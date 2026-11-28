"""Exact contraction of a finalized BTN.

Method: sparse variable elimination by a frontier sweep.  The partial contraction over the vertices
processed so far is stored as a table of (assignment of the frontier edges, integer count) rows with
zero rows omitted; this is exactly the partial tensor sum_{eliminated edges} prod_{processed v} P_v,
restricted to its nonzero entries.  Processing a vertex = multiplying in its 0/1 predicate tensor (a
relational join); an edge is summed out as soon as both of its ports are processed, unless it is kept
open (rows that then coincide are merged, adding counts).  Counts are int64 with an overflow guard.
No semantics of the gadgets are used: only the predicates P_v, evaluated on all 2^deg(v) bit tuples.
Rows are stored bit-packed (uint64 words, one slot per frontier edge).

contract_block(N, vids, keep)  -> Table over the kept + boundary edges of the vertex set vids.
contract_all(N, keep)          -> Table over keep, all vertices.
"""
import itertools
import numpy as np

ONE = np.uint64(1)


def relation(N, v):
    edges, pred, name = N.V[v]
    k = len(edges)
    sat = [t for t in itertools.product((0, 1), repeat=k) if pred(t)]
    return np.array(sat, dtype=np.uint8).reshape(len(sat), k)


class Table:
    def __init__(self):
        self.slot = {}          # live frontier edge -> bit slot
        self.free = []
        self.nslots = 0
        self.W = np.zeros((1, 1), dtype=np.uint64)
        self.cnt = np.ones(1, dtype=np.int64)

    @property
    def cols(self):
        return list(self.slot)

    def nrows(self):
        return len(self.cnt)

    def bit(self, e):
        if e not in self.slot and self.nrows() == 0:
            return np.zeros(0, dtype=np.uint8)
        s = self.slot[e]
        return ((self.W[:, s >> 6] >> np.uint64(s & 63)) & ONE).astype(np.uint8)

    def new_slot(self, e):
        if self.free:
            s = self.free.pop()
        else:
            s = self.nslots
            self.nslots += 1
            if (s >> 6) >= self.W.shape[1]:
                self.W = np.hstack([self.W, np.zeros((self.W.shape[0], 1), dtype=np.uint64)])
        self.slot[e] = s
        return s

    def drop(self, e):
        s = self.slot.pop(e)
        self.W[:, s >> 6] &= ~(ONE << np.uint64(s & 63))
        self.free.append(s)

    def dedupe(self):
        n = self.nrows()
        if n <= 1:
            return
        W = np.ascontiguousarray(self.W)
        V = W.view(np.dtype((np.void, W.shape[1] * 8))).ravel()
        u, first, inv = np.unique(V, return_index=True, return_inverse=True)
        if len(u) == n:
            return
        c = np.zeros(len(u), dtype=np.int64)
        np.add.at(c, inv.ravel(), self.cnt)
        self.W = W[first]
        self.cnt = c

    def total(self):
        return int(self.cnt.sum())


def join(T, edges, sat):
    """Multiply the table T by the 0/1 tensor of a vertex with edges `edges` and satisfying rows `sat`."""
    sh = [j for j, e in enumerate(edges) if e in T.slot]
    nw = [j for j, e in enumerate(edges) if e not in T.slot]
    n = T.nrows()
    if sh:
        keyT = np.zeros(n, dtype=np.int64)
        for i, j in enumerate(sh):
            keyT |= T.bit(edges[j]).astype(np.int64) << i
        w = (1 << np.arange(len(sh))).astype(np.int64)
        keyA = sat[:, sh].astype(np.int64) @ w if len(sat) else np.zeros(0, np.int64)
    else:
        keyT = np.zeros(n, dtype=np.int64)
        keyA = np.zeros(len(sat), dtype=np.int64)
    K = 1 << len(sh)
    cntA = np.bincount(keyA, minlength=K)
    num = cntA[keyT]
    if not nw:
        mask = num > 0
        if not mask.all():
            T.W = T.W[mask]
            T.cnt = T.cnt[mask]
        return
    order = np.argsort(keyA, kind='stable')
    start = np.concatenate([[0], np.cumsum(cntA)[:-1]])
    if (num == 1).all():
        idx = None
        arow = order[start[keyT]]
    else:
        idx = np.repeat(np.arange(n), num)
        offs = np.arange(len(idx)) - np.repeat(np.cumsum(num) - num, num)
        arow = order[start[keyT][idx] + offs]
        T.W = T.W[idx]
        T.cnt = T.cnt[idx]
    for j in nw:
        s = T.new_slot(edges[j])
        T.W[:, s >> 6] |= sat[arow, j].astype(np.uint64) << np.uint64(s & 63)


def schedule(N, vids):
    """Order: block vertices in construction order; an auxiliary vertex (finalize equality vertex,
    interface end, constant, any degree<=1 vertex) is placed right before the first vertex that
    touches one of its edges; degree-1 vertices on the edges of a placed vertex follow at once."""
    inb = set(vids)
    eager = set(v for v in vids if N.aux[v] or len(N.V[v][0]) <= 1)
    done = set()
    out = []

    def other(e, v):
        a, b = N.ports[e]
        return b if a == v else a

    def place(u):
        if u in done:
            return
        done.add(u)
        out.append(u)
        for e in N.V[u][0]:
            w = other(e, u)
            if w in inb and w in eager and w not in done and len(N.V[w][0]) <= 1:
                done.add(w)
                out.append(w)

    def place_connected(w):
        """Place aux vertex w; if w belongs to a partly placed equality tree, first place the path of
        tree vertices that links w to the placed part (otherwise its bits would enter unconstrained)."""
        par = {w: None}
        queue = [w]
        hit = None
        while queue and hit is None:
            x = queue.pop(0)
            for e in N.V[x][0]:
                y = other(e, x)
                if y in done:
                    hit = x
                    break
            if hit is not None:
                break
            for e in N.V[x][0]:
                y = other(e, x)
                if y in inb and y in eager and y not in done and y not in par and len(N.V[y][0]) > 1:
                    par[y] = x
                    queue.append(y)
        if hit is None:
            place(w)
            return
        path = []
        x = hit
        while x is not None:
            path.append(x)
            x = par[x]
        for x in path:          # from the placed side towards w
            place(x)

    for v in vids:
        if v in done or v in eager:
            continue
        for e in N.V[v][0]:
            w = other(e, v)
            if w in inb and w in eager and w not in done:
                place_connected(w)
        place(v)
    for v in vids:            # leftovers (aux vertices whose neighbours are all auxiliary)
        if v not in done:
            place(v)
    return out


def schedule_greedy(N, vids):
    """Greedy elimination order (min estimated growth).  For a regular vertex v let k(v) be the number
    of its edges already 'known' (on the frontier, in an equality group already on the frontier, or
    pinned by a constant).  Its estimated row growth is log2 |sat(v)| - k(v): filters (< 0) first,
    functional gates (0) next, guesses (> 0) last; ties by construction order.  Auxiliary vertices are
    placed as in schedule().  Any order gives the same exact contraction; this one keeps tables small."""
    import heapq, math
    inb = set(vids)
    eager = set(v for v in vids if N.aux[v] or len(N.V[v][0]) <= 1)
    regular = [v for v in vids if v not in eager]
    pos = {v: i for i, v in enumerate(vids)}
    grp = lambda e: N.origin.get(e, e)

    def other(e, v):
        a, b = N.ports[e]
        return b if a == v else a

    logsat = {}
    for v in regular:
        logsat[v] = math.log2(max(1, len(relation(N, v))))
    constpinned = set()
    for v in eager:
        if len(N.V[v][0]) == 1 and len(relation(N, v)) == 1:
            constpinned.add(N.V[v][0][0])
    active = set()
    users = {}
    for v in regular:
        for e in N.V[v][0]:
            users.setdefault(grp(e), set()).add(v)
    def known_count(v):
        return sum(1 for e in N.V[v][0] if e in constpinned or grp(e) in active)
    score = {v: logsat[v] - known_count(v) for v in regular}
    heap = [(score[v], pos[v], v) for v in regular]
    heapq.heapify(heap)
    done = set()
    out = []

    def activate(e):
        g = grp(e)
        if g in active:
            return
        active.add(g)
        for u in users.get(g, ()):
            if u not in done:
                score[u] = logsat[u] - known_count(u)
                heapq.heappush(heap, (score[u], pos[u], u))

    def place(u):
        if u in done:
            return
        done.add(u)
        out.append(u)
        for e in N.V[u][0]:
            activate(e)
            w = other(e, u)
            if w in inb and w in eager and w not in done and len(N.V[w][0]) <= 1:
                done.add(w)
                out.append(w)

    def place_connected(w):
        par = {w: None}
        queue = [w]
        hit = None
        while queue and hit is None:
            x = queue.pop(0)
            for e in N.V[x][0]:
                if other(e, x) in done:
                    hit = x
                    break
            if hit is not None:
                break
            for e in N.V[x][0]:
                y = other(e, x)
                if y in inb and y in eager and y not in done and y not in par and len(N.V[y][0]) > 1:
                    par[y] = x
                    queue.append(y)
        if hit is None:
            place(w)
            return
        path = []
        x = hit
        while x is not None:
            path.append(x)
            x = par[x]
        for x in path:
            place(x)

    while heap:
        sc, _, v = heapq.heappop(heap)
        if v in done or sc != score[v]:
            continue
        for e in N.V[v][0]:
            w = other(e, v)
            if w in inb and w in eager and w not in done:
                place_connected(w)
        place(v)
    for v in vids:
        if v not in done:
            place(v)
    return out


def contract_block(N, vids, keep=(), verbose=False, max_rows=None, progress=0, order='construction', pins=None):
    """pins: optional {edge: bit} for KEPT edges; the table starts with these edges fixed, which is the
    same as attaching a constant vertex to each (used to split an open word into its values)."""
    assert N.final
    inb = set(vids)
    keep = set(keep)
    remaining = {}
    for v in vids:
        for e in N.V[v][0]:
            remaining[e] = remaining.get(e, 0) + 1
    for e in remaining:
        if any(u not in inb for u in N.ports[e]):
            keep.add(e)          # boundary edge
    T = Table()
    if pins:
        for e, b in pins.items():
            assert e in keep
            sl = T.new_slot(e)
            T.W[:, sl >> 6] |= np.uint64(int(b)) << np.uint64(sl & 63)
    last = 1
    peak = 1
    order = schedule_greedy(N, vids) if order == 'greedy' else schedule(N, vids)
    assert len(order) == len(vids) and len(set(order)) == len(vids)
    seen_dead = set()
    for step, v in enumerate(order):
        edges = N.V[v][0]
        for e in edges:
            assert e not in seen_dead, 'edge re-entered the frontier after being summed out'
        join(T, edges, relation(N, v))
        dropped = False
        for e in edges:
            remaining[e] -= 1
            if remaining[e] == 0 and e not in keep:
                T.drop(e)
                seen_dead.add(e)
                dropped = True
        n = T.nrows()
        peak = max(peak, n)
        if max_rows and n > max_rows:
            raise MemoryError(f'table exceeded {max_rows} rows at step {step}')
        if dropped and n > 2 * last and n > 256:
            T.dedupe()
            last = max(T.nrows(), 1)
            if T.cnt.max(initial=0) >= (1 << 62):      # counts change only when rows merge
                raise OverflowError('count overflow guard')
        if progress and step % progress == 0:
            print(f'    step {step}/{len(order)} rows {n} cols {len(T.slot)} vertex {N.V[v][2]}', flush=True)
        if n == 0:
            break
    T.dedupe()
    if T.cnt.max(initial=0) >= (1 << 62):
        raise OverflowError('count overflow guard')
    T.peak = peak
    if verbose:
        print(f'  block of {len(vids)} vertices: peak rows {peak}, final rows {T.nrows()}, cols {len(T.slot)}')
    return T


def contract_all(N, keep=(), **kw):
    return contract_block(N, list(range(len(N.V))), keep, **kw)


def column_values(T, words):
    """Integer value of each word (list of edges) in each row of T."""
    out = []
    for w in words:
        v = np.zeros(T.nrows(), dtype=np.int64)
        for i, e in enumerate(w):
            v |= T.bit(e).astype(np.int64) << i
        out.append(v)
    return out
