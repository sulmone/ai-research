"""Barrier 3 (partial sums) step 2: cut ranks of real (toy) decomposition networks over Q and F_2.

For each network and each separator we report
  wires      : bits of the variables that cross the cut (what the network actually uses),
  rkQ, rk2   : rank over Q and over F_2 of the left tensor L(x_left, sigma_cut),
               obtained by exact contraction of the left half of the network,
  req_fixR   : rank of the unfolding of the network value W at the fixed target R
               (E2's fixed-R prediction |Im S_J cap (R - Im S_Jc)|; any network for this R),
  req_Robl   : |I_j|, the partial sums of extendable prefixes (Theorem 2 requirement;
               E2's "R as input" prediction |Im S_J|),
  req_seed   : Theorem 1 requirement for seed-local networks (Bochum only),
  e2_synth   : E2's synthetic min(j*k, b) with k = log2(#valid indices per block), b = log2 r.
Usage: python3 -I measure.py SCRIPTDIR OUTJSON
"""
import itertools, json, math, random, sys, time
from multiprocessing import Pool
sys.path.insert(0, sys.argv[1])
from nets import *
import flint

PRIMES = [(1 << 61) - 1, 4611686018427387847]   # rank mod large primes (lower bound on rank_Q)


def rank_exact(rows, ncols):
    """rows: list of dicts col->int. Returns (rank_Q, rank_F2, method)."""
    # drop zero rows, dedupe identical rows
    rs = {}
    for r in rows:
        r = {c: v for c, v in r.items() if v}
        if r:
            rs[tuple(sorted(r.items()))] = r
    rows = list(rs.values())
    if not rows:
        return 0, 0, "zero"
    cols = sorted(set(c for r in rows for c in r))
    if all(len(r) == 1 for r in rows):
        # every row is a multiple of a unit vector: rank = #distinct columns with a nonzero
        q = len(set(next(iter(r)) for r in rows))
        f2 = len(set(next(iter(r)) for r in rows if next(iter(r.values())) % 2))
        return q, f2, "unit-rows"
    ci = {c: i for i, c in enumerate(cols)}
    n, k = len(rows), len(cols)
    flat2 = [0] * (n * k)
    flatz = [0] * (n * k)
    for i, r in enumerate(rows):
        for c, v in r.items():
            flat2[i * k + ci[c]] = v % 2
            flatz[i * k + ci[c]] = v
    rk2 = flint.nmod_mat(n, k, flat2, 2).rank()
    if n * k <= 1500 * 1500:
        rkq = flint.fmpz_mat(n, k, flatz).rank()
        meth = "exact fmpz"
    else:
        rkq = max(flint.nmod_mat(n, k, [v % q for v in flatz], q).rank() for q in PRIMES)
        meth = "mod two 61/62-bit primes (lower bound, equal w.h.p.)"
    return rkq, rk2, meth


def left_tensor(net, left_groups):
    left = [c for c in net.cons if c.group in left_groups]
    cut = net.cut_vars(left)
    lv = set(v for c in left for v in c.vars)
    lopen = [v.name for v in net.open_vars() if v.name in lv]
    rows = []
    keys = []
    for vals in itertools.product(*[net.vars[o].domain for o in lopen]):
        fixed = dict(zip(lopen, vals))
        sols = net.enumerate(left, fixed)
        row = {}
        for s_ in sols:
            key = tuple(s_[c] for c in cut)
            row[key] = row.get(key, 0) + 1
        rows.append(row)
        keys.append(vals)
    wires = sum(net.vars[c].bits for c in cut)
    return rows, keys, cut, wires, lopen


def full_W(net):
    opens = [v.name for v in net.open_vars()]
    W = {}
    for vals in itertools.product(*[net.vars[o].domain for o in opens]):
        n = len(net.enumerate(net.cons, dict(zip(opens, vals))))
        if n:
            W[vals] = n
    return opens, W


def unfold_rank(opens, W, left_open):
    li = [opens.index(o) for o in left_open]
    ri = [i for i in range(len(opens)) if i not in li]
    rows = {}
    for x, w in W.items():
        lk = tuple(x[i] for i in li)
        rk = tuple(x[i] for i in ri)
        rows.setdefault(lk, {})[rk] = w
    q, f2, _ = rank_exact(list(rows.values()), None)
    return q, f2


def lg(n):
    return round(math.log2(n), 2) if n > 0 else float("-inf")


def chain_points(E, pts_of_row):
    pass


def run_chain(name, E, net, m, block_pts, R, group_sets, prefix_sums, extra=None):
    """block_pts[i]: list of points of block i (valid indices); prefix_sums(J) -> set of
    partial sums of extendable prefixes for left block set J (Theorem 2 requirement)."""
    t0 = time.time()
    opens, W = full_W(net)
    res = []
    b = math.log2(E.order)
    for label, groups, J in group_sets:
        rows, keys, cut, wires, lopen = left_tensor(net, groups)
        rkq, rk2, meth = rank_exact(rows, None)
        fq, f2 = unfold_rank(opens, W, lopen)
        Ij = prefix_sums(J)
        kbits = sum(math.log2(len(block_pts[i])) for i in J)
        rec = dict(network=name, p=E.p, r=E.order, m=m, cut=label, cut_vars=cut, wires=wires,
                   rank_L_Q=rkq, rank_L_F2=rk2, log2_rank_L_Q=lg(rkq), log2_rank_L_F2=lg(rk2), rank_method=meth,
                   req_fixR_Q=fq, req_fixR_F2=f2, log2_req_fixR=lg(fq),
                   req_Robl=len(Ij), log2_req_Robl=lg(len(Ij)),
                   e2_synth=round(min(kbits, b), 2), b=round(b, 2),
                   solutions=sum(W.values()))
        if extra:
            rec.update(extra(J))
        res.append(rec)
        print(json.dumps(rec), flush=True)
    print(f"# {name} done in {time.time() - t0:.1f}s", flush=True)
    return res


def sums_of(E, blocks, generic=True):
    """Distinct partial sums S_J over tuples of the given point lists, Kaarelson-generic
    steps only (no S = O, no equal x in a step) when generic=True."""
    cur = {P: 1 for P in blocks[0]}
    for B in blocks[1:]:
        nxt = {}
        for S in cur:
            for P in B:
                if generic and (S is None or S[0] == P[0]):
                    continue
                T = E.add(S, P)
                if generic and T is None:
                    continue
                nxt[T] = 1
        cur = nxt
    return set(cur)


def main():
    out = sys.argv[2]
    rnd = random.Random(2026)
    results = []
    # ---------------- Kaarelson-style chains (box factor base), Section 3.1 identities
    for p, m in ((1009, 3), (1009, 4), (4099, 3)):
        E = prime_order_curve(p, rnd)
        pts = E.points()
        Bx = round(p ** (1 / m)) + (2 if m == 4 else 1)
        box = [P for P in pts if P[0] < Bx]
        blocks = [box] * m
        # target with several decompositions
        def gen_sum(t, E=E):
            S = t[0]
            for P in t[1:]:
                if S is None or S[0] == P[0]:
                    return None
                S = E.add(S, P)
            return S
        cand = [gen_sum([rnd.choice(box) for _ in range(m)]) for _ in range(60)]
        cand = [c for c in cand if c is not None]
        boxset = set(box)

        def ndec(R, E=E, box=box, boxset=boxset, m=m):
            n = 0
            for t in itertools.product(box, repeat=m - 1):
                S = None
                for P in t:
                    S = E.add(S, P)
                P = E.add(R, E.neg(S))
                if P in boxset and gen_sum(list(t) + [P]) == R:
                    n += 1
            return n

        R = max(cand[:12], key=ndec)
        net = kaarelson_chain(E, m, Bx, R)
        gs = [(f"chain j={j}", set(range(j + 1)), list(range(j + 1))) for j in range(m - 1)]

        def pref(J, E=E, blocks=blocks, m=m):
            # extendable prefixes: partial sums of generic prefixes that extend generically for some R
            left = sums_of(E, [blocks[i] for i in J])
            rest = [blocks[i] for i in range(len(J), m)]
            return set(S for S in left if any(S is not None and S[0] != P[0] for P in rest[0]))

        results += run_chain(f"Kaarelson3.1-chain box Bx={Bx}", E, net, m, blocks, R, gs, pref)
        if m == 4:
            nett = kaarelson_tree(E, Bx, R)
            gt = [("tree {0,1}|{2,3},R", {0}, [0, 1]), ("tree {2,3}|{0,1},R", {1}, [2, 3])]
            results += run_chain(f"Kaarelson3.1-tree box Bx={Bx}", E, nett, 4, blocks, R, gt,
                                 lambda J, E=E, blocks=blocks: sums_of(E, [blocks[i] for i in J]))
    # ---------------- S3 x-only chains (box), not parsimonious
    for p, m in ((1009, 3), (1009, 4), (4099, 3)):
        E = prime_order_curve(p, rnd)
        pts = E.points()
        Bx = round(p ** (1 / m)) + (2 if m == 4 else 1)
        box = [P for P in pts if P[0] < Bx]
        R = None
        while R is None:
            t = [rnd.choice(box) for _ in range(m)]
            S = t[0]
            for P in t[1:]:
                S = E.add(S, P)
            R = S
        net = s3_chain(E, m, Bx, R[0])
        gs = [(f"chain j={j}", set(range(j + 1)), list(range(j + 1))) for j in range(m - 1)]
        xb = sorted(set(P[0] for P in box))

        def xpref(J, E=E, box=box):
            # x-coordinates of +-partial sums: what an x-only chain can carry
            return set(S[0] for S in sums_of(E, [box] * len(J), generic=False) if S is not None)

        results += run_chain(f"S3-chain box Bx={Bx}", E, net, m, [xb] * m, R, gs, xpref)
    # ---------------- Bochum-style hashed factor bases, index model, chain layout
    for p, m in ((251, 3), (1009, 3)):
        E = prime_order_curve(p, rnd)
        pts = E.points()
        r = E.order
        s = next(q for q in range(2 * p, 4 * p + 1) if is_prime(q))
        T = 2 * r ** (1 / m)
        tau = max(2, round(s * T / r))
        seeds = [(rnd.randrange(1, s), rnd.randrange(s)) for _ in range(m)]
        enc = lambda P: 2 * P[0] + (P[1] & 1)
        F = [[P for P in pts if (al * enc(P) + be) % s < tau] for (al, be) in seeds]
        R = max(rnd.sample(pts, 40), key=lambda R: len([1 for t in itertools.product(F[0], F[1])
                                                        if t[0][0] != t[1][0] and E.add(*t) == R]))
        net = bochum_chain(E, m, seeds, s, tau, R, "index")
        gs = [(f"chain j={j}", set(range(j + 1)), list(range(j + 1))) for j in range(m - 1)]

        def prefB(J, E=E, F=F, m=m):
            left = sums_of(E, [F[i] for i in J])
            nxt = F[len(J)]
            return set(S for S in left if any(S[0] != P[0] for P in nxt))

        def seedreq(J, E=E, F=F, m=m, R=R):
            # Theorem 1 (knowledge class = left blocks): |R - Im S_{right}| \ {O}
            right = [F[i] for i in range(m) if i not in J]
            Ir = sums_of(E, right, generic=False)
            Q = set(E.add(R, E.neg(S)) for S in Ir) - {None}
            return dict(req_seed=len(Q), log2_req_seed=lg(len(Q)))

        results += run_chain(f"Bochum-hashed-index-chain tau={tau} |F|={[len(f) for f in F]}", E, net, m, F, R,
                             gs, prefB, seedreq)
        # delta(V_i): the seed-dependent vertex hash_i alone
        for i in range(m):
            Q = generic_Q(E, F, R, i)
            # left tensor of V_i over rows (seed_i, h_i): sample seeds
            ss = [(rnd.randrange(1, s), rnd.randrange(s)) for _ in range(300)]
            reach = set()
            for (al, be) in ss:
                ai = pow(al, -1, s)
                for h in range(tau):
                    e = (h - be) * ai % s
                    if e < 2 * p:
                        reach.add(e)
            wires = bitlen(2 * p)
            # M_i = L_i B_i: rank = rank of B_i on reached e; B_i[e, x_-i] = 1 iff decode(e) = R - S_-i
            # (contracted below by the network itself for p = 251 only)
            rec = dict(network="Bochum-hashed-index delta(V_i)", p=p, r=r, m=m, cut=f"delta(V_{i})",
                       wires=wires, rank_L_reached_e=len(reach), log2_rank_L=lg(len(reach)),
                       req_seed=len(Q), log2_req_seed=lg(len(Q)), b=round(math.log2(r), 2))
            if p == 251:
                rec.update(bochum_Mi(E, m, seeds, s, tau, R, i, reach, F))
            results.append(rec)
            print(json.dumps(rec), flush=True)
    json.dump(results, open(out, "w"), indent=1)


def generic_Q(E, F, R, i):
    """Points P such that inserting P at slot i of some tuple of the other blocks gives a
    generic decomposition of R (the set Q_i of Theorem 1 for the network's solution set)."""
    m = len(F)
    others = [F[j] for j in range(m) if j != i]
    Q = set()
    for t in itertools.product(*others):
        S = None
        for P in t:
            S = E.add(S, P)
        P = E.add(R, E.neg(S))
        if P is None:
            continue
        tup = list(t[:i]) + [P] + list(t[i:])
        A = tup[0]
        ok = True
        for B in tup[1:]:
            if A is None or A[0] == B[0]:
                ok = False
                break
            A = E.add(A, B)
        if ok and A == R:
            Q.add(P)
    return Q


def bochum_Mi(E, m, seeds, s, tau, R, i, reach, F):
    """Contract the complement of V_i with the network: B_i[e, x_-i]. Then rank of M_i
    restricted to reached rows over Q and F_2."""
    net = bochum_chain(E, m, seeds, s, tau, R, "index")
    right = [c for c in net.cons if c.name != f"hash{i}"]
    opens = [v.name for v in net.open_vars() if v.name != f"h{i}"]
    rows = []
    for e in sorted(reach):
        row = {}
        for vals in itertools.product(*[net.vars[o].domain for o in opens]):
            fixed = dict(zip(opens, vals))
            fixed[f"e{i}"] = e
            n = len(net.enumerate(right, fixed))
            if n:
                row[vals] = n
        rows.append(row)
    q, f2, meth = rank_exact(rows, None)
    return dict(rank_Mi_Q=q, rank_Mi_F2=f2, log2_rank_Mi=lg(q), Mi_method=meth)


if __name__ == "__main__":
    main()
