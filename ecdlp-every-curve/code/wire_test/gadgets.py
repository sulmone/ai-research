"""Bit-level Bochum gadgets for the wire-level test of the paper's Lemma 4.3 (2026-11-27).

Every gadget is built from BTN vertices and edges only (one bit per edge).  Words are lists of edge ids,
least significant bit first.  References are to Bochum v0.2 (bochum-excerpts.md).

  Lemma 2   : add (ripple carry, one vertex per bit, c_0 = 0, c_d = z_d), less (ripple comparison
              chain, LSB first, final state pinned to 1), is_zero (OR chain, final state pinned 0),
              gated_eq (one vertex per bit checking sigma = 0 or a_i = b_i, sigma shared by an
              equality tree), copying (sharing + equality trees, done by finalize).
  Theorem 3 : SUBSTITUTED by a schoolbook multiplier (AND vertices + Lemma 2 ripple adders).  It is
              parsimonious and has constant degree, but O(d^2) edges instead of O(d).
  Lemma 8   : add_mod (guess bit beta and (d+1)-bit word s; x + y = s and z + beta*q = s, beta*q is
              beta wired to the one-positions of q), mul_mod (guess d-bit theta; x*y = theta*q + z by
              two multipliers and one Lemma 2 adder on 2d-bit words); both check x, y, z < q.
  Corollary 1/2 : modular words mod p, zero tests, five selectors, switched constraints evaluated
              unconditionally then gated equality, lambda forced to 0 in the inactive cases,
              point validity.
  Lemma 4.3 : build_decomposition (chain, pins, enc by wires, hash via Lemma 8, comparison via Lemma 2).
"""
import itertools
from btn import BTN

# Negative controls only (mutants.py): names of deliberately removed constraints.  Empty = faithful.
MUT = set()
# Optional alternative multiplier (a function mul(N, a, b) -> 2d-bit word), e.g. a second, independent implementation,
# used by mul_mod instead of the interleaved schoolbook rows.  None = own multiplier.
ALT_MUL = None
# Optional alternative Lemma 2 gadgets: ALT_L2 = (add_check(N,a,b,z), less_than(N,a,b), gated_eq(N,sig,a,b)).
ALT_L2 = None


# ----------------------------------------------------------------------------------------------
# Framework extension: block tags, self-loop-free finalize, origin map, binary equality trees.
# ----------------------------------------------------------------------------------------------
class BTN2(BTN):
    """BTN with (i) a block tag per vertex, (ii) a finalize that also splits an edge used twice by the
    same vertex (Bochum's graphs have no self-loops), (iii) origin[c] = e for every copy edge c made by
    finalize, (iv) equality trees of arity eq_arity (3 = binary tree as in Bochum's Lemma 2 proof)."""

    def __init__(self, eq_arity=3):
        super().__init__()
        self.tag = []
        self.block = 'main'
        self.aux = []          # True for vertices added by finalize
        self.origin = {}
        self.eq_arity = eq_arity

    def vertex(self, edges, pred, name=''):
        vid = super().vertex(edges, pred, name)
        self.tag.append(self.block)
        self.aux.append(False)
        return vid

    def _auxvertex(self, edges, pred, name, tag):
        vid = BTN.vertex(self, edges, pred, name)
        self.tag.append(tag)
        self.aux.append(True)
        return vid

    def finalize(self):
        assert not self.final
        n = len(self.ports)
        for e in range(n):
            ps = self.ports[e]
            if len(ps) == 0:
                raise ValueError(f'edge {e} is used by no vertex')
            if len(ps) == 1:
                self._auxvertex([e], lambda t: True, 'interface-end', self.tag[ps[0]])
            elif len(ps) > 2 or ps[0] == ps[1]:
                users = ps[:]
                tag0 = self.tag[users[0]]
                # group the users by block; the first group keeps e (for users[0]); every other
                # block gets ONE link edge, joined to its own users by a local equality tree, so
                # that blocks share exactly one edge per shared bit.
                groups = {}
                for k, v in enumerate(users):
                    groups.setdefault(self.tag[v], []).append((k, v))
                main = []
                for tg, members in groups.items():
                    local = []
                    for k, v in members:
                        if k == 0:
                            local.append(e)
                            continue
                        c = self.edge()
                        self.origin[c] = e
                        self._reroute(v, e, c)
                        local.append(c)
                    if tg == tag0:
                        main.extend(local)
                    elif len(local) == 1:
                        main.append(local[0])          # a single user: its copy is the link edge
                    else:
                        L = self.edge()
                        self.origin[L] = e
                        self._eq_tree([L] + local, tg, e)
                        main.append(L)
                self.ports[e] = [users[0]]
                self._eq_tree(main, tag0, e)
        self.final = True
        for e, ps in enumerate(self.ports):
            assert len(ps) == 2 and ps[0] != ps[1], (e, ps)

    def _reroute(self, v, e, c):
        edges, pred, name = self.V[v]
        lst = list(edges)
        lst[_last_index(lst, e)] = c
        self.V[v] = (tuple(lst), pred, name)
        self.ports[c].append(v)

    def _eq_tree(self, edges, tag, orig):
        a = self.eq_arity
        eqp = lambda t: len(set(t)) == 1
        while len(edges) > a:
            head, edges = edges[:a - 1], edges[a - 1:]
            j = self.edge()
            self.origin[j] = orig
            self._auxvertex(head + [j], eqp, 'eq', tag)
            edges = edges + [j]
        self._auxvertex(edges, eqp, 'eq', tag)


def _last_index(lst, e):
    # replace the LAST remaining occurrence of e (the first occurrence keeps e for users[0] when the
    # same vertex appears twice in ports)
    for i in range(len(lst) - 1, -1, -1):
        if lst[i] == e:
            return i
    raise ValueError


def bits(v, d):
    return [(v >> i) & 1 for i in range(d)]


def wval(bitsvals):
    return sum(int(b) << i for i, b in enumerate(bitsvals))


def const_word(N, value, d):
    w = N.word(d)
    N.const_word(w, value)
    return w


def pad(N, w, d):
    """Extend word w to d bits with pinned zero edges."""
    assert len(w) <= d
    extra = N.word(d - len(w))
    for e in extra:
        N.const(e, 0)
    return list(w) + extra


# ----------------------------------------------------------------------------------------------
# Lemma 2
# ----------------------------------------------------------------------------------------------
def _p_add_first(t):      # (a0, b0, z0, c1)   with c0 = 0
    a, b, z, c1 = t
    return a + b == z + 2 * c1


def _p_add_mid(t):        # (ai, bi, ci, zi, ci+1)
    a, b, c, z, c1 = t
    return a + b + c == z + 2 * c1


def _add_vertex(N, a, b, z, carries, i):
    if i == 0:
        N.vertex([a[0], b[0], z[0], carries[1]], _p_add_first, 'add')
    else:
        N.vertex([a[i], b[i], carries[i], z[i], carries[i + 1]], _p_add_mid, 'add')


def add(N, a, b, z=None):
    """Lemma 2 adder a + b = z; len(a) == len(b) == d, len(z) == d + 1.  Returns z.
    Vertex v_i checks a_i + b_i + c_i = z_i + 2 c_{i+1}; c_0 = 0 (absent), c_d = z_d."""
    d = len(a)
    assert len(b) == d and d >= 1
    if z is None:
        z = N.word(d + 1)
    assert len(z) == d + 1
    if ALT_L2 is not None:
        ALT_L2[0](N, a, b, z)
        return z
    carries = [None] + N.word(d - 1) + [z[d]]      # c_1..c_{d-1} auxiliary, c_d = z_d
    for i in range(d):
        _add_vertex(N, a, b, z, carries, i)
    return z


def _p_less_first(t):     # (a0, b0, l1)  with l0 = 0
    a, b, l1 = t
    return l1 == int(a < b)


def _p_less_mid(t):       # (ai, bi, li, li+1)
    a, b, l, l1 = t
    return l1 == int(a < b or (a == b and l == 1))


def less(N, a, b):
    """Lemma 2 comparison a < b (ripple chain LSB -> MSB, state = [a mod 2^i < b mod 2^i])."""
    d = len(a)
    assert len(b) == d
    if ALT_L2 is not None:
        ALT_L2[1](N, a, b)
        return
    l = [None] + N.word(d)
    for i in range(d):
        if i == 0:
            N.vertex([a[0], b[0], l[1]], _p_less_first, 'less')
        else:
            N.vertex([a[i], b[i], l[i], l[i + 1]], _p_less_mid, 'less')
    N.const(l[d], 1)


def is_zero(N, a):
    """Lemma 2 zero test a = 0 (OR chain, o_{i+1} = o_i or a_i, final state pinned to 0)."""
    d = len(a)
    o = [None] + N.word(d)
    for i in range(d):
        if i == 0:
            N.vertex([a[0], o[1]], lambda t: t[1] == t[0], 'or')
        else:
            N.vertex([a[i], o[i], o[i + 1]], lambda t: t[2] == (t[0] | t[1]), 'or')
    N.const(o[d], 0)


def _p_gated(t):          # (sigma, ai, bi)
    s, a, b = t
    return s == 0 or a == b


def gated_eq(N, sigma, a, b):
    """Lemma 2 gated equality sigma => (a = b); sigma is one edge, shared (equality tree by finalize)."""
    assert len(a) == len(b)
    if ALT_L2 is not None:
        ALT_L2[2](N, sigma, a, b)
        return
    for i in range(len(a)):
        N.vertex([sigma, a[i], b[i]], _p_gated, 'gated')


# ----------------------------------------------------------------------------------------------
# Multiplication (stand-in for Bochum's Theorem 3)
# ----------------------------------------------------------------------------------------------
def _p_and(t):
    a, b, c = t
    return c == (a & b)


def mul_gen(N, a, b):
    """Schoolbook multiplier a * b (SUBSTITUTE for Theorem 3): row j = AND vertices a_i & b_j, added
    to the accumulator by a Lemma 2 adder.  Generator: yields the accumulator after each row (its bits
    0..j are final after row j); the last yield is the full product word of len(a) + len(b) bits."""
    la, lb = len(a), len(b)
    acc = None
    L = la + lb
    for j in range(lb):
        r = N.word(la)
        for i in range(la):
            N.vertex([a[i], b[j], r[i]], _p_and, 'and')
        if j == 0:
            acc = r
        else:
            hi = acc[j:]
            w = max(len(hi), la)
            hi = pad(N, hi, w)
            rj = pad(N, r, w)
            sm = add(N, hi, rj)
            acc = acc[:j] + sm
        if j < lb - 1:
            yield acc
    if len(acc) < L:
        acc = pad(N, acc, L)
    elif len(acc) > L:
        for e in acc[L:]:
            N.const(e, 0)      # these top bits equal 0 for every input (a*b < 2^(la+lb))
        acc = acc[:L]
    yield acc


def mul(N, a, b, z=None):
    """Schoolbook multiplier a * b = z, len(z) = len(a) + len(b).  SUBSTITUTE for Theorem 3."""
    for acc in mul_gen(N, a, b):
        pass
    if z is None:
        return acc
    for e, f in zip(acc, z):      # z given: share by equality vertices (Composing gadgets)
        N.vertex([e, f], lambda t: t[0] == t[1], 'eqw')
    return z


# ----------------------------------------------------------------------------------------------
# Lemma 8 (canonical words modulo a public q, d = len(word), q < 2^d)
# ----------------------------------------------------------------------------------------------
def canon(N, x, q):
    less(N, x, const_word(N, q, len(x)))


def add_mod(N, x, y, z, q):
    """x + y = z (mod q) on canonical d-bit words.  Guesses beta (1 bit) and s ((d+1)-bit word):
    x + y = s and z + beta*q = s (two Lemma 2 adders), x, y, z < q (three Lemma 2 comparisons).
    Construction order (irrelevant to the network, relevant to contraction speed): the two adders
    bit by bit interleaved, the comparisons last."""
    d = len(x)
    assert len(y) == d and len(z) == d and q < (1 << d)
    beta = N.edge()
    s = N.word(d + 1)
    bq = []
    for i in range(d):
        if (q >> i) & 1:
            bq.append(beta)            # beta copied to the one-positions of q (shared edge)
        else:
            e = N.edge()
            N.const(e, 0)
            bq.append(e)
    if ALT_L2 is not None:
        add(N, x, y, s)
        add(N, z, bq, s)
        canon(N, x, q)
        canon(N, y, q)
        canon(N, z, q)
        return
    c1 = [None] + N.word(d - 1) + [s[d]]
    c2 = [None] + N.word(d - 1) + [s[d]]
    for i in range(d):
        _add_vertex(N, x, y, s, c1, i)        # x + y = s
        _add_vertex(N, z, bq, s, c2, i)       # z + beta q = s
    canon(N, x, q)
    canon(N, y, q)
    if 'no_canon_addmod_z' not in MUT:
        canon(N, z, q)


def mul_mod(N, x, y, z, q):
    """x * y = z (mod q): guess theta (d bits); check x*y = theta*q + z with two multipliers (q
    hard-coded) and one Lemma 2 adder on 2d-bit words (carry-out pinned 0), and x, y, z < q.
    Construction order: the rows of x*y and of q*theta interleaved with the final adder bits (bit j
    right after row j), the comparisons last."""
    d = len(x)
    assert len(y) == d and len(z) == d and q < (1 << d)
    theta = N.word(d)
    qw = const_word(N, q, d)
    if ALT_MUL is not None or ALT_L2 is not None:
        P = (ALT_MUL or mul)(N, x, y)
        Q = (ALT_MUL or mul)(N, qw, theta)
        assert len(P) == 2 * d and len(Q) == 2 * d
        zz = pad(N, z, 2 * d)
        top = N.edge()
        N.const(top, 0)
        add(N, Q, zz, P + [top])
        canon(N, x, q)
        canon(N, y, q)
        canon(N, z, q)
        return
    gP = mul_gen(N, x, y)
    gQ = mul_gen(N, qw, theta)
    zz = pad(N, z, 2 * d)
    top = N.edge()
    N.const(top, 0)
    carries = [None] + N.word(2 * d - 1) + [top]
    P = Q = None
    for j in range(d):
        P = next(gP)
        Q = next(gQ)
        _add_vertex(N, Q, zz, P, carries, j)   # Q + zz = P (+ top), bit j
    for j in range(d, 2 * d):
        _add_vertex(N, Q, zz, P, carries, j)
    assert len(P) == 2 * d and len(Q) == 2 * d
    canon(N, x, q)
    canon(N, y, q)
    canon(N, z, q)


# ----------------------------------------------------------------------------------------------
# Corollary 1 / 2 : arithmetic mod p on d-bit canonical words
# ----------------------------------------------------------------------------------------------
class ModP:
    def __init__(self, N, p, d):
        self.N, self.p, self.d = N, p, d

    def W(self):
        return self.N.word(self.d)

    def C(self, c):
        return const_word(self.N, c % self.p, self.d)

    def add(self, x, y, z=None):
        z = self.W() if z is None else z
        add_mod(self.N, x, y, z, self.p)
        return z

    def sub(self, x, y, z=None):          # z = x - y  <=>  y + z = x
        z = self.W() if z is None else z
        add_mod(self.N, y, z, x, self.p)
        return z

    def mul(self, x, y, z=None):
        z = self.W() if z is None else z
        mul_mod(self.N, x, y, z, self.p)
        return z

    def one_minus(self, x):               # z = 1 - x  <=>  x + z = 1
        z = self.W()
        add_mod(self.N, x, z, self.C(1), self.p)
        return z


def curve_eq(M, x, y, aE, bE):
    """The example after Corollary 1: x*x=u1, u1*x=u2, ca*x=u3, u2+u3=u4, u4+cb=u5, y*y=u5."""
    u1 = M.mul(x, x)
    u2 = M.mul(u1, x)
    u3 = M.mul(M.C(aE), x)
    u4 = M.add(u2, u3)
    u5 = M.add(u4, M.C(bE))
    M.mul(y, y, u5)


def valid_point(M, P, aE, bE):
    """Corollary 2: iota*iota = iota, iota*x = iota*y = 0, and (1 - iota) * (curve equation) = 0."""
    io, x, y = P
    M.mul(io, io, io)
    M.mul(io, x, M.C(0))
    M.mul(io, y, M.C(0))
    u1 = M.mul(x, x)
    u2 = M.mul(u1, x)
    u3 = M.mul(M.C(aE), x)
    u4 = M.add(u2, u3)
    u5 = M.add(u4, M.C(bE))
    lhs = M.mul(y, y)
    r = M.sub(lhs, u5)
    n = M.one_minus(io)
    M.mul(n, r, M.C(0))


def zero_test(M, a):
    """Corollary 2 step 1: guess zeta, e; a*zeta = 0, a*e = 1 - zeta, zeta*e = 0.  Returns (zeta, 1-zeta)."""
    zeta, e = M.W(), M.W()
    M.mul(a, zeta, M.C(0))
    omz = M.one_minus(zeta)
    M.mul(a, e, omz)
    if 'no_zeta_e' not in MUT:
        M.mul(zeta, e, M.C(0))
    return zeta, omz


def switched(M, sigma, C, D, mode):
    """sigma (C - D) = 0 with C, D already evaluated unconditionally.
    mode 'gated'  : Lemma 2 gated equality with selector bit sigma[0] (faithful reading of Cor. 2 proof)
    mode 'product': Lemma 8: diff = C - D, sigma * diff = 0 (literal formula sigma(C - D) = 0)."""
    if mode == 'gated':
        gated_eq(M.N, sigma[0], C, D)
    elif mode == 'product':
        diff = M.sub(C, D)
        M.mul(sigma, diff, M.C(0))
    else:
        raise ValueError(mode)


def point_add(M, P1, P2, P3, aE, bE, mode='gated', validity=True):
    """Corollary 2: P1 + P2 = P3 on points (iota, x, y) of E(F_p); all words canonical mod p."""
    i1, x1, y1 = P1
    i2, x2, y2 = P2
    i3, x3, y3 = P3
    if validity:
        valid_point(M, P1, aE, bE)
        valid_point(M, P2, aE, bE)
    # 1. zero tests
    ax = M.sub(x1, x2)
    zx, omzx = zero_test(M, ax)
    ay = M.add(y1, y2)
    zy, omzy = zero_test(M, ay)
    # 2. selectors
    n1 = M.one_minus(i1)
    n2 = M.one_minus(i2)
    s1 = i1
    s2 = M.mul(n1, i2)
    n12 = M.mul(n1, n2)
    t3 = M.mul(n12, zx)
    s3 = M.mul(t3, zy)
    s4 = M.mul(n12, omzx)
    s5 = M.mul(t3, omzy)
    # lambda, forced to 0 unless sigma4 or sigma5
    lam = M.W()
    g = M.add(s4, s5)
    w = M.one_minus(g)
    if 'no_lambda_zero' not in MUT:
        M.mul(w, lam, M.C(0))
    # slope (10): lambda (x2 - x1) = y2 - y1
    dx = M.sub(x2, x1)
    dy = M.sub(y2, y1)
    C10 = M.mul(lam, dx)
    switched(M, s4, C10, dy, mode)
    # slope (11): lambda * 2 y1 = 3 x1^2 + aE
    ty = M.add(y1, y1)
    C11 = M.mul(lam, ty)
    x1sq = M.mul(x1, x1)
    t3x = M.mul(M.C(3), x1sq)
    D11 = M.add(t3x, M.C(aE))
    switched(M, s5, C11, D11, mode)
    # (12) x3 = lambda^2 - x1 - x2 ; case constraints on x3
    lsq = M.mul(lam, lam)
    sx = M.add(x1, x2)
    x3p = M.sub(lsq, sx)
    switched(M, s4, x3, x3p, mode)
    switched(M, s5, x3, x3p, mode)
    switched(M, s1, x3, x2, mode)
    switched(M, s2, x3, x1, mode)
    if 'no_case3_x' not in MUT:
        switched(M, s3, x3, M.C(0), mode)
    # (12) y3 = lambda (x1 - x3) - y1
    d13 = M.sub(x1, x3)
    t = M.mul(lam, d13)
    y3p = M.sub(t, y1)
    switched(M, s4, y3, y3p, mode)
    switched(M, s5, y3, y3p, mode)
    switched(M, s1, y3, y2, mode)
    switched(M, s2, y3, y1, mode)
    switched(M, s3, y3, M.C(0), mode)
    # iota3
    switched(M, s1, i3, i2, mode)
    switched(M, s2, i3, i1, mode)
    switched(M, s3, i3, M.C(1), mode)
    switched(M, s4, i3, M.C(0), mode)
    switched(M, s5, i3, M.C(0), mode)
    if validity:
        valid_point(M, P3, aE, bE)


# ----------------------------------------------------------------------------------------------
# Lemma 4.3 of the paper: the network N(S, R)
# ----------------------------------------------------------------------------------------------
def dbits(n):
    """Word length for canonical residues mod n: smallest d with n <= 2^d (so n - 1 fits;
    for prime p this is b = ceil(log2 p))."""
    d = 1
    while (1 << d) < n:
        d += 1
    return d


def build_decomposition(p, aE, bE, m, s, tau, seed=None, R='open', mode='gated', eq_arity=3,
                        hash_slots=None):
    """Build N(S, R) of the paper's Lemma 4.3.

    seed = [(alpha_i, beta_i)] hard-codes the seed; seed=None keeps alpha_i, beta_i as OPEN words
    (pinning them later gives exactly the hard-coded network).  R = (iota, x, y) public constant, or
    'open' (open words; pinning gives the hard-coded network).  Blocks: 'chain', 'hash<i>'.
    Returns (N, info) with info holding the interface words."""
    N = BTN2(eq_arity=eq_arity)
    d = dbits(p)
    ds = dbits(s)
    assert 2 * p <= s <= 4 * p and tau <= s < (1 << ds) and d + 1 <= ds
    M = ModP(N, p, d)
    info = {'d': d, 'ds': ds, 'x': [], 'y': [], 'alpha': [], 'beta': [], 'iota': [], 'S': []}
    N.block = 'chain'
    A = []
    for i in range(m):
        io = M.C(0)                  # pinned iota_i = 0
        x, y = M.W(), M.W()
        curve_eq(M, x, y, aE, bE)    # curve equation for A_i
        A.append((io, x, y))
        info['x'].append(x)
        info['y'].append(y)
    S = A[0]                         # S_1 = A_1 (shared words)
    for j in range(1, m):
        if j == m - 1:
            if R == 'open':
                P3 = (M.W(), M.W(), M.W())
                info['R'] = P3
            else:
                io_R, xR, yR = R
                P3 = (M.C(io_R), M.C(xR), M.C(yR))
        else:
            P3 = (M.W(), M.W(), M.W())
            info['S'].append(P3)
        point_add(M, S, A[j], P3, aE, bE, mode=mode)
        S = P3
    slots = range(m) if hash_slots is None else hash_slots
    for i in slots:
        N.block = f'hash{i}'
        x, y = A[i][1], A[i][2]
        encw = pad(N, [y[0]] + list(x), ds)   # enc(A_i) = 2 x_i + (y_i mod 2), by wires
        if seed is None:
            al, be = N.word(ds), N.word(ds)
        else:
            al, be = const_word(N, seed[i][0], ds), const_word(N, seed[i][1], ds)
        info['alpha'].append(al)
        info['beta'].append(be)
        t = N.word(ds)
        mul_mod(N, al, encw, t, s)
        h = N.word(ds)
        add_mod(N, t, be, h, s)
        less(N, h, const_word(N, tau, ds))
    N.finalize()
    return N, info
