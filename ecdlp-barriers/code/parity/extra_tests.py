"""Barrier 2 (parity), experiment C: three further parity-only candidates.

C1 (char-2 Cauchy deformation).  Slots = an F_2-subspace V of F_{2^e} (|V| = L = 2^a).
    W_xy(T) = C(T) / (C' * (T + x + y)),  C(T) = prod_{v in V} (T + v)  (additive polynomial),
    C' = prod_{v != 0} v.  W(0) = I, W(t) = XOR shift (a permutation, local for D.1's grouping by
    bit i of t), and Hermite interpolation at the L-1 nonzero nodes loses NO precision (node
    differences are units of the field).  Near t: W_xy(t+z) = C(z)/(C'(t+x+y+z)) since C(t+z)=C(z).
    Test: the number of mode linear forms needed for the crossing interaction up to z-order w =
    rank of the stacked crossing coefficient matrices.  D.1 (2-adic) needs 2^{i+1} forms per packet
    per weight (one per tile); here we measure the char-2 rank.
C2 (V-adic analogue of D.1 in F_2[V]/(V^l)).  Grid = polynomials of degree <= a over F_2, valuation
    v_V.  We compare the Hermite loss sum_{s != 0,t} q_s (v(s) - v(t - s)) with the 2-adic grid's.
C3 (involution / symmetry).  Ordered m-tuples from ONE common box F with sum R: the slot swap is an
    involution, so the parity equals the parity of its fixed points; for m = 2 that is [R/2 in F].
    With independent slot boxes F_1, F_2 (Bochum) there is no such involution.
Run: python3 -I extra_tests.py
"""
import random, itertools

# ---------- GF(2^e) ----------
E = 16; POLY = (1 << 16) | (1 << 12) | (1 << 3) | (1 << 1) | 1   # x^16+x^12+x^3+x+1 (irreducible)
def gmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> E: a ^= POLY
    return r
def gpow(a, n):
    r = 1
    while n:
        if n & 1: r = gmul(r, a)
        a = gmul(a, a); n >>= 1
    return r
def ginv(a): return gpow(a, (1 << E) - 2)

def rank_gf2e(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        iv = ginv(rows[rk][c]); rows[rk] = [gmul(iv, x) for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]; rows[i] = [x ^ gmul(f, y) for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def series_inv_linear(c, w):
    """coefficients of 1/(c + z) up to z^(w-1) in char 2: sum c^{-(b+1)} z^b"""
    ci = ginv(c); out = []; cur = ci
    for _ in range(w):
        out.append(cur); cur = gmul(cur, ci)
    return out

def C1(a, wmax=6, seed=3):
    rnd = random.Random(seed)
    # basis of V: random independent elements
    while True:
        basis = [rnd.randrange(1, 1 << E) for _ in range(a)]
        span = {0}
        for bv in basis: span |= {s ^ bv for s in span}
        if len(span) == 1 << a: break
    def elt(bits):   # slot number -> element of V
        s = 0
        for i in range(a):
            if bits >> i & 1: s ^= basis[i]
        return s
    L = 1 << a
    # C(z) = prod_{v in V}(z + v): its z-coefficients (as poly over GF(2^e)), we need C(z)/C' up to z^wmax
    Cz = [1]
    for x in range(L):
        v = elt(x); new = [0] * (len(Cz) + 1)
        for k, c in enumerate(Cz):
            new[k + 1] ^= c; new[k] ^= gmul(c, v)
        Cz = new
    Cp = 1
    for x in range(1, L): Cp = gmul(Cp, elt(x))
    Cz = [gmul(c, ginv(Cp)) for c in Cz]          # C(z)/C'
    assert Cz[0] == 0 and Cz[1] == 1
    out = []
    for tbits in range(1, L):
        i = (tbits & -tbits).bit_length() - 1
        t = elt(tbits)
        rows_x = [x for x in range(L)]
        # crossing pairs (packet with unequal symbols in coordinate i): bit_i(x) == bit_i(y)
        # take row group: rows with bit_i = 0, crossing columns: bit_i = 0 as well
        R = [x for x in range(L) if not (x >> i) & 1]
        Cc = [y for y in range(L) if not (y >> i) & 1]
        ranks = []
        for w in range(1, wmax + 1):
            stack = []
            for x in R:
                for b in range(1, w + 1):        # coefficient of z^b in W_xy(t+z)
                    row = []
                    for y in Cc:
                        c = t ^ elt(x) ^ elt(y)
                        assert c != 0
                        ser = series_inv_linear(c, b)    # 1/(c+z) up to z^(b-1)
                        # z^b coefficient of (C(z)/C') * 1/(c+z)
                        val = 0
                        for k in range(1, b + 1):
                            if k < len(Cz): val ^= gmul(Cz[k], ser[b - k])
                        row.append(val)
                    stack.append(row)
            ranks.append(rank_gf2e(stack))
        out.append((tbits, i, len(R), len(Cc), ranks))
    return out

# ---------- C2: V-adic grid ----------
def vV(x):
    return (x & -x).bit_length() - 1 if x else 10**9      # polynomial over F_2 as bitmask: valuation at V
def v2(x):
    x = abs(x); return (x & -x).bit_length() - 1 if x else 10**9

def C2(a=6, u=5, M=5):
    L = 1 << a; h = -(-3 * M // u)
    # integer grid
    Sint = [t for t in range(-L, L) if t != 0]
    qint = {t: h * max(0, u - v2(t)) for t in Sint}
    # V-adic grid: all F_2-polynomials of degree <= a (bitmasks 1..2^{a+1}-1); difference = XOR
    Sv = list(range(1, 1 << (a + 1)))
    qv = {t: h * max(0, u - vV(t)) for t in Sv}
    lint, lv = {}, {}
    for i in range(u):
        t_int = next(t for t in Sint if v2(t) == i)
        t_v = 1 << i
        lint[i] = -sum(q * (v2(s) - v2(t_int - s)) for s, q in qint.items() if s != t_int)
        lv[i] = -sum(q * (vV(s) - vV(t_v ^ s)) for s, q in qv.items() if s != t_v)
    return lint, lv

# ---------- C3: involution ----------
def C3(seed=5):
    import sys
    sys.path.insert(0, '.')
    from net_test import curve_points, add
    p, A, B = 101, 2, 3
    pts = curve_points(p, A, B); r = len(pts)
    rnd = random.Random(seed)
    def mul(k, P):
        Q = None
        for _ in range(k): Q = add(Q, P, p, A)
        return Q
    res = {'common_match': 0, 'common_total': 0, 'indep_odd': 0, 'indep_total': 0}
    for trial in range(300):
        F = rnd.sample(pts[1:], 20)
        R = pts[rnd.randrange(1, r)]
        cnt = sum(1 for X in F for Y in F if add(X, Y, p, A) == R)
        # R/2 exists uniquely only if the group has odd order; else count the halves
        halves = sum(1 for X in F if add(X, X, p, A) == R)
        res['common_total'] += 1
        res['common_match'] += (cnt % 2 == halves % 2)
        F1, F2 = rnd.sample(pts[1:], 20), rnd.sample(pts[1:], 20)
        c2 = sum(1 for X in F1 for Y in F2 if add(X, Y, p, A) == R)
        res['indep_total'] += 1; res['indep_odd'] += c2 % 2
    return r, res

if __name__ == '__main__':
    print("C1: char-2 Cauchy deformation, crossing-block rank by z-order w (rows x crossing cols)")
    for a in (2, 3, 4):
        for tbits, i, nr, nc, ranks in C1(a):
            if tbits & (tbits - 1) == 0 or a < 4:
                print(f"  a={a} L={1<<a} node t={tbits:0{a}b} (bit level i={i}): crossing block {nr}x{nc}; "
                      f"rank of stacked z^1..z^w coefficients, w=1..6: {ranks}; D.1 2-adic tiles for this block: "
                      f"{2**i} per weight (cumulative {[2**i*w for w in range(1,7)]})")
    print("C2: Hermite loss -v(E_t(0)) for the D.1 taper (a=6,u=5,M=5): integer 2-adic grid vs F_2[V] V-adic grid")
    lint, lv = C2()
    for i in lint: print(f"  level i={i}: 2-adic {lint[i]}, V-adic {lv[i]}")
    print("C3: involution test on y^2=x^3+2x+3 over F_101")
    r, res = C3()
    print(f"  group order {r}; common box: parity(#ordered pairs summing to R) == parity(#X in F with 2X=R) in "
          f"{res['common_match']}/{res['common_total']} trials; independent boxes: odd counts in {res['indep_odd']}/{res['indep_total']}")
