"""Barrier 2 (parity), experiment A: how much 2-adic child precision does D.1's Hermite step need for PARITY?

Setting (OpenAI Appendix D, Lemma D.5): L = 2^a, S = {-L,...,L-1}, alpha = 2^(a+1),
N = M(2L-1). Admissible polynomials (D.5's hypotheses with l = 1, one coordinate):
    Lam = { F in Q[T], deg F <= N : F(0) in Z_(2), F(t + alpha z) in Z_(2)[z] for all t in S }.
Data at node t (q_t > 0): the first q_t coefficients of F(t + alpha z), known mod 2^(p_t).
Question: is F(0) mod 2 (parity) a function of the data?  Because Lam is a group and the
data map is additive, this holds iff every F in Lam with zero data has F(0) even.

We compute v* = max{v : every F in Lam with zero data has v2(F(0)) >= v} exactly, by duality:
  Lam* = Z-span of the rows of the integer matrices E_t (Taylor shift + scaling), t in S;
  Lam = {c : H^T c in Z^n} with H an HNF basis of Lam*;  substitute c = (H^T)^{-1} y;
  2^{-v} g0 must lie in Z^n + sum_{t,j} 2^{-p_t} G_{tj} Z  (g0 = F(0) form, G = jet forms).
Parity is recoverable iff v* >= 1.

Run: uv run --no-project --with cypari2 python -I hermite_lattice.py  [a u M ...]
"""
import sys, math, itertools
from fractions import Fraction
import cypari2
pari = cypari2.Pari()
pari.allocatemem(8 * 10**9)

def v2(x):
    x = abs(int(x))
    return (x & -x).bit_length() - 1 if x else 10**9

def setup(a, M):
    L = 2 ** a; S = list(range(-L, L)); al = 2 ** (a + 1); N = M * (2 * L - 1); n = N + 1
    # E_t[j][k] = coeff of z^j in (t + al z)^k = binom(k,j) t^(k-j) al^j
    E = {}
    for t in S:
        E[t] = [[math.comb(k, j) * t ** (k - j) * al ** j if k >= j else 0 for k in range(n)] for j in range(n)]
    cols = []
    for t in S:
        cols.extend(E[t])           # each row of E_t is a dual vector
    # Lam* contains the rows al^j e_j of E_0, hence al^N Z^n: use a modular HNF with that modulus.
    dmod = al ** N
    Dual = pari.matrix(n, len(cols), [cols[c][r] % dmod for r in range(n) for c in range(len(cols))])
    H = pari.mathnfmodid(Dual, dmod)   # n x n, columns span Lam*
    Hinv = pari.matsolve(pari.mattranspose(H), pari.matid(n))   # (H^T)^{-1}
    return dict(a=a, M=M, L=L, S=S, al=al, N=N, n=n, E=E, Hinv=Hinv)

def forms(ctx, t, j):
    """row vector (as pari) of the linear form y -> coeff_j F(t+al z)"""
    row = pari.matrix(1, ctx['n'], ctx['E'][t][j])
    return row * ctx['Hinv']

def vstar(ctx, q, p):
    """q, p: dicts node -> multiplicity / precision (only q_t>0 nodes). Returns v* (capped at P)."""
    n = ctx['n']
    P = max(p.values())
    gens = []
    for t, qt in q.items():
        if qt <= 0: continue
        for j in range(min(qt, n)):
            g = forms(ctx, t, j) * (2 ** (P - p[t]))
            gens.append([int(g[0, k]) for k in range(n)])
    mod = 2 ** P
    cols = [[x % mod for x in g] for g in gens]
    Mx = pari.matrix(n, len(cols), [cols[c][r] for r in range(n) for c in range(len(cols))])
    H2 = pari.mathnfmodid(Mx, mod)   # HNF of columns + 2^P Z^n
    g0 = pari.matrix(1, n, ctx['E'][0][0]) * ctx['Hinv']
    x = pari.matsolve(H2, pari.mattranspose(g0))
    worst = 0
    for k in range(n):
        d = int(pari.denominator(x[k, 0]))
        assert d & (d - 1) == 0, "odd denominator?"
        worst = max(worst, d.bit_length() - 1)
    return P - worst

def d1_schedule(a, u, M, p_root=1):
    """D.1 / Lemma D.5: h = ceil(3M/u), q_t = h*max(0,u-v2(t)), p_t = p + 8 h D_t + 8 M (a+1)."""
    L = 2 ** a; h = -(-3 * M // u)
    q, pD, pexact = {}, {}, {}
    for t in range(-L, L):
        if t == 0: continue
        i = v2(t)
        qt = h * max(0, u - i)
        if qt > 0:
            q[t] = qt
            pD[t] = p_root + 8 * h * (L >> i) + 8 * M * (a + 1)
    return q, pD, h

def hermite_loss(a, q):
    """exact -v2(E_t(0)) + (q_t - 1)(a+1-i): the loss of formula (D.9) at node t (Astra I2)."""
    L = 2 ** a
    out = {}
    for t, qt in q.items():
        i = v2(t)
        ve = sum(qq * (v2(s) - v2(t - s)) for s, qq in q.items() if s != t)
        out[t] = -ve + (qt - 1) * (a + 1 - i)
    return out

def product_family_bound(a, q, N, qprime):
    """Lemma A: G(T) = prod_t ((t-T)/t)^{q'_t}, G(0)=1, deg = sum q' <= N.
    Coefficients of G(t+alpha z) have valuation >= l_t = (a+1-i) q'_t + sum_{s != t} q'_s (v2(t-s) - v2(s)).
    Returns (min over nodes t with q'_t < q_t of l_t, min over all grid t of l_t [must be >= 0])."""
    L = 2 ** a
    assert sum(qprime.values()) <= N
    ell = {}
    for t in range(-L, L):
        if t == 0: continue
        i = v2(t)
        ell[t] = (a + 1 - i) * qprime.get(t, 0) + sum(qq * (v2(t - s) - v2(s)) for s, qq in qprime.items() if s != t)
    relevant = [ell[t] for t in q if qprime.get(t, 0) < q[t]]
    return (min(relevant) if relevant else 10**9), min(ell.values())

def main(args):
    cases = [(2, 1, 2), (2, 2, 2), (2, 2, 3), (3, 2, 2), (3, 3, 2), (3, 2, 3), (3, 3, 3), (4, 3, 2), (4, 4, 2)]
    if args:
        cases = [tuple(int(x) for x in args[i:i + 3]) for i in range(0, len(args), 3)]
    print("a u M | N | h | #nodes sum_q | v*(D.1 p_t) | v*(all p_t=1) | p*_unif (min uniform p for parity) | "
          "max D.1 p_t | max exact (D.9) loss+1 | product-family lower bound on max p_t | min kappa with p_t=1+kappa*D_t")
    for a, u, M in cases:
        ctx = setup(a, M)
        q, pD, h = d1_schedule(a, u, M)
        N = ctx['N']
        loss = hermite_loss(a, q)
        vD = vstar(ctx, q, pD)
        v1 = vstar(ctx, q, {t: 1 for t in q})
        # minimal uniform precision for parity (binary search; monotone in p)
        lo, hi = 1, max(pD.values())
        assert vstar(ctx, q, {t: hi for t in q}) >= 1
        while lo < hi:
            mid = (lo + hi) // 2
            if vstar(ctx, q, {t: mid for t in q}) >= 1: hi = mid
            else: lo = mid + 1
        pu = lo
        # product-family lower bound: best level-constant non-increasing q' with sum <= N
        L = 2 ** a; Dl = [L >> i for i in range(a + 1)]
        best = 0; bestq = None
        levels = sorted(set(v2(t) for t in q))
        # search non-increasing integer level schedules q'(0) >= q'(1) >= ... over all levels 0..a
        maxq = max(q.values())
        def rec(i, prev, cur, acc):
            nonlocal best, bestq
            if i == a + 1:
                qp = {t: cur[v2(t)] for t in range(-L, L) if t != 0 and cur[v2(t)] > 0}
                lb, mn = product_family_bound(a, q, N, qp)
                assert mn >= 0
                if lb > best: best, bestq = lb, list(cur)
                return
            for x in range(prev, -1, -1):
                if acc + x * Dl[i] <= N:
                    rec(i + 1, x, cur + [x], acc + x * Dl[i])
        rec(0, min(maxq, N), [], 0)
        # cost proxy: minimal kappa (in 1/8 steps) such that p_t = 1 + ceil(kappa*D_t) recovers parity
        def ok(k8):
            return vstar(ctx, q, {t: 1 + -(-k8 * (L >> v2(t)) // 8) for t in q}) >= 1
        k8 = 1
        while not ok(k8): k8 *= 2
        lo8, hi8 = k8 // 2 + 1, k8
        while lo8 < hi8:
            mid = (lo8 + hi8) // 2
            if ok(mid): hi8 = mid
            else: lo8 = mid + 1
        up = 1 + max(v2(t) for t in q)
        print(f"{a} {u} {M} | {N} | {h} | {len(q)} {sum(q.values())} | {vD} | {v1} | {pu} | {max(pD.values())} | "
              f"{max(loss.values()) + 1} | >= {best + 1} (q' levels {bestq}) | kappa*={lo8/8:.3f} vs M/u'={M/up:.3f}, D.1 8h={8*h}", flush=True)

if __name__ == '__main__':
    main(sys.argv[1:])
