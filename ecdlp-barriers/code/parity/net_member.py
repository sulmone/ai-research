"""Barrier 2 (parity) revision: is Lemma B's tapered witness G_{q'} in the Z_(2)-span of network polynomials, and what
kappa* do actual-network (additive) recovery rules need?  Packings of full packets, arbitrary tables.
Run: uv run --no-project --with cypari2 python -I net_member.py"""
import sys
from fractions import Fraction as Fr
sys.path.insert(0, '.')
import hermite_lattice as HL
from hermite_lattice import pari, v2
from net_lattice import generators, net_basis, vstar_net
from net_index import basis_polys
from net_test import pmul

def member(H, den, poly, n):
    vec = pari.matrix(n, 1, [poly[i] if i < len(poly) else 0 for i in range(n)])
    x = pari.matsolve(H / den, vec)
    return min(v2(int(pari.numerator(x[k, 0]))) - v2(int(pari.denominator(x[k, 0]))) if x[k, 0] != 0 else 10**9
               for k in range(int(pari.matsize(H)[1])))

def run(a, u, k, npk):
    L = 2 ** a; M = k * npk
    c1 = HL.setup(a, k)
    H1, d1 = net_basis(c1, generators(a, [(0, s) for s in range(k)]))
    B1 = basis_polys(H1, d1, c1['n'])
    polys = [[Fr(1)]]
    for _ in range(npk): polys = [pmul(f, g) for f in polys for g in B1]
    ctx = HL.setup(a, M); n = ctx['n']
    H, den = net_basis(ctx, polys)
    assert int(pari.matsize(H)[1]) == n
    up = u; c = (M * (2 * L - 1)) // (2 * up * L)
    lev = [c * max(0, up - i) for i in range(a + 1)]
    G = [Fr(1)]
    for t in range(-L, L):
        if t and lev[v2(t)]:
            for _ in range(lev[v2(t)]): G = pmul(G, [Fr(1), Fr(-1, t)])
    mv = member(H, den, G, n)
    q, pD, h = HL.d1_schedule(a, u, M)
    def first_ok(fn, lo, hi):
        while lo < hi:
            mid = (lo + hi) // 2
            if fn(mid): hi = mid
            else: lo = mid + 1
        return lo
    kn = first_ok(lambda kk: vstar_net(ctx, H, den, q, {t: 1 + -(-kk * (L >> v2(t)) // 8) for t in q}) >= 1, 1, 64 * h)
    kf = first_ok(lambda kk: HL.vstar(ctx, q, {t: 1 + -(-kk * (L >> v2(t)) // 8) for t in q}) >= 1, 1, 64 * h)
    print(f"a={a} u={u} {npk}x{k} full-packet edges (M={M}): tapered G_q' levels {lev} (deg {len(G)-1} <= N={M*(2*L-1)}): "
          f"min 2-adic valuation of its coordinates in Lam_net = {mv} ({'IN' if mv >= 0 else 'NOT in'} Lam_net (x) Z_(2)); "
          f"kappa* net = {kn/8:.3f}, full = {kf/8:.3f}", flush=True)

for args in [(2, 2, 4, 1), (2, 2, 4, 2), (2, 1, 4, 2), (2, 2, 4, 3)]:
    run(*args)
