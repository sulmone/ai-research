"""Barrier 2 (parity) revision: 2-adic index [Lam : Lam_net] for packings of FULL packets (arbitrary tables).
Lam_net(packet set) = span of products f1*f2*... with f_k in the span of packet k (tables are arbitrary,
generators factor over packets).  Index 2^0 means Lam_net (x) Z_(2) = Lam, so every admissible polynomial,
in particular Lemma B's G_{q'}, is a Z_(2)-combination of network polynomials.
Run: uv run --no-project --with cypari2 python -I net_index.py"""
import sys, math
from fractions import Fraction as Fr
sys.path.insert(0, '.')
import hermite_lattice as HL
from hermite_lattice import pari, v2
from net_lattice import generators, net_basis, vstar_net
from net_test import pmul

def basis_polys(H, den, n):
    r = int(pari.matsize(H)[1])
    return [[Fr(int(pari.numerator(H[i, k] / den)), int(pari.denominator(H[i, k] / den))) for i in range(n)] for k in range(r)]

def index_v2(ctx, polys):
    n = ctx['n']
    H, den = net_basis(ctx, polys)
    Hfull = pari.mattranspose(ctx['Hinv'])  # H^T of dual-HNF... recompute: y = H^T c, Hinv = (H^T)^{-1}
    Y = pari.matsolve(ctx['Hinv'], H / den)  # Lam coordinates of the Lam_net basis
    r = int(pari.matsize(H)[1])
    for i in range(n):
        for k in range(r):
            assert v2(int(pari.denominator(Y[i, k]))) == 0, "network polynomial not admissible?"
    if r < n: return r, None, H, den
    d = pari.matdet(Y)
    return r, v2(int(pari.numerator(d))) - v2(int(pari.denominator(d))), H, den

def run(a, u, Lfull_slots, npackets):
    L = 2 ** a; k = Lfull_slots
    M = k * npackets
    ctx1 = HL.setup(a, k)
    H1, den1 = net_basis(ctx1, generators(a, [(0, s) for s in range(k)]))
    B1 = basis_polys(H1, den1, ctx1['n'])
    polys = [[Fr(1)]]
    for _ in range(npackets):
        polys = [pmul(f, g) for f in polys for g in B1]
    ctx = HL.setup(a, M)
    r, iv, H, den = index_v2(ctx, polys)
    q, pD, h = HL.d1_schedule(a, u, M)
    v1 = vstar_net(ctx, H, den, q, {t: 1 for t in q})
    def first_ok(fn, lo, hi):
        while lo < hi:
            mid = (lo + hi) // 2
            if fn(mid): hi = mid
            else: lo = mid + 1
        return lo
    pu_net = first_ok(lambda c: vstar_net(ctx, H, den, q, {t: c for t in q}) >= 1, 1, max(pD.values()))
    pu_full = first_ok(lambda c: HL.vstar(ctx, q, {t: c for t in q}) >= 1, 1, max(pD.values()))
    print(f"a={a} u={u}: {npackets} packet(s) x {k} edges (M={M}): rank {r}/{ctx['n']}, v2 index [Lam:Lam_net] = {iv}; "
          f"v*(p=1)={v1}; uniform p* net={pu_net} full={pu_full}", flush=True)

if __name__ == '__main__':
  for args in [(2, 2, 3, 1), (2, 2, 4, 1), (2, 2, 4, 2), (2, 2, 3, 2), (3, 3, 5, 1), (3, 3, 6, 1), (3, 3, 8, 1)]:
    run(*args)
