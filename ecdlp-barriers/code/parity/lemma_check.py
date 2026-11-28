"""Barrier 2 (parity): direct check of Lemma B's test polynomial G(T) = prod_t ((t - T)/t)^{q'_t} on the D.1 grid.
Claims: G(0) = 1; every coefficient of G(t + alpha z) has 2-adic valuation >= l_t, where
l_t = (a+1-v2(t)) q'_t + sum_{s != t} q'_s (v2(t-s) - v2(s)) (for q' non-increasing in v2, l_t >= 0
at every grid point, so G is admissible).  Run: python3 -I lemma_check.py"""
import math, sys
from fractions import Fraction as Fr
sys.path.insert(0, '.')
from net_test import pmul, taylor_shift_scale, v2, v2q
def check(a, levels):
    L = 2 ** a; al = 2 ** (a + 1)
    qp = {t: levels[v2(t)] for t in range(-L, L) if t != 0 and levels[v2(t)] > 0}
    G = [Fr(1)]
    for t, k in qp.items():
        for _ in range(k): G = pmul(G, [Fr(1), Fr(-1, t)])
    assert G[0] == 1
    worst = 10**9; tight = 0
    for t in range(-L, L):
        if t == 0: continue
        i = v2(t)
        l = (a + 1 - i) * qp.get(t, 0) + sum(k * (v2(t - s) - v2(s)) for s, k in qp.items() if s != t)
        mv = min(v2q(c) for c in taylor_shift_scale(G, t, al) if c != 0)
        assert mv >= l >= 0, (t, mv, l)
        tight += (mv == l); worst = min(worst, mv - l)
    print(f"a={a} q' levels={levels} deg={len(G)-1}: G(0)=1, all grid t: valuation >= l_t >= 0 (equality at {tight}/{2*L-1} points)")
for a, lev in [(2, [1, 1, 1]), (2, [2, 1, 0]), (3, [3, 2, 1, 0]), (3, [1, 1, 1, 1]), (4, [4, 3, 2, 1, 0]), (4, [2, 2, 2, 2, 0])]:
    check(a, lev)
