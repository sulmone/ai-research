"""Exhaustive fully pinned one-packet contents (parallel over centers). Same maths as pinned_content.py.
Run (from out/): uv run --no-project --with numpy python -I ../pinned_exhaustive.py a nproc"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from multiprocessing import Pool
import pinned_content as PC
a = int(sys.argv[1]); nproc = int(sys.argv[2]); L = 2 ** a; K = 40; mask = (1 << K) - 1
P = PC.local_entry_polys(a, K)
def work(t):
    allst = np.arange(1 << L, dtype=np.int64)
    bits = ((allst[:, None] >> np.arange(L)[None, :]) & 1).astype(np.int64)
    tot = np.zeros(1 << L, dtype=np.int64); cap = 0
    for x in range(L):
        Mx = np.stack([P[t][y - x] for y in range(L)]).astype(np.float64)
        # exact: entries < 2^40, L terms -> < 2^44 < 2^53, so float64 matmul is exact
        row = (bits.astype(np.float64) @ Mx).astype(np.int64) & mask
        one = np.zeros(2 * L, dtype=np.int64); one[0] = 1
        rowf = np.where(bits[:, x:x + 1] == 1, row, (one[None, :] - row) & mask)
        low = rowf & (-rowf)
        val = np.full(rowf.shape, K, dtype=np.int64); nz = rowf != 0
        val[nz] = np.round(np.log2(low[nz].astype(np.float64))).astype(np.int64)
        c = val.min(axis=1); cap += int((c >= K).sum()); tot += c
    return t, tot, cap
if __name__ == '__main__':
    centers = [t for t in range(-L, L) if t]
    with Pool(nproc) as pool:
        out = pool.map(work, centers)
    res = {t: tot for t, tot, _ in out}; caps = sum(c for _, _, c in out)
    lev = {i: np.min(np.stack([res[t] for t in res if PC.v2(t) == i]), axis=0) for i in range(a + 1)}
    print(f"L={L}: exhaustive over all {1 << L} fully pinned states (Y = X), capped row contents: {caps}")
    for i in range(a + 1):
        best = lev[i].max(); arg = np.flatnonzero(lev[i] == best)
        print(f"  level i={i}: max over X of min_{{v2(t)=i}} content = {best}, attained by {len(arg)} states, e.g. {[hex(int(s)) for s in arg[:8]]}")
    for u in range(1, a + 1):
        sc = np.min(np.stack([lev[i] * (2 ** i) for i in range(u)]), axis=0)
        best = sc.max(); arg = np.flatnonzero(sc == best)
        print(f"  u'={u}: max_X min_{{i<u'}} 2^i*content_i = {best} (single-type K = {L*L/(u*best):.3f}); e.g. {hex(int(arg[0]))} profile {[int(lev[i][arg[0]]) for i in range(a + 1)]}")
    np.savez_compressed(f"pinned_levels_a{a}.npz", **{f"lev{i}": lev[i] for i in lev})
    np.savez_compressed(f"pinned_centers_a{a}.npz", centers=np.array(centers), cont=np.stack([res[t] for t in centers], axis=1).astype(np.int16))
