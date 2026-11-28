"""Integer dual certificate for the per-center LP at u'=1: for every fully pinned state X,
(ell_X(t1) + ell_X(t2))/2 <= L(a+1) - 1/2 for a fixed pair of odd centers (t1, t2) -> no mixture of fully pinned packets
beats average odd-center content L(a+1) - 1/2 per packet.  Searches all pairs of odd centers.
Run (from out/): uv run --no-project --with numpy python -I ../dual_check.py a"""
import sys, numpy as np
a = int(sys.argv[1]); L = 2 ** a
z = np.load(f"pinned_centers_a{a}.npz"); C = list(z['centers']); V = z['cont'].astype(np.int64)
odd = [j for j, t in enumerate(C) if t % 2]
best = None
for x in range(len(odd)):
    for y in range(x, len(odd)):
        m = (V[:, odd[x]] + V[:, odd[y]]).max()
        if best is None or m < best[0]: best = (m, C[odd[x]], C[odd[y]])
print(f"L={L}: min over pairs of odd centers (t1,t2) of max_X [ell_X(t1)+ell_X(t2)] = {best[0]} at (t1,t2)=({best[1]},{best[2]}); "
      f"so every mixture has min odd-center average <= {best[0]/2} ; L(a+1)-1/2 = {L*(a+1)-0.5}")
