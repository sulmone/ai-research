#!/usr/bin/env python3
"""leverB floor when the private row keeps a FIXED old field among L[delta] balanced fields.
Field dilution (proof.tex, Lemma 4): (33) then forces K >= c/w_j = L[delta], i.e. kap >= delta.
Same cost rows as leverB.global_cov, with kap tied to delta (kap = max(kap0, delta))."""
import leverB as LB
import floor_mnfs as F
INF = float("inf")

def global_tied(kap0=0.0):
    def f(p):
        kappa, e, r, a, t = p
        if min(kappa, e, r, a) <= 0 or t < 0:
            return INF
        kap = max(kap0, t)
        R = 1 / (3 * kappa * r); A = (1 / kappa + kappa * e) / (3 * a)
        D = max(r, a + t)
        short = D + kap - (2 * e - R - A + t)
        if short > 0:
            return 10 + short
        return max(2 * e, 2 * e - R + t, 2 * D + kap, 35 * (D + kap) / 17)
    starts = [[1.43, 0.94, 0.928, 0.826, 0.102], [1.44, 0.962, 0.9345, 0.9345, 0.0],
              [1.44, 0.96, 0.93, 0.90, 0.02], [1.44, 0.96, 0.93, 0.92, 0.005]]
    best = None
    for step in (0.02, 0.005):
        x, v = F.polish(f, starts, step)
        if best is None or v < best[1]:
            best = (x, v)
    return best

for k0 in (0.0, 0.005):
    x, v = global_tied(k0)
    print(f"fixed old field, kap = max({k0}, delta): floor {v:.7f}  delta={x[4]:.4f}  "
          f"(one-field leverB value at kap={k0}: {LB.floor(k0, mnfs=False)[0]:.7f})")
print(f"random private field (dilution removed), kap=0: {LB.floor(0.0, True)[0]:.7f}")
