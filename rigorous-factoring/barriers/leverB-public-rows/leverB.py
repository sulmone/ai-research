#!/usr/bin/env python3
"""Lever B: one private target + a public sampler with coverage constant K = L[kap].

Copy of the mnfs-track model (floor_mnfs.py, imported unchanged).  Design (supplement r20, (33)-(34)):
  * public rows: ordinary relations from the global (Coppersmith) form on L[delta] fields sharing G;
    the old field is one of them.  m = 4 K D_reg rows, D_reg = L[D] registry columns, K = L[kap].
  * one private row (E.4-E.5 hidden root), descended into the same registry.
Charges kept (Lambda units, all as in floor_mnfs.py):
  public points enumerated     2e
  public algebraic tests       2e - R + delta      (rational survivors x fields)
  supply                       2e - R - A + delta >= D + kap
  sparse prescribed solve      2D + kap            (Wiedemann, supplement r20)
  products and roots           35 (D + kap) / 17
  one private target           min_T max(P(T), old-near j(T))   (count 1: budget j = c)
  private terminal tier        X(D) (count 1)  -- below the public tier, never binds
Coverage hypothesis (33) with K = L[kap] is ASSUMED, not proved.  Output = conditional floor.
"""
import math
import floor_mnfs as F

INF = float("inf")


def private_target_cost(D):
    """One private row: the private screen and old near are paid once (row count L[0])."""
    def f(T):
        return max(F.P(T), F.old_near_j(T, D, INF))
    T, v = F.scan_min(f, 0.2, 1.5, 80)
    return v, T


def global_cov(kap, mnfs=True, products=True):
    def f(p):
        kappa, e, r, a, t = p
        t = t if mnfs else 0.0
        if min(kappa, e, r, a) <= 0 or t < 0:
            return INF
        R = 1 / (3 * kappa * r); A = (1 / kappa + kappa * e) / (3 * a)
        D = max(r, a + t)
        short = D + kap - (2 * e - R - A + t)
        if short > 0:
            return 10 + short
        rows = [2 * e, 2 * e - R + t, 2 * D + kap] + ([35 * (D + kap) / 17] if products else [])
        return max(rows)
    starts = [[1.401753, 0.950942, 0.950942, 0.825909, 0.125033], [1.42, 0.93, 0.93, 0.81, 0.11],
              [1.43, 0.94, 0.928, 0.826, 0.102], [1.45, 0.92, 0.92, 0.80, 0.12],
              [1.39, 0.96, 0.96, 0.96, 0.0]]
    if not mnfs:
        starts = [[s[0], s[1], s[2], s[3], 0.0] for s in starts]
    best = None
    for step in (0.02, 0.005):
        x, v = F.polish(f, starts, step)
        if best is None or v < best[1]:
            best = (x, v)
    x, v = best
    kappa, e, r, a, t = x
    t = t if mnfs else 0.0
    D = max(r, a + t)
    return v, dict(kappa=kappa, e=e, r=r, a=a, delta=t, D=D)


def floor(kap, mnfs=True):
    c, x = global_cov(kap, mnfs)
    pc, T = private_target_cost(x["D"])
    return max(c, pc), c, pc, T, x


def main():
    print("Lever B conditional floors (coverage (33) assumed with K = L[kap])")
    print(f"  GNFS (64/9)^(1/3) = {F.GNFS:.7f}   current private-row floor (c2) = 1.9463663")
    for mnfs in (True, False):
        tag = "MNFS (L[delta] fields)" if mnfs else "single field, delta = 0"
        print(f"-- {tag}")
        for kap in (0.0, 0.002, 0.005, 0.01, 0.02):
            v, c, pc, T, x = floor(kap, mnfs)
            print(f"   kap={kap:.3f}: floor {v:.7f}  (public {c:.7f}, one private target {pc:.4f} at T={T:.3f})"
                  f"  D={x['D']:.4f} r={x['r']:.4f} a={x['a']:.4f} delta={x['delta']:.4f} kappa={x['kappa']:.4f}")
        if mnfs:
            lo, hi = 0.0, 0.05
            for _ in range(40):
                m = (lo + hi) / 2
                lo, hi = (m, hi) if floor(m, True)[0] < F.GNFS else (lo, m)
            print(f"   largest kap with floor < 1.9230 (MNFS): {lo:.5f}")
    # Lever-B ceiling: kap at which the conditional floor reaches the current floor 1.9463663
    lo, hi = 0.0, 0.2
    for _ in range(40):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if floor(m, True)[0] < 1.9463663 else (lo, m)
    print(f"   largest kap with floor < 1.9463663 (MNFS): {lo:.5f}")
    print("Cross-check with supplement r20 conditional target (b fixed, draw cost 1.09, kap = .005):")
    b, c19 = 0.842642213371009990601261, 1946427657089793e-15
    rows = [c19 - b, b + .005 + 1.09, 2 * b + .005, 35 * (b + .005) / 17]
    print(f"   max = {max(rows):.12f} (supplement: 1.937642213371)")
    print("Reference: script's hypothetical public-row design (kap=0): 1.9105179 / 1.9240467")


if __name__ == "__main__":
    main()
