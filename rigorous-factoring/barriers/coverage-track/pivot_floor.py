#!/usr/bin/env python3
"""Coverage track: floors for the PIVOT (triangular-rank) design, and a rerun of the leverB floor.

Design (proof.tex, Lemma 1 and Theorem 3):
  * Order the registry columns by level.  Columns below a free threshold form the free set K,
    |K| = L[c_p].  Every other column x gets one public PIVOT relation: an ordinary relation
    found by special-q sieving at x, with x to the first power and every other odd column
    strictly below x in the order.  Pivots make a unitriangular block, so
    codim(span of public rows) <= |K| (Lemma 1).  No parity statement is used.
  * m_s = |K| + 1 private rows (E.4-E.5) then force a dependency with a private coordinate
    (supplement r20, d_s >= m_s - codim >= 1); Lemma A gives the split.
Charges (Lambda units; same relaxation as floor_mnfs.py: chain, bridges, entry, cleanup,
probes free, so every printed value is a LOWER bound for its design, conditional on its
pivot hypothesis):
  pivots at level t          (#columns at level t) + max(X_t, tests_t), tier at parent L[t]
  private rows               c_p + min_T max(P(T), old-near j(T))        (L[c_p] rows)
  private terminal tier      c_p + max(X, A) at the top tier            (never binds)
  dependence                 2D            (Wiedemann on the whole sparse matrix)
  products and roots         35D/17        (a dependency may use every row)
Models:
  T-opt-1  one field; every column pivoted (needs H_piv for algebraic columns)
  T-opt-M  L[delta] fields sharing the rational form; every column pivoted; algebraic
           pivots are single-field searches (no MNFS gain)
  T-rig-M  L[delta] fields; ALL algebraic columns free (a + delta <= c_p); only rational
           pivots, each searched in all fields (independent forms -> Poisson tails)
  T-rig-1  same with one field
"""
import math
import floor_mnfs as F

INF = float("inf")
NT = 48


def guards(kappa, X, A, e):
    return A < 36 * kappa / 25 and X < 25 * kappa / 12 and e * kappa ** 2 > 1.2 and 1 / kappa ** 3 < 3.75


def priv_cost(D, a_o=None):
    """One private row: min_T max(P(T), old near into cutoff a_o (default D)), as leverB."""
    a_o = D if a_o is None else a_o
    def f(T):
        return max(F.P(T), F.old_near_j(T, a_o, INF, 0.0, a_o))
    T, v = F.scan_min(f, 0.2, 1.5, 60)
    return v, T


PRIV_CACHE = {}


def priv(D):
    k = round(D, 4)
    if k not in PRIV_CACHE:
        PRIV_CACHE[k] = priv_cost(k)
    return PRIV_CACHE[k]


def tier_cost(kappa, rr, aa, dl, parent, count):
    t = F.tier(kappa, rr, aa, dl, parent)
    if t is None:
        return INF, False
    X, A, e = t
    return count + max(X, A), guards(kappa, X, A, e)


def pivot_rows(p, model):
    """Return dict of rows (max over levels) and a guard flag."""
    if model in ("T-opt-1", "T-rig-1"):
        kappa, r, a, cp = p
        dl = 0.0
    else:
        kappa, r, a, dl, cp = p
    if min(kappa, r, a, cp) <= 0 or dl < 0:
        return None
    if model == "T-opt-1":
        a = r
    D = max(r, a + dl)
    rows, ok = {}, True
    if model.startswith("T-opt"):
        # rational pivots at rational level t in [max(cp, 0), r]; algebraic bound a t / r
        lo = min(cp, r)
        worst = -INF
        for i in range(NT + 1):
            t = lo + (r - lo) * i / NT
            if t <= 0:
                continue
            c, g = tier_cost(kappa, t, a * t / r, dl, t, t)
            worst = max(worst, c); ok = ok and g
        rows["rational pivots"] = worst
        # algebraic pivots at algebraic level u in [cp - dl, a] (count u + dl), single field
        lo = max(min(cp - dl, a), 1e-3)
        worst = -INF
        for i in range(NT + 1):
            u = lo + (a - lo) * i / NT
            c, g = tier_cost(kappa, r * u / a, u, 0.0, u, u + dl)
            worst = max(worst, c); ok = ok and g
        rows["algebraic pivots"] = worst
    else:  # T-rig: algebraic all free
        if a + dl > cp + 1e-12:
            return None
        lo = min(cp, r)
        worst = -INF
        for i in range(NT + 1):
            t = lo + (r - lo) * i / NT
            c, g = tier_cost(kappa, t, a, dl, t, t)
            worst = max(worst, c); ok = ok and g
        rows["rational pivots"] = worst
    pv, T = priv(D if model.startswith("T-opt") else a)
    rows["private rows c_p + P"] = cp + pv
    c, g = tier_cost(kappa, r, a, dl, r, cp)
    rows["private terminal tier"] = c
    rows["dependence 2D"] = 2 * D
    rows["products 35D/17"] = 35 * D / 17
    return rows, ok, D, T


def objective(model):
    def f(p):
        res = pivot_rows([abs(x) for x in p], model)
        if res is None:
            return 10.0
        rows, ok, D, T = res
        return max(rows.values())
    return f


STARTS = {
    "T-opt-1": [[1.44, 0.93, 0.93, 0.83], [1.40, 0.95, 0.95, 0.85], [1.5, 0.9, 0.9, 0.8]],
    "T-rig-1": [[1.2, 0.93, 0.80, 0.83], [1.1, 0.95, 0.85, 0.86], [1.3, 0.9, 0.8, 0.82]],
    "T-opt-M": [[1.41, 0.93, 0.83, 0.10, 0.83], [1.44, 0.93, 0.90, 0.03, 0.84],
                [1.40, 0.95, 0.80, 0.15, 0.85]],
    "T-rig-M": [[1.2, 0.93, 0.78, 0.05, 0.83], [1.1, 0.95, 0.80, 0.03, 0.84],
                [1.3, 0.92, 0.75, 0.08, 0.84]],
}


def solve(model):
    f = objective(model)
    best = None
    for s0 in STARTS[model]:
        x, v = F.polish(f, [s0], 0.03)
        if best is None or v < best[1]:
            best = (x, v)
    x = [abs(t) for t in best[0]]
    return best[1], x, pivot_rows(x, model)


def main():
    print("Pivot (triangular-rank) design: conditional floors, Lambda units")
    print(f"  GNFS {F.GNFS:.7f}   current private-row floor (c2) 1.9463663")
    for model in ("T-opt-1", "T-opt-M", "T-rig-1", "T-rig-M"):
        v, x, (rows, ok, D, T) = solve(model)
        names = "kappa r a cp" if model.endswith("1") else "kappa r a delta cp"
        par = " ".join(f"{n}={t:.4f}" for n, t in zip(names.split(), x))
        print(f"-- {model}: floor {v:.7f}  D={D:.4f}  T={T:.3f}  guards {'ok' if ok else 'FAIL'}")
        print(f"     {par}")
        for k, val in rows.items():
            flag = "  <- binds" if val > v - 2e-6 else ""
            print(f"     {k:<26s} {val:.7f}{flag}")


if __name__ == "__main__":
    main()
