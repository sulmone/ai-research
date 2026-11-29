#!/usr/bin/env python3
"""Honest floor script for a Coppersmith-style multiple-field (MNFS) variant of T3.

Standard library only.  All exponents are in Lambda units: L[x] = exp((x+o(1))Lambda).
Every model is a relaxation of the T3 ledger (supplement.tex, r14-r16): a row that is
dropped is charged zero, so each infimum printed is a LOWER bound for the floor of the
architecture it names, unless the label says "witness" or "upper".

Notation (one tier = one descent step for a rational request p = L[r]^{1+o(1)}):
  kappa  degree coefficient          e   box width exponent (V = L[e])
  r      rational child cutoff       a   per-field algebraic cutoff
  delta  V-fields exponent: k = L[delta] algebraic fields share one rational form
  D      column exponent = max(r, a+delta, b_o); rows = L[D] (supplement l.474: C+1 rows)
  j      per-request budget = c - D (each of the L[D] rows/requests)
  R = 1/(3 kappa r)                      rational Dickman loss
  A = (1/kappa + kappa e)/(3a)            algebraic loss in one field (H = 0 at tiers)
  X = R + max(A - delta, 0)              raw draws per success ("at least one field")
  tests = A                              algebraic evaluations on rational survivors
  area: 2e - r >= X                      parent congruence leaves L[2e-r] points
Old field (single field, Gaussian height H = 3 kappa_o T^2/4, rational cutoff v_r):
  X_o = kappa_o e_o/(3 b_o) + (1+2H)/(3 kappa_o b_o) + 1/(3 kappa_o v_r) <= j,
  area 2e_o - b_o >= X_o,  private screen P(T) = 2/(9T^2) + (2 sqrt2/3) T <= j.
Backend: dependence 2D, products and roots 35D/17 (supplement l.2149).
"""
from fractions import Fraction as Fr
import math

SQ2 = math.sqrt(2.0)
GNFS = (64 / 9) ** (1 / 3)
COPPERSMITH = (92 + 26 * math.sqrt(13)) ** (1 / 3) / 3
PMIN = (4 / 3) ** (1 / 3)          # min_T P(T)
INF = float("inf")
PRIV_FN = None     # leverA hook: replacement private price P(T)
TMAX = INF         # leverA hook: top private band guard (H = 3 kappa T^2/4 < 1/2)


def golden(f, lo, hi, it=70):
    g = (math.sqrt(5) - 1) / 2
    a, b = lo, hi
    c, d = b - g * (b - a), a + g * (b - a)
    fc, fd = f(c), f(d)
    for _ in range(it):
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - g * (b - a); fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + g * (b - a); fd = f(d)
    x = (a + b) / 2
    return x, f(x)


def scan_min(f, lo, hi, n=60):
    """Coarse scan, then golden refinement around the best cell."""
    xs = [lo + (hi - lo) * i / n for i in range(n + 1)]
    vs = [f(x) for x in xs]
    i = min(range(n + 1), key=lambda k: vs[k])
    return golden(f, xs[max(i - 1, 0)], xs[min(i + 1, n)])


def nelder_mead(f, x0, step=0.05, it=3000):
    n = len(x0)
    pts = [list(x0)] + [[x0[k] + (step if k == i else 0) for k in range(n)] for i in range(n)]
    vals = [f(p) for p in pts]
    for _ in range(it):
        order = sorted(range(n + 1), key=lambda i: vals[i])
        pts = [pts[i] for i in order]; vals = [vals[i] for i in order]
        if vals[-1] - vals[0] < 1e-15:
            break
        cen = [sum(p[i] for p in pts[:-1]) / n for i in range(n)]
        refl = [2 * cen[i] - pts[-1][i] for i in range(n)]; fr = f(refl)
        if fr < vals[0]:
            exp = [3 * cen[i] - 2 * pts[-1][i] for i in range(n)]; fe = f(exp)
            pts[-1], vals[-1] = (exp, fe) if fe < fr else (refl, fr)
        elif fr < vals[-2]:
            pts[-1], vals[-1] = refl, fr
        else:
            con = [(cen[i] + pts[-1][i]) / 2 for i in range(n)]; fc = f(con)
            if fc < vals[-1]:
                pts[-1], vals[-1] = con, fc
            else:
                for k in range(1, n + 1):
                    pts[k] = [(pts[0][i] + pts[k][i]) / 2 for i in range(n)]
                    vals[k] = f(pts[k])
    i = min(range(n + 1), key=lambda k: vals[k])
    return pts[i], vals[i]


def polish(f, starts, step=0.05):
    best = None
    for x0 in starts:
        x, v = nelder_mead(f, x0, step)
        for s in (step / 4, step / 16, step / 64, step / 256):
            x, v = nelder_mead(f, x, s)
        if best is None or v < best[1]:
            best = (x, v)
    return best


# ---------------------------------------------------------------- one tier
def tier(kappa, r, a, delta, parent=None):
    """Smallest-area box for a rational request at parent exponent `parent` (default r).
    Returns (X, A, e) or None.  Area tight: 2e - parent = X."""
    parent = r if parent is None else parent
    if kappa <= 0 or r <= 0 or a <= 0 or delta < 0 or 1 - kappa / (6 * a) <= 0:
        return None
    R = 1 / (3 * kappa * r)
    # X = R + A - delta with A = (1/kappa + kappa e)/(3a), e = (parent + X)/2
    X = (R + 1 / (3 * kappa * a) + kappa * parent / (6 * a) - delta) / (1 - kappa / (6 * a))
    e = (parent + X) / 2
    A = (1 / kappa + kappa * e) / (3 * a)
    if A < delta:          # more fields than useful: X = R, A at its own box
        X = R; e = (parent + X) / 2; A = (1 / kappa + kappa * e) / (3 * a)
    return X, A, e


def term_cost(D, mnfs=True):
    """phi_t(D) = min over (kappa, r<=D, delta) of max(X, tests); a = D - delta."""
    def g(p):
        kappa, rf, delta = p[0], p[1], (abs(p[2]) if mnfs else 0.0)
        r = D * min(1.0, abs(rf))
        t = tier(kappa, r, D - delta, delta) if D - delta > 0 else None
        return INF if t is None else max(t[0], t[1])
    starts = [[1.45, 1.0, 0.0], [1.45, 0.95, 0.1], [1.5, 0.9, 0.2], [1.3, 1.0, 0.05]]
    x, v = polish(g, starts if mnfs else starts[:1])
    return v, x


def term_cost_gnfs(D):
    """Closed form at delta = 0, r = a = D: X(kappa) = (2/(3 kappa D) + kappa/6)/(1 - kappa/(6D))."""
    f = lambda k: (2 / (3 * k * D) + k / 6) / (1 - k / (6 * D)) if k < 6 * D else INF
    return scan_min(f, 1e-3, 6 * D - 1e-6)[1]


# ---------------------------------------------------------------- old field
def P(T, lam=1.0):
    return 2 / (9 * T * T) + lam * 2 * SQ2 * T / 3


def old_near_j(T, b, vr, delta_o=0.0, a_o=None):
    """Least j with an old-near box: 6 a j - 3T^2 - 6 a delta >= 2 sqrt(2 (b+j)(1 + a/v_r)) form,
    computed by bisection over j with kappa optimised exactly (AM-GM).  a_o = algebraic cutoff."""
    a = b if a_o is None else a_o
    w = 0.0 if vr == INF else a / vr
    def ok(j):
        # kappa(b+j)+2(1+w)/kappa + 3T^2 <= 6a(j+delta_o) - 6a*0 ... (area parent b, cutoff a)
        # derived from X_o = kappa e/(3a) + (1+2H)/(3 kappa a) + 1/(3 kappa v_r) - delta_o <= j,
        # e = (b + j)/2, H = 3 kappa T^2/4.
        return 6 * a * (j + delta_o) - 3 * T * T - 2 * math.sqrt(2 * (b + j) * (1 + w)) >= 0
    lo, hi = 0.0, 20.0
    if not ok(hi):
        return INF
    for _ in range(64):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if ok(mid) else (mid, hi)
    return hi


def old_cost(D, vr=INF, lam=1.0, b_o=None, delta_o=0.0, private_gain=0.0, shrink=0.0):
    """phi_o(D) = min_T max(P(T) - gain, X_o(T)); old field cutoff b_o (default D)."""
    b = (D if b_o is None else b_o) - shrink   # top-level: L[shrink] old fields share D
    a = b - delta_o
    if a <= 0:
        return INF, None
    vrr = vr(D) if callable(vr) else vr
    def f(T):
        if T > TMAX:
            return INF
        if PRIV_FN is not None:
            priv = PRIV_FN(T)
        else:
            priv = max(2 / (9 * T * T) - private_gain, 0) + lam * 2 * SQ2 * T / 3
        return max(priv, old_near_j(T, b, vrr, delta_o, a))
    T, v = scan_min(f, 0.2, 1.5, 60)
    return v, T


# ---------------------------------------------------------------- models
def model(name, *, mnfs_term=True, old=True, vr=INF, sweep=False, lam=1.0, products=True,
          mnfs_old=False, top_gain=False, private_only=False):
    """Return (c_inf, D, rows) for one charge family, minimising over D in one dimension."""
    memo = {}
    def rows_at(D):
        if D in memo:
            return memo[D]
        memo[D] = _rows(D)
        return memo[D]
    def _rows(D):
        rows = {"dependence 2D": 2 * D}
        if products:
            rows["products and roots 35D/17"] = 35 * D / 17
        t, tx = term_cost(D, mnfs_term) if mnfs_term else (term_cost_gnfs(D), None)
        rows["terminal tier (draws, tests)"] = D + t
        if old and not private_only:
            if sweep:
                # r15: sweep to B(v) costs v_r <= c; v_r = c is optimal.  Solve self-consistently.
                c = D + t
                for _ in range(60):
                    o, _T = old_cost(D, c, lam)
                    c_new = max(D + t, D + o, 2 * D, 35 * D / 17 if products else 0)
                    if abs(c_new - c) < 1e-13:
                        break
                    c = c_new
                rows["roughness sweep v_r"] = c
            else:
                if top_gain or mnfs_old:
                    def oc(p):
                        dl = abs(p[0])
                        return old_cost(D, vr, lam, b_o=D, delta_o=(dl if mnfs_old else 0.0),
                                        private_gain=(dl if top_gain else 0.0),
                                        shrink=(dl if top_gain else 0.0))[0]
                    o = min(golden(lambda x: oc([x]), 0.0, 0.4, 80)[1], oc([0.0]))
                else:
                    o, _T = old_cost(D, vr, lam)
            rows["old near + private screen"] = D + o
        if private_only and old:
            rows["private screen D+min P"] = D + (min_P(lam) if PRIV_FN is None
                                                    else min(PRIV_FN(t / 1000) for t in range(200, int(1000 * min(TMAX, 1.5)))))
        return rows
    def cD(D):
        return max(rows_at(D).values())
    D, c = scan_min(cD, 0.6, 1.1, 100)
    return c, D, rows_at(D)


def min_P(lam):
    # min_T 2/(9T^2) + lam (2 sqrt2/3) T = 3 (alpha beta^2/4)^(1/3)
    alpha, beta = 2 / 9, lam * 2 * SQ2 / 3
    return 3 * (alpha * beta * beta / 4) ** (1 / 3)


def coppersmith_global(products=False):
    """Astra's global form: inf max(2e, D + A, 2D [, 35D/17]) s.t. 2e - R - A + t >= D."""
    def f(p):
        kappa, e, r, a, t = p
        if min(kappa, e, r, a) <= 0 or t < 0:
            return INF
        R = 1 / (3 * kappa * r); A = (1 / kappa + kappa * e) / (3 * a)
        D = max(r, a + t)
        if 2 * e - R + t - A < D:
            return 10 + (D - (2 * e - R + t - A))
        rows = [2 * e, 2 * e - R + t, 2 * D] + ([35 * D / 17] if products else [])
        return max(rows)
    starts = [[1.401753, 0.950942, 0.950942, 0.825909, 0.125033], [1.42, 0.93, 0.93, 0.81, 0.11],
              [1.43, 0.94, 0.928, 0.826, 0.102], [1.45, 0.92, 0.92, 0.80, 0.12]]
    best = None
    for step in (0.02, 0.005):
        x, v = polish(f, starts, step)
        if best is None or v < best[1]:
            best = (x, v)
    return best[1], best[0]


# ---------------------------------------------------------------- exact checks
def sqrt_up(x, den=10**30):
    x = Fr(x); n = math.isqrt(x.numerator * den * den // x.denominator) + 1
    return Fr(n, den)


def exact_gnfs_balance():
    """(a): at delta=0 the tier needs 6Dj >= kappa c + 4/kappa >= 4 sqrt c and Dj <= c^2/4."""
    lo, hi = Fr(19229, 10000), Fr(19231, 10000)
    for c in (lo, hi):
        # feasible iff c^2/4 >= 2 sqrt(c)/3  <=>  9 c^3 >= 64 (squared, c > 0)
        print(f"   exact: c={float(c):.4f}  9c^3-64 = {float(9*c**3-64):+.6f}")
    return lo, hi


def r15_contact():
    """Reproduce supplement (26): c - beta(c) = P(sqrt(Q(c, beta(c))))."""
    def H(c):
        beta = (c - math.sqrt(c * c - 8 * math.sqrt(c) / 3)) / 2
        Q = 2 * beta * (c - beta) - 2 / 3 * math.sqrt(2 * (c + beta))
        return c - beta - P(math.sqrt(Q))
    lo, hi = 1.99, 2.0
    for _ in range(200):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if H(m) < 0 else (lo, m)
    return hi


def private_terminal_closed_form():
    """GNFS tier + private screen only: D p = (2/3) sqrt(D+p), p = (4/3)^(1/3)."""
    p = PMIN
    D = 2 * (1 + math.sqrt(13)) / (9 * p * p)
    return D + p, D


def required_lambda(target, mnfs_term):
    lo, hi = 0.3, 1.0
    for _ in range(40):
        m = (lo + hi) / 2
        c = model("", mnfs_term=mnfs_term, lam=m)[0]
        lo, hi = (m, hi) if c < target else (lo, m)
    return lo


def guard_report(D):
    v, x = term_cost(D, True)
    kappa, r, delta = x[0], D * min(1, abs(x[1])), abs(x[2])
    a = D - delta
    X, A, e = tier(kappa, r, a, delta)
    return {"kappa": kappa, "r": r, "a": a, "delta": delta, "e": e, "X": X, "A": A,
            "point floor A<36k/25": A < 36 * kappa / 25,
            "joint floor X<25k/12": X < 25 * kappa / 12,
            "G.38 e k^2>6/5": e * kappa ** 2 > 1.2, "G.57 1/k^3<15/4": 1 / kappa ** 3 < 3.75}


def show(label, res, note=""):
    c, D, rows = res
    bind = [k for k, v in rows.items() if v > c - 2e-6]
    print(f"{label:<62s} {c:.7f}  D={D:.4f}  binds: {', '.join(bind)} {note}")


def main():
    print("=" * 110)
    print("MNFS floor script for T3 (Lambda units).  GNFS (64/9)^(1/3) =", f"{GNFS:.10f}",
          "  Coppersmith =", f"{COPPERSMITH:.10f}")
    print("=" * 110)
    print("(a) single-field terminal balance, delta = 0, every other charge free")
    ca = model("", mnfs_term=False, old=False, products=False)
    show("    descent tier at parent L[b] (T3 floor-round elimination)", ca)
    exact_gnfs_balance()
    print("(b) k = L[delta] fields sharing one rational form, other charges free")
    cg, xg = coppersmith_global()
    print(f"    global relation collection (Astra/Coppersmith form)            {cg:.7f}  "
          f"kappa={xg[0]:.4f} e={xg[1]:.4f} r={xg[2]:.4f} a={xg[3]:.4f} delta={xg[4]:.4f}")
    show("    descent tier, rows D+X, D+A, 2D (per-request box pays r only)",
         model("", mnfs_term=True, old=False, products=False))
    cgp, _ = coppersmith_global(products=True)
    print(f"    global form + products and roots 35D/17                        {cgp:.7f}")
    show("    descent tier + products and roots 35D/17", model("", mnfs_term=True, old=False))
    print("    guards at the (b) descent optimum:", {k: (round(v, 4) if isinstance(v, float) else v)
                                                   for k, v in guard_report(0.9499).items()})
    print("(c) add back the old-field charges (old near, private screen, backend)")
    print("    Relaxation: chain above tier 1, bridges, entry/cleanup, probes, signs: free;")
    print("    old near rational cutoff v_r = infinity unless stated.  Lower bounds.")
    print("  -- checks against the supplement --")
    print(f"    r15 contact (26) re-solved: c* = {r15_contact():.12f} (supplement: 1.996390458118005..6)")
    show("    model, r15 sweep v_r<=c, delta=0", model("", mnfs_term=False, sweep=True))
    show("    model, r16 reach bound v_r = (117/20) D, delta=0",
         model("", mnfs_term=False, vr=lambda D: 117 / 20 * D), "(r16 proves >= 1.955 with bridges)")
    pc, pD = private_terminal_closed_form()
    print(f"    closed form, GNFS tier + private screen only: {pc:.10f} at D = {pD:.6f}")
    print("  -- results --")
    show("    c0: delta=0 (r16 family, v_r=inf)", model("", mnfs_term=False))
    show("    c1: MNFS on rational requests; obstruction ignored at old near",
         model("", mnfs_old=True))
    show("    c2: MNFS on rational requests; obstruction imposed (old near 1 field)",
         model(""))
    show("    c3: c2 with r15 sweep v_r <= c", model("", sweep=True))
    show("    c4: c2 + top-level MNFS: private arrival -delta, old cutoff D-delta",
         model("", top_gain=True))
    show("    c5: tier + private screen only (old near free), MNFS", model("", private_only=True))
    print("    c2 terminal optimum:", {k: (round(v, 4) if isinstance(v, float) else v)
                                 for k, v in guard_report(0.8426).items()})
    print("  -- what would have to change --")
    print("    delta=0 tier: no private price suffices; the tier alone forces c >= 1.9229994 (row a)")
    for mt in (True,):
        lam = required_lambda(GNFS, mt)
        print(f"    private ECM price multiplier lambda needed for c < 1.92300 "
              f"({'MNFS' if mt else 'delta=0'} tier): lambda < {lam:.4f}  (min P = {min_P(lam):.4f}"
              f" vs now {PMIN:.4f})")
    print("    MNFS gain at fixed column exponent D (phi_t GNFS - phi_t MNFS):")
    for D in (0.80, 0.84, 0.85, 0.88, 0.92, 0.95):
        g, m = term_cost_gnfs(D), term_cost(D, True)[0]
        print(f"      D={D:.2f}: gnfs {g:.6f}  mnfs {m:.6f}  gain {g - m:+.6f}")
    print("    hypothetical public-row design (rows need no private screen; E.5 must change):")
    print(f"      = global form + 35D/17: {cgp:.7f}   (delta=0 analogue: "
          f"{model('', mnfs_term=False, old=False)[0]:.7f})")


if __name__ == "__main__":
    import leverA
    leverA.main()
