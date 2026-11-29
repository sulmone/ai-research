#!/usr/bin/env python3
"""Lever A: price options for the private screen, and the honest floor with each.

Private screen model (supplement Sec. private-ecm and 'The floor of these charges'):
  tail T(w) = sum of private masses at ECM scale >= w; normalisation int_0^T 3 w T(w) dw = 1;
  stage at scale w costs arrival T(w)/3 + recognition price tau*w  <= u = c - b.
  ECM: tau = lambda_s + 1/(2 lambda_s) >= sqrt 2  =>  P(T) = 2/(9T^2) + (2 tau/3) T.
Hybrid R (KeyBreak Lemma 5.1 route): ECM stages on [0, w*], then factor the remaining cofactor of
  log-size mu*log N (mu = 3 theta T^2/4) completely by a recursive call of cost c_rec * mu^(1/3).
"""
import math
import floor_leverA as F

SQ2 = math.sqrt(2)


def P_ecm(T, tau=SQ2):
    return 2 / (9 * T * T) + 2 * tau * T / 3


def theta_max(u, T, c_rec):
    """largest top mass theta with theta/3 + c_rec (3 theta T^2/4)^(1/3) <= u"""
    lo, hi = 0.0, 3 * u
    for _ in range(60):
        m = (lo + hi) / 2
        if m / 3 + c_rec * (0.75 * m * T * T) ** (1 / 3) <= u:
            lo = m
        else:
            hi = m
    return lo


def coverage(u, T, c_rec, tau=SQ2):
    tm = theta_max(u, T, c_rec)
    def cov(ws):
        th = min(3 * (u - tau * ws), tm)
        if th < 0:
            return -1
        return 9 * (u * ws * ws / 2 - tau * ws ** 3 / 3) + 1.5 * th * (T * T - ws * ws)
    best = max(cov(T * k / 200) for k in range(201))
    return best


def P_hybrid(T, c_rec, tau=SQ2):
    lo, hi = 0.3, P_ecm(T, tau) + 1e-9
    for _ in range(45):
        u = (lo + hi) / 2
        lo, hi = (lo, u) if coverage(u, T, c_rec, tau) >= 1 else (u, hi)
    return hi


def table(fn, lo=0.2, hi=1.5, step=0.002):
    ts = [lo + step * i for i in range(int((hi - lo) / step) + 1)]
    vs = [fn(t) for t in ts]
    def g(T):
        if T <= lo:
            return vs[0] if T == lo else fn(T)
        if T >= hi:
            return fn(T)
        i = int((T - lo) / step); f = (T - lo) / step - i
        return vs[i] * (1 - f) + vs[i + 1] * f
    return g


def run(label, priv=None, tmax=F.INF, lam=1.0):
    F.PRIV_FN, F.TMAX = priv, tmax
    out = []
    for name, kw in (("c0 single field", dict(mnfs_term=False, lam=lam)),
                     ("c2 MNFS rational requests", dict(lam=lam)),
                     ("c5 tier+private only, MNFS", dict(private_only=True, lam=lam))):
        c, D, rows = F.model("", **kw)
        out.append((name, c, D))
    F.PRIV_FN, F.TMAX = None, F.INF
    print(f"{label}")
    for name, c, D in out:
        print(f"    {name:<30s} c = {c:.7f}  D = {D:.4f}  {'< GNFS' if c < F.GNFS else ''}")
    return out


def main():
    print("min_T P_ecm =", f"{(4/3)**(1/3):.6f}", " needed min P <=", f"{(4/3)**(1/3)*0.8857**(2/3):.6f}")
    print("Hybrid R screen alone, min over T (no top-band guard):")
    for c_rec in (1.0, 1.5, 1.9230, 1.9464, 2.169):
        best = min((P_hybrid(t / 100, c_rec), t / 100) for t in range(40, 301, 5))
        print(f"    c_rec={c_rec:.4f}: P_hyb(0.55)={P_hybrid(0.55, c_rec):.4f} P_hyb(0.69)={P_hybrid(0.69, c_rec):.4f}"
              f"  inf_T={best[0]:.4f} at T={best[1]}")
    print("Limit T->inf: u^3 >= 1/(3/4 + 2/c_rec^3):",
          {c: round((1 / (0.75 + 2 / c ** 3)) ** (1 / 3), 4) for c in (1.923, 1.9464, 2.169)})
    print("=" * 90)
    run("BASELINE (ECM, tau = sqrt2)")
    run("GENUS-2 HECM (tau = 2, lambda = sqrt2)", lam=SQ2)
    # self-consistent hybrid: c_rec = floor it produces (optimistic for the recursion)
    c_rec = 1.9464
    for it in range(3):
        g = table(lambda T: P_hybrid(T, c_rec))
        out = run(f"HYBRID R, c_rec = {c_rec:.5f}, no top guard", priv=g)
        c_rec = out[0][1]
    g = table(lambda T: P_hybrid(T, 1.0))
    run("HYBRID R with hypothetical c_rec = 1.0 (no top guard)", priv=g)
    g = table(lambda T: P_hybrid(T, 2.169))
    run("HYBRID R with c_rec = 2.169 (the proved T3 constant)", priv=g)
    for lam in (0.95, 0.90, 0.8857, 0.85):
        run(f"HYPOTHETICAL ECM multiplier lambda = {lam}", lam=lam)


if __name__ == "__main__":
    main()
