"""Barrier 1 (mode weights): exact counts of mode tuples  N(p) = #{beta >= 0 : sum_Z w_Z beta_Z < p}  for V identical tiles,
for the per-tile weight profiles below.  Exact integers via the recurrence
    n G_n = sum_{k=1..n} V * sigma_W(k) * G_{n-k},   sigma_W(k) = sum_{w in W, w | k} w * mult_W(w),
for G = prod_Z (1 - q^{w_Z})^{-1}.  N(p) = G_0 + ... + G_{p-1}.
Run: python3 -I tuple_counts.py
Profiles (w0 = common offset, the a+1-i of the exact profile; here w0 = 3):
  power   w0 + b                     (paper (D.12)-(D.14), exact base)        slope 1
  newton  w0 + b + v2(b!)            (Vandebroek's Newton modes)              slope ~2
  smith   w0 + 2b + 2 v2(b!), b < R  (optimal integral linear family, R = D/2) slope ~4
  square  w0 + b^2                   (HYPOTHETICAL superlinear, kappa = 2; not realizable for (D.7))
Prediction for linear slope sigma: ln N ~ 2 pi sqrt(V p / (6 sigma)), i.e. ln N / sqrt(V p) -> 2.565/sqrt(sigma).
"""
import math


def v2fact(n):
    s, k = 0, 2
    while k <= n:
        s += n // k
        k *= 2
    return s


def profile(name, p, w0=3, R=32):
    ws = []
    b = 0
    while True:
        if name == "power":
            w = w0 + b
        elif name == "newton":
            w = w0 + b + v2fact(b)
        elif name == "smith":
            if b >= R:
                break
            w = w0 + 2 * b + 2 * v2fact(b)
        elif name == "square":
            w = w0 + b * b
        if w >= p:
            break
        ws.append(w)
        b += 1
    return ws


def count(ws, V, p):
    mult = {}
    for w in ws:
        mult[w] = mult.get(w, 0) + 1
    sig = [0] * p
    for w, m in mult.items():
        for k in range(w, p, w):
            sig[k] += w * m * V
    G = [0] * p
    G[0] = 1
    for n in range(1, p):
        s = 0
        for k in range(1, n + 1):
            if sig[k]:
                s += sig[k] * G[n - k]
        G[n] = s // n
    return sum(G)


def main():
    print(f"{'V':>5} {'p':>6} | " + " ".join(f"{n:>22}" for n in ("power", "newton", "smith", "square")))
    print(f"{'':>5} {'':>6} | " + " ".join(f"{'lnN   lnN/sqrt(Vp)':>22}" for _ in range(4)))
    for V in (16, 64, 256):
        for p in (250, 500, 1000, 2000, 4000):
            row = []
            for name in ("power", "newton", "smith", "square"):
                N = count(profile(name, p), V, p)
                lnN = math.log(N) if N > 0 else float('nan')
                row.append(f"{lnN:10.1f} {lnN / math.sqrt(V * p):10.4f}")
            print(f"{V:5d} {p:6d} | " + " ".join(f"{r:>22}" for r in row), flush=True)
    print("\nasymptotic ln N/sqrt(Vp) for slope sigma: 2.565/sqrt(sigma): sigma=1 -> 2.565, 2 -> 1.814, 4 -> 1.283")
    print("(w0 = 3 offset lowers the finite-p ratios; the 'square' ratio falls like (V/p)^(1/6): no sqrt(Vp) law)")


if __name__ == "__main__":
    main()
