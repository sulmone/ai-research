"""Barrier 1 (mode weights): check Theorem 4 step 3 numerically.  For a set X of density delta in [0, N), the mean over random
k-subsets of sum_{pairs} v2(m - m') is at most C(k,2) * (log2(1/delta) + 2).  Also tries the
adversarial clustered set (multiples of 2^r).  Run: python3 -I subset_bound_check.py"""
import math, random
def v2(n):
    n = abs(n); v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v
rng = random.Random(7)
print(f"{'N':>6} {'set':>18} {'delta':>6} {'k':>4} {'mean/C(k,2)':>12} {'bound':>7}")
for N in (512, 4096):
    for name in ("random", "clustered"):
        for delta in (1/2, 1/4, 1/8):
            if name == "random":
                X = rng.sample(range(N), int(delta * N))
            else:
                r = int(round(math.log2(1 / delta)))
                X = list(range(0, N, 2 ** r))
            for k in (8, 32):
                tot = 0.0; T = 200
                for _ in range(T):
                    S = rng.sample(X, k)
                    tot += sum(v2(S[a] - S[b]) for a in range(k) for b in range(a))
                mean = tot / T / (k * (k - 1) / 2)
                print(f"{N:6d} {name:>18} {delta:6.3f} {k:4d} {mean:12.3f} {math.log2(1/delta)+2:7.3f}")
