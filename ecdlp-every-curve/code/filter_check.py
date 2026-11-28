# Exhaustive check of the anchored filter Q_c(X) = prod_{j=-w}^{w} (X - c - jM)^2 with w = 2m:
# for every d in [-w(M-1), w(M-1)]:  Q_c(d) = 0  <=>  d = c (mod M);  and max |linear factor| <= (2w+1)M.
# Covers every c | M (c = M/r), including c = M (r = 1) and the worst negative tail d = -w(M-1).
import sys
bad = 0; cases = 0
for m in (2, 3, 4):
    w = 2 * m
    for M in range(2, 61):
        for r in [r for r in range(1, M + 1) if M % r == 0]:
            c = M // r; cases += 1
            roots = {c + j * M for j in range(-w, w + 1)}
            maxfac = 0
            for d in range(-w * (M - 1), w * (M - 1) + 1):
                zero = d in roots
                if zero != ((d - c) % M == 0): bad += 1; print("FAIL", m, M, c, d)
                maxfac = max(maxfac, max(abs(d - c - j * M) for j in range(-w, w + 1)))
            if maxfac > (2 * w + 1) * M: bad += 1; print("FACTOR", m, M, c, maxfac)
print(f"cases={cases} failures={bad}")
print("CHECK filter:", "PASS" if (bad == 0 and cases == 780) else "FAIL")
sys.exit(0 if (bad == 0 and cases == 780) else 1)
