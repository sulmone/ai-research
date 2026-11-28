"""Computed checks for the Miller-witness results (Python, no dependencies).
(1) Least Miller witness of every odd composite n <= N1 versus 2 (ln n)^2.
(2) The hypothesis BachSubgroupBound 2 for every 1 < n <= N2: every proper subgroup of
    (Z/nZ)* omits some 1 <= a <= 2 (ln n)^2.  Equivalent test: either some a <= X shares a
    factor with n, or the units among 1..X generate (Z/nZ)*  (X = floor(2 ln^2 n))."""
import math, sys
from math import gcd

def strong_liar(n, a):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

def part1(N1):
    # sieve
    sieve = bytearray([1]) * (N1 + 1); sieve[0] = sieve[1] = 0
    for i in range(2, int(N1 ** 0.5) + 1):
        if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
    worst = (0, 0, 0.0); fails = []; hist = {}
    for n in range(9, N1 + 1, 2):
        if sieve[n]: continue
        a = 2
        while strong_liar(n, a): a += 1
        hist[a] = hist.get(a, 0) + 1
        r = a / (math.log(n) ** 2)
        if r > worst[2]: worst = (n, a, r)
        if a > 2 * math.log(n) ** 2: fails.append((n, a))
    return worst, fails, hist

def generated_size(n, gens):
    seen = {1}; frontier = [1]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = x * g % n
                if y not in seen:
                    seen.add(y); nxt.append(y)
        frontier = nxt
    return len(seen)

def phi(n):
    r, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0: m //= p
            r -= r // p
        p += 1
    if m > 1: r -= r // m
    return r

def part2(N2):
    fails = []; tight = []
    for n in range(2, N2 + 1):
        if phi(n) == 1:
            continue  # trivial unit group (n = 2): no proper subgroup, nothing to test
        X = math.floor(2 * math.log(n) ** 2)
        if X < 1:
            fails.append(n); continue
        if any(gcd(a, n) > 1 for a in range(2, X + 1)):
            continue
        gens = [a % n for a in range(2, X + 1)]
        if generated_size(n, gens) != phi(n):
            fails.append(n)
    return fails

if __name__ == "__main__":
    N1 = int(sys.argv[1]); N2 = int(sys.argv[2])
    print(f"part1 domain: odd composite n <= N1")
    worst, f1, hist = part1(N1)
    print(f"part1 N1={N1}: odd composites with least witness > 2 ln^2 n: {len(f1)} {f1[:10]}")
    print(f"part1 worst ratio a/ln^2 n: n={worst[0]} a={worst[1]} ratio={worst[2]:.4f}")
    print(f"part1 histogram of least witness: {dict(sorted(hist.items()))}")
    f2 = part2(N2)
    print(f"part2 domain: 2 <= n <= N2, skipping n whose unit group is trivial (n = 2)")
    print(f"part2 N2={N2}: n with a proper subgroup containing all 1..floor(2 ln^2 n): {len(f2)} {f2[:20]}")
