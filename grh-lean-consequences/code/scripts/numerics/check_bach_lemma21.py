# Numerical sanity check of the hypothesis BachLemma21 (Bach 1997 Lemma 2.1) with A = 4:
#   |sum_{n<x} Λ(n)χ0(n)(1-n/x) - x/2| <= A sqrt(x),  |sum_{n<x} Λ(n)χ(n)(1-n/x)| <= A sqrt(x) log p.
# Reports the largest observed ratios.  This checks the transcription, not GRH.
import math, numpy as np, sympy
X = 20000
lam = np.zeros(X + 1)
for q in sympy.primerange(2, X + 1):
    k = q
    while k <= X:
        lam[k] = math.log(q); k *= q
xs = np.concatenate([np.arange(1, 200, 0.37), np.arange(200, X, 7.3)])
worst0 = worstc = 0.0; arg0 = argc = None
for p in list(sympy.primerange(3, 400)) + [1009, 10007]:
    g = sympy.primitive_root(p)
    ind = np.zeros(X + 1, dtype=np.int64); mask = np.zeros(X + 1, bool)
    dl = {}; v = 1
    for k in range(p - 1): dl[v] = k; v = v * g % p
    n = np.arange(X + 1)
    r = n % p; mask = r != 0
    ind[mask] = [dl[int(t)] for t in r[mask]]
    for j in range(p - 1):
        chi = np.where(mask, np.exp(2j * np.pi * j * ind / (p - 1)), 0)
        w = lam * chi
        cs = np.cumsum(w); cns = np.cumsum(w * n)
        for x in xs:
            m = int(math.ceil(x)) - 1  # n < x  <=>  n <= ceil(x)-1
            S = cs[m] - cns[m] / x
            if j == 0:
                rt = abs(S - x / 2) / math.sqrt(x)
                if rt > worst0: worst0, arg0 = rt, (p, x)
            else:
                rt = abs(S) / (math.sqrt(x) * math.log(p))
                if rt > worstc: worstc, argc = rt, (p, j, x)
    if p > 60 and j > 40: pass
print("domain: p in primes 3..397 and p = 1009, 10007; real x on the grids 1 + 0.37 k < 200 and 200 + 7.3 k < 20000 (observations on these grids only)")
print("max |S0 - x/2|/sqrt(x) =", worst0, "at", arg0)
print("max |S_chi|/(sqrt(x) log p) =", worstc, "at", argc)
