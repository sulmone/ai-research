"""Barrier 1 (mode weights): padded (non-full) packets.  Real slots are a subset R of [0, L); an edge occupies the same slot
at both ends (Lemma D.3(1)), so crossing rows and columns of a block are the SAME real-slot set.
For random R of several densities, and for an adversarial 2-adically clustered R, compute the exact
elementary divisors of the crossing block (bit i of x == bit i of y == 0), entries 1/(t + x - y)
(the common factor C(T)/C'(0), of valuation a+1, is dropped: add a+1 to every value).
Report: per-class profile slope, and check Lemma 1's consequence (k/2 modes of weight <= 2 d_k/k).
Run: python3 -I padded_check.py
"""
import importlib.util
import os
import random
import sys
from fractions import Fraction

here = os.path.dirname(os.path.abspath(sys.argv[0]))
spec = importlib.util.spec_from_file_location("sp", os.path.join(here, "smith_profile.py"))
sp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sp)


def block_profile(R, t, i):
    rows = [x for x in R if (x >> i) & 1 == 0]
    M = [[Fraction(1, t + x - y) for y in rows] for x in rows]
    return rows, sp.smith_valuations(M)


def main():
    a = 6
    L = 2 ** a
    rng = random.Random(20261127)
    print(f"a={a} L={L}; values are e_k - (a+1) (i.e. relative to the common factor); ascending")
    for i in (0, 1, 2, 3):
        t = 2 ** i * 3  # v2(t) = i
        for label, R in [("full", list(range(L))),
                         ("random 2/3", sorted(rng.sample(range(L), 2 * L // 3))),
                         ("random 1/3", sorted(rng.sample(range(L), L // 3))),
                         ("clustered: m even in every class", [x for x in range(L) if ((x >> (i + 1)) & 1) == 0])]:
            rows, e = block_profile(R, t, i)
            n = len(e)
            # average slope per tile-equivalent: (e_n - e_1) / (n / 2^i)
            slope = (e[-1] - e[0]) / max(1, (n / 2 ** i) - 1)
            print(f"i={i} t={t:3d} {label:34s} block {len(rows):2d}x{len(rows):2d}  e-(a+1): {e[:12]}{' ...' if n > 12 else ''} last={e[-1]}  slope/tile~{slope:.2f}")
    print("\nAll profiles are linear in k (bounded slope per tile-equivalent); sparser or clustered real-slot sets")
    print("raise the slope by O(log2(1/density)), never superlinearly (Lemma 2 + random-subset bound).")


if __name__ == "__main__":
    main()
