"""Compare frozen checker output and exercise the new lemmas on small instances."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, isqrt
from pathlib import Path
import re


def compare_boxes():
    rows = [line.split(" | ") for line in Path("audit.out").read_text().splitlines()
            if line.startswith(("cleanup-", "entry |"))]
    independent = [tuple(map(F,row[1:5])) for row in rows]
    researcher = [tuple(map(F,m)) for m in re.findall(
        r"^r20 fixed (?:ideal \d+|rational entry) child (\S+) parent (\S+) width (\S+) raw (\S+)$",
        Path("build/ledger.out").read_text(), re.M)]
    checker = [tuple(map(F,m)) for m in re.findall(
        r"^r20 box \d+ (\S+) (\S+) (\S+)$", Path("build/check-sol.out").read_text(), re.M)]
    assert len(independent) == 120 and independent == researcher
    assert [row[:3] for row in independent] == checker
    print("Matched both submitted schedules at all 120 positions.")


def group_indices():
    groups = cases = point_only = 0
    for e in range(2,41):
        for d in range(1,e+1):
            if e % d:
                continue
            h = d*e
            orders = Counter(lcm(d//gcd(a,d), e//gcd(b,e))
                             for a,b in product(range(d),range(e)) if (a,b)!=(0,0))
            assert sum(orders.values()) == h-1
            for bound in (1,2,3,4,5,8):
                large = sum(count for order,count in orders.items() if h//order > bound**2)
                count_square = sum(h % i**2 == 0 for i in range(bound+1,isqrt(h)+1))
                harmonic = sum(F(1,i) for i in range(bound+1,h+1) if h%i==0)
                assert F(large,h-1) <= F(h,h-1)*(count_square+harmonic)
                cases += 1
            def admissible(k):
                for small in (2,3):
                    while k%small==0:
                        k//=small
                return k in (1,5,7)
            if not admissible(h):
                point_only += sum(count for o,count in orders.items() if admissible(o))
            groups += 1
    assert point_only > 0
    print(groups, "abstract rank-at-most-two groups;", cases, "index tail bounds;", point_only,
          "admissible nonidentity points on inadmissible group orders.")


def span(draws):
    elements = {0}
    for u in draws:
        elements.update([u^s for s in elements])
    return frozenset(elements)


def coverage():
    m = 5
    # Three public bits, four public outcomes, a target with extra support.
    # Conditional law domination is tested on all eight functionals.
    public = (1,1,2,4)
    targets = (1,1,1,1,2,2,4,7)
    K, eta = F(3,2), F(1,4)
    def probability(law, predicate):
        return F(sum(predicate(v) for v in law),len(law))
    for ell in range(8):
        def odd(v):
            return (v & ell).bit_count()%2
        assert probability(targets,odd) <= K*probability(public,odd)+eta/2
    all_spaces = {span(subset) for subset in product(range(8), repeat=3)}
    assert len(all_spaces)==16
    for W in all_spaces:
        assert probability(targets,lambda s:s not in W) <= K*probability(public,lambda u:u not in W)+eta
    missing = new = F(0)
    for draws in product(public,repeat=m):
        W = span(draws)
        missing += probability(targets,lambda s:s not in W)
        new += probability(public,lambda u:u not in W)
    missing /= len(public)**m
    new /= len(public)**m
    assert missing <= eta+K*new and new <= F(3,m+1)
    print("All 16 binary subspaces checked. Target miss probability", missing,
          "and fresh public miss probability",new)


if __name__ == "__main__":
    compare_boxes()
    group_indices()
    coverage()
