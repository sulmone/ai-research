"""Compare a reciprocal divisor cover with exact modular square counts."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod


def test(modulus, prime_divisors, bands, counts):
    X=isqrt(2*modulus)+(isqrt(2*modulus)**2<2*modulus)
    def tag(value):
        return sum((pow(value,(p-1)//2,p)==p-1)<<i for i,p in enumerate(prime_divisors))
    I=1<<len(prime_divisors)
    valid=[[prod(combo) for combo in combinations(band,k) if gcd(prod(combo),modulus)==1]
            for band,k in zip(bands,counts)]
    if not all(valid):
        return 0
    first=defaultdict(F)
    for d in valid[0]:first[tag(d)]+=F(1,d)
    units=[u for u in range(1,X+1) if gcd(u,modulus)==1]
    def weighted_rest(blocks):
        hist=defaultdict(F)
        for ds in product(*blocks):
            D=prod(ds)
            for u in units:hist[tag(D*u)]+=F(1,D*u)
        return hist
    rest=weighted_rest(valid[1:])
    full=weighted_rest(valid)
    assert sum(full.values())==sum(first.values())*sum(rest.values())
    actual=[x for x in units if all(any(x%d==0 for d in choices) for choices in valid)]
    squares={h*h%modulus for h in range(1,modulus) if gcd(h,modulus)==1}
    inv={x:pow(x,-1,modulus) for x in actual}
    for sign in (1,-1):
        wanted=tag(sign)
        pairs=sum(sign*x*inv[y]%modulus in squares for x,y in product(actual,repeat=2))
        exact=X**2 * sum(v*full.get(c^wanted,0) for c,v in full.items())
        pointwise=X**2*max(first.values())*sum(rest.values())*sum(full.values())
        assert pairs <= exact <= pointwise
        eligible={sign*x*inv[y]%modulus for x,y in product(actual,repeat=2)} & squares
        private=sum(h*h%modulus in eligible for h in range(1,modulus) if gcd(h,modulus)==1)
        assert private <= I*pairs
    return 2

if __name__=='__main__':
    n=0
    for ps in [(5,7),(3,5,7),(7,7,11),(3,3,7,11),(5,7,11,13)]:
        for bands,counts in [([(2,3,5,7)],(2,)), ([(2,3,5,7),(11,13,17)],(1,1)),
                             ([(2,3,5,7),(11,13,17)],(2,1))]:
            n+=test(prod(ps),sorted(set(ps)),bands,counts)
    print(n,'signed reciprocal-cover comparisons passed')
