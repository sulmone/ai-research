"""Finite checks of parity, multiplicity, harmonic normalization and error exponents."""
from cmath import exp
from collections import Counter
from fractions import Fraction as F
from itertools import permutations
from math import factorial, isqrt, log, prod


def distinct_transform(values,k):
    # Newton identities for the ordered injective sum (k! times e_k).
    values=list(values)
    coeff=[1]
    for n in range(1,k+1):
        coeff.append(sum((-1)**(j-1)*sum(z**j for z in values)*coeff[n-j]
                         for j in range(1,n+1))/n)
    return factorial(k)*coeff[-1]


def main():
    assert -F(1,4)+2*F(1,20)==-F(3,20)
    assert F(1,50)-F(1,4)+F(1,20)==-F(9,50)
    vertical=2*(F(3,5)-1)+2*F(1,50)+F(1,2)
    assert vertical==-F(13,50) and 1+vertical<F(5,6)
    print("original squared vertical, ordinary measure exponents",vertical,1+vertical)
    primes=[p for p in range(11,48) if all(p%i for i in range(2,isqrt(p)+1))]
    k=3
    logs={p:log(p) for p in primes}
    weights={p:(1+((p-11)%7))/p for p in primes}
    tuples=list(permutations(primes,k))
    counts=Counter(2*prod(v) for v in tuples)
    assert set(counts.values())=={factorial(k)} and all(n%4==2 for n in counts)
    X=20000
    hits=prime_hits=prime_total=0
    for n in range(X,2*X+1):
        has=any(h>n+2 and 4*(h-n)**2<n for h in counts if h>n)
        hits+=has
        if all(n%i for i in range(2,isqrt(n)+1)):
            prime_hits+=has
            prime_total+=1
    assert 0<hits<X
    print("distinct orders, integer centres hit, prime centres hit/total",
          len(counts),hits,f"{prime_hits}/{prime_total}")
    # All primes are units mod 5. Recover the four class transforms independently.
    chars={1:0,2:1,4:2,3:3}
    for t in (0,.013,2.7,91.0):
        coeff={p:weights[p]*exp(-1j*t*logs[p]) for p in primes}
        exact={s:sum(prod(coeff[p] for p in v) for v in tuples if prod(v)%5==s)
               for s in chars}
        transformed=[distinct_transform((coeff[p]*1j**(a*chars[p%5]) for p in primes),k)
                     for a in range(4)]
        for s in exact:
            val=sum(1j**(-a*chars[s])*transformed[a] for a in range(4))/4
            assert abs(val-exact[s])<1e-12
        assert abs(sum(abs(v)**2 for v in exact.values())-
                   sum(abs(v)**2 for v in transformed)/4)<1e-12
    print("four class transforms and Parseval match direct enumeration at four frequencies")


if __name__=="__main__":
    main()
