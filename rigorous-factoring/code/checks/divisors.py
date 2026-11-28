"""Audit the necessary partial-divisibility count on arbitrary residual cofactors."""
from fractions import Fraction as F
from itertools import combinations,product
from math import factorial,prod

def check(x,bands,counts):
    valid=[n for n in range(1,x+1) if all(sum(n%p==0 for p in b)>=k for b,k in zip(bands,counts))]
    exact_sum=F(0)
    for m in product(*(list(combinations(b,k)) for b,k in zip(bands,counts))):
        div=prod(p for block in m for p in block)
        exact_sum+=x//div
    upper=x*prod(sum(F(1,p) for p in b)**k/factorial(k) for b,k in zip(bands,counts))
    assert len(valid)<=exact_sum<=upper
    return len(valid)
if __name__=='__main__':
    samples=0;strict=0
    for x in (100,512,2048,8192):
        bands=[(2,3,5),(7,11,13),(17,19)]
        for counts in ((1,),(2,),(1,1),(2,1),(1,1,1),(2,1,1)):
            got=check(x,bands[:len(counts)],counts)
            strict+=bool(got);samples+=1
    print(samples,'partial-divisibility bounds checked against direct counts;',strict,'nonempty')
