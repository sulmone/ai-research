"""Finite cross-check of the common-set argument for mixed-band coordinate shapes."""
from itertools import combinations,product
from math import gcd,isqrt,prod

def run(bands,counts,factors):
    N=prod(factors);X=isqrt(N)//4;primes=sorted(set(factors));I=2**len(primes)
    A={prod(prod(block) for block in choices) for choices in product(
       *(list(combinations(b,k)) for b,k in zip(bands,counts)))}
    assert max(A)<=X and all(gcd(x,N)==1 for x in A)
    assert len(A)==prod(len(list(combinations(b,k))) for b,k in zip(bands,counts))
    label=lambda x:tuple(pow(x,(p-1)//2,p) for p in primes)
    same=[(a,b) for a in A for b in A if label(a)==label(b)]
    assert I*len(same)>=len(A)**2
    deleted=sum(gcd(a,b)>1 for a,b in product(A,repeat=2))
    num=sum(sum(a%p==0 for a in A)**2 for band in bands for p in band)
    assert deleted<=num and num*min(bands[0])<=sum(counts)*X*len(A)
    valid=[(a,b) for a,b in same if gcd(a,b)==1]
    ratios={a*pow(b,-1,N)%N for a,b in valid}
    assert len(valid)==len(ratios)
    assert all(label(x)==(1,)*len(primes) for x in ratios)
    return len(A),len(same),len(valid)
if __name__=='__main__':
    bands=[(2,3,5),(7,11,13),(17,19)]
    for factors in ((10007,10009),(10007,10007,10009),(10007,10009,10037)):
        assert all(all(p%i for i in range(2,isqrt(p)+1)) for p in factors)
        print('A, same class, coprime distinct square ratios:',run(bands,[1,1,1],factors))
