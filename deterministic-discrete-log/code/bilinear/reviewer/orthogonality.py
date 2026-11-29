"""Exhaustive small-field field sums against independent orbit enumeration."""
from math import isqrt


def truth(p,a):
    logs={}
    x=1
    while x not in logs:
        logs[x]=len(logs)
        x=x*a%p
    return logs


def run():
    inputs=pairs=0
    empty=nonprimitive=0
    primes=[p for p in range(2,44) if all(p%d for d in range(2,isqrt(p)+1))]
    for p in primes:
        n=p-1
        b=(p-1).bit_length()
        for a in range(1,p):
            reference=truth(p,a)
            minus=[pow(pow(a,-1,p),z,p) for z in range((n-1)**2+1)]
            for h in range(1,p):
                plus=[pow(h,j,p) for j in range(n)]
                row=[sum(plus[j]*minus[i*j] for j in range(n))%p for i in range(n)]
                assert all(v==(n if pow(a,i,p)==h else 0) for i,v in enumerate(row))
                count=sum(row)*pow(n,-1,p)%p
                if count:
                    d,r=divmod(n,count)
                    assert r==0
                    x=0
                    for k in range(b):
                        bit=sum(row[i] for i in range(d) if (i>>k)&1)*pow(n,-1,p)%p
                        assert bit in (0,1)
                        x+=bit<<k
                    assert d==len(reference) and x==reference[h] and pow(a,x,p)==h
                    # Independent exact-integer first-moment recovery with the same counts.
                    moment=sum((1<<k)*(sum(row[i] for i in range(n) if (i>>k)&1)
                                         *pow(n,-1,p)%p) for k in range(b))
                    assert moment==count*x+d*count*(count-1)//2
                else:
                    assert h not in reference
                    empty+=1
                inputs+=1
                nonprimitive+=len(reference)<n
                pairs+=n*n
    print("Primes, arbitrary-unit instances, exponent pairs:",len(primes),inputs,pairs)
    print("Nonmembership and nonprimitive-base instances:",empty,nonprimitive)


if __name__=='__main__':
    run()
