"""Exact controls for prime-product coverage, signed jet digit splitting and the ledger."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb,isqrt,prod

def primes(y):
    return [i for i in range(2,y+1) if all(i%d for d in range(2,isqrt(i)+1))]

def grow(p,Y,m):
    acc={1:1}
    for _ in range(m):
        nxt=Counter()
        for z,count in acc.items():
            for q in primes(Y):
                if q!=p:nxt[z*q%p]+=count
        acc=nxt
    return len(acc),min(acc.values()),sum(acc.values())

def jet(y,sign,ell,B):
    return [((comb(y,i) if sign==1 else ((-1)**i*(comb(y+i-1,i) if y else int(i==0))))%B) for i in range(ell)]

def multiply(fs,ell,B):
    out=[1]+[0]*(ell-1)
    for f in fs:
        out=[sum(out[i-j]*f[j] for j in range(i+1))%B for i in range(ell)]
    return out

def digit_test():
    ell=7;P=21;big=1<<P;sm=3;base=1<<sm
    # Tiles of 3 bits in this finite control are much smaller than the source buffer.
    raw=[jet(y,sign,ell,big) for y,sign in [(177,1),(91,-1),(13,-1)]]
    parts=[[[x >> (sm*j) & (base-1) for x in f] for j in range((P+sm-1)//sm)] for f in raw]
    recovered=[0]*ell
    smallP=1+len(raw)*(sm+ell.bit_length())
    for ds in product(range(len(parts[0])),repeat=len(raw)):
        selected=[part[j] for part,j in zip(parts,ds)]
        exact=multiply(selected,ell,1<<smallP)
        assert all(x<1<<(smallP-1) for x in exact)
        for i,v in enumerate(exact):recovered[i]+=v << (sm*sum(ds))
    assert [x%big for x in recovered]==multiply(raw,ell,big)
    return len(parts[0])**len(raw)

if __name__=='__main__':
    for p,Y,m in [(101,19,5),(257,31,6),(1009,43,7)]:
        supported,least,total=grow(p,Y,m)
        assert supported==p-1
        print('prime, factor cutoff, slots, residues covered, smallest count:',p,Y,m,supported,least)
    theta=F(1,4)
    assert theta-F(1,2)==-F(1,4)
    assert theta+(theta-1)/2==-F(1,8)
    assert -theta/2==-F(1,8)
    print('signed lookup reconstruction:',digit_test(),'digit tuples; leading ledger powers -1/4, -1/8, -1/8')
