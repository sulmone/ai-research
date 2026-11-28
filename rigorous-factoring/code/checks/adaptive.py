"""Finite checks for fresh-block conditioning, optional stopping and square fibres."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, gcd, isqrt, prod


def square_guard(N, bands, counts):
    B = 1 << N.bit_length()
    X = isqrt(2*N) + (isqrt(2*N)**2 < 2*N)
    representative = {r:[] for r in range(N)}
    for h in range(1,N):
        if gcd(h,N) == 1:
            representative[h*h % N].append(h)
    fibre = max(map(len,representative.values()))
    assert all(not hs or len(hs)==fibre for hs in representative.values())
    tested = 0
    for i in range(len(bands)+1):
        def qualifies(x):
            return all(sum(x % p == 0 for p in band) >= k for band,k in zip(bands[:i],counts[:i]))
        eligible = [x for x in range(1,X+1) if qualifies(x)]
        units = [x for x in eligible if gcd(x,N)==1]
        residues = {sign*a*pow(b,-1,N) % N for a,b in product(units, repeat=2) for sign in (-1,1)}
        private = sum(len(representative[r]) for r in residues)
        reciprocal = prod(sum(F(1,p) for p in band)**k / factorial(k)
                          for band,k in zip(bands[:i],counts[:i]))
        assert len(eligible) <= X*reciprocal
        assert private <= min(B,4*fibre*X**2*reciprocal**2)
        tested += 1
    return tested


def test_tapes():
    total=0
    for M in range(2,6):
        pool=range(M)
        for K in range(1,M):
            for R in range(1,6):
                dist=[0]*(R+1)
                for tape in product(pool,repeat=R):
                    count=0
                    for j,x in enumerate(tape):
                        # The current ticket set varies with previous blocks.
                        pivot=(j+sum(tape[:j])+2*count)%M
                        if (x-pivot)%M < K:
                            count+=1
                        if count==2 and j%2==0:
                            break
                    dist[count]+=1
                for s in range(R+1):
                    assert 2**s*sum(dist[s:]) <= (M+K)**R
                    total+=1
    # Reusing one block gives an explicit violation of the fresh-block estimate.
    assert F(1,4) > (1+F(1,4))**6 / 2**6
    return total


if __name__=='__main__':
    bounds=0
    for N in [35,45,77,105,165,231,273,315,385,1001,1365,2145]:
        for counts in ((1,1),(2,1),(1,2)):
            bounds+=square_guard(N,[(2,3,5),(7,11,13)],counts)
    print(bounds,'square-fibre and divisibility bounds;',test_tapes(),'adaptive tail inequalities')
