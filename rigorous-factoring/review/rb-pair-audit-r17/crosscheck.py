"""Count the finite cubic example by modular sieving and compare the independent cost files."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))

def small_factors(x,primes):
    if x<=0:
        return None
    factors=[]
    for p in primes:
        if x%p==0:
            factors.append(p)
            while x%p==0:
                x//=p
    return factors if x==1 else None

def cubics():
    primes=[p for p in range(2,90) if prime(p)]
    points=[]
    for d in range(90,1000):
        if not prime(d) or d==101:
            continue
        # Choose the divided rational numerator first, invert the congruence to get a.
        for t in range(1,69*d//97+1):
            a,r=divmod(69*d-97*t,101)
            if not r and a>0 and small_factors(t,[p for p in primes if p<=43]) is not None:
                points.append((a,d,97*t))
    multi=lost=bad=ordered=0
    events=Counter()
    goodroots=Counter()
    for j in range(-5,6):
        tally=Counter()
        for p in primes:
            if p>7:
                for s in range(p):
                    if (s**3-s+1+j*(69-101*s))%p==0:
                        goodroots[p,s]+=1
        for a,d,w in points:
            z=abs(a**3+d*d*(d-a+j*w))
            factors=small_factors(z,primes)
            if factors is None:
                continue
            labels=[(p,(a*pow(d,-1,p))%p) for p in factors if p>7 and w%p]
            multi+=len(labels)>1
            failures=sum((p+s+j)%3!=0 for p,s in labels)
            bad+=failures
            lost+=failures>0
            tally.update(labels)
        for label,t in tally.items():
            p,s=label
            assert (s**3-s+1+j*(69-101*s))%p==0
            events[label]+=t*t
            ordered+=t*(t-1)
    assert all(goodroots[label]>0 for label in events)
    print('rational points, multilabel events, discarded points, bad incidences, ordered off-diagonal terms:',
          len(points),multi,lost,bad,ordered)
    assert (len(points),multi,lost,bad,ordered)==(352,6,5,11,2)

def compare():
    ours=Path('audit.out').read_text().splitlines()
    ours=[Q(line.split(' cost ')[1].split()[0]) for line in ours if line.startswith('RANK ')]
    submitted=[Q(line.split()[-1]) for line in Path('build/check-sol.out').read_text().splitlines()
               if line.startswith('r17 cost ')]
    assert len(ours)==len(submitted)==132
    for i,j in [(0,40),(40,132)]:
        A=Counter(ours[i:j])
        B=Counter(submitted[i:j])
        matches=sum((A&B).values())
        left=sorted((A-B).elements())
        right=sorted((B-A).elements())
        diff=max(abs(x-y) for x,y in zip(left,right))
        assert matches==j-i-2 and diff<Q('2.01e-15')
        print('groups, exact agreements, largest absolute outward radical difference:',j-i,matches,float(diff))

if __name__=='__main__':
    cubics()
    compare()
