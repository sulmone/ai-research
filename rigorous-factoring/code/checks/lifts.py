"""Check the dyadic integral-root lemma on tiny quotient rings only."""
from itertools import product
from collections import Counter


def square(x, g, mod=None):
    d=len(x)
    coeff=[0]*(2*d-1)
    for i,a in enumerate(x):
        for j,b in enumerate(x):coeff[i+j]+=a*b
    for i in range(2*d-2,d-1,-1):
        for j,b in enumerate(g):coeff[i-d+j]-=coeff[i]*b
    return tuple(t%mod if mod else t for t in coeff[:d])


def exhaustive(g,level):
    d=len(g)
    mod=2**level
    counts=Counter(square(x,g,mod) for x in product(range(mod),repeat=d) if any(y%2 for y in x))
    return max(counts.values())


def centred(x,mod):
    return tuple(y if y<mod//2 else y-mod for y in x)


def lift_unit(target,g,bits):
    assert any(x%2 for x in target)
    d=len(g)
    roots=[(0,)*d]
    for j in range(bits):
        step=2**j; mod=2*step
        wanted=tuple(x%mod for x in target)
        new=[]
        for x in roots:
            for digit in product((0,1),repeat=d):
                y=tuple(a+step*b for a,b in zip(x,digit))
                if square(y,g,mod)==wanted:new.append(y)
        assert len(new)<=2**(d+1)
        roots=new
    return {centred(x,mod) for x in roots if square(centred(x,mod),g)==target}


def run():
    for g,levels in [((1,1),(3,4,5)),((1,1,0),(3,4)),((1,1,0,0),(3,))]:
        counts=[exhaustive(g,j) for j in levels]
        assert all(n==2**(len(g)+1) for n in counts)
        print("degree",len(g),"unit-root maxima",counts)
    g=(1,1,0)
    tested=0
    for x in product(range(-2,3),repeat=3):
        if not any(a%2 for a in x):continue
        roots=lift_unit(square(x,g),g,5)
        assert roots=={x,tuple(-a for a in x)}
        tested+=1
    target=square((2,-4,6),g)
    v=min((abs(a)&-abs(a)).bit_length()-1 for a in target if a)
    assert v==2
    scaled=tuple(a//2**v for a in target)
    restored={tuple(a*2**(v//2) for a in x) for x in lift_unit(scaled,g,5)}
    assert restored=={(2,-4,6),(-2,4,-6)}
    assert not lift_unit((-1,0,0),g,5)
    # Repeated reduction admits more roots: missing field hypothesis has a finite witness.
    bad=exhaustive((0,0),4)
    assert bad>8
    print("signed exact integral-root pairs:",tested,"unit inputs; reducible control maximum:",bad)


if __name__=="__main__":
    run()
