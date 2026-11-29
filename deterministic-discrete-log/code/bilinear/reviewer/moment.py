"""One-pass packed count/first moment for small finite-field checks."""
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

helper=run_path(str(Path(__file__).with_name("digits.py")))


def decode(p,c,moment):
    if c==0:
        return None
    d,r=divmod(p-1,c)
    assert r==0
    x=(moment-d*(c*(c-1)//2))*pow(c,-1,p)%p
    assert x<d
    return x


def packed(p,a,h,width):
    n=p-1;b=n.bit_length();pad=2*b
    layout=helper["blocks"](b,width)
    rows=[]
    for i,j in product(range(n),repeat=2):
        z=helper["integer_product"](i,j,b)
        W=[]
        for kind,s,w in layout:
            v=((j if kind=='j' else z)>>s)&((1<<w)-1)
            W.append(pow(h if kind=='j' else pow(a,-1,p),v<<s,p))
        rows.append((i,W))
    c0=c1=0
    for t in product(range(b),repeat=len(layout)):
        packed_count=sum((1+(i<<pad)) for i,W in rows if all((v>>k)&1 for v,k in zip(W,t)))
        assert 0<=packed_count<1<<(5*b+1)
        hi,lo=divmod(packed_count,1<<pad)
        assert lo<=n*n and hi<=n**3
        weight=pow(2,sum(t),p)
        c0=(c0+weight*lo)%p
        c1=(c1+weight*hi)%p
    inv=pow(n,-1,p)
    return c0*inv%p,c1*inv%p


if __name__=='__main__':
    cases=wrapped=0
    for p in (2,3,5,7,11,13):
        for a,h in product(range(1,p),repeat=2):
            c,s=packed(p,a,h,(p-1).bit_length())
            answers=[i for i in range(p-1) if pow(a,i,p)==h]
            assert c==len(answers) and s==sum(answers)%p
            assert decode(p,c,s)==(answers[0] if answers else None)
            cases+=1
            wrapped+=sum(answers)>=p
    print("Packed full-interval reductions:",cases,"with integer first moment at least p:",wrapped)
    # Exhaust the selector semantics at tiny widths without using the multiplicity formula.
    for b in (1,2,3):
        for i in range(1<<b):
            total=sum((u==v==0 if mode==0 else u<i) for mode in (0,1)
                      for u in range(1<<b) for v in range(1<<(2*b)))
            assert total==1+(i<<(2*b))
    print("Auxiliary Boolean multiplicities matched at every input of widths 1, 2, 3.")
