"""One-input reduction. The caller provides a closed Boolean contraction engine."""
from itertools import product
from pathlib import Path
from runpy import run_path

graphs=run_path(str(Path(__file__).with_name('graph.py')))


def fourth_root_ceil(cube):
    lo,hi=0,1
    while hi**4<cube:
        hi*=2
    while lo<hi:
        mid=(lo+hi)//2
        if mid**4>=cube:
            hi=mid
        else:
            lo=mid+1
    return lo


def solve(p,a,h,contract):
    if not(1<=a<p and 1<=h<p):
        raise ValueError("expected two nonzero residues modulo the supplied prime")
    n=p-1
    b=n.bit_length()
    width=fourth_root_ceil(b**3)
    groups=(b+width-1)//width+(2*b+width-1)//width
    precision=2*b+1
    def count(limit,pin):
        answer=0
        for selection in product(range(b),repeat=groups):
            core,_=graphs['build'](p,a,h,limit,pin,width,selection)
            vertices,edges=graphs['complete'](core)
            # vertices tagged 'gate' call the corresponding core.gates entry;
            # all other entries are Boolean equalities or the all-ones cap.
            c=contract(core,vertices,edges,precision)
            if not 0<=c<=n*n:
                raise ValueError("contraction residue lies outside the exact count bound")
            answer=(answer+pow(2,sum(selection),p)*c)%p
        return answer*pow(n,-1,p)%p
    total=count(n,None)
    if total==0:
        return None
    period,r=divmod(n,total)
    if r:
        raise ValueError("inconsistent full count")
    x=0
    for k in range(b):
        bit=count(period,k)
        if bit not in (0,1):
            raise ValueError("inconsistent bit count")
        x|=bit<<k
    if x>=period or pow(a,x,p)!=h:
        raise ValueError("log verification failed")
    return x


if __name__=='__main__':
    def tiny(core,vertices,edges,precision):
        # The test backend uses Boolean input enumeration and the functional
        # gate semantics. It is not an implementation of Appendix D.
        b=len(core.external[0])
        assert b<=3 and precision==2*b+1
        return sum(core.assignment(i,j)[1] for i,j in product(range(1<<b),repeat=2))%(1<<precision)
    for p,a,h in ((2,1,1),(5,2,3),(7,2,4),(7,2,3),(7,1,1),(7,1,5)):
        x=solve(p,a,h,tiny)
        expected=next((i for i in range(p-1) if pow(a,i,p)==h),None)
        assert x==expected
        print("literal driver:",p,a,h,"=>",x)
