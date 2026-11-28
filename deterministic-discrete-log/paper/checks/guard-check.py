"""Exact valuation counts on the full signed dyadic grid."""
from fractions import Fraction as F

def v2(x):
    x=abs(x)
    assert x
    return (x & -x).bit_length()-1

def main():
    total=0
    for a in range(1,9):
        H=1<<a;grid=list(range(-H,H))
        for t in grid:
            if not t:continue
            i=v2(t);D=H>>i
            if i>=a:continue
            # Sum the unweighted differences by valuation of the node q.
            by_level=[0]*(a+1)
            for q in grid:
                if q not in (0,t):
                    k=v2(q);by_level[k]+=k-v2(t-q)
                    assert v2(t-q)<=a
            for u in range(i+1,a+1):
                for M in (u,3*u+1):
                    h=(3*M+u-1)//u
                    qn=lambda n:h*max(0,u-n)
                    direct=sum(qn(k)*d for k,d in enumerate(by_level))
                    paired=sum((D>>j)*j*(qn(i+j)-qn(i)) for j in range(1,a-i+1))
                    assert direct==paired and direct>=-6*D*h
                    assert direct-(qn(i)-1)*(a+1-i)>=-6*D*h-4*M*(a+1)
                    total+=1
    assert sum(F(j*j,2**j) for j in range(1,61))<6
    print(total,'node/multiplicity guards: signed-grid valuation, paired formula and evaluation loss matched')

if __name__=='__main__':main()
