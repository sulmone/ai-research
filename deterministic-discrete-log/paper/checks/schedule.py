"""Integer checks of the changed scale inequalities at symbolic input lengths."""
from math import isqrt

def ceil_fourth(n):
    x=isqrt(isqrt(n))
    return x+int(x**4<n)

def check(L):
    # Use b=2^L-2, so ceil(log2(b+2))=L exactly. No field element is instantiated.
    b=(1<<L)-2
    j=ceil_fourth(L);m=1<<j;k0=(3*b+m-1)//m;k=k0+1
    beta=4*m*k;ell=8*m+3;h=b//(4*m)
    assert 1<=h and 3*b<=m*k0<3*b+m
    Psmall=2+beta+4*m*(h+(ell-1).bit_length())
    T=(1<<20)*b*(j+1)
    assert Psmall<T and ell<T and k0<b-1
    lam=(T-1).bit_length();logr=6+2*j;r=1<<logr;u=lam//(1024*logr);a=2*u
    assert u>=1
    tile=1<<a;arr=1<<(2*a*logr)
    assert (2*(a+2)*arr*arr)**10<=T and tile*arr<=T
    assert (2*tile)**10<=T**9
    assert ((1<<u)>=u*(a+2)) and (m*m*(a+2)<=b)
    n=r+4*m;K0=n*(4*lam-1)+1
    assert K0*ell<=beta and n*(4*lam*ell).bit_length()<=beta
    assert m*m*lam<=b//j and (T//r)<=b//j
    print('L',L,'log2 m',j,'log2 r',logr,'u',u,'all integer inequalities passed')

if __name__=='__main__':
    for L in ((1<<20)-1,1<<20,(1<<20)+1,(1<<21)-3):check(L)
