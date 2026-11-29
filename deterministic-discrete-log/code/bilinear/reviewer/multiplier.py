"""Exact finite checks of the source's two-stage Fermat-ring multiplication layout."""
from itertools import product
from random import Random


def schedule(bits):
    J=1
    while J*J<64*(bits+1):
        J*=2
    limb=J//4
    n=(bits+limb-1)//limb
    L=1<<(2*n-1).bit_length()
    L1=1<<((L.bit_length()-1)//2)
    return J,limb,n,L,L1,L//L1


def trace_dft(xs,root,L1,L2,mod,scale=1):
    # Store both layers solely for the finite verifier.
    first=[[sum(xs[L2*j1+j2]*pow(root,L2*j1*t1,mod)
                for j1 in range(L1))%mod for t1 in range(L1)] for j2 in range(L2)]
    out=[0]*(L1*L2)
    for t1 in range(L1):
        for t2 in range(L2):
            out[t1+L1*t2]=scale*sum(first[j2][t1]*pow(root,j2*t1+L1*j2*t2,mod)
                                     for j2 in range(L2))%mod
    return first,out


def multiply(a,b,bits):
    assert 0<=a<1<<bits and 0<=b<1<<bits
    J,k,n,L,L1,L2=schedule(bits)
    q=(1<<J)+1
    root=pow(2,2*J//L,q)
    assert 2*J%L==0 and pow(root,L//2,q)==q-1
    D=1<<k
    limbs=lambda x:[(x>>(j*k))&(D-1) for j in range(n)]+[0]*(L-n)
    u,v=limbs(a),limbs(b)
    _,A=trace_dft(u,root,L1,L2,q);_,B=trace_dft(v,root,L1,L2,q)
    spec=[x*y%q for x,y in zip(A,B)]
    _,coeff=trace_dft(spec,pow(root,-1,q),L1,L2,q,pow(L,-1,q))
    assert all(x==sum(u[i]*v[j-i] for i in range(n) if 0<=j-i<n)
               for j,x in enumerate(coeff))
    carry=z=0
    for j in range(2*n):
        value=coeff[j]+carry
        carry,digit=divmod(value,D)
        assert carry<1<<J
        z+=digit<<(k*j)
    assert carry==0 and z<1<<(2*bits)
    return z


def sizing(bits):
    J,k,n,L,L1,L2=schedule(bits)
    # Conservative port count, allowing full-width words even for constant/short limbs.
    # Three transforms, each two layers. Each layer reads and writes at most L words.
    # Pointwise L products, carry chain, block checks, and bit comparisons counted separately.
    fft=12*L*(J+1)
    product_ports=3*L*(J+1)
    carry=2*n*(3*(J+1)+k)
    other=14*bits+3
    lo,hi=1,bits
    while lo<hi:
        mid=(lo+hi)//2
        if mid**4>=bits**3:
            hi=mid
        else:
            lo=mid+1
    width=lo
    edges=4*(fft+product_ports+carry+other)
    degree=max(2*max(L1,L2)*(J+1),3*(J+1)+k,width,4)
    assert edges<=5000*(bits+1)
    assert degree**4<=(300**4)*(bits+1)**3
    return edges,degree


if __name__=='__main__':
    checked=0
    for bits in range(1,7):
        for a,b in product(range(1<<bits),repeat=2):
            assert multiply(a,b,bits)==a*b
            checked+=1
    rng=Random(123)
    for bits in (7,8,9,15,16,17,31,32,33,63,64,65,129,257,1025):
        for a,b in [(0,(1<<bits)-1),(1,(1<<bits)-1),((1<<bits)-1,(1<<bits)-1)]+[
                (rng.getrandbits(bits),rng.getrandbits(bits)) for _ in range(4)]:
            assert multiply(a,b,bits)==a*b
            checked+=1
    for bits in [*range(1,140),*((1<<k)+v for k in range(8,65,4) for v in (-1,0,1))]:
        sizing(bits)
    print("Fourier-layout multiplications matched exact integer products:",checked)
    print("Conservative linear edge and three-quarter-degree bounds passed: 184 sizes.")
