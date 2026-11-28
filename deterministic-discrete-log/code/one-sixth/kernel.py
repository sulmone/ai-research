"""Check the literal Appendix D polynomial, truncated modes and two-endpoint factors."""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import runpy

codec=runpy.run_path(str(Path(__file__).with_name('check.py')))
H,t,precision=4,1,6
modulus=1<<precision
alpha=2*H
T=t+alpha
C=prod(T-s for s in range(-H,H))
Cp=prod(-s for s in range(-H,H) if s)
rowgroup=[x%2 for x in range(H)]
colgroup=[1-y%2 for y in range(H)]


def residue(q):
    assert q.denominator%2
    return q.numerator*pow(q.denominator,-1,modulus)%modulus


def W(x,y):
    return residue(Fraction(C,Cp*(T-y+x)))


modes=[(y0,j) for y0 in range(2) for j in range(precision-1)]
weights=[j+1 for _,j in modes]
suffix=codec['code_table'](weights,precision-1)
selectors=[codec['unrank'](weights,suffix,s,i) for s in range(precision)
           for i in range(suffix[0][s])]
terms=[[residue(Fraction(C,Cp*(T-y0+x))*Fraction(2,T-y0+x)**j)
        if rowgroup[x]!=colgroup[y0] else 0 for y0,j in modes] for x in range(H)]
empty=(0,)*len(modes)


def run():
    checks=0
    for X in product((0,1),repeat=H):
        substitution=[sum(pow((y-y0)//2,j)*X[y] for y in range(y0,H,2)) for y0,j in modes]
        local=[sum(W(x,y)*X[y] for y in range(H) if rowgroup[x]==colgroup[y]) for x in range(H)]
        raw=[sum(W(x,y)*X[y] for y in range(H))%modulus for x in range(H)]
        assert all((local[x]+sum(c*v for c,v in zip(terms[x],substitution)))%modulus==raw[x] for x in range(H))
        for Y in product((0,1),repeat=H):
            direct=prod((1-Y[x])+(2*Y[x]-1)*raw[x] for x in range(H))%modulus
            polys=[]
            for g in (0,1):
                poly={empty:1}
                for x in range(H):
                    if rowgroup[x]!=g:
                        continue
                    sign=2*Y[x]-1
                    nxt={}
                    for v,z in poly.items():
                        nxt[v]=(nxt.get(v,0)+z*((1-Y[x])+sign*local[x]))%modulus
                        deg=sum(k*w for k,w in zip(v,weights))
                        for j,c in enumerate(terms[x]):
                            if c and deg+weights[j]<precision:
                                v2=list(v)
                                v2[j]+=1
                                key=tuple(v2)
                                nxt[key]=(nxt.get(key,0)+z*sign*c)%modulus
                    poly=nxt
                polys.append(poly)
            actual=0
            for v in selectors:
                combined=1
                for g in (0,1):
                    incoming=tuple(e if colgroup[y0]!=g else 0 for e,(y0,j) in zip(v,modes))
                    outgoing=prod(pow(z,e,modulus) for z,e,(y0,_) in zip(substitution,v,modes)
                                  if colgroup[y0]==g)
                    combined*=polys[g].get(incoming,0)*outgoing
                actual+=combined
            assert actual%modulus==direct
            checks+=1
    print('literal packet deformation vs coded pair sum',checks,'port assignments;',len(selectors),'valid codes over all exact weights')


if __name__=='__main__':
    run()
