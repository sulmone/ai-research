"""Literal Boolean counts for every externally chosen weight bit, on toy words."""
from itertools import product
from math import prod


def less(x,c,b):
    borrow=0
    for k in range(b):
        borrow=int(((x>>k)&1)<((c>>k)&1)+borrow)
    return bool(borrow)


def blocks(b,w):
    return [(kind,s,min(w,bits-s)) for kind,bits in (('j',b),('z',2*b))
            for s in range(0,bits,w)]


def integer_product(i,j,b):
    # Independent local carry evaluation of the ordinary 2b-bit arithmetic relation.
    carry=z=0
    for k in range(2*b):
        total=carry+sum(((i>>r)&1)*((j>>(k-r))&1)
                        for r in range(max(0,k-b+1),min(b-1,k)+1))
        z+=(total&1)<<k
        carry=total>>1
    assert not carry and z==i*j
    return z


def count(p,a,h,m,bit,width,*,precision=None,truncate=False):
    b=(p-1).bit_length()
    layout=blocks(b,width)
    tables=[]
    for kind,s,left in layout:
        base=h if kind=='j' else pow(a,-1,p)
        tables.append([pow(base,k<<s,p) for k in range(1<<left)])
    rows=[]
    for i in range(1<<b):
        if not less(i,m,b) or (bit is not None and not ((i>>bit)&1)):
            continue
        for j in range(1<<b):
            if not less(j,p-1,b):
                continue
            z=integer_product(i,j,b)
            if truncate:
                z&=(1<<b)-1
            words=[]
            for (kind,s,left),tab in zip(layout,tables):
                pos=((j if kind=='j' else z)>>s)&((1<<left)-1)
                words.append(tab[pos])
            rows.append(words)
    # The Boolean tensor count for a selected tuple is the sum of its products of bits.
    ans=0
    P=2*b+1 if precision is None else precision
    for chosen in product(range(b),repeat=len(layout)):
        C=sum(all((u>>k)&1 for u,k in zip(row,chosen)) for row in rows)
        if precision is None:
            assert C<1<<P
        ans=(ans+pow(2,sum(chosen),p)*(C%(1<<P)))%p
    if not truncate and precision is None:
        assert ans==sum(prod(row) for row in rows)%p
    return (ans*pow(p-1,-1,p))%p


def run():
    calls=0
    for p,alist,hlist,widths in ((2,(1,),(1,),(1,)),(3,(1,2),(1,2),(2,)),
                                 (5,(1,2,4),(1,2,3,4),(2,3)),
                                 (7,(1,2,3,6),(1,3,4,6),(2,3)),
                                 (11,(2,3,10),(1,2,8),(4,))):
        b=(p-1).bit_length()
        for a,h,w,m,bit in product(alist,hlist,widths,(0,1,p-2,p-1),(None,0,b-1)):
            expected=sum(pow(a,i,p)==h and (bit is None or ((i>>bit)&1)) for i in range(m))
            assert count(p,a,h,m,bit,w)==expected
            calls+=1
    print("Expanded Boolean count queries matching direct enumeration:",calls)
    for option in ('truncate','precision'):
        bad=None
        for a,h in product(range(1,7),repeat=2):
            correct=sum(pow(a,i,7)==h for i in range(6))
            opts={'truncate':True} if option=='truncate' else {'precision':2}
            observed=count(7,a,h,6,None,3,**opts)
            if observed!=correct:
                bad=(a,h,correct,observed)
                break
        assert bad is not None
        print("Negative control",option,"at p=7 (base,target,expected,observed):",bad)


if __name__=='__main__':
    run()
