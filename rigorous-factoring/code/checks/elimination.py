"""Independent finite tests of the public row-dependence accounting over F2."""
from itertools import product
from random import Random


def reduced(rows, width):
    # Store combinations as masks; follow the proof's split by rows.
    if not rows:
        return [], [], []
    if len(rows)==1:
        pivots=[(rows[0]&-rows[0]).bit_length()-1] if rows[0] else []
        return rows[:], [1], pivots
    half=len(rows)//2
    top, left, pp = reduced(rows[:half], width)
    bottom=rows[half:].copy()
    ancestry=[1<<(half+j) for j in range(len(bottom))]
    for i,row in enumerate(bottom):
        for v,tag,p in zip(top,left,pp):
            if row>>p&1:
                row ^= v
                ancestry[i] ^= tag
        bottom[i]=row
    low, tags, qq=reduced(bottom,width)
    lowtags=[combine(mask,ancestry) for mask in tags]
    for i in range(len(pp)):
        for v,mask,p in zip(low,lowtags,qq):
            if top[i]>>p&1:
                top[i]^=v
                left[i]^=mask
    r,s=len(pp),len(qq)
    return (top[:r]+low[:s]+top[r:]+low[s:],
            left[:r]+lowtags[:s]+left[r:]+lowtags[s:],pp+qq)


def combine(mask,vector):
    value=0
    for i,x in enumerate(vector):
        if mask>>i&1:value^=x
    return value


def verify(rows,n):
    out,trans,piv=reduced(rows,n)
    assert all(combine(mask,rows)==v for mask,v in zip(trans,out))
    # Exhaustive independent span oracle; also checks singular/rectangular subblocks.
    assert len({combine(i,trans) for i in range(1<<len(rows))})==1<<len(rows)
    assert len({combine(i,rows) for i in range(1<<len(rows))})==1<<len(piv)
    assert all(out[i]>>p&1 == (i==j) for i in range(len(out)) for j,p in enumerate(piv))
    assert not any(out[len(piv):])
    if len(rows)>n: assert trans[-1] and not out[-1]


def main():
    count=0
    for m,n in ((1,0),(2,1),(3,2),(4,3),(2,4),(4,1)):
        for rows in product(range(1<<n),repeat=m):
            verify(list(rows),n)
            count+=1
    rng=Random(427)
    for m,n in ((5,5),(7,6),(6,8)):
        for _ in range(20):
            verify([rng.randrange(1<<n) for i in range(m)],n)
            count+=1
    print(count,"rectangular/singular small matrices: transform, rank and kernel matched exhaustive spans")


if __name__=="__main__":
    main()
