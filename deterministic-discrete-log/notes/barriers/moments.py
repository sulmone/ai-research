"""Integer moments on two original fixtures; two separate histogram computations."""
from itertools import product
from math import comb, prod
from checks import block


def cyclic(a, b):
    # Pack nonnegative coefficients with enough space for every ordinary sum.
    n = len(a)
    width = max(1, ((n*max(a)*max(b)).bit_length()+7)//8)
    def pack(row):
        return int.from_bytes(b''.join(x.to_bytes(width,'little') for x in row),'little')
    data = (pack(a)*pack(b)).to_bytes(2*n*width,'little')
    vals = [int.from_bytes(data[j:j+width],'little') for j in range(0,len(data),width)]
    return tuple(x+y for x,y in zip(vals[:n],vals[n:]))


def verify(p, generator, r, slots, bits, prefix):
    powers = tuple(pow(generator,i,p) for i in range(p-1))
    addresses = tuple(tuple(int(x in s) for x in powers) for s in slots)
    allowed = tuple(tuple(int(a and bits[x]) for x,a in zip(powers,s)) for s in addresses)
    q = 2*sum(max(bits[x] for x in s)-min(bits[x] for x in s) for s in slots)//r
    def weight(x,y):
        return prod((y-x-j*r)**2 for j in range(-q,q+1))
    def difference(i,j):
        return sum((-1)**(i+j-u-v)*comb(i,u)*comb(j,v)*weight(u,v)
                   for u in range(i+1) for v in range(j+1))

    patterns = tuple(product(range(3),repeat=2))
    def side(all_bits, one_bits, exact):
        cells = []
        for all_row, one_row in zip(all_bits,one_bits):
            other = tuple(a-b for a,b in zip(all_row,one_row)) if exact else all_row
            cells.append([cyclic(other,other),cyclic(other,one_row),cyclic(one_row,one_row)])
        totals = [[0]*(p-1) for _ in range(5)]
        for i,j in patterns:
            row = cyclic(cells[0][i],cells[1][j])
            mul = comb(2,i)*comb(2,j)
            for k,value in enumerate(row):
                totals[i+j][k] += mul*value
        return totals

    def evaluate(blocks_x, active_x):
        direct_x = side(blocks_x,active_x,True)
        direct_y = side(addresses,allowed,True)
        pinned_x = side(blocks_x,active_x,False)
        pinned_y = side(addresses,allowed,False)
        def counts(x,y):
            return [[sum(v*b[(i+1)%(p-1)] for i,v in enumerate(a)) for b in y] for a in x]
        direct, pins = counts(direct_x,direct_y),counts(pinned_x,pinned_y)
        masses = [sum(weight(i,j)*direct[i][j] for i,j in product(range(5),repeat=2)),
                  sum(difference(i,j)*pins[i][j] for i,j in product(range(5),repeat=2))]
        assert masses[0] == masses[1] and masses[0] > 0
        exposed = sum(direct[i][j] for i,j in product(range(5),repeat=2) if (j-i)%r)
        assert exposed > 0
        if p == 12289 and blocks_x == addresses:
            assert all(sum(row[k] for row in direct_x)%2 == 0 for k in range(p-1))
        return exposed,masses[0]
    full = evaluate(addresses,allowed)
    # All four X entries fixed to the identity, an ordinary full-X prefix.
    singleton = tuple(int(x == prefix) for x in powers)
    single_bits = tuple(v*bits[prefix] for v in singleton)
    assert all(prefix in s for s in slots)
    restricted = evaluate((singleton,singleton),(single_bits,single_bits))
    # Recover Y under this positive prefix. Each suffix table groups ordinary
    # completions by product and by bit sum. The weighted child mass is exact.
    ordered = [slots[0],slots[0],slots[1],slots[1]]
    indices = {value:i for i,value in enumerate(powers)}
    suffix = [[[int(i == 0) for i in range(p-1)]]]
    for block_i in reversed(ordered):
        by_bit = [[int(x in block_i and bits[x] == bit) for x in powers] for bit in (0,1)]
        prev = suffix[-1]
        current = [[0]*(p-1) for _ in range(len(prev)+1)]
        for degree,row in enumerate(prev):
            for bit in (0,1):
                added = cyclic(row,by_bit[bit])
                current[degree+bit] = [x+y for x,y in zip(current[degree+bit],added)]
        suffix.append(current)
    target = generator*pow(prefix,4,p)%p
    rem, bit_sum, parent = indices[target],0,restricted[1]
    word = []
    for pos,block_i in enumerate(ordered):
        children = []
        for x in sorted(block_i):
            next_rem = (rem-indices[x])%(p-1)
            mass = sum(row[next_rem]*weight(4*bits[prefix],bit_sum+bits[x]+j)
                       for j,row in enumerate(suffix[3-pos]))
            children.append((x,next_rem,mass))
        assert sum(mass for _,_,mass in children) == parent
        x,rem,parent = next(child for child in children if child[2])
        bit_sum += bits[x]
        word.append(x)
    assert rem == 0 and (bit_sum-4*bits[prefix])%r and prod(word)%p == target
    print(f'p={p} r={r} q={q} full (exposing pairs, integer weight)={full}; '
          f'X all {prefix}, same counts={restricted}; recovered Y={word}')


def main():
    p = 101
    a, b = (set(block(p,40,*seed)) for seed in ((62,47),(1,25)))
    verify(p,2,5,(a,b),{x:int(x==11) for x in a|b},1)
    p = 12289
    a, b = (set(block(p,8193,*seed)) for seed in ((1,4096),(19,3121)))
    assert {1,11,13} <= b and 1 in a and len(b)*2 > p-1
    entries = tuple(sorted(b))
    flags = {x:int(x==13) for x in b}
    for x in a-b:
        for y in entries:
            z = x*pow(y,-1,p)%p
            if z in b:
                flags[x] = (int(y==13)+int(z==13))%2
                break
        assert x in flags
    assert flags[11] == flags[1] == 0 and flags[13] == 1
    verify(p,11,2,(a,b),flags,1)


if __name__ == '__main__':
    main()
