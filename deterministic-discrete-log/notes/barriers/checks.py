"""Exact, self-contained finite checks for the note. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, prod


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def order_factors(n):
    return [q for q in range(2, n + 1) if n % q == 0 and prime(q)]


def block(p, t, a, d):
    return tuple(x for x in range(1, p) if (a*x + d) % p < t)


def potential(p, t, blocks):
    a, b = blocks
    hist = Counter(x*y % p for x in a for y in b)
    assert hist == Counter(x*y % p for x in b for y in a)
    mu = Fraction((p-1)*t, p)**2
    w = len(a)*len(b)
    c = sum(count*count for count in hist.values())
    phi = ((p-1)*c + 64*(w-mu)**2)/mu**2
    assert phi < Fraction(64, 57)
    return w, c, phi


def decompositions(p, slots):
    """Suffix reachability followed by greedy numerical pinning."""
    right = [{1}]
    for slot in reversed(slots):
        right.append({x*y % p for x in slot for y in right[-1]})
    assert len(right[-1]) == p-1
    table = {}
    for z in range(1, p):
        rem, word = z, []
        for slot, suffix in zip(slots, reversed(right[:-1])):
            x = next(x for x in slot if rem*pow(x, -1, p) % p in suffix)
            rem = rem*pow(x, -1, p) % p
            word.append(x)
        assert rem == 1
        table[z] = tuple(word)
    return table


def row_system(p, g, blocks, target):
    coords = sorted(set.union({1, g, target}, *map(set, blocks)))
    slots = [s for s in blocks for _ in range(2)]
    table = decompositions(p, slots)
    rows = [{1: 1}, {g: 1}]
    for x in coords:
        for c, r in ((1, 1), (5, 1), (1, g)):
            row = Counter({x: c})
            row.subtract(table[pow(x, c, p)*r % p])
            rows.append({v: n for v, n in row.items() if n})
    return coords, table, rows


def kernel_log(rows, coords, q, exponent):
    """Exact kernel log_q modulo q^e. A unit pivot determines one variable."""
    if exponent == 0:
        return 0
    modulus = q**exponent
    active = [{j: n % modulus for j, n in row.items() if n % modulus}
              for row in rows]
    free_count = len(coords)
    rest = []
    pivot_rows = {}
    for row in active:
        while row:
            # All saved rows have unit leading coefficient at their pivot key.
            col = next((k for k in row if k in pivot_rows), None)
            if col is None:
                break
            lead = row[col]
            for k, n in pivot_rows[col].items():
                v = (row.get(k, 0) - lead*n) % modulus
                if v:
                    row[k] = v
                elif k in row:
                    del row[k]
        key = next((k for k, n in row.items() if n % q), None)
        if key is None:
            if row:
                rest.append(row)
        else:
            inv = pow(row[key], -1, modulus)
            pivot_rows[key] = {k: n*inv % modulus for k, n in row.items()}
            free_count -= 1
    # Echelon pivots can introduce only keys saved later. Substitute in order.
    for row in rest:
        for key, pivot in pivot_rows.items():
            if key in row:
                lead = row[key]
                for k, n in pivot.items():
                    row[k] = (row.get(k, 0)-lead*n) % modulus
                del row[key]
    assert all(n % q == 0 for row in rest for n in row.values())
    free = [k for k in coords if k not in pivot_rows]
    return free_count + kernel_log([{k: n//q for k,n in row.items()} for row in rest],
                                   free, q, exponent-1)


def order(rows, coords, modulus):
    size = 1
    for q in order_factors(modulus):
        power, rem = 0, modulus
        while rem % q == 0:
            power += 1
            rem //= q
        size *= q**kernel_log(rows, coords, q, power)
    return size


def swap_case(p, g, t, a, b, target, dense):
    assert prime(p) and all(pow(g, (p-1)//q, p) != 1 for q in order_factors(p-1))
    w, c, phi = potential(p, t, (a, b))
    results = []
    for last in (b, a):
        first = a if last is b else b
        coords, table, rows = row_system(p, g, [first, last], target)
        group_order = order(rows, coords, p-1)
        proj = group_order // order(rows + [{target: 1}], coords, p-1)
        results.append((group_order, proj))
        if dense and last is b:
            u = target*pow(g, -1, p) % p
            v = target*g % p
            assert set(range(1,p)) - set(coords) == {u,v}
            assert {z for z, word in table.items() if target in word} == {target,v}
            assert all(row.get(target, 0) % 5 == 0 for row in rows)
            assert target not in table[u] and table[target].count(target) == 1
    assert results == ([(5, 5), (1, 1)] if dense else [(25, 5), (1, 1)])
    print(f'p={p} P={g} T={t} W={w} C={c} Phi={phi} orders/projections={results}')


def swaps():
    swap_case(101, 2, 40, block(101,40,62,47), block(101,40,1,25), 11, False)
    for p,g in [(151,54), (191,47), (311,23), (421,350), (811,115), (821,482), (2221,1679)]:
        h = g*g*pow(2*(g*g-1), -1, p) % p
        a = g*pow(3*(g*g-1), -1, p) % p
        if p == 2221:
            assert p < 20*h and 50*h < 3*p and 751*p < 2000*a < 763*p
        t = p-h-1
        assert pow(3,(p-1)//5,p) != 1 and pow(3*g,(p-1)//5,p) != 1
        # Translation sends the complement of a hole interval onto [0,T).
        left = block(p,t,a,-(3*h))
        right = block(p,t,a,-(2*h+1))
        swap_case(p,g,t,left,right,3,True)


def parity_rank(rows):
    pivots = {}
    for v in rows:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return len(pivots)


def lookups():
    # Independently reconstruct restrictions of (4.1) for all binary last-block
    # assignments on small normalized blocks. The extension is integral.
    p, g = 17, 3
    blocks = [(1,2,5,9), (1,3,7), (1,4,8,16)]
    words = decompositions(p,[s for s in blocks for _ in range(2)])
    variables = sorted(set.union(*map(set,blocks)))
    d = {}
    for j in range(p-1):
        d[pow(g,j,p)] = j
    hits = set()
    for bits in product(range(2), repeat=3):
        h = {1:0, **dict(zip(blocks[-1][1:],bits))}
        for block_i in reversed(blocks):
            for x in block_i:
                if x in h:
                    continue
                h[x] = 0 if [u for u in words[x] if u != 1] == [x] else sum(h[u] for u in words[x])
        assert all(h[x] == sum(h[u] for u in words[x]) for x in variables)
        if h[g] % (p-1) == 0:
            hits.add(tuple((d[x]+bit)%2 for x,bit in zip(blocks[-1][1:],bits)))
    assert len(hits) >= 4
    print('triangular extensions checked:', 8, 'binary pin-compatible patterns:',len(hits))
    for t in (8,16,32,64,128):
        address = lambda i,j: t*t + i*t+j
        rows = [sum(int(((a:=address(i,j))//t)%t == a%t)<<j for j in range(t)) for i in range(t)]
        assert parity_rank(rows) == t
        print(f'bit-equality square {t}x{t}: exact GF(2) rank {t}')
    for p,g in ((67,2),(257,3),(12289,11)):
        assert all(pow(g,(p-1)//q,p) != 1 for q in order_factors(p-1))
        s = 2
        while 2*(2*s)**2 < p:
            s *= 2
        k, d = (2*p-1).bit_length(),s.bit_length()-1
        region = range(s*s,2*s*s)
        marked = {g} | {region.start+i*s+i for i in range(s)}
        negative = tuple((-1)**i for i in range(19))
        positive = (1,1)+(0,)*17
        unit, zero = (1,)+(0,)*18,(0,)*19
        for address_value in range(1<<k):
            row, col = divmod(address_value-s*s,s)
            high = (address_value>>(2*d)) == 1
            low_equal = all(((address_value>>i)^(address_value>>(d+i)))&1 == 0
                            for i in range(d))
            bit = (high and low_equal) or address_value == g
            assert bit == (address_value in marked)
            valid = 0 < address_value < p
            for sign,selected in ((1,positive),(-1,negative)):
                circuit = (selected if bit else unit) if valid else zero
                label = int(address_value == g or (address_value in region and row == col))
                if sign == 1:
                    direct = tuple(comb(label,j) if j <= label else 0 for j in range(19))
                else:
                    direct = tuple((-1)**j*comb(label+j-1,j) for j in range(19)) if label else unit
                assert circuit == (direct if valid else zero)
        assert 1 not in marked
        print(f'full-block equality candidate p={p}: both signed jets and padding at {1<<k} addresses')
    for p in (257, 1031, 4099):
        assert prime(p)
        n = 8
        ranks = Counter()
        for offset in range(n*n,p):
            rows = [sum((pow((i*n+j-offset)%p,(p-1)//2,p)==p-1)<<j
                        for j in range(n)) for i in range(n)]
            ranks[parity_rank(rows)] += 1
        assert ranks[n] > 0
        print(f'true parity, p={p}, all valid offsets of the 8x8 square:',sorted(ranks.items()))


def locality():
    p, g, t = 11, 2, 3
    checked = 0
    for count in (1,2):
        for indices in combinations((0,1,2,3),count):
            blocks = [i//2 for i in indices]
            for x in product(range(t),repeat=count):
                for y in product(range(t),repeat=count):
                    roots = sum((prod(y[j]-beta[b] for j,b in enumerate(blocks))
                               - g*prod(x[j]-beta[b] for j,b in enumerate(blocks))) % p == 0
                                for beta in product(range(p),repeat=2))
                    assert roots <= count*p
                    checked += 1
    print('offset polynomials checked at every pair of offsets:', checked)


if __name__ == '__main__':
    swaps()
    lookups()
    locality()
