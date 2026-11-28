"""Exact finite checks for ordered-slot extraction. Python standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path


def cyclic(a, b):
    """Integer polynomial multiplication with carry-free packing, then cyclic folding."""
    n = len(a)
    width = max(1, ((sum(a) * max(b)).bit_length() + 7) // 8)
    def pack(x):
        return int.from_bytes(b"".join(v.to_bytes(width, "little") for v in x), "little")
    raw = (pack(a) * pack(b)).to_bytes(2 * n * width, "little")
    coeff = [int.from_bytes(raw[i:i + width], "little") for i in range(0, len(raw), width)]
    return [coeff[i] + coeff[n + i] for i in range(n)]


def mass_ranks(M):
    """Ranks of the exact rational masses in the published exponent distribution."""
    H, J = 4096, 32*M.bit_length()
    primes = []
    n = 2
    while len(primes) < J:
        if all(n % q for q in primes if q*q <= n):
            primes.append(n)
        n += 1
    den = prod(primes)
    mass = [0]*M
    cycles, rem = divmod(H, M)
    for q in primes:
        diff = [0]*(M+1)
        for j in range(q):
            a = j*M//q
            last = a+rem
            diff[a] += 1
            diff[min(M,last)] -= 1
            if last > M:
                diff[0] += 1
                diff[last-M] -= 1
        ways = cycles*q
        scale = den//q
        for t in range(M):
            ways += diff[t]
            # Independent grid count: #{j: floor(jM/q) < x} = ceil(q*x/M).
            lo = t+1-rem
            before_end = (q*(t+1)+M-1)//M
            start = lo+M if lo < 0 else lo
            before_start = (q*start+M-1)//M
            assert ways == cycles*q + before_end - before_start + (q if lo < 0 else 0)
            mass[t] += ways*scale
    assert sum(mass) == H*J*den and min(mass) > 0
    ranks = {score: i for i, score in enumerate(sorted(set(mass)))}
    return [ranks[v] for v in mass]


class Fixture:
    def __init__(self, p, g, T, seed):
        self.p, self.g, self.T = p, g, T
        self.k = (2*T - 1).bit_length()
        self.blocks = [{(a*x + b) % p: x for x in range(1, p) if (a*x+b) % p < T}
                       for a, b in seed]
        self.slots = [block for block in self.blocks for _ in range(2)]
        M = p - 1
        powers = [pow(g, i, p) for i in range(M)]
        self.log = {x: i for i, x in enumerate(powers)}
        self.mass_rank = mass_ranks(M)
        assert len(self.log) == M
        # q=3 occurs in both prime lists. This subset already covers each fixture.
        support = {(j*M//3 + u) % M for j in range(3) for u in range(4096)}
        assert len(support) == M
        A, B = (set(block.values()) for block in self.blocks)
        one = cyclic([int(x in A) for x in powers], [int(x in B) for x in powers])
        two = cyclic(one, one)
        W = len(A)*len(B)
        mu = Fraction(M*T, p)**2
        phi = (M*sum(v*v for v in one) + 64*(W-mu)**2) / mu**2
        assert sum(two) == W**2 and min(one) >= 2 and phi < Fraction(64, 57)
        assert min(two) > 0
        if p == 12289:
            assert A == {(-x) % p for x in A} and all(n % 2 == 0 for n in two)
        print(f"p={p} sizes={len(A)},{len(B)} k={self.k} anchors={len(support)} "
              f"one-pick min={min(one)} two-pick min={min(two)} odd fibres={sum(v%2 for v in two)} "
              f"Phi={phi}")
        self.zero = tuple(block[0] for block in self.slots)
        self.z0 = prod(self.zero) % p
        print(f"  zero addresses: tuple={self.zero} z={self.z0} t={self.log[self.z0]}")
        least = [i for i, rank in enumerate(self.mass_rank) if rank == 0]
        print(f"  exact cyclic mass levels={len(set(self.mass_rank))}; minimum at "
              f"{len(least)} residues, first={least[0]}")


def rank_mod(rows, q):
    basis = {}
    for row in rows:
        v = [x % q for x in row]
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j not in basis:
                inv = pow(v[j], -1, q)
                basis[j] = [x*inv % q for x in v]
                break
            v = [(x-v[j]*y) % q for x, y in zip(v, basis[j])]
    return len(basis)


def small_case(f):
    p, M = f.p, f.p-1
    by_value = [{x: a for a, x in s.items()} for s in f.slots]
    canonical = {}
    hist = defaultdict(Counter)
    # By product and label incidences, retain the least exact mass rank and tie count.
    packed_minima = defaultdict(dict)
    radix = 1 << f.k
    for vals in product(*(sorted(s) for s in by_value)):
        z = prod(vals) % p
        canonical.setdefault(z, vals)
        a0,a1,a2,a3 = (s[x] for s, x in zip(by_value, vals))
        w = sum(a.bit_count() for a in (a0,a1,a2,a3))
        counts = (vals.count(11), vals.count(76))
        hist[z][counts + (w,)] += 1
        idx = (((a0*radix+a1)*radix+a2)*radix+a3) % M
        level = f.mass_rank[idx]
        old_level, ties, shortest = packed_minima[z].get(counts, (M, 0, 0))
        if level < old_level:
            packed_minima[z][counts] = (level, 1, w)
        elif level == old_level:
            packed_minima[z][counts] = (level, ties+1, min(shortest, w))
    assert len(hist) == M and sum(sum(h.values()) for h in hist.values()) == prod(map(len, f.slots))
    variables = sorted(set().union(*by_value, {1, f.g, 13}))
    rows = [[int(x==j) for x in variables] for j in (1, f.g)]
    for j in variables:
        for power, shift in [(1, 0), (5, 0), (1, 1)]:
            u = canonical[pow(j, power, p)*pow(f.g, shift, p) % p]
            rows.append([power*(x==j) - u.count(x) for x in variables])
    assert len(variables) == 63 and rank_mod(rows, 5) == 61
    assert all(row[variables.index(j)] % 5 == 0 for row in rows for j in (11, 76))
    print("  identified-coordinate power/shift system: 63 columns, rank 61 over F5; free 11,76")
    records = ["c11\tc76\tj\tside\tfibres\tmin_exposing\tmax_exposing\t"
               "unique_exponent_weight\tunique_bitweight\tleast_unique_bitweight\t"
               "greatest_unique_bitweight\tmax_minimum_bitweight\tunique_packed_mass\t"
               "least_packed_tie\tgreatest_packed_tie\tmin_shortest_packed\tmax_shortest_packed"]
    minimum, maximum, bit_unique, sides = None, 0, 0, 0
    all_minimum_weights, all_unique_weights = [], []
    packed_unique = 0
    all_packed_ties, all_packed_lengths = [], []
    for a, b in product(range(5), repeat=2):
        for j, cj in [(11, a), (76, b)]:
            if not cj:
                continue
            hints = {11: a, 76: b}
            zero_sum = sum(hints.get(x, 0) for x in f.zero) % 5
            assert zero_sum or (zero_sum-cj) % 5
            for side, offset in [("base", 0), ("translated", cj)]:
                total_counts, minimum_weights, unique_weights = [], [], []
                packed_ties, packed_lengths = [], []
                for t in range(M):
                    z = pow(f.g, t, p)*(1 if side=="base" else j) % p
                    layers = Counter()
                    for (n, k, w), count in hist[z].items():
                        if (n*a+k*b-offset) % 5:
                            layers[w] += count
                    total_counts.append(sum(layers.values()))
                    assert layers
                    minimum_weights.append(min(layers))
                    if layers and layers[min(layers)] == 1:
                        unique_weights.append(min(layers))
                    groups = [v for (n,k),v in packed_minima[z].items() if (n*a+k*b-offset) % 5]
                    least = min(level for level,_,_ in groups)
                    packed_ties.append(sum(ties for level,ties,_ in groups if level==least))
                    packed_lengths.append(min(w for level,_,w in groups if level==least))
                lo, hi = min(total_counts), max(total_counts)
                assert lo > 1
                minimum = lo if minimum is None else min(lo, minimum)
                maximum = max(hi, maximum)
                bit_unique += len(unique_weights)
                all_minimum_weights.extend(minimum_weights)
                all_unique_weights.extend(unique_weights)
                sides += 1
                packed_unique += packed_ties.count(1)
                all_packed_ties.extend(packed_ties)
                all_packed_lengths.extend(packed_lengths)
                records.append("\t".join(map(str, [a,b,j,side,M,lo,hi,total_counts.count(1),
                                                    len(unique_weights),min(unique_weights, default="-"),
                                                    max(unique_weights, default="-"),max(minimum_weights),
                                                    packed_ties.count(1),min(packed_ties),max(packed_ties),
                                                    min(packed_lengths),max(packed_lengths)])))
    assert sides == 80
    Path("directions-101.tsv").write_text("\n".join(records) + "\n")
    print(f"  {sides*M} direction/coordinate/side/anchor cases; exposing counts {minimum}..{maximum}; "
          f"unique anchor-only=0; unique native Hamming={bit_unique}")
    print(f"  least exposing Hamming weight {min(all_minimum_weights)}..{max(all_minimum_weights)}; "
          f"on uniquely minimized fibres {min(all_unique_weights)}..{max(all_unique_weights)}")
    print(f"  packed-index mass unique={packed_unique}; minimum layer multiplicity "
          f"{min(all_packed_ties)}..{max(all_packed_ties)}; shortest Hamming weight in layer "
          f"{min(all_packed_lengths)}..{max(all_packed_lengths)}")


def large_labels(f, r):
    """One initialized direction for an actual lexicographic (4.1) system."""
    B = set(f.blocks[1].values())
    assert {1, 11, 13} <= B and 1 in f.blocks[0].values() and len(B)*2 > f.p-1
    j = f.blocks[1][1]
    assert j not in (1, 11)
    labels = {x: int(x==j) for x in B}
    elems = set(f.blocks[0].values()) | B | {f.g, 13}
    inv = [(y, pow(y, -1, f.p)) for y in sorted(B)]
    for x in sorted(elems):
        y = next(y for y, yi in inv if (x*yi % f.p) in B)
        v = x*pow(y, -1, f.p) % f.p
        value = (labels[y]+labels[v]) % r
        assert x not in labels or labels[x] == value
        labels[x] = value
    assert labels[1] == labels[f.g] == 0 and labels[j] == 1
    return j, labels


def packed_mass_ties(f, labels):
    """Certify ties on every fibre for this initialized direction on the larger control."""
    M = f.p-1
    radix = 1 << f.k
    residue = f.mass_rank.index(0)
    # All higher place values are multiples of 4096. Their residues depend only
    # on the corresponding digit modulo 3. The last digit is fixed exactly.
    last = next(a for a in sorted(f.blocks[1]) if a%4096 == residue%4096 and a != 1)
    assert labels[f.blocks[1][last]] == 0
    for side, third in [("base", 1), ("translated", 2)]:
        assert labels[f.blocks[1][third]] == int(side=="base")
        second = next(k for k in range(3) if ((k*radix+third)*radix+last) % M == residue)
        blocks = [{x for a,x in f.blocks[0].items() if a%3 == rem and labels[x]==0}
                  for rem in [0, second]]
        left, right = ([int(x in b) for x in f.log] for b in blocks)
        multiplicities = cyclic(left, right)
        assert min(multiplicities) > 1
        witness = [min((a for a,x in f.blocks[0].items() if a%3 == rem and labels[x] == 0),
                       key=lambda a: (a.bit_count(), a)) for rem in [0, second]] + [third, last]
        target = prod(s[a] for s,a in zip(f.slots,witness)) % f.p
        packed = sum(a*radix**(3-i) for i,a in enumerate(witness))
        assert f.mass_rank[packed % M] == 0
        assert sum(labels[s[a]] for s,a in zip(f.slots,witness)) == int(side=="base")
        print(f"  packed-index global minimum: {side}, first two digits mod 3=(0,{second}), "
              f"last two digits=({third},{last}), every target has >= {min(multiplicities)} ties; "
              f"example addresses={witness}, Hamming={sum(a.bit_count() for a in witness)}, z={target}")


def count(z, slots, p):
    left = Counter(x*y % p for _, x in slots[0] for _, y in slots[1])
    return sum(left.get(z*pow(x*y % p, -1, p) % p, 0) for _, x in slots[2] for _, y in slots[3])


def pinned_evaluation(z, slots, p, r, labels, offset):
    # This interface consumes only modular counts of the unrestricted product predicate.
    calls = 0
    def oracle(allowed):
        nonlocal calls
        calls += 1
        return count(z, allowed, p) % r
    value = -offset*oracle(slots)
    for i, block in enumerate(slots):
        for addr, x in block:
            if labels.get(x, 0):
                restricted = slots.copy()
                restricted[i] = [(addr, x)]
                value += labels[x]*oracle(restricted)
    return value % r, calls


def extraction_demo(f, r, j, labels, translated=True, masks=(15, 15, 15, 15)):
    # The exhaustive histogram selects a regression case and independently grades the oracle.
    offset = labels[j] if translated else 0
    slots = [[(addr, x) for addr, x in s.items() if addr & ~mask == 0]
             for s, mask in zip(f.slots, masks)]
    bins = defaultdict(Counter)
    for pairs in product(*slots):
        vals = [x for _, x in pairs]
        delta = (sum(labels.get(x, 0) for x in vals)-offset) % r
        bins[prod(vals) % f.p][delta] += 1
    z = next(z for z, h in sorted(bins.items())
             if h[0] and sum(h.values())-h[0] >= 2 and sum(d*n for d, n in h.items()) % r)
    h = bins[z]
    expected = sum(d*n for d, n in h.items()) % r
    value, calls = pinned_evaluation(z, slots, f.p, r, labels, offset)
    assert value == expected
    for i in range(len(slots)):
        for k in reversed(range(masks[i].bit_length())):
            if not masks[i] & (1 << k):
                continue
            zeros = [v for v in slots[i] if not v[0] & (1 << k)]
            child = slots.copy()
            child[i] = zeros
            sub, n = pinned_evaluation(z, child, f.p, r, labels, offset)
            calls += n
            if sub:
                slots, value = child, sub
            else:
                slots[i] = [v for v in slots[i] if v[0] & (1 << k)]
    assert all(len(s)==1 for s in slots)
    addresses, vals = zip(*(s[0] for s in slots))
    assert prod(vals) % f.p == z
    assert (sum(labels.get(x, 0) for x in vals)-offset) % r == value != 0
    factor = j if translated else 1
    t = f.log[z*pow(factor,-1,f.p) % f.p]
    assert factor*pow(f.g,t,f.p) % f.p == z
    print(f"  r={r} {'translated' if translated else 'base'} j={j} t={t} z={z}; mask={masks}; "
          f"delta histogram={dict(sorted(h.items()))}; eval={expected}, calls={calls}; "
          f"row addresses={addresses}, entries={vals}, leaf={value}")


def main():
    small = Fixture(101, 2, 40, [(62,47),(1,25)])
    small_case(small)
    extraction_demo(small, 5, 76, {76:1})
    large = Fixture(12289, 11, 8193, [(1,4096),(19,3121)])
    for r in [2, 3]:
        j, labels = large_labels(large, r)
        packed_mass_ties(large, labels)
        extraction_demo(large, r, j, labels)
        if r == 2:
            extraction_demo(large, r, j, labels, translated=False, masks=(31, 15, 31, 15))
        tz = large.log[large.z0*pow(j,-1,large.p) % large.p]
        delta = sum(labels[x] for x in large.zero) % r
        assert delta or (delta-labels[j]) % r
        print(f"  zero-mask checks r={r}: base residue={delta}; translated t={tz}, "
              f"residue={(delta-labels[j]) % r}")


if __name__ == "__main__":
    main()

