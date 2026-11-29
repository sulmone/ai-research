"""Exact, batched finite checks. Run with Python 3.10+; no dependencies."""
from array import array
from bisect import bisect_left
from functools import lru_cache
from itertools import product
from math import gcd
from operator import mul


def digits(x, base, width):
    out = []
    for _ in range(width):
        x, digit = divmod(x, base)
        out.append(digit)
    assert not x
    return out


def remainder(coeff, monic, p):
    work = list(coeff)
    n = len(monic) - 1
    for k in range(len(work) - 1, n - 1, -1):
        lead = work[k] % p
        for s in range(n):
            work[k - n + s] -= lead * monic[s]
    return [work[k] % p if k < len(work) else 0 for k in range(n)]


class Field:
    def __init__(self, p, n):
        self.p, self.n, self.q = p, n, p**n
        divisors = [digits(x, p, k) + [1] for k in range(1, n//2 + 1)
                    for x in range(p**k)]
        for code in range(self.q):
            monic = digits(code, p, n) + [1]
            if all(any(remainder(monic, g, p)) for g in divisors):
                self.f = monic
                break
        else:
            raise AssertionError("missing irreducible polynomial")
        self.coeff = [digits(x, p, n) for x in range(self.q)]
        self.N = self.q - 1
        self.b = self.N.bit_length()

    def encode(self, coeff):
        return sum(v * self.p**k for k, v in enumerate(coeff))

    def multiply(self, x, y):
        coeff = [0] * (2*self.n - 1)
        for k, u in enumerate(self.coeff[x]):
            for s, v in enumerate(self.coeff[y]):
                coeff[k+s] += u*v
        return self.encode(remainder(coeff, self.f, self.p))

    def powers(self, a):
        orbit = [1]
        t = self.multiply(1, a)
        while t != 1:
            assert t and len(orbit) < self.N
            orbit.append(t)
            t = self.multiply(t, a)
        return orbit

    def stride(self, k):
        mass = self.n * (self.p - 1)
        return 1 + 2*self.b + k*(mass-1).bit_length()

    def pack(self, x, stride):
        return sum(c << (k*stride) for k, c in enumerate(self.coeff[x]))

    def decode(self, scalar, stride, factors):
        length = factors*(self.n-1) + 1
        assert 0 <= scalar < 1 << (length*stride)
        mask = (1 << stride) - 1
        coeff = [(scalar >> (k*stride)) & mask for k in range(length)]
        bound = self.N**2 * (self.n*(self.p-1))**factors
        assert max(coeff) <= bound
        r = remainder(coeff, self.f, self.p)
        assert not any(r[1:]), (self.f, r)
        return (-r[0]) % self.p


def least(count, N):
    limit = 1
    while not count(0, limit):
        if limit == N:
            return -1
        limit = min(N, 2*limit)
    lo, hi = 0, limit
    while hi-lo > 1:
        mid = (lo+hi)//2
        if count(0, mid):
            hi = mid
        else:
            lo = mid
    return hi-1


def prefix_size(end, x, period):
    if x < 0 or end <= x:
        return 0
    return 1 + (end-1-x)//period


def diagonal_orbits(N):
    # Common multiplication by a unit permutes the complete j-sum.
    units = [t for t in range(N) if gcd(t, N) == 1]
    ids = array("i", [-1]) * (N*N)
    reps = []
    for H in range(N):
        for A in range(N):
            if ids[H*N+A] >= 0:
                continue
            index = len(reps)
            reps.append((H, A))
            for t in units:
                ids[(H*t % N)*N + A*t % N] = index
    assert min(ids) >= 0
    return ids, reps


def exhaustive(field):
    N = field.N
    exp = next(o for a in range(1, N+1) if len(o := field.powers(a)) == N)
    stride = field.stride(2)
    packed = [field.pack(x, stride) for x in exp]
    # One block on j and one on z. Each row is the actual integer unary table
    # in j order. All tested word widths fit the block rule in PROOF.md.
    rows = [[packed[(v*j) % N] for j in range(N)] for v in range(N)]
    ids, reps = diagonal_orbits(N)
    dot = [sum(map(mul, rows[H], rows[U])) for H, U in reps]
    intervals = [(0, 0), (0, 1), (0, N//2), (N//3, (2*N+2)//3),
                 (max(0, N-2), N), (0, N)]
    results = []
    @lru_cache(maxsize=8192)
    def decode(raw):
        return field.decode(raw, stride, 2)
    for H, A in reps:
        prefix = [0]
        row = H*N
        for i in range(N):
            # Native product A*i only labels the precomputed row. z=i*j
            # gives (g^-A)^z = (g^(-A*i))^j before packing that block.
            prefix.append(prefix[-1] + dot[ids[row + (-A*i) % N]])
        def count(left, right):
            return decode(prefix[right] - prefix[left])
        x = least(count, N)
        results.append((x, tuple(count(l, r) for l, r in intervals)))
    inverse_exp = {v: i for i, v in enumerate(exp)}
    members = wraps = vanishing = 0
    for a in range(1, N+1):
        # Independent oracle: polynomial products in the input basis.
        orbit = field.powers(a)
        hits = [[] for _ in range(N+1)]
        for i in range(N):
            hits[orbit[i % len(orbit)]].append(i)
        A = inverse_exp[a]
        inverse_query = ids[(-A % N)*N + A]
        period = results[inverse_query][0] + 1
        assert period == len(orbit)
        for h in range(1, N+1):
            idx = ids[inverse_exp[h]*N + inverse_exp[a]]
            x, residues = results[idx]
            matches = hits[h]
            assert x == (matches[0] if matches else -1)
            members += bool(matches)
            for (l, r), residue in zip(intervals, residues):
                c = bisect_left(matches, r) - bisect_left(matches, l)
                assert residue == c % field.p
                assert prefix_size(r, x, period) - prefix_size(l, x, period) == c
                wraps += c >= field.p
                vanishing += c > 0 and residue == 0
    return N*N, len(reps), members, wraps, vanishing


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--p", type=int, nargs="+", default=[2, 3, 5, 7])
    args = parser.parse_args()
    print("p n modulus(low first) pairs orbit_reps members wrapped_intervals positive_zero_intervals", flush=True)
    for p, n in product(args.p, range(1, 5)):
        field = Field(p, n)
        print(p, n, field.f, *exhaustive(field), flush=True)
