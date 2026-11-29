"""Exact small-matrix check, including the success probability over all observers."""

from collections import Counter
from fractions import Fraction
from itertools import product


def apply(rows, vector):
    return sum(((row & vector).bit_count() % 2) << i for i, row in enumerate(rows))


def poldiv(a, b):
    assert b
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length() - b.bit_length()
        q ^= 1 << j
        a ^= b << j
    return q, a


def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result


def lcm(a, b):
    x, y = a, b
    while y:
        x, y = y, poldiv(x, y)[1]
    return mul(poldiv(a, x)[0], b)


def least(samples, h):
    # Enumerate monic polynomials in increasing degree, including 1.
    for p in range(1, 2 << h):
        for start in range(h):
            value = 0
            for j in range(p.bit_length()):
                if (p >> j) & 1:
                    value ^= samples[start + j]
            if value:
                break
        else:
            return p
    raise AssertionError("no recurrence")


def euclid(samples, h):
    S = 0
    for bit in samples:
        S = (S << 1) | bit
    a, b = 1 << (2 * h), S
    prev, cur = 0, 1
    while b.bit_length() > h:
        q, rem = poldiv(a, b)
        a, b = b, rem
        prev, cur = cur, prev ^ mul(q, cur)
    return cur


def check(rows):
    h = len(rows)
    n = 1 << h
    k = (8 * h).bit_length()
    successes = 0
    for v in range(n):
        seq = [v]
        for _ in range(2 * h - 1):
            seq.append(apply(rows, seq[-1]))
        mv = least(seq, h)
        obs = Counter()
        for w in range(n):
            scalar = [(u & w).bit_count() % 2 for u in seq]
            found = euclid(scalar, h)
            assert found == least(scalar, h) and poldiv(mv, found)[1] == 0
            obs[found] += 1
        # Count every k-observer tuple by its resulting least common multiple.
        dist = {1: 1}
        for _ in range(k):
            new = Counter()
            for x, count in dist.items():
                for y, mult in obs.items():
                    new[lcm(x, y)] += count * mult
            dist = new
        assert 8 * dist[mv] >= 7 * n**k
        for p, count in dist.items():
            if p & 1:
                continue
            z = 0
            for i in range((p >> 1).bit_length()):
                if (p >> (i + 1)) & 1:
                    z ^= seq[i]
            if z and apply(rows, z) == 0:
                successes += count
            elif p == mv:
                raise AssertionError(
                    "true vector annihilator did not give a kernel vector"
                )
    rate = Fraction(successes, n ** (k + 1))
    assert rate >= Fraction(7, 16)
    return rate


if __name__ == "__main__":
    rates = []
    for rows in product(range(8), repeat=3):
        if any(apply(rows, v) == 0 for v in range(1, 8)):
            rates.append(check(rows))
    print(
        "All singular 3-by-3 matrices:",
        len(rates),
        "least exact chance of a verified dependency:",
        min(rates),
    )
    # Long nilpotent block; nilpotent block plus repeated unit eigenvalue.
    for rows in [(2, 4, 8, 0), (2, 0, 12, 8)]:
        print("order-four rows", rows, "verified dependency probability", check(rows))
