"""Check the combined coordinate-bit reduction in F_3[t]/(t^2+1)."""
from collections import Counter
from itertools import product

ONE = (1, 0)
ALPHA = (0, 1)
N = 8
B = 4


def multiply(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d) % 3, (a * d + b * c) % 3


def power(x, exponent):
    result = ONE
    for _ in range(exponent % N):
        result = multiply(result, x)
    return result


def blocks(base, word, bits):
    for offset in range(0, bits, 3):
        mask = ((1 << min(3, bits - offset)) - 1) << offset
        value = power(base, word & mask)
        yield [(s, t) for s, coeff in enumerate(value)
               for t in range(2) if (coeff >> t) & 1]


def solve(a, h):
    # The known factorization of 8 supplies the same input as Prop. 2.6.
    d = N
    while d % 2 == 0 and power(a, d // 2) == ONE:
        d //= 2
    if power(h, d) != ONE:
        return None

    inverse = power(a, N - 1)
    x = 0
    for bit in range(B):
        counts = Counter()
        for i in range(d):
            if (i >> bit) & 1:
                for j in range(N):
                    choices = [*blocks(h, j, B), *blocks(inverse, i * j, 2 * B)]
                    counts.update(product(*choices))
        total = [0, 0]
        for selection, count in counts.items():
            assert count <= d * N < 2 ** (2 * B)
            scalar = pow(2, sum(t for s, t in selection), 3)
            basis = power(ALPHA, sum(s for s, t in selection))
            for index in (0, 1):
                total[index] += count * scalar * basis[index]
        normalized = tuple(v * pow(N, -1, 3) % 3 for v in total)
        assert normalized in ((0, 0), ONE)
        x += normalized[0] << bit
    return x


def main():
    units = [u for u in product(range(3), repeat=2) if u != (0, 0)]
    members = 0
    for a in units:
        orbit = {}
        value = ONE
        while value not in orbit:
            orbit[value] = len(orbit)
            value = multiply(value, a)
        for h in units:
            assert solve(a, h) == orbit.get(h)
            members += h in orbit
    print(f"F9 coordinate-bit queries and membership agreed with all 64 orbit answers "
          f"({members} members, {64 - members} nonmembers).")


if __name__ == "__main__":
    main()
