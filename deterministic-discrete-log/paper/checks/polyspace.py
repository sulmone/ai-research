"""Independent finite controls for prefix counts and guarded coefficient recovery."""
from collections import Counter
from itertools import product
from math import comb, prod


def word(values):
    return "".join(format(x, "02b") for x in values)


def fibre(size, n, pin):
    for xs in product((1, 2, 3), repeat=size):
        if prod(xs) == n and word(xs).startswith(pin):
            yield xs


def check_counts():
    sizes = (2, 2, 1, 1)
    p = 7
    expected = Counter()
    for xs in product((1, 2, 3), repeat=sum(sizes)):
        bits = word(xs)
        for end in range(len(bits) + 1):
            expected[bits[:end], prod(xs) % p] += 1

    def count(pin, i, pos, residue, multiplicity, totals):
        if i == len(sizes):
            totals[residue] += multiplicity
            return
        size = sizes[i]
        end = pos + 2 * size
        for n in range(1, 1 << (2 * size)):
            freq = sum(1 for _ in fibre(size, n, pin[pos:end]))
            if freq:
                count(pin, i + 1, end, residue * n % p, multiplicity * freq, totals)

    checked = 0
    for end in range(2 * sum(sizes) + 1):
        for bits in product("01", repeat=end):
            pin = "".join(bits)
            totals = [0] * p
            count(pin, 0, 0, 1, 1, totals)
            assert all(totals[r] == expected[pin, r] for r in range(p))
            checked += 1
    assert all(expected["", r] > 0 for r in range(1, p))
    print(f"Stage I: {checked} prefixes, {p * checked} residue counts; group sizes {sizes}")


def binomial(x, j):
    return comb(x, j) if x >= 0 else (-1)**j * comb(j - x - 1, j)


def check_digits():
    # Two slots on each side, one group per side. Use the source score and precision.
    p, g, h, beta, ell = 17, 3, 2, 8, 11
    precision = 2 + beta + (ell - 1) * (4 * (p - 1) + 1).bit_length()
    inner = 2 + beta + 2 * h
    modulus, mask = 1 << precision, (1 << h) - 1
    assert (inner, precision) == (14, 80)

    def score(x):
        return prod((x - 1 - i * (p - 1))**2 for i in range(-2, 3))

    newton = [sum((-1)**(j-i) * comb(j, i) * score(i) for i in range(j+1))
              for j in range(ell)]
    good = {1: 0, 2: 14, 3: 1}
    bad = {**good, 2: 5}
    assert all(pow(g, y, p) == x for x, y in good.items())
    observed = []
    for labels, pin in ((good, ""), (bad, ""), (bad, "0"), (bad, "11"), (bad, "000")):
        direct = 0
        expected = [0] * ell
        for a, b, c, d in product(labels, repeat=4):
            if (g*a*b-c*d) % p or not word((a, b, c, d)).startswith(pin):
                continue
            delta = labels[c] + labels[d] - labels[a] - labels[b]
            direct += score(delta)
            for j in range(ell):
                expected[j] += binomial(delta, j)

        # Materialize the tiny reference fibres to keep this finite test quick.
        # Each cell below is the scalar for one degree tuple and one digit tuple.
        coeffs = []
        for sign, pins in ((-1, pin[:4]), (1, pin[4:])):
            side = []
            for n in range(16):
                ys = [sign * sum(labels[x] for x in xs) for xs in fibre(2, n, pins)]
                side.append([sum(binomial(y, j) for y in ys) % modulus for j in range(ell)])
            coeffs.append(side)
        pairs = [(a, b) for a, b in product(range(16), repeat=2)
                 if (g*a-b) % p == 0 and coeffs[0][a][0] and coeffs[1][b][0]]
        recovered = [0] * ell
        for j in range(ell):
            for k in range(ell - j):
                for shift_a in range(0, precision, h):
                    for shift_b in range(0, precision - shift_a, h):
                        cell = sum(((coeffs[0][a][j] >> shift_a) & mask)
                                   * ((coeffs[1][b][k] >> shift_b) & mask) for a, b in pairs)
                        assert 0 <= cell < (1 << inner)
                        recovered[j+k] += (cell % (1 << inner)) << (shift_a + shift_b)
        assert [v % modulus for v in recovered] == [v % modulus for v in expected]
        assert sum(v*c for v, c in zip(recovered, newton)) % modulus == direct < modulus
        observed.append(direct)
    assert observed[0] == observed[-1] == 0 and observed[1] > (1 << inner)
    print(f"Stage II: {inner}-bit scalars to {precision}-bit jets; exact scores {observed}")


if __name__ == "__main__":
    check_counts()
    check_digits()
