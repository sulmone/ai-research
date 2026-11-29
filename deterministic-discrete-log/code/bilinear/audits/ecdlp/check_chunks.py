"""Exact finite check of chunk interpolation before extension-field reduction."""
from itertools import product
from math import prod

P = 5
K = 6
R = 3
H = min(K, 1 + (P - 1) // R)
D = R * (H - 1)


def coefficients_product(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] = (out[i + j] + a * b) % P
    return out


def evaluate(coeffs, u):
    return sum(c * u**i for i, c in enumerate(coeffs)) % P


def interpolate(values):
    out = [0] * len(values)
    for u, value in enumerate(values):
        basis = [1]
        denominator = 1
        for v in range(len(values)):
            if v != u:
                basis = coefficients_product(basis, [-v, 1])
                denominator *= u - v
        scale = value * pow(denominator, -1, P)
        for i, c in enumerate(basis):
            out[i] = (out[i] + scale * c) % P
    return out


def chunk_product(factors):
    out = [0] * (R * (K - 1) + 1)
    for offsets in product(range(0, K, H), repeat=R):
        pieces = [f[o:o + H] for f, o in zip(factors, offsets)]
        values = [prod(evaluate(piece, u) for piece in pieces) % P
                  for u in range(D + 1)]
        for i, c in enumerate(interpolate(values)):
            out[sum(offsets) + i] = (out[sum(offsets) + i] + c) % P
    return out


def main():
    fixtures = [[0]*K, [1] + [0]*(K-1), [0]*(K-1) + [1], [4]*K,
                [0, 2, 3, 0, 4, 1], [2, 1, 4, 3, 0, 2]]
    for factors in product(fixtures, repeat=R):
        reference = [1]
        for f in factors:
            reference = coefficients_product(reference, f)
        assert chunk_product(factors) == reference
    print(f"{len(fixtures)**R} exact polynomial products; p={P}, k={K}, "
          f"r={R}, chunk width={H}, interpolation nodes={D + 1}")


if __name__ == "__main__":
    main()
