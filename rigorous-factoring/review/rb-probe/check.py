"""Independent arithmetic and finite Walsh checks for rb-probe."""

from fractions import Fraction as F
from itertools import product
from math import log2, sqrt


def walsh(values):
    return [
        sum((-1) ** ((s & i).bit_count()) * v for i, v in enumerate(values))
        for s in range(len(values))
    ]


def ledger():
    size = F(19, 20)
    for label, log_s in [("source", F(1, 2)), ("short probes", F(0))]:
        print(f"{label}: setup={4*log_s}, retained={size+3*log_s}")
    elimination = size * F(9, 4)
    assert elimination == F(171, 80)
    strassen = float(size) * log2(7)
    products = float(size) * (1 + log2(3))
    coordinate = 7 / 5 + 2 * sqrt(40 / 81)
    fixed = 7 / 5 + (201 / 100) * sqrt(40 / 81)
    source = 62 / 25 + sqrt(76313 / 322500)
    assert float(elimination) < products < strassen < coordinate < fixed < F(57, 20)
    assert F(237, 80) < source < F(297, 100)
    for key, value in [
        ("9/4 elimination", elimination), ("Strassen", strassen),
        ("products and root recovery", products), ("coordinate limit", coordinate),
        ("fixed coordinate", fixed), ("source maximum", source),
    ]:
        print(f"{key}: {float(value):.12f}")


def small_histograms():
    # All binary histograms, both operands and all shifts, at w=1,2.
    checked = 0
    for w in (1, 2):
        length = 2**w
        inputs = list(product(range(2), repeat=length))
        spectra = {f: walsh(f) for f in inputs}
        for f, g in product(inputs, repeat=2):
            corr = [sum(f[i] * g[i ^ a] for i in range(length)) for a in range(length)]
            for p in (1, 2, 3):
                modulus = 2 ** (p + w)
                products = [(x % modulus) * (y % modulus) for x, y in zip(spectra[f], spectra[g])]
                for a, value in enumerate(walsh(products)):
                    assert value % modulus == (length * corr[a]) % modulus
                    assert (value % modulus) // length == corr[a] % (2**p)
                    checked += 1
    print(f"lifted Walsh recovery: {checked} comparisons")


def precision_collision():
    checked = 0
    for p, w in product(range(1, 7), repeat=2):
        length = 2**w
        for j in range(w):
            modulus = 2 ** (p + j)
            value = 2 ** max(0, p + j - w)
            spectrum = walsh([value] * length)
            assert all(x % modulus == 0 for x in spectrum)
            # Dot with a point mass gives this value for any translate.
            assert 0 < value < 2**p
            checked += 1
    print(f"indistinguishable transform pairs: {checked} precisions")


if __name__ == "__main__":
    ledger()
    small_histograms()
    precision_collision()
