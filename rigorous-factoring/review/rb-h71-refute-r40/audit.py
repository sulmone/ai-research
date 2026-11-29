"""Exact margin checks for the r40 audit. No simulation or manuscript code."""

from fractions import Fraction as F
from math import comb


def scan_margins(cutoff):
    base = F(".84432")
    extra_cutoff = F(".92797")
    degree = 4 / (3 * base * F("1.10138998"))
    slope = 2 - degree / (3 * base)

    def rational_price(r):
        return 1 / (3 * degree * r)

    width = (base + rational_price(cutoff) + rational_price(base)) / slope + F(".0001")

    def count(r):
        return slope * width - rational_price(r) - rational_price(base)

    small = F("1.08") - rational_price(cutoff)
    tail_free = count(extra_cutoff)
    square = count(cutoff) - extra_cutoff
    pair = 2 * count(cutoff) - extra_cutoff
    assert max(small, tail_free, square, pair) < F(".8426")
    assert F(".54") < width < F(".956") and cutoff < F("1.08")
    assert F(".495") * (1 + F(".54") * degree**2) - F("1.005") > F(".02")
    assert count(cutoff) < F(".84449") < base + F("0.0002")
    assert 2 * width + F(".00001") < F("1.910535")
    print("r, width, four (79) exponents, all-large exponent")
    print(*(f"{float(x):.9f}" for x in (cutoff, width, small, tail_free, square, pair, count(cutoff))))


def margins():
    v = 2**20
    base = F(".84432")
    price = F("1.10138998")
    assert F(2, v) < F(1, 4)
    assert F("1.00000424") - F("1.000001") == F(81, 25000000)
    assert (99 * 3 * v - 201) / F(200) == F(311426871, 200)
    assert base - 3 * price / 4 == F(3655503, 200000000)
    assert base - F(".8442") == F(3, 25000)
    assert F(".84449") - F(1, 5000) == base - F(3, 100000)
    assert F(49, 57) / 2 > F(1, 4) and F(7, 8)**8 < F(1, 2)
    bands = 2**18
    width = F(".655")
    eta = 2 / (3 * width**2) - F("1.41421358") * width * (bands - 1) * (2 * bands - 1) / (2 * bands**2)
    assert 32 * eta > 18 and 10**8 * F(".00000001") == 1
    assert 1 - F(".757") == F(".243")
    assert F(".32")**2 < F(1, 8) and 204 < 250 < 306
    old_price = F(6720023077418534761, 5827741286400000000)
    print(f"eta = {eta}, 32 eta = {float(32 * eta):.9f}")
    print(f"redesigned private collection charge = {float(old_price + F('.845')):.9f}")


def bonferroni_check():
    # Pointwise identity used before discarding the unit condition.
    for k in range(2, 18, 2):
        for a in range(40):
            value = sum((-1)**i * comb(a, i) for i in range(k + 1))
            assert value == (1 if a == 0 else comb(a - 1, k))
            assert int(a == 0) <= value <= int(a == 0) + comb(a, k)
    print("320 even-truncation identities checked")


if __name__ == "__main__":
    for r in (F(".935"), F(".940")):
        scan_margins(r)
    margins()
    bonferroni_check()
