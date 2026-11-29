"""Exact arithmetic for the fixed-parent lemma. All decimals are input strings."""

from fractions import Fraction as F


def main():
    k, b, v, h, xi = map(F, ("1.05", ".774", "2.58", "1.50", ".0001"))
    budget = F("1.998") - b - 2 * xi
    u = F(1)
    for _ in range(12):
        tier_k = 2 * (1 + 1 / u) / (3 * b * budget)
        tier_g = 3 * budget / (2 * tier_k)
        next_u = F((2 * tier_g - (budget + 3 * xi) / b) * 10**6 // 1, 10**6)
        assert u < next_u and tier_g < 2
        u = next_u
    assert u == F("1.604370")
    rational = 1 / (3 * k * b * u)
    assert rational < b and 1 / k**3 < F(15, 4)
    print("u =", u, " rational price =", rational)
    for name, g, y, charge in [
        ("entry", F("2.90"), h, v + h),
        ("cleanup", F("1.55"), F(1), h),
    ]:
        a = (k * g / 3 + 1 / (3 * k * b)) / y
        j = a + rational
        variance = (2 * g - charge) * b - rational
        margin = variance - a - 2 * xi
        period = (15 * (1 + g * b * k**2) - 33) / (32 * k**3)
        assert g < 2 * y and 8 * b * y > 2 * a
        assert a + xi < 36 * k / 25 and j + xi < 25 * k / 12
        assert period > 0 and margin > k / 50
        if name == "entry":
            assert F(".1253") < margin < F(".12535")
        else:
            assert F(".02985") < margin < F(".0299")
        print(name)
        for label, value in [
            ("algebraic price", a), ("joint price", j),
            ("rational variance surplus", variance), ("area less joint price and two slacks", margin),
            ("G.32 surplus", g * b / k), ("G.38 surplus", period),
        ]:
            print(f"  {label}: {value} = {float(value):.12f}")


if __name__ == "__main__":
    main()
