"""Check (50), the margins for (73), and the four inherited cost terms."""
from fractions import Fraction as F

ba = F(".84432")
ka = 4 / (3 * ba * F("1.10138998"))
extra_cap = F(382107, 200000)
old_price = F(6720023077418534761, 5827741286400000000)


def count_terms(k, b, e, r, delta):
    rational_price = 1 / (3 * k * r)
    small = delta + F("1.08") - rational_price
    large = delta + 2 * e - rational_price - (1 / k + k * e) / (3 * b)
    saving = F(99, 200) * (1 + F(".54") * k * k) - F(201, 200)
    assert saving > F(".02") and 2 - k / (3 * b) > 0
    assert F(".54") < e and delta + 2 * e < 3
    assert large > small
    return small, large


def run():
    extra_small, extra = count_terms(F("1.4135"), F(".82767"), F(".955265"),
                                      F(".92797"), F(".10030"))
    assert F(".932") - extra > F(".004")
    print(f"Extra family: small={float(extra_small):.12f} large={extra} ({float(extra):.12f})")
    for name, r, s, delta in [
        ("r30", F(".92797"), F(".940"), F(".003")),
        ("A", F(".92797"), F(".940"), F(0)),
        ("B935", F(".935"), F(".940"), F(0)),
        ("B940", F(".940"), F(".945"), F(0)),
    ]:
        slope = 2 - ka / (3 * ba)
        e = F(".958") if name == "r30" else (
            (ba + 1 / (3 * ka * r) + 1 / (3 * ka * ba)) / slope + F(".0001")
        )
        small, large = count_terms(ka, ba, e, r, delta)
        if name != "r30":
            assert large == ba + slope / 10000
        assert F(".86") - large > F(".009")
        assert max(F(".86") + delta, F(".932")) < F(".933") < s
        scan = max(extra_cap, delta + 2 * e + F(".00001"))
        private = F(".757") + delta + old_price
        charges = (scan, private, 2 * s, F(129, 64) * s)
        if name.startswith("B"):
            assert max(charges) == extra_cap
        print(f"{name}: e={float(e):.12f} small={float(small):.12f} large={large} ({float(large):.12f})")
        print("  scan, private, solve, reconstruction:", *(f"{float(v):.12f}" for v in charges))
        print("  maximum:", max(charges))


if __name__ == "__main__":
    run()
