"""Certificate for the limiting coefficients of design B. Standard library only."""

from fractions import Fraction as F
from itertools import pairwise
from math import isqrt

K, B, R = F(3, 4), F(19, 20), F(51, 430)
U, OLD = F(5, 9), F(17, 60)
DELTA = ETA = EPS = F(1, 10000)
MESH = 10**18
X1, X2, X3 = (U * R**i for i in (1, 2, 3))
LOW, HIGH, V1, V2 = F(".18"), F(".279"), F(".501") * X1, OLD * R**2


def sqrt_bounds(x):
    """Absolute outward rational bounds by integer square root."""
    a = isqrt(x.numerator * MESH**2 // x.denominator)
    lo, hi = F(a, MESH), F(a + 1, MESH)
    assert lo**2 <= x < hi**2
    return lo, hi


def log_bounds(a):
    """Enclose log(a) using its positive atanh series and geometric tail."""
    t = F(a - 1, a + 1)
    n = 60
    s = sum(2 * t ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    return s, s + 2 * t ** (2 * n + 1) / ((2 * n + 1) * (1 - t**2))


def show(q, digits=12):
    # Round an exact rational to nearest, half up.
    scaled = q * 10**digits + F(1, 2)
    a = scaled.numerator // scaled.denominator
    return f"{a // 10**digits}.{a % 10**digits:0{digits}d}"


def render(bounds):
    lo, hi = bounds
    assert show(lo) == show(hi)
    return show(lo)


def run():
    w = [F(".6325") + j * (F("1.05408") - F(".6325")) / 511 for j in range(512)]
    z = [t**2 / 2 for t in w]
    # Solve the adjacent row equalities by differences, then the normalization.
    mass = [F(16, 3) * (y - x) for x, y in pairwise(w)]
    mass.append((1 - sum(a * x for a, x in zip(mass, z))) / z[-1])
    assert min(mass) > 0 and sum(a * x for a, x in zip(mass, z)) == 1
    last = tail = 0
    private0, private = [], []
    for upper in z:
        lower = F(65535, 65536) * upper
        v = LOW if upper <= F(".35") else HIGH
        assert max(last, v, X1) < lower < upper < min(U, 2 * v)
        if v == HIGH:
            assert lower > F(".35")
        assert 33 * X1 - 15 * (1 + v - upper) < -8
        last = upper
    for a, t in reversed(list(zip(mass, w))):
        tail += a
        private0.append(B + tail / 4 + 4 * t / 3)
        private.append(B + EPS + tail / 4 + (2 + ETA) * 2 * t / 3)
    assert len(set(private0)) == 1
    print("private (512 checked)", show(max(private0)), show(max(private)))
    print(
        "bands low / high", sum(x <= F(".35") for x in z), sum(x > F(".35") for x in z)
    )
    print("private zero-slack exact", private0[0])
    shape_bound = B + EPS + tail / 4
    print(
        "attempt count allowance, tree count allowance",
        show(shape_bound),
        show(B + EPS),
    )
    assert shape_bound < private[-1]
    other_rows = [max(private), shape_bound, B + EPS]
    suffix = B + EPS + DELTA + F(43, 40) + (1 + V2) / (3 * K * B)
    for name, v, child, s in (
        ("low top", LOW, X1, 1),
        ("high top", HIGH, X1, 1),
        ("level one", V1, X2, 1 + V1),
        ("suffix", V2, X3, 1 + V2),
    ):
        a = K * v / (3 * child)
        if name == "suffix":
            assert a == F(43, 40)
        raw0 = B + a + s / (3 * K * B)
        raw = raw0 + DELTA + EPS
        alg0 = tuple(B + a + 2 * h for h in sqrt_bounds(2 * child / (3 * K)))
        alg = tuple(
            B + a + DELTA + EPS + (2 + ETA) * h
            for h in sqrt_bounds(2 * child / (3 * K))
        )
        print(
            name,
            "a =",
            a,
            "raw/alg zero",
            show(raw0),
            render(alg0),
            "raw/alg fixed",
            show(raw),
            render(alg),
        )
        other_rows.append(alg[1])
        if name != "suffix":
            other_rows.append(raw)
        else:
            assert raw == suffix
    for name, x in (
        ("setup", B),
        ("probe construction", 8 * K / 3),
        ("retained probes", B + 2 * K),
        ("assembly", 2 * B),
        ("binary dependence", 5 * B / 2),
    ):
        print(name, show(x))
        other_rows.append(x)
    l2, h2 = log_bounds(2)
    l3, h3 = log_bounds(3)
    root = (B * (1 + l3 / h2), B * (1 + h3 / l2))
    print("products / integral root", render(root))
    other_rows.append(root[1])
    assert max(other_rows) < suffix < F("2.495")
    assert F("2.4949008972765") < suffix < F("2.4949008972775")
    print("maximum", suffix, show(suffix), "headroom", F("2.495") - suffix)
    print("top cofactor floor, G.17, own and incoming mean powers")
    for v, upper in [(LOW, F(".35")), (HIGH, U)]:
        print(
            v,
            1 + v - upper,
            (33 * X1 - 15 * (1 + v - upper)) / 32,
            2 * v - upper,
            2 * v - X1,
        )
        assert 2 * v > upper and v > X1 and upper < 1
    print("level one own margin, G.12", 2 * V1 - X1, (33 * X1 - 15 * (1 + V1)) / 32)
    assert 2 * V1 - X1 == F(17, 129000) and V1 > X2
    assert (33 * X1 - 15 * (1 + V1)) / 32 < -F(1, 4)
    assert 2 * OLD > 3 * X1 and OLD < F(1, 2)
    assert F(15, 4) - (1 + 2 * OLD) / K**3 == F(59, 1620)
    assert F(5, 3) * B - K * (F(25, 12) + F(1, 50)) > 0
    assert F(237, 320) - F(400, 640) * F(19, 15) == -F(49, 960) < -F(1, 25)


if __name__ == "__main__":
    run()
