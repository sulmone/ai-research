"""Independent rational audit of the charged bounds in rounds 03 and 04."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt


def rational_list(s):
    return tuple(F(x) for x in s.split())


@dataclass(frozen=True)
class Design:
    k: F
    b: F
    g: F
    r: F
    x: F
    first: F
    last: F
    high: F
    slack: F
    bands: tuple
    power: F
    sign_power: int


def design(s, bands, power, sign_power):
    return Design(
        *rational_list(s), tuple(rational_list(p) for p in bands), F(power), sign_power
    )


round3 = design(
    ".875 .865 1.36 .17 .064 .228 .571 .215 .0001", [".127 .065", ".223 .115"], 4, 2
)
round4 = design(
    "1.119 .7905 1.458 .22 .09487 .23784 .55435 .25792 .00001",
    [".189 .09491", ".335 .17"],
    "52/17",
    2,
)
legacy = design(".81096 .81096 1.5375 .17 .064 .405 .557 .19 .0001", [], 4, 3)
s = F(".51")
band_fraction = F(65535, 65536)
price = F("2.01")


def upper_root(x, degree):
    """Round a nonnegative radical upwards on a fixed rational mesh."""
    unit = 2**44
    n = x.numerator * unit**degree // x.denominator
    if degree == 2:
        root = isqrt(n)
    else:
        lo, hi = 0, 1 << ((n.bit_length() + degree - 1) // degree)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid**degree > n:
                hi = mid
            else:
                lo = mid
        root = lo
    up = F(root + 1, unit)
    assert (up - F(1, unit)) ** degree <= x < up**degree
    return up


def audit(d, hi=None):
    # Bounding rectangle for the legacy limit; otherwise an exact singleton.
    k, b, g, x, r, H, slack = d.k, d.b, d.g, d.x, d.r, d.high, d.slack
    k1, b1 = (k, b) if hi is None else (hi, hi)
    w = [d.first + (d.last - d.first) * i / 511 for i in range(512)]
    z = [3 * v * v / 2 for v in w]  # z_h/k
    # Integrate the equalized zero-slack tails in z_h/k to normalize the mass.
    increments = [right - left for left, right in zip([0] + z[:-1], z)]
    intercept = (F(1, 3) + sum(2 * v * dz for v, dz in zip(w, increments))) / z[-1]
    tails = [3 * (intercept - 2 * v) for v in w]
    masses = [a - bb for a, bb in zip(tails, tails[1:] + [0])]
    assert min(masses) > 0 and sum(a * t for a, t in zip(masses, z)) == 1
    chosen = Counter()
    margins = {}

    def margin(name, value):
        margins[name] = min(margins.get(name, value), value)

    prev = 0
    private = []
    for v, t, tail in zip(w, z, tails):

        def width(zz):
            return next((h for end, h in d.bands if zz <= end), H)

        h = width(k1 * t)
        assert h == width(k * t)
        chosen[h] += 1
        margin("band order", band_fraction * k * t - max(prev, x, h))
        margin("top width over child", h - x)
        margin("top own area", 2 * h - k1 * t)
        margin("top incoming area", 2 * h - x)
        margin("upper parent below M", 1 - k1 * t)
        margin("G.17 beyond 1/4", (15 * (1 + h - k1 * t) - 33 * x - 8) / 32)
        prev = k1 * t
        private.append(b1 + slack + tail / 3 + (2 + slack) * v)
    assert max(private) == private[-1]
    rat = 1 / (3 * k * b)
    hb_min = g + (1 + 2 * H) / (b1 * k1 * k1)
    hb_max = g + (1 + 2 * H) / (b * k * k)
    near_a, far_a = k1 * hb_max / 3, k1 * s / (3 * r)
    J = near_a + rat
    far_j = far_a + rat * (1 + s * x)
    Jmin = k * hb_min / 3 + 1 / (3 * k1 * b1)
    geom = (2 * g - 1) * b
    margin("near dominates far and top", Jmin - max(far_j, k1 * H / (3 * x) + rat))
    margin("algebraic ratio ordering", hb_min - s / r)
    margin("internal G.12 beyond 1/4", (15 - 33 * x - 8) / 32)
    margin("G.10 absolute mean", geom - J - slack - k1 / 50)
    margin("G.15 relative variance", geom - rat * (1 + s * x))
    margin("point floor", 36 * k / 25 - slack - max(near_a, far_a, k1 * H / (3 * x)))
    margin("joint floor", 25 * k / 12 - slack - J)
    margin("height", F(15, 4) - (1 + 2 * H) / k**3)
    margin("raw guard", F(1, 2) - H)
    margin("Gaussian conditioning", 2 * H - 3 * x)
    margin("internal width below maximum", H - s * x)
    margin("G.32 at base", 2 * H / k1**3 + g * b / k1)
    if hi is None:
        margin("G.38 at base", (15 * (1 + 2 * H + g * b * k * k) - 33) / (32 * k**3))
    else:
        assert 15 * (1 + 2 * H + g * F(8, 15)) == 33
    assert g > 1 and 2 * s > 1 and 0 < r < s < 1 and min(margins.values()) > 0
    rows = {
        "shape draws": b1 + slack + tails[0] / 3,
        "admitted trees": b1 + slack,
        "private screen 512": max(private),
        "internal raw near": b1 + 2 * slack + J,
        "internal raw far": b1 + 2 * slack + far_j,
        "internal tests near": b1
        + 2 * slack
        + near_a
        + price * upper_root(2 * r * x / (3 * k), 2),
        "internal tests far": b1
        + 2 * slack
        + far_a
        + price * upper_root(2 * r * x / (3 * k), 2),
        "setup": b1,
        "probe construction": d.power * 2 * k1 / 3,
        "retained signs": b1 + d.sign_power * 2 * k1 / 3,
        "assembly": 2 * b1,
        "dependence": 5 * b1 / 2,
        "products, root": F("2.585") * b1,
    }
    assert 3**200 < 2**317  # log2(3) < 1.585
    for h in chosen:
        a = k1 * h / (3 * x)
        rows[f"raw top {h}"] = b1 + 2 * slack + a + rat
        rows[f"tests top {h}"] = (
            b1 + 2 * slack + a + price * upper_root(2 * x / (3 * k), 2)
        )
    print("band counts", dict(chosen))
    for name, val in sorted(rows.items(), key=lambda p: -p[1]):
        print(f"  {name:28} {float(val):.12f}  {val}")
    for name, val in margins.items():
        print(f"  margin {name:28} {float(val):.12f}  {val}")
    if hi is not None:
        assert (
            max(
                cost
                for row, cost in rows.items()
                if row not in {"internal raw near", "retained signs"}
            )
            < 3 * k
        )
    return rows


def exclusion(c, fourth):
    """Enclose the coupled inequalities on closed rectangles; convex tangent bound."""
    stack = [(F(0), c, F(1, 4), F(2), 0)]
    leaves = Counter()
    max_depth = 0
    while stack:
        bl, br, kl, kr, depth = stack.pop()
        max_depth = max(depth, max_depth)
        assert depth < 50
        U = c - bl
        K = min(kr, 3 * U / 4, 3 * c / 8 if fourth else kr)
        if kl > K or 3 * U**3 < 8:
            leaves["initial"] += 1
            continue
        mid = (kl + K) / 2
        fmid = c * mid + mid**2 / 50 + 4 / mid
        deriv = c + mid / 25 - 4 / mid**2
        penalty = fmid + min(deriv * (kl - mid), deriv * (K - mid))
        peak = min(max(bl, c / 2), br)
        bound = 2 * peak * (c - peak) - penalty / 3
        if bound <= 0:
            leaves["terminal"] += 1
            continue
        t = min(U / 2, upper_root(bound, 2))
        for _ in range(16):
            surplus = F(9, 2) * U * t * t - 6 * t**3 - 1
            if surplus < 0:
                leaves["private"] += 1
                break
            ym = min(upper_root(surplus / 3, 3), 2 * U / (3 * price))
            t = min(t, upper_root(6 * ym * ym * (U - price * ym) / kl, 2))
        else:
            if br - bl > kr - kl:
                m = (br + bl) / 2
                bounds = [(bl, m, kl, kr), (m, br, kl, kr)]
            else:
                m = (kr + kl) / 2
                bounds = [(bl, br, kl, m), (bl, br, m, kr)]
            stack.extend((*v, depth + 1) for v in bounds)
    print("excluded budget", c, "leaves", dict(leaves), "max depth", max_depth)


def rounded_levels(d, bit_scale):
    """Trace the actual integer cutoff chain; N itself need not be materialized."""
    n = 2**bit_scale + 37  # bit length of N
    mb = n.bit_length()
    lo, hi = 0, 2 ** ((bit_scale + 4) // 3)
    while hi - lo > 1:
        m = (hi + lo) // 2
        if m**3 * mb < d.k**3 * n:
            lo = m
        else:
            hi = m
    degree = hi if hi % 2 else hi + 1
    assert (degree - 2) ** 3 * mb < d.k**3 * n <= degree**3 * mb
    t = degree * mb
    base = -(-d.b * t // d.k)
    e = d.x * n // degree
    levels = []
    while e > base:
        ex = e - base
        child = base + d.r * ex // 1
        width = -(-(d.g * base + s * ex) // 1)
        assert (
            child < e and width >= child + 6 and 2 * width - e >= (2 * d.g - 1) * base
        )
        levels.append(ex)
        e = child
    assert e == base and levels[-1] < 1 / d.r
    print(f"  n=2^{bit_scale}+37, active steps {len(levels)}, last excess {levels[-1]}")


def arithmetic_checks():
    # Factor odd test denominators for a direct product of local Euler symbols.
    jacobi_count = reduction_count = corrections = 0
    for p in range(3, 128, 2):
        remaining = p
        primes = []
        for divisor in range(3, p + 1, 2):
            while remaining % divisor == 0:
                remaining //= divisor
                primes.append(divisor)
        for a in range(-2 * p, 2 * p + 1):
            u, v, sign = a % p, p, 1
            while u:
                if u % 2 == 0:
                    sign *= -1 if v % 8 in (3, 5) else 1
                    u //= 2
                else:
                    if u < v:
                        sign *= -1 if u % 4 == v % 4 == 3 else 1
                        u, v = v, u
                    u -= v
            expected = 1
            for prime in primes:
                residue = pow(a, (prime - 1) // 2, prime)
                expected *= -1 if residue == prime - 1 else residue
            assert (sign if v == 1 else 0) == expected
            jacobi_count += 1
        scale = 1 << (2 * p.bit_length())
        reciprocal = scale // p
        for z in range(scale):
            tentative = z - p * ((z * reciprocal) // scale)
            assert 0 <= tentative < 2 * p
            assert tentative - p * (tentative >= p) == z % p
            reduction_count += 1
            corrections += tentative >= p
    print(
        "finite signed Jacobi, reciprocal, correction counts",
        jacobi_count,
        reduction_count,
        corrections,
    )


if __name__ == "__main__":
    for title, spec, winner, value in [
        ("r03", round3, "probe construction", F(7, 3)),
        ("r04", round4, "retained signs", F(913, 400)),
    ]:
        print(title)
        rows = audit(spec)
        ordered = sorted(rows, key=rows.get, reverse=True)
        assert ordered[:2] == [winner, "private screen 512"] and rows[winner] == value
        print("exact margin over runner-up", value - rows[ordered[1]])
        for bits in (192, 257, 380):
            rounded_levels(spec, bits)
    print("schoolbook limiting enclosure")
    assert legacy.k**3 < F(8, 15) < F(".81097") ** 3
    audit(legacy, F(".81097"))
    arithmetic_checks()
    q = 2**17
    assert (2 * q - 1) ** 17 < q**18
    u0, c0 = F("1.3867"), F(571, 250)
    assert c0 / 2 < u0 and u0**3 < F(8, 3) and c0 * u0 * (c0 - u0) < F(128, 45)
    exclusion(F(4659, 2000), True)
    exclusion(F(4563, 2000), False)
