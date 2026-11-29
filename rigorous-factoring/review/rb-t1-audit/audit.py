"""Exact certificate for the parameter substitution. Uses only the standard library."""

import csv
from fractions import Fraction as F
from itertools import accumulate, pairwise
from math import ceil, floor, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
k = F(371, 500)
b = F(939, 1000)
epsilon = delta = eta = F(1, 10000)
s, h = F(51, 100), F(247, 300)
r = F(153, 1290)
x1 = F(61, 1000)
x2, x3 = r * x1, r**2 * x1
v_low, v_high = F(18, 100), F(259, 1000)
v1, v2 = F(501, 1000) * x1, s * x2
R = 1 / (3 * k * b)
target = b + epsilon + delta + k * v2 / (3 * x3) + (1 + v2) * R
assert target == F(79700976721, 32099715000) < F(2483, 1000)


def write_rows(name, header, rows):
    with (ROOT / name).open("w", newline="") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def root_bounds(value):
    scale = 10**18
    n = isqrt(value.numerator * scale**2 // value.denominator)
    lower = F(n, scale)
    upper = lower if lower**2 == value else F(n + 1, scale)
    assert lower**2 <= value <= upper**2
    return lower, upper


def public_and_backend():
    rows = []
    point_gaps = []
    joint_gaps = []
    regions = [
        ("top-low", v_low, x1, 1),
        ("top-high", v_high, x1, 1),
        ("internal-1", v1, x2, 1 + v1),
        ("internal-2-on", v2, x3, 1 + v2),
    ]
    for name, width, child, rational_scale in regions:
        algebraic = k * width / (3 * child)
        joint = algebraic + R * rational_scale
        point_gaps.append(F(36, 25) * k - algebraic)
        joint_gaps.append(F(25, 12) * k - joint)
        raw = b + epsilon + delta + joint
        rows.append((name + " raw", str(raw), raw, raw))
        base = b + epsilon + delta + algebraic
        radicand = 2 * child / (3 * k)
        assert (target - base) > 0
        assert (target - base) ** 2 > (2 + eta) ** 2 * radicand
        # Public recognition also fits if one keeps H.3's original trial slack.
        assert (target - base) ** 2 > F(201, 100) ** 2 * radicand
        lo, hi = root_bounds(radicand)
        rows.append(
            (
                name + " recognition",
                f"{base}+{2 + eta}*sqrt({radicand})",
                base + (2 + eta) * lo,
                base + (2 + eta) * hi,
            )
        )
    # H.22 gives S* from (2d)!, H.27 charges its cube on retained occurrences.
    probe = 2 * k / 3
    for name, value in (
        ("setup", b),
        ("probes", 4 * probe),
        ("retained eval", b + 3 * probe),
        ("assembly", 2 * b),
        ("binary dependence", 5 * b / 2),
    ):
        rows.append((name, str(value), value, value))
    # Integer power comparisons certify the transcendental row.
    power = 100000
    bit = (3**power).bit_length()
    rows.append(
        (
            "products and integral root",
            f"{b}*(1+log2(3))",
            b * (1 + F(bit - 1, power)),
            b * (1 + F(bit, power)),
        )
    )
    assert all(hi < target for name, _, _, hi in rows if name != "internal-2-on raw")
    assert min(point_gaps) > 0 and min(joint_gaps) > 0
    write_rows("public.tsv", ["operation", "exact", "lower", "upper"], rows)
    print("G.3 margins (Lambda)", min(point_gaps), min(joint_gaps))
    return rows


def private_grid():
    # Solve equal zero-slack rows using the unit first moment of their tail.
    # This reconstructs the masses from the grid instead of assuming a tail total.
    w = [F(850 + i, 2000) for i in range(512)]
    z = [3 * k * u**2 / 2 for u in w]
    dz = [z[0], *(right - left for left, right in pairwise(z))]
    intercept = (k / 3 + sum(2 * u * step for u, step in zip(w, dz))) / z[-1]
    tail = [3 * (intercept - 2 * u) / k for u in w] + [F(0)]
    mass = [left - right for left, right in pairwise(tail)]
    assert all(m > 0 for m in mass) and sum(m * p for m, p in zip(mass, z)) == 1
    assert all(mass[i] == 6 * (w[i + 1] - w[i]) / k for i in range(511))
    assert mass[-1] == (1 - sum(p * m for p, m in zip(z[:-1], mass[:-1]))) / z[-1]
    tails_again = list(reversed(list(accumulate(reversed(mass)))))
    rows = []
    low_count = 0
    f = F(65535, 65536)
    U = F(516, 1000)
    separation = []
    own = []
    lower = []
    max_private = (F(0), 0)
    for i, (u, p, m, A) in enumerate(zip(w, z, mass, tails_again)):
        width = v_low if p <= F(35, 100) else v_high
        low_count += width == v_low
        floor = f * p
        previous = z[i - 1] if i else 0
        separation.append(floor - max(previous, width, x1))
        own.append(2 * width - p)
        lower.append(1 + width - p)
        assert max(previous, width, x1) < floor < p < min(2 * width, U)
        assert u**2 == 2 * p / (3 * k) and A == tail[i]
        arrival = b + epsilon + k * A / 3
        total = arrival + (2 + eta) * u
        max_private = max(max_private, (total, i + 1))
        assert total < target
        rows.append(
            (
                i + 1,
                width,
                floor,
                p,
                m,
                A,
                arrival,
                (2 + eta) * u,
                total,
                target - total,
            )
        )
    write_rows(
        "private.tsv",
        [
            "stage",
            "width",
            "fz",
            "z",
            "mass",
            "tail",
            "arrival",
            "recognition",
            "total",
            "headroom_to_winner",
        ],
        rows,
    )
    assert low_count == 272
    print("private maximum (value, stage)", *max_private)
    print("low / high stage counts", low_count, len(w) - low_count)
    print(
        "min lower-band separation, own upper gap, divided scale",
        min(separation),
        min(own),
        min(lower),
    )
    return max_private[0]


def margins():
    slope = F(43, 10)
    assert slope * r == s and slope * F(247, 1290) == h
    assert slope * F(1125, 1290) == F(15, 4)
    assert s + h == F(4, 3)
    first_ratio_gap = min(
        slope - width / child for width, child in ((v_low, x1), (v_high, x1), (v1, x2))
    )
    assert v2 / x3 == slope
    basebits = b / k
    height = (1 + 2 * v_high) / k**3
    endpoint = height + (s + h) * basebits
    axes = (
        ("internal", 1),
        ("low", 1 + v_low - F(35, 100)),
        ("high", 1 + v_high - F(516, 1000)),
    )
    quantities = {
        "base minus fixed point, per t": basebits - (247 * basebits + 1125) / 1137,
        "suffix child separation, per t (unclamped)": (s + h - F(400, 1290)) * basebits
        - F(1125, 1290),
        "G.57, per L": F(15, 4) - height,
        "raw guard, per n": F(1, 2) - v_high,
        "three roots, per log M": 2 * v_high - 3 * x1,
        "internal-1 own, per log M": 2 * v1 - x1,
        "internal-1 child, per log M": v1 - x2,
        "internal-1 incoming, per log M": 2 * v1 - x2,
        "global width over first internal": v_high - v1,
        "global width over suffix": v_high - v2,
        "smallest fixed 4.3 minus algebraic ratio": first_ratio_gap,
        "G.15 bottom net of rational density, per Lambda": 5 * b / 3 - (1 + v2) * R,
        "bottom mean above 1/50 using old floor, per Lambda_d": 5 * basebits / 3
        - F(25, 12)
        - F(1, 50),
        "G.38, per L": (15 * endpoint - 33 / k**3) / 32,
        "G.32, per L": endpoint - 1 / k**3,
        "G.38, per dE": 15 * s / 32,
        "G.32, per dE": s,
        "low own, per log M": 2 * v_low - F(35, 100),
        "high own, per log M": 2 * v_high - F(516, 1000),
        "least top incoming, per log M": 2 * v_low - x1,
        "target headroom": F(2483, 1000) - target,
    }
    for name, power in axes:
        quantities["G.12/17 decay power of M, " + name] = (15 * power - 33 * x1) / 32
    for name, value in quantities.items():
        assert value > 0, name
        print(name, value)


def finite_cutoff_checks():
    # n denotes the bit length. These integer checks need no n-bit input allocation.
    for exponent in (96, 192, 384):
        n = 2**exponent + 1
        mb = n.bit_length()
        lo, hi = 0, 1
        while hi**3 * mb < k**3 * n:
            hi *= 2
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if mid**3 * mb >= k**3 * n:
                hi = mid
            else:
                lo = mid
        d = max(3, hi if hi % 2 else hi + 1)
        assert (d - 2) ** 3 * mb < k**3 * n <= d**3 * mb
        t = d * mb
        e_base = ceil(b * t / k)
        parent = floor(x1 * n / d)
        level = 1
        while parent > e_base:
            child = max(e_base, (153 * parent + 247 * e_base + 1125 * t + 1289) // 1290)
            width = (
                ceil(s * parent + h * e_base)
                if level > 1
                else ceil(F(501, 1000) * parent)
            )
            assert child < parent and width - child >= 6 and 2 * width > parent
            if level > 1:
                assert 3 * (2 * width - parent) >= 5 * e_base
                assert 43 * child >= 10 * (s * parent + h * e_base + F(15, 4) * t)
            parent = child
            level += 1
        assert parent == e_base and level < n + 10
        # First band's separate private guard, evaluated even when the cutoff tests pass.
        z = 3 * k * F(425, 1000) ** 2 / 2
        units = F(6, 2000) / k
        e = floor(z * n / d)
        share = floor(z * units * (((n - 1) // 2) - 2))
        count = (share + e - 1) // e
        digits = count.bit_length()
        quota = count + (count + digits - 1) // digits
        J = 2 * (quota * e - share + quota) // quota
        print(
            f"finite n=2^{exponent}+1: clamp j={level}; first-band tuple fits: {J + 1 <= e // 65536}"
        )


if __name__ == "__main__":
    private = private_grid()
    public = public_and_backend()
    margins()
    finite_cutoff_checks()
    print("fixed-slack winner", target)
    for name, _, lo, hi in public + [("private maximum", "", private, private)]:
        # Display only. Round outwards on a 10^-12 grid.
        places = 10**12
        left = floor(lo * places)
        right = ceil(hi * places)
        print(
            f"{name:32} [{left // places}.{left % places:012}, "
            f"{right // places}.{right % places:012}]"
        )
