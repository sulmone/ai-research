"""Independent arithmetic certificate for the T2 paper, using only its definitions."""

from csv import writer
from fractions import Fraction as Q
from itertools import pairwise
from math import ceil, floor, isqrt
from pathlib import Path

FOLDER = Path(__file__).resolve().parent
degree = Q(3699, 5000)
base = Q(9353, 10000)
slack = Q(1, 10000)
low, high = Q(18, 100), Q(259, 1000)
slope, intercept = Q(153, 300), Q(247, 300)
ratio = Q(153, 1290)
x1 = Q(61, 1000)
x2, x3 = ratio * x1, ratio**2 * x1
v1, v2 = Q(501, 1000) * x1, slope * x2
f = Q(65535, 65536)
stage_count = 512
price = 2 + slack


def report(name, value):
    print(f"{name}: {value}  ({float(value):.12f})")


def positive(name, value):
    assert value > 0, (name, value)
    report(name, value)


def tsv(name, columns, rows):
    with (FOLDER / name).open("w", newline="") as stream:
        table = writer(stream, delimiter="\t", lineterminator="\n")
        table.writerow(columns)
        table.writerows(rows)


def private():
    # Interior masses are constant. Sum the squared arithmetic progression
    # in closed form to solve its remaining mass from the product budget.
    first, last = Q(17, 40), Q(1363, 2000)
    count = stage_count - 1
    step = (last - first) / count
    alpha = 6 * step / degree
    squares = (
        count * first**2
        + first * step * count * (count - 1)
        + step**2 * count * (count - 1) * (2 * count - 1) / 6
    )
    last_mass = (1 - (3 * degree / 2) * alpha * squares) / (3 * degree / 2 * last**2)
    assert min(last_mass, alpha) > 0
    band_rows, band_gaps, charges = [], [], []
    last_end = norm = nlow = 0
    for i in range(stage_count):
        w = first + i * step
        z = 3 * degree * w**2 / 2
        v = low if z <= Q(35, 100) else high
        nlow += v == low
        lower = f * z
        band_gaps.extend(
            [lower - max(last_end, v, x1), z - lower, min(Q(516, 1000), 2 * v) - z]
        )
        if v == high:
            assert lower > Q(35, 100)
        assert (33 * x1 - 15 * (1 + v - z)) / 32 < -Q(1, 4)
        mass = alpha if i < count else last_mass
        norm += mass * z
        tail = (count - i) * alpha + last_mass
        arrival = base + slack + degree * tail / 3
        charge = arrival + price * w
        band_rows.append((i + 1, w, lower, z, v, mass, tail, arrival, charge))
        charges.append(charge)
        last_end = z
    assert norm == 1 and nlow == 273
    assert all(b - a == slack * step for a, b in pairwise(charges))
    positive("smallest band ordering gap (including band thickness)", min(band_gaps))
    print(f"assigned low/high: {nlow}/{stage_count - nlow}")
    report("interior mass", alpha)
    report("last mass", last_mass)
    report("private maximum, stage 512", charges[-1])
    tsv(
        "private.tsv",
        [
            "stage",
            "w",
            "lower",
            "upper",
            "width",
            "mass",
            "tail",
            "arrival",
            "screened",
        ],
        band_rows,
    )
    return band_rows[0][-2], charges[-1], alpha


def sqrt_interval(square):
    # Enclose the whole radical contribution on a dyadic grid.
    precision = 1 << 64
    lo = Q(isqrt(floor(square * precision**2)), precision)
    hi = lo + Q(1, precision)
    assert lo**2 <= square < hi**2
    return lo, hi


def analysis_and_cost(shape, largest_private):
    states = [
        ("low top", low, x1, 1),
        ("high top", high, x1, 1),
        ("internal 1", v1, x2, 1 + v1),
        ("internal 2+", v2, x3, 1 + v2),
    ]
    assert slope + intercept == Q(4, 3)
    cap = slope / ratio
    assert (cap, cap * Q(247, 1290), cap * Q(1125, 1290)) == (
        Q(43, 10),
        intercept,
        Q(15, 4),
    )
    assert max(low / x1, high / x1, v1 / x2) < cap == v2 / x3
    assert x2 < v1 < high and v2 < high and low > x1
    loss = {}
    rows = []
    quotas = []
    for name, v, y, numerator_exponent in states:
        algebraic = degree * v / (3 * y)
        rational = numerator_exponent / (3 * degree * base)
        joint = algebraic + rational
        loss[name] = joint
        point_quota = (algebraic + slack) / degree
        joint_quota = (joint + slack) / degree
        quotas.append(
            (
                name,
                algebraic,
                rational,
                joint,
                point_quota,
                joint_quota,
                Q(36, 25) * degree - algebraic - slack,
            )
        )
        assert point_quota < Q(36, 25)
        draw = base + slack + degree * joint_quota
        rows.append((name + " raw", str(draw), draw, draw))
        offset = base + slack + degree * point_quota
        for rate, label in [(price, "recognition"), (Q(201, 100), "H.3 recognition")]:
            square = rate**2 * 2 * y / (3 * degree)
            lo, hi = sqrt_interval(square)
            rows.append(
                (
                    name + " " + label,
                    f"{offset} + sqrt({square})",
                    offset + lo,
                    offset + hi,
                )
            )
    joint = max(loss.values())
    assert (
        joint
        == loss["internal 2+"]
        > max(value for key, value in loss.items() if key != "internal 2+")
    )
    tsv(
        "quotas.tsv",
        [
            "request",
            "algebraic",
            "rational",
            "joint",
            "point_per_t",
            "joint_per_t",
            "point_slack_left",
        ],
        quotas,
    )
    report("uniform leading loss", joint)
    report("uniform exponent per t", (joint + slack) / degree)
    positive("excess over old joint budget", joint - Q(25, 12) * degree)
    positive(
        "mean surplus in Lambda, with quota slack",
        5 * base / 3 - joint - slack - degree / 50,
    )
    positive(
        "rational count surplus in Lambda",
        5 * base / 3 - (1 + v2) / (3 * degree * base),
    )
    intercept_M = 1 / degree**3
    field_height = (1 + 2 * high) * intercept_M
    bottom_value = field_height + (slope + intercept) * base / degree
    positive(
        "separate-period intercept (L bits)",
        (15 * bottom_value - 33 * intercept_M) / 32,
    )
    positive("separate-period slope (dE bits)", 15 * slope / 32)
    positive("rare-pattern intercept (L bits)", bottom_value - intercept_M)
    positive("rare-pattern slope (dE bits)", slope)
    positive("height cap (L bits)", Q(15, 4) - field_height)
    positive("raw exponent (n bits)", Q(1, 2) - high)
    positive("Gaussian over triple roots (log M)", 2 * high - 3 * x1)
    fixed_point = (247 * base / degree + 1125) / 1137
    positive("clamp gap (t bits)", base / degree - fixed_point)
    positive(
        "active width minus affine child (t bits)",
        (slope + intercept - Q(400, 1290)) * base / degree - Q(1125, 1290),
    )
    positive("fixed level 1 area", 2 * v1 - x1)
    for name, v, ceiling in [("low", low, Q(35, 100)), ("high", high, Q(516, 1000))]:
        positive(name + " own area", 2 * v - ceiling)
        positive(name + " incoming area", 2 * v - x1)
        positive(
            name + " main-term decay beyond 1/4",
            (15 * (1 + v - ceiling) - 33 * x1) / 32 - Q(1, 4),
        )
    positive("internal main-term decay beyond 1/4", (15 - 33 * x1) / 32 - Q(1, 4))
    for name, value in [
        ("shape generation", shape),
        ("tree admissions", base + slack),
        ("setup", base),
        ("probe construction", 8 * degree / 3),
        ("retained probe evaluation", base + 2 * degree),
        ("matrix assembly", 2 * base),
        ("binary dependence", 5 * base / 2),
    ]:
        rows.append((name, str(value), value, value))
    exponent = 100000
    bits = (3**exponent).bit_length()
    rows.append(
        (
            "products and integral root",
            f"{base}*(1+log2(3))",
            base * (1 + Q(bits - 1, exponent)),
            base * (1 + Q(bits, exponent)),
        )
    )
    winner = next(lo for label, _, lo, _ in rows if label == "internal 2+ raw")
    assert all(hi < winner for label, _, _, hi in rows if label != "internal 2+ raw")
    assert largest_private < winner == Q(276637657422611, 111574509075000)
    tsv("public.tsv", ["operation", "expression", "lower", "upper"], rows)
    for name, _, _, hi in rows:
        report(name + " upper", hi)
    report("leader", winner)
    positive("headroom below 2.480", Q(248, 100) - winner)
    positive("improvement over T1", Q(79700976721, 32099715000) - winner)


def finite_schedule(exponent, first_mass):
    # n is a bit length. Work with exponent integers, never the huge input.
    n = 2**exponent + 37
    mb = n.bit_length()
    lo, hi = 0, n
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**3 * mb >= degree**3 * n:
            hi = mid
        else:
            lo = mid
    d = max(3, hi + int(hi % 2 == 0))
    assert (d - 2) ** 3 * mb < degree**3 * n <= d**3 * mb
    t = d * mb
    e_b = ceil(base * t / degree)
    e = first_cutoff = floor(x1 * n / d)
    log_m_lo, log_m_hi = (n - 1) // d, Q(n, d)
    vstar_lo, vstar_hi = ceil(high * log_m_lo), ceil(high * log_m_hi)
    height_cap = floor(Q(15, 4) * d * t)
    # Bound the slowly growing integer factor directly, including 2H+1 <= 3H.
    poly_height = (768 * (n + 2) ** 2 * (d + 2) * n**20).bit_length()
    assert poly_height + d + log_m_hi + 2 * vstar_hi <= height_cap
    assert height_cap + d * vstar_hi <= Q(n - 1, 2)
    suffix_loss = degree * v2 / (3 * x3) + (1 + v2) / (3 * degree * base)
    joint_bits = ceil((suffix_loss + slack) * t / degree)
    index = 1
    while e > e_b:
        child = max(e_b, ceil(Q(153 * e + 247 * e_b + 1125 * t, 1290)))
        assert e_b <= child < e
        v = ceil(Q(501, 1000) * e) if index == 1 else ceil(slope * e + intercept * e_b)
        assert v >= child + 6 and 2 * v >= e
        if index >= 2:
            assert 2 * v - e >= Q(5, 3) * e_b
            assert Q(43, 10) * child >= slope * e + intercept * e_b + Q(15, 4) * t
            assert 2 * v - e - joint_bits > Q(t, 50)
            value_lo = d * v + log_m_lo + 2 * vstar_lo
            period_hi = log_m_hi + 3 * v
            assert 15 * value_lo > 33 * period_hi
            assert value_lo > period_hi + 2 * v
        e = child
        index += 1
    prev = 0
    for stage in range(stage_count):
        w = Q(17, 40) + Q(513, 2000) * stage / (stage_count - 1)
        z = 3 * degree * w**2 / 2
        width = low if z <= Q(35, 100) else high
        end = floor(z * n / d)
        start = ceil(f * end)
        assert max(prev, ceil(width * log_m_hi), first_cutoff) < start < end
        assert end < 2 * ceil(width * log_m_lo)
        prev = end
    z = 3 * degree * Q(17, 40) ** 2 / 2
    endpoint = floor(z * n / d)
    allocation = floor(z * first_mass * ((n - 1) // 2 - 2))
    count = ceil(Q(allocation, endpoint))
    length = count.bit_length()
    k = count + ceil(Q(count, length))
    j = (2 * (k * endpoint - allocation + k)) // k
    print(
        f"n=2^{exponent}+37: first clamp {index}; first private fence passes: "
        f"{j + 1 <= endpoint // 65536}"
    )


if __name__ == "__main__":
    shape, largest_private, first_mass = private()
    analysis_and_cost(shape, largest_private)
    for exp in (72, 145, 380):
        finite_schedule(exp, first_mass)
