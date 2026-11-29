"""Independent exact certificate for r07. Only the printed inputs are data."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import pairwise
from math import ceil, floor, isqrt

Q = 10**20
SHRINK, SLOPE, CHILD = F(6, 25), F(51, 100), F(3, 5)
C = F("2.248355020065373")
T = F(".580511862169963678")
K = F("1.333821002213583581")


def out(name, value):
    with localcontext() as ctx:
        ctx.prec = 44
        print(name, Decimal(value.numerator) / Decimal(value.denominator), value)


def sqrt_enclosure(x):
    scale = 10**48
    n = isqrt(floor(x * scale**2))
    return F(n, scale), F(n + 1, scale)


def v_bounds(m, den):
    # Integer endpoints: round the positive decrement opposite to the sum.
    lo = hi = den
    bounds = [None, (lo, hi)]
    for _ in range(2, m + 1):
        a = 4 * den**3
        divisor = 27 * lo**2
        lo = den - (a + divisor - 1) // divisor
        hi = den - a // (27 * hi**2)
        assert 2 * den < 3 * lo <= 3 * hi <= 3 * den
        bounds.append((lo, hi))
    return bounds


def envelope(c, v, t):
    u = F(2, 9) / t**2 + 2 * v * t
    du = 2 * v - F(4, 9) / t**3
    return 2 * u * (c - u) - t**2, 2 * (c - 2 * u) * du - 2 * t


def optimize(c, v):
    left, right = F(1, 2), F(2, 3)
    assert envelope(c, v, left)[1] > 0 > envelope(c, v, right)[1]
    for _ in range(100):
        mid = (left + right) / 2
        if envelope(c, v, mid)[1] > 0:
            left = mid
        else:
            right = mid
    p, slope = envelope(c, v, left)
    assert p > 0
    # A concave function is below its tangent throughout the bracket.
    return left, right, p, p + slope * (right - left)


def floor_checks():
    for count, c in [(159, F(9, 4)), (408, F("2.249"))]:
        den = 10**42
        lo, _ = v_bounds(count, den)[-1]
        v = F(lo, den)
        _, _, _, up = optimize(c, v)
        gap = 16 * c / 9 - up**2
        assert gap > 0
        out(f"{count} excluded, squared margin lower", gap)
    v = F(2, 3)
    c0 = C - F(1, 10**15)
    blo, bhi = F(".5805118621699"), F(".5805118621701")
    for c in (c0, C):
        left, right, lower, upper = optimize(c, v)
        assert blo < left < right < bhi
        assert envelope(c, v, blo)[1] > 0 > envelope(c, v, bhi)[1]
        gap = 16 * c / 9 - upper**2 if c == c0 else lower**2 - 16 * c / 9
        assert gap > 0
        out(f"{c} signed squared margin magnitude lower", gap)
    # Derivative affinity in c keeps the critical point bracket valid in between.
    ul = F(2, 9) / bhi**2 + 4 * blo / 3
    uh = F(2, 9) / blo**2 + 4 * bhi / 3
    dl = 2 * ul - 2 / (3 * sqrt_enclosure(c0)[0])
    dh = 2 * uh - 2 / (3 * sqrt_enclosure(C)[1])
    assert 2 * ul > C and dl > 0
    low = 16 * blo * (2 * ul - C) / (9 * dh)
    high = 16 * bhi * (2 * uh - c0) / (9 * dl)
    assert F(".263") < low < high < F(".264")
    out("first-order penalty lower", low)
    out("first-order penalty upper", high)


def least_degree(n, k):
    v = ceil(k**3 * n / n.bit_length())
    # Newton iteration using integer quotients.
    a = 1 << ((v.bit_length() + 2) // 3)
    while True:
        h = (2 * a + v // a**2) // 3
        if h >= a:
            break
        a = h
    d = max(3, a + (a**3 < v))
    d += d % 2 == 0
    assert (d - 2) ** 3 < v <= d**3
    return d


def tuple_fits(n, d, z, alpha, m):
    e = floor(z * n / d)
    length = floor(z * alpha * ((n - 1) // 2 - 2))
    count = (length + e - 1) // e
    bits = count.bit_length()
    k = count + (count + bits - 1) // bits
    excess = k * e - length
    span = 2 * (excess + k) // k
    assert excess <= k * span // 2 <= excess + k
    assert 2 * bits * (span + 1) >= e
    return span + 1 <= e // (2 * m)


def mesh(m, t):
    bounds = v_bounds(m, Q)
    units = [int(t * Q)]
    assert F(units[0], Q) == t
    for count in range(m - 1, 0, -1):
        units.append(2 * Q * units[-1] // (3 * bounds[count][1]))
    return [F(i, Q) for i in reversed(units)]


def witness(m, k, t, c, xi, compact):
    print("\nBANDS", m)
    ratio = F(1, 2) + (xi if compact else F(1, 100 * m))
    f = 1 - F(1, 2 * m)

    def zz(w):
        return 3 * k * w * w / 2

    if compact:
        nodes = mesh(m, t)
        masses = [6 * (y - x) for x, y in pairwise(nodes)]
        # Compute the last weight from the exact unit moment (not the row budget).
        used = sum(3 * w * w * a / 2 for w, a in zip(nodes, masses))
        last = (1 - used) / (3 * t * t / 2)
        masses.append(last)
        assert (
            min(masses) > 0 and sum(zz(w) * a / k for w, a in zip(nodes, masses)) == 1
        )
        first, prev = nodes[0], nodes[-2]
        first_mass, total = masses[0], sum(masses)
        n = 2**12288 + 37
        d = least_degree(n, k)
        lowlog, highlog = (n - 1) // d, F(n, d)
        geo = []
        old = F(0)
        for w, a in zip(nodes, masses):
            z, v = zz(w), ratio * zz(w)
            x = CHILD * v
            geo.append(
                min(f * z - max(old, v, x), (1 - f) * z, 2 * v - z, 1 - z, v - x)
            )
            e, emin = floor(z * highlog), ceil(f * floor(z * highlog))
            assert floor(old * highlog) < emin < e < min(2 * ceil(v * lowlog), lowlog)
            assert max(ceil(v * highlog), floor(x * highlog)) < emin
            assert tuple_fits(n, d, z, a / k, m)
            old = z
        assert min(geo) > 0
        out("least top margin", min(geo))
        print("all compact integer top cells and tuple spans/centers passed", m)
    else:
        first, prev = t / m, t * (m - 1) / m
        first_mass = 6 * first
        sumsq = (m - 1) * m * (2 * m - 1) // 6
        last = (1 - 3 * first**2 * first_mass * sumsq / 2) / (3 * t * t / 2)
        assert last > 0
        total = (m - 1) * first_mass + last
        assert 3 * (first**2 * first_mass * sumsq + t * t * last) / 2 == 1
        # f*i^2-(i-1)^2 increases on the entire integer interval.
        assert 2 - (2 * m - 1) * F(1, 2 * m) > 0
        assert CHILD * ratio < ratio < f < 1 < 2 * ratio and zz(t) < 1
        geo = [
            zz(first) * min(f, f - ratio, 1 - f, 2 * ratio - 1, ratio * (1 - CHILD)),
            1 - zz(t),
        ]
        out("uniform top margin lower", min(geo))
        h = 2**66
        assert zz(first) > F(1, 2**112) and min(last, first_mass) / k > F(1, 2**56)
        assert h // 2 - 113 > (12 * m).bit_length() and h // 4 - 59 >= 24 * m
    inc = last / 3 + 2 * t
    b = c - inc - xi * (1 + t)
    H = zz(t) * ratio
    Rb = 1 / (3 * k * b)
    g = (b + (2 + 2 * H) * Rb + 3 * xi) / (2 * b - k / 3)
    xmax = CHILD * H
    near = k * g / 3 + (1 + 2 * H) * Rb
    far = k * SLOPE / (3 * SHRINK)
    top = k / (3 * CHILD)
    J = near + Rb
    margin = {
        "degree denominator": 2 * b - k / 3,
        "width over child, base": g - 1,
        "max internal width": H - SLOPE * xmax,
        "conditioning": 2 * H - 3 * xmax,
        "raw height": F(1, 2) - H,
        "field height": F(15, 4) - (1 + 2 * H) / k**3,
        "G12 beyond 1/4": (15 - 33 * xmax) / 32 - F(1, 4),
        "G17 beyond 1/10": (15 * (1 - H) - 33 * xmax) / 32 - F(1, 10),
        "G38 base": (15 * (1 + 2 * H + g * b * k**2) - 33) / (32 * k**3),
        "G32 base": 2 * H / k**3 + g * b / k,
        "internal variance": (2 * g - 1) * b - Rb * (1 + SLOPE * xmax),
        "point floor": F(36, 25) * k - near - xi,
        "joint floor": F(25, 12) * k - J - xi,
        "near minus other joint": J - max(far + Rb * (1 + SLOPE * xmax), top + Rb),
        "near minus other point": near - max(far, top),
        "mean after quota and required rate": (2 * g - 1) * b - J - 2 * xi,
    }
    assert (
        min(margin.values()) > 0 and margin["mean after quota and required rate"] == xi
    )
    for name, val in margin.items():
        out("margin " + name, val)
    out("b", b)
    out("g", g)
    public = b + 2 * xi
    rows = {
        "shape draws": b + xi + total / 3,
        "completed admissions": b + xi,
        "near raw": public + J,
        "far raw": public + far + Rb * (1 + SLOPE * xmax),
        "top raw": public + top + Rb,
        "near algebraic": public + near,
        "far algebraic upper": public
        + far
        + F(201, 100) * sqrt_enclosure(2 * SHRINK * xmax / (3 * k))[1],
        "top algebraic upper": public
        + top
        + F(201, 100) * sqrt_enclosure(2 * xmax / (3 * k))[1],
        "trial division and setup": b,
        "short probe construction": F(0),
        "short retained signs and sparse label sort": b,
        "expanded signs or dense assembly": 2 * b,
        "binary elimination": 5 * b / 2,
        "expanded products and verified integral root upper": F(259, 100) * b,
    }
    assert 3**100 < 2**159
    rows["last screen"] = b + xi + last / 3 + (2 + xi) * t
    rows["penultimate screen"] = c - xi * (t - prev)
    rows["first screen"] = b + xi + total / 3 + (2 + xi) * first
    assert rows["first screen"] == c - xi * (t - first)
    if compact:
        tail = F(0)
        screens = []
        for w, a in zip(reversed(nodes), reversed(masses)):
            tail += a
            screen = b + xi + tail / 3 + (2 + xi) * w
            assert screen == c - xi * (t - w)
            screens.append(screen)
        assert all(x > y for x, y in pairwise(screens))
        rows["third from last"] = screens[2]
    else:
        assert first_mass / 3 == 2 * first
        rows["third from last"] = c - 2 * xi * first
    assert rows["last screen"] == c
    ranked = sorted(rows, key=rows.get, reverse=True)
    assert ranked[:3] == ["last screen", "penultimate screen", "third from last"]
    for name in ranked:
        out("row " + name, rows[name])
    for name in ("penultimate screen", "third from last", "shape draws", "near raw"):
        out("distance to " + name, c - rows[name])
    nonscreen = {
        key: val
        for key, val in rows.items()
        if "screen" not in key and key != "third from last"
    }
    assert rows["first screen"] > max(nonscreen.values())
    print("largest charge outside private screens:", max(nonscreen, key=nonscreen.get))
    if not compact:
        n = 2**1301 + 37
        d = least_degree(n, k)
        assert not tuple_fits(n, d, zz(first), first_mass / k, m)
        tbits = d * n.bit_length()
        eb = ceil(b * tbits / k)
        split = isqrt(d) * eb
        lowlog, highlog = (n - 1) // d, F(n, d)
        Hlo, Hhi = ceil(H * lowlog), ceil(H * highlog)
        L = d * tbits
        assert highlog + 2 * Hhi + 24 * n.bit_length() + d + 32 <= 15 * L // 4
        assert 2 * (15 * L // 4 + d * Hhi) <= n - 1
        depths = []

        def child(E, z):
            w = ceil(g * eb + SLOPE * E)
            y = eb + floor(SHRINK * E)
            assert eb <= y < eb + E and y + 6 <= w <= Hlo
            assert 2 * w - eb - E - ceil((J + xi) * tbits / k) > xi * tbits / k
            value = lowlog + 2 * Hlo + d * w
            assert 15 * value > 33 * (highlog + 3 * w) and value > highlog + 5 * w
            aj = (
                k
                * (highlog + 2 * Hhi + d * w + 24 * n.bit_length() + d + 32)
                / (3 * d * y)
            )
            cutoff_bound = (
                J if E <= split else far + Rb * (1 + SLOPE * CHILD * ratio * z)
            )
            assert aj + Rb * (1 + F(w, lowlog)) < cutoff_bound + xi
            return y

        for i in (1, 2, m // 8, m // 2, m - 1, m):
            z = zz(i * first)
            e = floor(CHILD * ratio * z * highlog)

            for E in (1, 2, 3, 4, 5, split, split + 1):
                assert (child(E, z) == eb) == (E < 5)
            nstep = 0
            while e > eb:
                e = child(e - eb, z)
                nstep += 1
            assert e == eb
            depths.append(nstep)
        print(
            "integer path lengths",
            depths,
            "total",
            sum(depths),
            "first tuple fails at 2^1301+37",
        )
        assert sum(depths) == 2424


def check_sign_modulus(p, rng):
    corrections = cases = 0
    s = p.bit_length()
    B = 1 << s
    h = B * B // p

    def reduce(z):
        nonlocal corrections
        assert 0 <= z < B**2
        r = z - p * (z * h // (B * B))
        assert 0 <= r < 2 * p
        corrections += r >= p
        return r - p if r >= p else r

    def stream(a):
        r = 0
        for j in reversed(range((abs(a).bit_length() + s - 1) // s)):
            r = reduce(B * r + ((abs(a) >> (s * j)) & (B - 1)))
        return (-r) % p if a < 0 else r

    def jacobi(a):
        sign = 1
        x, y = a, p
        while x:
            if x % 2 == 0:
                x //= 2
                if y % 8 in (3, 5):
                    sign = -sign
            else:
                if x < y:
                    if x % 4 == y % 4 == 3:
                        sign = -sign
                    x, y = y, x
                x -= y
        return sign if y == 1 else 0

    factors = []
    rem = p
    for q in range(3, p + 1, 2):
        while rem % q == 0:
            factors.append(q)
            rem //= q
    values = [0, 1, p, -p, B**6 - 1, -(B**10)] + [
        rng.randrange(-(B**7), B**7) for _ in range(7)
    ]
    for a in values:
        for b in values:
            for root in {0, p - 1, rng.randrange(p)}:
                val = a - b * root
                reduced = (stream(a) - reduce(stream(b) * root)) % p
                assert reduced == val % p
                ref = 1
                for q in factors:
                    euler = pow(val, (q - 1) // 2, q)
                    ref *= -1 if euler == q - 1 else euler
                assert jacobi(reduced) == ref
                cases += 1
    return cases, corrections


def sign_checks():
    import random

    rng = random.Random(112707)
    counts = [check_sign_modulus(p, rng) for p in range(3, 152, 2)]
    cases = sum(c for c, _ in counts)
    corrections = sum(r for _, r in counts)
    print("multiblock sign cases", cases, "one-step corrections", corrections)
    for k, b, claim in [
        (F("1.119"), F(".7905"), F(913, 400)),
        (F("1.095"), F(".809"), F(2269, 1000)),
    ]:
        s = 2 * k / 3
        assert b + max(2 * s, F(18, 17) * s, b + s / 17) == claim
        out("long sign total", claim)
        out("long proposal setup", F(104, 51) * k)


if __name__ == "__main__":
    sign_checks()
    floor_checks()
    witness(160, F(4, 3), F(".580615"), F("2.2499999"), F(1, 10**10), True)
    witness(409, F("1.33363"), F(".580553"), F("2.2489999"), F(1, 10**10), True)
    witness(2**54, K, T, C, F(1, 10**20), False)
