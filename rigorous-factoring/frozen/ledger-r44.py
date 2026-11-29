"""Rounds r03--r44. Exact certificates and finite replays. Run with python3 -IB."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt

S = F(".51")
SLACK = F(1, 10000)
BAND_FRACTION = F(65535, 65536)
WITNESS = (F(".875"), F(".865"), F("1.36"), F(".215"))
LIMIT_CUBE = F(8, 15)
KLO, KHI = F(".81096"), F(".81097")


def ceil(x):
    return -(-x.numerator // x.denominator)


def sqrt_above(x):
    scale = 10**15
    n = isqrt(x.numerator * scale**2 // x.denominator)
    assert F(n, scale) ** 2 <= x < F(n + 1, scale) ** 2
    return F(n + 1, scale)


@dataclass(frozen=True)
class Schedule:
    shrink: F
    cutoff: F
    first: F
    last: F
    # (upper private exponent, assigned top width) before the high width.
    bands: tuple
    counts: tuple
    slack: F


SCHOOLBOOK = Schedule(F(".17"), F(".064"), F(".405"), F(".557"),
                      (), (512,), SLACK)
JACOBI = Schedule(F(".17"), F(".064"), F(".228"), F(".571"),
                  ((F(".127"), F(".065")), (F(".223"), F(".115"))),
                  (124, 151, 237), SLACK)
FAST = Schedule(F(".22"), F(".09487"), F(".23784"), F(".55435"),
                ((F(".189"), F(".09491")), (F(".335"), F(".17"))),
                (158, 180, 174), F(1, 100000))
FAST_WITNESS = tuple(map(F, ("1.119", ".7905", "1.458", ".25792")))
FAST_ARITY = 2**17


def grid(design):
    return [design.first + (design.last - design.first) * i / 511 for i in range(512)]


def width(z, high, design):
    for end, v in design.bands:
        if z <= end:
            return v
    return high


def private(kl, kh, bh, high, design):
    x = design.cutoff
    w = grid(design)
    step = w[1] - w[0]
    # k * alpha_i is independent of k, including at the terminal stage.
    scaled = [6 * step] * 511
    norm = [3 * wi**2 / 2 for wi in w]
    scaled.append((1 - sum(a * z for a, z in zip(scaled, norm))) / norm[-1])
    assert min(scaled) > 0 and sum(a * z for a, z in zip(scaled, norm)) == 1
    zero, positive = [], []
    tail = 0
    for wi, a in reversed(list(zip(w, scaled))):
        tail += a
        zero.append(bh + tail / 3 + 2 * wi)
        positive.append(bh + design.slack + tail / 3 + (2 + design.slack) * wi)
    assert len(set(zero)) == 1 and max(positive) == positive[0]
    counts = {}
    margins = {}
    previous = 0
    for z in norm:
        zl, zh = kl * z, kh * z
        v = width(zh, high, design)
        assert width(zl, high, design) == v and v > x
        assert max(previous, v, x) < BAND_FRACTION * zl
        assert zh < min(2 * v, 1) and 33 * x - 15 * (1 + v - zh) < -8
        for name, margin in (
            ("top G.17", (-8 - 33 * x + 15 * (1 + v - zh)) / 32),
            ("top individual area", 2 * v - zh),
            ("top band separation", BAND_FRACTION * zl - max(previous, v, x)),
            ("top width over child", v - x),
            ("top incoming area", 2 * v - x),
        ):
            margins[name] = min(margins.get(name, margin), margin)
        counts[v] = counts.get(v, 0) + 1
        previous = zh
    assert tuple(counts.values()) == design.counts
    if design == FAST:
        assert min(margins.values()) > 0
        print("minimum top margins", {key: str(value) for key, value in margins.items()})
    print("private widths and counts", [(str(v), n) for v, n in counts.items()])
    return {
        "private screens": max(positive),
        "shape draws": bh + design.slack + tail / 3,
        "admitted trees": bh + design.slack,
    }


def retained_long_signs(b, k):
    """Charge both expanded-coordinate reduction and the s-bit Jacobi loop."""
    p = 2 * k / 3
    front_end = max(F(18, 17) * p, b + p / 17)
    assert front_end < 2 * p
    return b + max(front_end, 2 * p)


def certificate(kl, kh, bl, bh, g, high, design):
    r, x = design.shrink, design.cutoff
    # Singleton interval for the new algorithm. Outward bounds over a rational
    # box enclosing the one-parameter limiting family for its strict inequalities.
    pl, ph = bl * kl**2, bh * kh**2
    rho_lo, rho_hi = g + (1 + 2 * high) / ph, g + (1 + 2 * high) / pl
    rat = 1 / (3 * kl * bl)
    bottom = kh * rho_hi / 3 + rat
    far = kh * S / (3 * r) + rat * (1 + S * x)
    top_a = kh * high / (3 * x)
    top = top_a + rat
    assert max(far, top) < kl * rho_lo / 3 + 1 / (3 * kh * bh)
    assert g > 1 and S > r and 2 * S > 1 and 0 < r < 1
    assert S * x < high and 33 * x - 15 < -8
    assert rho_lo > S / r and kl * rho_lo > 3 * top_a
    assert max(kh * rho_hi / 3, top_a) + design.slack < F(36, 25) * kl
    assert bottom + design.slack < F(25, 12) * kl
    geometric = (2 * g - 1) * bl
    gaps = {
        "absolute mean": geometric - bottom - design.slack - kh / 50,
        "rational variance": geometric - rat * (1 + S * x),
        "G.57 height": F(15, 4) - (1 + 2 * high) / kl**3,
        "raw height": F(1, 2) - high,
        "Gaussian conditioning": 2 * high - 3 * x,
        "endpoint": 2 * high / kh**3 + g * bl / kh,
    }
    if design != SCHOOLBOOK:
        gaps["period (bits per d^2 m_b)"] = (15 * (1 + 2 * high + g * pl) - 33) / (
            32 * kh**3
        )
    else:
        # The limiting period gap is zero. Every actual tuple uses k=b>a.
        assert (1 + 2 * high + g * LIMIT_CUBE) * 15 == 33
    for name, gap in gaps.items():
        assert gap > 0, name
        print(name, gap)

    rows = private(kl, kh, bh, high, design)
    probe_power = F(52, 17) if design == FAST else 4
    rows.update(
        {
            "internal raw near": bh + 2 * design.slack + bottom,
            "internal raw far": bh + 2 * design.slack + far,
            "top raw upper": bh + 2 * design.slack + top,
            "internal tests upper": bh
            + 2 * design.slack
            + kh * rho_hi / 3
            + F(201, 100) * sqrt_above(2 * r * x / (3 * kl)),
            "top tests upper": bh
            + 2 * design.slack
            + top_a
            + F(201, 100) * sqrt_above(2 * x / (3 * kl)),
            "trial division and setup": bh,
            "probe construction": probe_power * 2 * kh / 3,
            "retained signs": (retained_long_signs(bh, kh) if design == FAST
                               else bh + (2 * kh if design == SCHOOLBOOK else 4 * kh / 3)),
            "assembly": 2 * bh,
            "dependence": 5 * bh / 2,
            "products and root upper": F(259, 100) * bh,
        }
    )
    assert 3**100 < 2**159
    for name, cost in rows.items():
        print(name, cost)
    if design == FAST:
        assert FAST_ARITY == 2**17 and (2 * FAST_ARITY - 1)**17 < FAST_ARITY**18
        winner = rows["retained signs"]
        assert max(cost for name, cost in rows.items() if name != "retained signs") < winner
        assert winner == F(913, 400)
        second = max(value for name, value in rows.items() if name != "retained signs")
        assert second == rows["private screens"]
        print("margin over private screens", winner - second)
        print("maximum", winner, "gain on r03", F(7, 3) - winner)
    elif design == JACOBI:
        winner = F(7, 3)
        assert rows["probe construction"] == winner
        others = {n: v for n, v in rows.items() if n != "probe construction"}
        assert max(others.values()) == rows["private screens"] < winner
        print("maximum", winner, "runner-up slack", winner - max(others.values()))
    else:
        assert all(
            value < 3 * KLO
            for name, value in rows.items()
            if name not in ("internal raw near", "retained signs")
        )
        # At k=b=a, rho = 11/(5 a^3) and J/k = 2.
        assert ((1 + 2 * high) / LIMIT_CUBE + g + 1 / LIMIT_CUBE) / 3 == 2
    print("joint near, far and top", bottom, far, top)


def finite(k, b, g, high, design, bits):
    r, x = design.shrink, design.cutoff
    n = 2**bits + 37
    mb = n.bit_length()
    lo, hi = 0, 1 << ((bits + 2) // 3)
    target = k**3 * n / mb
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 >= target:
            hi = mid
        else:
            lo = mid
    d = hi if hi % 2 else hi + 1
    assert (d - 2) ** 3 < target <= d**3
    t, eb = d * mb, ceil(b * d * mb / k)
    mlo, mhi = (n - 1) // d, F(n, d)
    # 2^mlo <= M < 2^mhi, even on a power-of-two input N.
    vhlo, vhhi = ceil(high * mlo), ceil(high * mhi)
    overhead = 24 * mb + d + 32  # covers the G.57 and G.25 prefactors
    th = 15 * d * t // 4
    assert mhi + 2 * vhhi + overhead <= th and 2 * (th + d * vhhi) <= n - 1
    previous = 0
    for wi in grid(design):
        z = 3 * k * wi**2 / 2
        v = width(z, high, design)
        e = int(z * mhi)
        low = ceil(BAND_FRACTION * e)
        assert max(previous, ceil(v * mhi), int(x * mhi)) < low < e < 2 * ceil(v * mlo)
        assert ceil(v * mlo) >= int(x * mhi) + 6
        previous = e
    e = int(x * mhi)
    depth = near = far = 0
    bottom_a = k * (g + (1 + 2 * high) / (b * k**2)) / 3
    rat = 1 / (3 * k * b)
    while e > eb:
        excess = e - eb
        v = ceil(g * eb + S * excess)
        child = eb + int(r * excess)
        assert eb <= child < e and child + 6 <= v <= vhlo
        assert 2 * v - e >= (2 * g - 1) * eb
        assert 2 * v - e - ceil((bottom_a + rat + design.slack) * t / k) > F(t, 50)
        value_lo = mlo + 2 * vhlo + d * v
        period_hi = mhi + 3 * v
        assert 15 * value_lo > 33 * period_hi and value_lo > period_hi + 2 * v
        # Finite leading-cost majorants including bit rounding and height padding.
        a = k * (mhi + 2 * vhhi + d * v + overhead) / (3 * d * child)
        rational = rat * (1 + F(v, mlo))
        if excess <= isqrt(d) * eb:
            near += 1
            assert a + rational < bottom_a + rat + design.slack
        else:
            far += 1
            assert a + rational < k * S / (3 * r) + rat * (1 + S * x) + design.slack
        e = child
        depth += 1
    assert e == eb and near and far
    if design == FAST:
        split = isqrt(d) * eb
        for excess in (1, 2, 3, 4, 5, split, split + 1):
            v = ceil(g * eb + S * excess)
            child = eb + int(r * excess)
            assert (child == eb) == (excess <= 4)
            assert 2 * v - eb - excess - ceil((bottom_a + rat + design.slack) * t / k) > F(t, 50)
            a = k * (mhi + 2 * vhhi + d * v + overhead) / (3 * d * child)
            joint = a + rat * (1 + F(v, mlo))
            cap = bottom_a + rat if excess <= split else k * S / (3 * r) + rat * (1 + S * x)
            assert joint < cap + design.slack
    print("finite exponent, active internal levels, near, far", bits, depth, near, far)


def jacobi(a, p):
    """Binary reciprocity with a single ordered subtraction per odd step."""
    assert p > 0 and p % 2
    u, v = a % p, p
    sign = 1
    while u:
        while u % 2 == 0:
            u //= 2
            if v % 8 in (3, 5):
                sign = -sign
        if u < v:
            if u % 4 == v % 4 == 3:
                sign = -sign
            u, v = v, u
        u -= v
    return sign if v == 1 else 0


def finite_signs():
    # Independent oracle: factor small moduli and use Euler at each prime.
    cases = 0
    for p in range(1, 192, 2):
        factors = []
        residual = p
        for t in range(3, p + 1, 2):
            while residual % t == 0:
                factors.append(t)
                residual //= t
        assert residual == 1
        for a in range(-p, 2 * p + 1):
            symbol = 1
            for t in factors:
                euler = pow(a, (t - 1) // 2, t)
                symbol *= -1 if euler == t - 1 else euler
            assert jacobi(a, p) == symbol
            cases += 1
    print("signed Jacobi cases", cases)


def finite_block_signs():
    cases = 0
    for p in range(3, 128, 2):
        s = p.bit_length()
        base = 1 << s
        reciprocal = base**2 // p

        def reduce(z):
            assert 0 <= z < base**2
            residue = z - ((z * reciprocal) >> (2*s)) * p
            assert 0 <= residue < 2*p
            return residue - p if residue >= p else residue

        def scan(value):
            magnitude = abs(value)
            r = 0
            for pos in reversed(range(0, magnitude.bit_length(), s)):
                block = (magnitude >> pos) & (base-1)
                r = reduce(r*base + block)
            if value < 0 and r:
                r = p-r
            assert r == value % p
            return r

        coordinates = (0, -1, p, base**2-1, -(base**8+1), p*(base**21+1),
                       base**37-base**13+base-1)
        for a in coordinates:
            for b in coordinates:
                for root in (0, 1, p//2, p-1):
                    residue = scan(a) - reduce(scan(b)*root)
                    if residue < 0:
                        residue += p
                    assert residue == (a-b*root) % p
                    assert jacobi(residue, p) == jacobi(a-b*root, p)
                    cases += 1
    print("r07 signed block reduction and Jacobi cases", cases)


def interpolation_weights(nodes):
    # Coefficients of the Lagrange basis polynomials at 0,...,nodes-1.
    weights = []
    for j in range(nodes):
        coeff = [1]
        denom = 1
        for i in range(nodes):
            if i == j:
                continue
            left = [-i * a for a in coeff] + [0]
            right = [0] + coeff
            coeff = [a + b for a, b in zip(left, right)]
            denom *= j - i
        weights.append([F(a, denom) for a in coeff])
    return weights


def finite_probe_arithmetic():
    # One full split, evaluation, interpolation and recombination at small
    # arities. The proof uses the same identities for every fixed arity.
    products = 0
    for arity in (2, 3, 4, 8):
        nodes = 2 * arity - 1
        weights = interpolation_weights(nodes)
        for bits in (1, 3, 9):
            base = 1 << bits
            bound = base**arity
            values = sorted({0, 1, base - 1, base, bound // 2, bound - 1,
                             sum((base - 1) * base**i for i in range(0, arity, 2))})
            def evaluations(a):
                pieces = [(a >> (bits * i)) % base for i in range(arity)]
                return [sum(v * j**i for i, v in enumerate(pieces)) for j in range(nodes)]

            for a in values:
                for b in values:
                    samples = [x * y for x, y in zip(evaluations(a), evaluations(b))]
                    coeff = [sum(z * row[i] for z, row in zip(samples, weights))
                             for i in range(nodes)]
                    assert all(z.denominator == 1 and z >= 0 for z in coeff)
                    assert sum(int(z) * base**i for i, z in enumerate(coeff)) == a * b
                    products += 1

    reductions = corrections = powers = 0
    for p in range(3, 96, 2):
        s = p.bit_length()
        recip = (1 << (2 * s)) // p

        def reduce(z):
            assert 0 <= z < 1 << (2 * s)
            q = (z * recip) >> (2 * s)
            rem = z - q * p
            assert 0 <= rem < 2 * p
            return rem - p if rem >= p else rem

        for z in range(1 << (2 * s)):
            assert reduce(z) == z % p
            corrections += ((z * recip) >> (2 * s)) != z // p
            reductions += 1
        prime = all(p % q for q in range(2, isqrt(p) + 1))
        for a in range(p):
            for e in (p, (p - 1) // 2, p - 2):
                v = 1
                for digit in bin(e)[2:]:
                    v = reduce(v * v)
                    if digit == '1':
                        v = reduce(v * a)
                assert v == pow(a, e, p)
                if e == p - 2:
                    if prime and a:
                        assert reduce(a * v) == 1
                    if reduce(a * v) == 1:
                        assert gcd(a, p) == 1 and v == pow(a, -1, p)
                powers += 1
    assert 0 < corrections < reductions
    print("interpolated products, reductions, one-corrections, powers",
          products, reductions, corrections, powers)


def finite_polynomial_powers():
    # Check both H.6 polynomial exponents at roots by scalar evaluation.
    # Include repeated roots and composite moduli on which the algorithm is capped.
    checks = 0
    for p in (3, 5, 7, 9, 15, 25):
        shift = 2 * p.bit_length()
        recip = (1 << shift) // p

        def product(a, b):
            z = a * b
            rem = z - ((z * recip) >> shift) * p
            return rem - p if rem >= p else rem

        for u in range(p):
            for v in range(p):
                # f=(X-u)(X-v) is monic; use X^2=(u+v)X-uv.
                linear, constant = (u + v) % p, (-u * v) % p

                def mul(left, right):
                    a, b = left
                    c, d = right
                    bd = product(b, d)
                    return ((product(a, c) + product(bd, constant)) % p,
                            (product(a, d) + product(b, c) + product(bd, linear)) % p)

                for a, b, exponent in ((0, 1, p), (v, (1 + u) % p, (p - 1) // 2)):
                    coeff = (1, 0)
                    for digit in bin(exponent)[2:]:
                        coeff = mul(coeff, coeff)
                        if digit == '1':
                            coeff = mul(coeff, (a, b))
                    for root in (u, v):
                        assert (coeff[0] + root * coeff[1]) % p == pow(a + root * b, exponent, p)
                        checks += 1
    print("H.6 polynomial power evaluations", checks)


def dyadic_root_above(value, degree):
    """Outward rational endpoint for the square and cube roots in the floor proof."""
    assert value >= 0 and degree in (2, 3)
    scale = 2**30
    scaled = value.numerator * scale**degree // value.denominator
    if degree == 2:
        root = isqrt(scaled)
    else:
        lo, hi = 0, 1 << ((scaled.bit_length() + 2) // 3)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid**3 <= scaled:
                lo = mid
            else:
                hi = mid
        root = lo
    assert root**degree <= scaled < (root + 1)**degree
    return F(root + 1, scale)


def excludes_box(c, bl, bh, kl, kh, original_probes):
    u = c - bl
    kh = min(kh, 3 * u / 4)
    if original_probes:
        kh = min(kh, 3 * c / 8)
    if kh < kl or 3 * u**3 < 8:
        return True

    # b(c-b) peaks at the projection of c/2 onto the b interval.
    mid = min(bh, max(bl, c / 2))
    # Lower bound for F(k) = c k + k^2/50 + 4/k. Its derivative increases.
    left, right = kl, kh
    if c + right / 25 <= 4 / right**2:
        left = right
    elif c + left / 25 >= 4 / left**2:
        right = left
    f_lo = c * left + left**2 / 50 + 4 / right
    t2 = 2 * mid * (c - mid) - f_lo / 3
    if t2 <= 0:
        return True
    t = min(u / 2, dyadic_root_above(t2, 2))
    price = F(201, 100)
    for _ in range(24):
        cap = 9 * u * t**2 / 2 - 6 * t**3
        if cap < 1:
            return True
        y = min(dyadic_root_above((cap - 1) / 3, 3), 2 * u / (3 * price))
        top = 6 * y**2 * (u - price * y) / kl
        new_t = min(t, dyadic_root_above(top, 2))
        if new_t == t:
            break
        t = new_t
    return False


def floor_certificate(c, original_probes):
    # A putative witness is contained in this closed rectangle. Split a
    # surviving rectangle on its longest side. A depth limit is a test failure.
    pending = [(F(0), c, F(1, 4), F(2), 0)]
    leaves = depth = 0
    while pending:
        bl, bh, kl, kh, level = pending.pop()
        if excludes_box(c, bl, bh, kl, kh, original_probes):
            leaves += 1
            depth = max(level, depth)
            continue
        assert level < 48, (bl, bh, kl, kh, c)
        if bh - bl >= kh - kl:
            mid = (bl + bh) / 2
            children = ((bl, mid, kl, kh), (mid, bh, kl, kh))
        else:
            mid = (kl + kh) / 2
            children = ((bl, bh, kl, mid), (bl, bh, mid, kh))
        pending.extend((*box, level + 1) for box in children)
    print("excluded budget, terminal boxes, maximum depth", c, leaves, depth)


RATIO = F(31, 50)  # first child exponent / top width exponent
LANE_SHRINK = F(6, 25)
LANE_CLAIM = F(225318319, 10**8)


def phi(t):
    return 2 / (9 * t**2) + 4 * t / 3


def private_increment(t, m, slack):
    return phi(t) + t / m - t / (3 * m**2) + slack * (1 + t)


def lane_bounds(kl, kh, bl, bh, gl, gh, hl, hh, slack, *, ratio=RATIO, mean_rate=F(1, 50),
                shrink=LANE_SHRINK, top_price=F(201, 100), sparse_backend=False,
                near_height=None, near_rational_cutoff=1, local_root_budget=False):
    """Outward bounds at singleton inputs or on the limiting parameter box."""
    x = ratio * hh
    near_low, near_high = (hl, hh) if near_height is None else near_height
    rat = 1 / (3 * kl * bl)
    a = kh * gh / 3 + (1 + 2 * near_high) / (3 * kl * bl)
    near = a + rat / near_rational_cutoff
    a_lo = kl * gl / 3 + (1 + 2 * near_low) / (3 * kh * bh)
    near_lo = a_lo + 1 / (3 * kh * bh * near_rational_cutoff)
    far_a = kh * S / (3 * shrink)
    far = far_a + rat * (1 + S * x)
    top_a = kh / (3 * ratio)
    assert max(far, top_a + rat) < near_lo
    assert max(far_a, top_a) < a_lo and gl > 1 and 2 * bl > kh / 3
    assert 0 < shrink < S and 2 * S > 1
    # z <= 2v, including the limit z = 2v.
    eps17 = F(1, 512) if local_root_budget else F(1, 32)
    root_units = 2 + shrink if local_root_budget else 3
    margins = {
        "G.17": (F(1, 2)-eps17)*(1-hh) - (1+eps17)*x,
        "G.12": (15 - 33 * x) / 32,
        "conditioning": 2 * hl - root_units * x,
        "G.57": F(15, 4) - (1 + 2 * hh) / kl**3,
        "raw guard": F(1, 2) - hh,
        "period L": (15 * (1 + 2 * near_low + gl * bl * kl**2) - 33) / (32 * kh**3),
        "endpoint L": 2 * near_low / kh**3 + gl * bl / kh,
        "variance": (2 * gl - 1) * bl - rat * (1 + S * x),
        "point floor": F(36, 25) * kl - a - slack,
        "joint floor": F(25, 12) * kl - near - slack,
    }
    assert min(margins.values()) > 0 and S * x < hl
    price = F(201, 100)
    rows = {
        "raw near": bh + 2 * slack + near,
        "raw far": bh + 2 * slack + far,
        "raw top": bh + 2 * slack + top_a + rat,
        "recognition near": bh + 2 * slack + a,
        "recognition far": bh + 2 * slack + far_a
                           + price * sqrt_above(2 * shrink * x / (3 * kl)),
        "recognition top": bh + 2 * slack + top_a + top_price * sqrt_above(2 * x / (3 * kl)),
        "trial division and setup": bh,
        "assembly": 2 * bh,
        "dependence": 5 * bh / 2,
        "products and root upper": F(259, 100) * bh,
    }
    if sparse_backend:
        rows["dependence"] = 2 * bh
        rows["products and root upper"] = F(35, 17) * bh
    return rows, margins, (2 * gl - 1) * bl - near - slack - kh * mean_rate


def private_grid_costs(b, t0, m, slack):
    rows = {}
    # All h < m have the same scaled mass 6t0/m. Sum h^2 explicitly.
    step = t0 / m
    squares = (m - 1) * m * (2 * m - 1) // 6
    last = (1 - 9 * step**3 * squares) / (3 * t0**2 / 2)
    assert last > 0
    rows["admissions"] = b + slack
    rows["shape draws"] = b + slack + (last + 6 * step * (m - 1)) / 3
    rows["private screens"] = b + slack + last / 3 + (2 + slack) * t0
    assert rows["private screens"] == b + private_increment(t0, m, slack)
    return rows


def lane_witness(k, b, t0, g, m, slack, short):
    h = (F(1, 2) + F(1, 100 * m)) * 3 * k * t0**2 / 2
    rows, margins, mean = lane_bounds(k, k, b, b, g, g, h, h, slack)
    assert mean > 0
    assert margins["G.12"] > F(1, 4) and margins["G.17"] > F(1, 10)
    assert mean > (F(6, 10**9) if short else F(9, 10**5))
    rows.update(private_grid_costs(b, t0, m, slack))
    rows["probe construction"] = 0 if short else F(104, 51) * k
    rows["retained signs"] = b if short else retained_long_signs(b, k)
    assert 2 * b <= rows["assembly"]  # expanded-coordinate fallback with short probes
    assert 3**100 < 2**159
    winner = "private screens" if short else "raw near"
    assert max(val for key, val in rows.items() if key != winner) < rows[winner]
    if short:
        assert rows[winner] == LANE_CLAIM
        assert rows[winner] - rows["raw near"] > F(4, 10**9)
    else:
        assert rows[winner] == F(61763103447793637, 27213465600000000) < F(4563, 2000)
    print("r05", "short probes" if short else "r04 probes", "k,b,t0,g,H", k, b, t0, g, h)
    print("r05 margins", {key: str(value) for key, value in margins.items()}, "mean", mean)
    for name, value in rows.items():
        print("r05", name, value)
    print("r05 maximum", rows[winner])


def lane_finite(k, b, t0, g, m, slack, bits, all_bands, *, ratio=RATIO, mean_rate=F(1, 50), shrink=LANE_SHRINK):
    """Top endpoint replay uses integer multiples of one rational per schedule."""
    n = 2**bits + 37
    mb = n.bit_length()
    lo, hi = 0, 1 << ((bits + 3) // 3 + 1)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 * mb >= k**3 * n:
            hi = mid
        else:
            lo = mid
    d = hi + (hi % 2 == 0)
    assert (d - 2)**3 * mb < k**3 * n <= d**3 * mb
    t = d * mb
    eb = ceil(b * t / k)
    ml, mh = (n - 1) // d, F(n, d)
    z = 3 * k * (t0 / m)**2 / 2
    v = z * (F(1, 2) + F(1, 100 * m))
    x = ratio * v
    # A pair (numerator,denominator) gives an endpoint linear in the squared band index.
    def scaled(value):
        return value.numerator, value.denominator
    zn, zd = scaled(z * mh)
    xn, xd = scaled(x * mh)
    ln, ld = scaled(v * ml)
    hn, hd = scaled(v * mh)
    vhlo, vhhi = ceil(v * m**2 * ml), ceil(v * m**2 * mh)
    overhead = 24 * mb + d + 32
    assert mh + 2 * vhhi + overhead <= 15 * d * t // 4
    assert 2 * (15 * d * t // 4 + d * vhhi) <= n - 1
    # All bands, with one-bit rounding allowances. For disjointness,
    # f*i^2 - (i-1)^2 increases on [1,m], with minimum f at 1.
    f = 1 - F(1, 2*m)
    assert f*z*mh > 2 and (1-f)*z*mh > 2
    assert (f*z-v)*mh > 2 and (f*z-x)*mh > 2
    assert 2*v*ml-z*mh > 1 and v*ml-x*mh > 6
    assert x*mh > eb+1 and z*mh*m**2 < ml-1
    assert 33*x*mh*m**2 < 15*(ml + (v*ml-z*mh)*m**2)
    # Monotonicity gives the longest path at the largest first cutoff.
    excess = xn * m**2 // xd - eb
    max_level = 1
    while excess > 0:
        excess = int(shrink * excess)
        max_level += 1
    diagonal_bits = 6 * (max_level + 10)**3 * mb
    assert mean_rate * t > diagonal_bits
    samples = (1, 2, m // 8, m // 2, m - 1, m)
    for i in range(1, m + 1) if all_bands else samples:
        j = i**2
        parent = zn * j // zd
        lower = -(-parent * (2*m - 1) // (2*m))
        child = xn * j // xd
        vl, vu = -(-ln * j // ld), -(-hn * j // hd)
        assert max(zn * (i-1)**2 // zd, vu, child) < lower < parent < min(2*vl, ml)
        assert eb < child <= vl - 6 and (33*child - 15*(ml+vl-parent)) < 0
    total = 0
    near_a = k * g / 3 + (1 + 2 * v * m**2) / (3 * k * b)
    rat = 1 / (3*k*b)
    for i in samples:
        e = xn * i**2 // xd
        split = isqrt(d) * eb
        near = far = 0
        def check(excess):
            w = ceil(g * eb + S * excess)
            child = eb + int(shrink * excess)
            assert eb <= child < eb + excess and child + 6 <= w <= vhlo
            assert 2*w - eb - excess - ceil((near_a + rat + slack)*t/k) > mean_rate*t
            value = ml + 2 * vhlo + d*w
            assert 15 * value > 33 * (mh+3*w) and value > mh + 5*w
            a = k * (mh + 2*vhhi + d*w + overhead) / (3*d*child)
            joint = a + rat * (1 + F(w, ml))
            bound = near_a + rat if excess <= split else (
                k * S / (3*shrink) + rat * (1+S*x*i**2))
            assert joint < bound + slack
            return child
        for excess in (1, 2, 3, 4, 5, split, split + 1):
            assert (check(excess) == eb) == (excess * shrink < 1)
        while e > eb:
            near += e - eb <= split
            far += e - eb > split
            e = check(e-eb)
        assert e == eb and near and far
        total += near + far
    print("finite bit-length exponent, bands, six path depths summed",
          bits, m if all_bands else len(samples), total)


def lane_infimum():
    """Strictly concave top envelope and strongly convex degree penalty."""
    cl, ch = F("2.25318318"), LANE_CLAIM
    ta, ka = F(".58005841"), F("1.31708231")
    def tprime(c, t):
        return 2 * (F(4, 3) - 4/(9*t**3)) * (c-2*phi(t)) - 2*t
    def kprime(c, k):
        return c + k/25 - 4/k**2
    def value(c):
        return 2*phi(ta)*(c-phi(ta)) - ta**2 - (c*ka + ka**2/50 + 4/ka)/3
    assert 3 * (ch/2)**3 < 8
    upper = value(cl) + tprime(cl, ta)**2/4 + F(25, 6)*kprime(cl, ka)**2
    assert upper < 0 < value(ch)
    tl, th = F(".58005"), F(".58007")
    kl, kh = F("1.31707"), F("1.31710")
    for c in (cl, ch):
        assert tprime(c, tl) > 0 > tprime(c, th)
        assert kprime(c, kl) < 0 < kprime(c, kh)
    assert th**3 < F(1, 3) and 2*phi(th) > kh/3
    bl, bh = cl - phi(tl), ch - phi(th)
    hl, hh = 3*kl*tl**2/4, 3*kh*th**2/4
    # g = 3(u - (2+2H)/(3kb))/k at the optimizing point.
    gl = 3*(phi(th) - (2+2*hh)/(3*kl*bl))/kh
    gh = 3*(phi(tl) - (2+2*hl)/(3*kh*bh))/kl
    rows, margins, _ = lane_bounds(kl, kh, bl, bh, gl, gh, hl, hh, F(0))
    assert min(margins.values()) > 0
    assert max(val for name, val in rows.items() if name != "raw near") < cl
    print("r05 sharp infimum strictly between", cl, ch)
    print("r05 extremum bounds pass; signs at endpoints", upper < 0, value(ch) > 0)


def finite_lane_masses():
    t0, slack = F(".580058414489"), F(1, 10**13)
    for m in (2, 3, 8, 31, 512):
        step = t0 / m
        nodes = [i * step for i in range(1, m + 1)]
        spent = sum(9 * step * w**2 for w in nodes[:-1])
        last = (1 - spent) / (3 * t0**2 / 2)
        tail = last
        screens = []
        for w in reversed(nodes):
            screens.append(slack + tail/3 + (2+slack)*w)
            tail += 6*step
        assert last > 0 and screens[0] == max(screens) == private_increment(t0, m, slack)
    print("r05 private normalization replay at five grid sizes")


def finite_probe_pairs():
    # K=Q(cuberoot(2)). Replay all integer and index outcomes in a small
    # dyadic interval. For gamma=alpha and gamma=-1, count square roots in F_p.
    x, degree = 256, 3
    pairs = {}
    root_counts = set()
    detections = [0, 0]
    for p in range(x//2 + 1, x + 1):
        if any(p % j == 0 for j in range(2, isqrt(p) + 1)):
            continue
        roots = [u for u in range(p) if pow(u, degree, p) == 2]
        root_counts.add(len(roots))
        for index in range(degree):
            if index >= len(roots):
                continue
            u = roots[index]
            pairs[p, u] = pairs.get((p, u), F(0)) + F(2, degree*x)
            for i, numerator in enumerate((u, -1)):
                lifts = sum(v*v % p == numerator % p for v in range(p))
                assert lifts == 1 + jacobi(numerator, p)
                detections[i] += lifts == 0
    assert root_counts == {0, 1, 3}
    assert set(pairs.values()) == {F(2, degree*x)}
    assert all(0 < count < len(pairs) for count in detections)
    print("r05 finite prime/root pairs, and inert counts for alpha and -1",
          len(pairs), *detections)


def round_five():
    k, t0, g = map(F, ("1.317082313337", ".580058414489", "1.3911149621"))
    m, slack = 2**28, F(1, 10**13)
    b = LANE_CLAIM - private_increment(t0, m, slack)
    short_params = (k, b, t0, g, m, slack)
    long_params = (*map(F, ("1.095", ".809", ".556", "1.4163")), 2**16, F(1, 10**8))
    for params, short in ((short_params, True), (long_params, False)):
        lane_witness(*params, short)
        for bits in ((640, 761) if short else (384, 503)):
            lane_finite(*params, bits, bits == 384)
    lane_infimum()
    finite_lane_masses()
    finite_probe_pairs()


RELAXED_RATIO = F(3, 5)
RELAXED_CLAIM = F(22483550201, 10**10)


def relaxed_witness(k, b, t0, g, m, slack, mean_rate, bits, all_bands):
    high = (F(1, 2) + F(1, 100*m)) * 3*k*t0**2/2
    rows, margins, excess = lane_bounds(k, k, b, b, g, g, high, high, slack,
                                        ratio=RELAXED_RATIO, mean_rate=mean_rate)
    assert excess > 0 and excess + k*mean_rate < k/50
    assert margins["G.17"] > F(1, 10) and margins["G.12"] > F(1, 4)
    rows.update(private_grid_costs(b, t0, m, slack))
    rows.update({"probe construction": F(0), "retained signs": b})
    assert 3**100 < 2**159
    print("r06 bands, k, b, g, H, T", m, k, b, g, high, t0)
    print("r06 margins", {name: str(gap) for name, gap in margins.items()})
    print("r06 mean slack over its specified rate", excess)
    for name, value in sorted(rows.items(), key=lambda item: -item[1]):
        print("r06", name, value)
    for size in bits:
        lane_finite(k, b, t0, g, m, slack, size, all_bands,
                    ratio=RELAXED_RATIO, mean_rate=mean_rate)
    return max(rows, key=rows.get), max(rows.values())


def relaxed_infimum():
    cl, ch = F("2.2483550200"), RELAXED_CLAIM
    t0, tl, th = F(".58051186217"), F(".58050"), F(".58053")
    kl, kh = F("1.33381"), F("1.33384")
    assert 3*(ch/2)**3 < 8 and th**3 < F(1, 3)
    assert cl*kh**2 > 4 and ch*kl**2 < 4
    assert 2*phi(th) > kh/3
    for c in (cl, ch):
        def derivative(t):
            return 2 * (F(4, 3) - 4/(9*t**3)) * (c-2*phi(t)) - 2*t
        assert derivative(tl) > 0 > derivative(th)
        root_hi = sqrt_above(c)
        root_lo = root_hi - F(1, 10**15)
        assert root_lo**2 <= c < root_hi**2
        test_value = 2*phi(t0)*(c-phi(t0)) - t0**2
        # Exact minimization in k gives 4 sqrt(c). A quadratic tangent in T
        # bounds the gain over its value at t0.
        if c == cl:
            sign_bound = test_value + derivative(t0)**2/4 - 4*root_lo/3
            assert sign_bound < 0
        else:
            sign_bound = test_value - 4*root_hi/3
            assert sign_bound > 0
        print("r06 floor endpoint and signed rational bound", c, sign_bound)
    bl, bh = cl - phi(tl), ch - phi(th)
    hl, hh = 3*kl*tl**2/4, 3*kh*th**2/4
    gl = 3*(phi(th) - (2+2*hh)/(3*kl*bl))/kh
    gh = 3*(phi(tl) - (2+2*hl)/(3*kh*bh))/kl
    rows, margins, _ = lane_bounds(kl, kh, bl, bh, gl, gh, hl, hh, F(0),
                                    ratio=RELAXED_RATIO, mean_rate=F(0))
    assert min(margins.values()) > 0
    assert margins["G.17"] > F(1, 10) and margins["G.12"] > F(1, 4)
    assert max(x for name, x in rows.items() if name != "raw near") < cl
    assert bh < cl  # short probes and admissions
    print("r06 sharp infimum lies strictly between", cl, ch)


def finite_diagonal():
    # Uniform finite laws with three atoms. Enumerate a normalized weighted
    # test and a nonnegative proxy, conditioning first on each fixed case.
    from itertools import product
    grid = tuple(F(i, 2) for i in range(3))
    triples = tuple(product(grid, repeat=3))
    checked = zero = 0
    for test in triples:
        mean = sum(test)/3
        for proxy in triples:
            proxy_squared_error = sum((d-mean)**2 for d in proxy)/3
            if proxy_squared_error > mean**2:
                continue  # Model the weaker consequence of G.8 in L2.
            loss = sum((f-d)**2 for f, d in zip(test, proxy))/3
            assert loss <= mean + 4*mean**2 <= 5*mean
            checked += 1
            zero += mean == 0
    assert 0 < zero < checked
    print("r06 diagonal tests meeting the proxy hypothesis", checked)


def tuple_guards(k, t0, m, bits, indices, *, nodes=None, masses=None):
    n = 2**bits + 37
    target = ceil(k**3 * n / n.bit_length())
    # Floor cube root by integer Newton, then round up to an odd degree.
    root = 1 << ((target.bit_length()+2)//3)
    while True:
        new = (2*root + target//(root*root))//3
        if new >= root:
            break
        root = new
    assert root**3 <= target < (root+1)**3
    d = root + (root**3 != target)
    d += d % 2 == 0
    assert (d-2)**3 < target <= d**3
    step = t0/m
    z_unit = 3*k*step**2/2
    last = 2/(3*t0**2) - t0*(m-1)*(2*m-1)/m**2
    base_length = (n-1)//2 - 2
    fitted = 0
    for i in indices:
        if nodes is None:
            z = z_unit*i**2
            alpha = (last if i == m else 6*step)/k
        else:
            z = 3*k*nodes[i-1]**2/2
            alpha = masses[i-1]/k
        mass = z*alpha
        e = z.numerator*n//(z.denominator*d)
        length = mass.numerator*base_length//mass.denominator
        count = -(-length//e)
        ell = count.bit_length()
        slots = count + -(-count//ell)
        excess = slots*e - length
        span = 2*(excess+slots)//slots
        center = slots*span//2
        assert excess <= center <= excess + slots and 2*ell*(span+1) >= e
        fitted += span+1 <= e//(2*m)
    print("private tuple guard: bit-length exponent, checked, fitted", bits, len(indices), fitted)
    return fitted


def symbolic_tuple_guards(k, t0, m, *, s=2**45, z_bits=80, mass_bits=40, price=F(2),
                          recursive_tail=None):
    # n=2**s is represented solely by s. Bounds hold at every band.
    assert F(1, 2) <= k < 2 and s % 4 == 0
    assert s//4 > (s+1).bit_length()+3 and s >= 64
    z_min = 3*k*(t0/m)**2/2
    low_count = m-1 if recursive_tail is None else recursive_tail
    last = 2/(3*t0**2) - price*t0*low_count*(low_count+1)*(2*low_count+1)/(2*m**3)
    assert F(1, 2**z_bits) < z_min <= z_min*m**2 < 1
    assert min(last, 3*price*t0/m)/k > F(1, 2**mass_bits)
    assert last*3*t0**2/2 <= 1
    assert s-z_bits-mass_bits > 6  # z*alpha*n > 64, to absorb both allocation floors
    assert s//2-z_bits-1 > (12*m).bit_length()
    assert s//4-mass_bits-3 > 24*m
    print("symbolic private tuple width and center guards, all", low_count+1, "bands at n=2^", s)


def round_six():
    k, t0, g = map(F, ("1.333821002214", ".580511862170", "1.37950382481"))
    m, slack = 2**35, F(1, 10**14)
    b = RELAXED_CLAIM - private_increment(t0, m, slack)
    main = relaxed_witness(k, b, t0, g, m, slack, F(1, 10**11), (649, 777), False)
    assert main == ("private screens", RELAXED_CLAIM)
    assert LANE_CLAIM - RELAXED_CLAIM == F(48281699, 10**10)
    small = relaxed_witness(F("1.334"), F(".815"), F(".581"), F("1.380"),
                            1024, F(1, 10**7), F(1, 10000), (352, 447), True)
    assert small[0] == "raw near" and small[1] == F(1877803133208461, 834977280000000) < F(2249, 1000)
    print("r06 exact maxima for the two fixed grids", main[1], small[1])
    for bits in (649, 777):
        assert tuple_guards(k, t0, m, bits, (1,)) == 0
    for bits in (352, 447):
        assert tuple_guards(F("1.334"), F(".581"), 1024, bits, (1,)) == 0
    assert tuple_guards(F("1.334"), F(".581"), 1024, 32768, range(1, 1025)) == 1024
    symbolic_tuple_guards(k, t0, m)
    relaxed_infimum()
    finite_diagonal()


def rounded_grid(m, t):
    """Outward recurrence for the optimum and fixed-denominator witness nodes."""
    scale = 10**20

    def down(x):
        return F(int(x * scale), scale)

    low = high = F(1)
    ratios = []
    for _ in range(1, m):
        ratios.append(2 / (3 * high))
        low = down(1 - 4 / (27 * low**2))
        high = F(ceil(scale * (1 - 4 / (27 * high**2))), scale)
        assert F(2, 3) < low <= high <= 1

    nodes = [t]
    for ratio in reversed(ratios):
        nodes.append(down(nodes[-1] * ratio))
    return nodes[::-1], low, high


def excluded_mesh(c, m, t):
    _, v, _ = rounded_grid(m, t)
    assert 3*(c/2)**3 < 8
    u = 2 / (9*t**2) + 2*v*t
    derivative = 2 * (2*v - 4/(9*t**3)) * (c-2*u) - 2*t
    peak_upper = 2*u*(c-u) - t**2 + derivative**2 / 4
    assert peak_upper > 0 and peak_upper**2 < 16*c/9
    print("r07 excluded band count, budget, squared-sign gap", m, c,
          16*c/9 - peak_upper**2)


def finite_mesh_program(c, k, t, m, slack, nodes=None):
    if nodes is None:
        h = (F(1, 2) + F(1, 100*m)) * 3*k*t**2/2
        b = c - private_increment(t, m, slack)
        private_rows = private_grid_costs(b, t, m, slack)
    else:
        f = 1 - F(1, 2*m)
        width_ratio = F(1, 2) + F(1, 10**10)
        h = width_ratio * 3*k*t**2/2
        previous = F(0)
        weighted_sum = F(0)
        for wi in nodes:
            assert 0 < wi <= t and previous**2 < f*wi**2
            assert max(width_ratio, RELAXED_RATIO*width_ratio) < f < 1 < 2*width_ratio
            weighted_sum += wi * (wi**2 - previous**2)
            previous = wi
        assert previous == t and len(nodes) == m and 3*k*t**2/2 < 1
        u = 2/(9*t**2) + 2*weighted_sum/t**2
        b = c - u - slack*(1+t)
        masses = [6*(wj-wi) for wi, wj in zip(nodes, nodes[1:])]
        masses.append(3*(u-2*t))
        assert min(masses) > 0 and sum(3*wi**2*a/2 for wi, a in zip(nodes, masses)) == 1
        tail = F(0)
        for wi, mass in reversed(list(zip(nodes, masses))):
            tail += mass
            screen = b + slack + tail/3 + (2+slack)*wi
            assert screen == c - slack*(t-wi)
        private_rows = {"admissions": b+slack, "shape draws": b+slack+tail/3,
                        "private screens": c}
        assert tuple_guards(k, t, m, 12288, range(1, m+1), nodes=nodes, masses=masses) == m
        _, optimum_low, optimum_high = rounded_grid(m, t)
        assert optimum_low <= weighted_sum/t**3 < optimum_high + F(1, 10**15)

    g = (b + (2+2*h)/(3*k*b) + 3*slack) / (2*b-k/3)
    rows, margins, mean = lane_bounds(k, k, b, b, g, g, h, h, slack,
                                      ratio=RELAXED_RATIO, mean_rate=slack/k)
    assert mean == slack and min(margins.values()) > 0
    assert margins["G.12"] > F(1, 4) and margins["G.17"] > F(1, 10)
    rows.update(private_rows)
    rows.update({"short probe construction": F(0), "retained signs": b,
                 "expanded short-sign fallback": 2*b})
    assert rows["private screens"] == c and max(v for name,v in rows.items()
                                              if name != "private screens") < c
    print("r07 bands, coefficient, near raw margin", m, c, c-rows["raw near"])
    for name, value in rows.items():
        print("r07", name, value)
    return b, g


def round_seven():
    for count, budget, t, k in (
        (160, F("2.25"), F(".580615"), F(4, 3)),
        (409, F("2.249"), F(".580553"), F("1.33363")),
    ):
        excluded_mesh(budget, count-1, t)
        nodes, _, _ = rounded_grid(count, t)
        finite_mesh_program(budget-F(1, 10**7), k, t, count, F(1, 10**10), nodes)

    claim = F("2.248355020065373")
    t = F(".580511862169963678")
    k = F("1.333821002213583581")
    m = 2**54
    slack = F(1, 10**20)
    b, g = finite_mesh_program(claim, k, t, m, slack)
    lane_finite(k, b, t, g, m, slack, 1301, False,
                ratio=RELAXED_RATIO, mean_rate=slack/k)
    assert tuple_guards(k, t, m, 1301, (1,)) == 0
    symbolic_tuple_guards(k, t, m, s=2**66, z_bits=112, mass_bits=56)
    # The r06 envelope is strictly increasing in its original isolating interval.
    for c, positive in ((claim-F(1, 10**15), False), (claim, True)):
        u = phi(t)
        v = 2*u*(c-u)-t**2
        derivative = 2*(F(4, 3)-4/(9*t**3))*(c-2*u)-2*t
        assert v > 0
        bound = v if positive else v + derivative**2/4
        signed = bound**2 - 16*c/9
        assert signed > 0 if positive else signed < 0
        print("r07 r06 limiting floor endpoint, signed square", c, signed)

    tl, th = F(".58050"), F(".58053")
    kl, kh = F("1.33381"), F("1.33384")
    cl = claim - F(1, 10**15)
    ul, uh = phi(th), phi(tl)  # phi decreases here; k = 2/sqrt(c).
    lower_penalty = 16*tl*(2*ul-claim) / (9*(2*uh-kl/3))
    upper_penalty = 16*th*(2*uh-cl) / (9*(2*ul-kh/3))
    assert F(".263") < lower_penalty <= upper_penalty < F(".264")
    assert RELAXED_CLAIM - claim == F(34627, 10**15)
    assert retained_long_signs(F(".7905"), F("1.119")) == F(913, 400)
    assert retained_long_signs(F(".809"), F("1.095")) == F(2269, 1000)
    print("r07 finite-band penalty interval", lower_penalty, upper_penalty)


class CurveFactor(Exception):
    """A checked affine operation exposed a proper divisor."""


def curve_zero(value, modulus):
    divisor = gcd(value, modulus)
    if 1 < divisor < modulus:
        raise CurveFactor(divisor)
    return divisor == modulus


def curve_add(left, right, coefficient, modulus):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if curve_zero(u-x, modulus):
        if curve_zero(v+y, modulus):
            return None
        assert (v-y) % modulus == 0
        numerator, denominator = 3*x*x+coefficient, 2*y
    else:
        numerator, denominator = v-y, u-x
    slope = numerator * pow(denominator, -1, modulus) % modulus
    out_x = (slope*slope-x-u) % modulus
    return out_x, (slope*(x-out_x)-y) % modulus


def curve_multiple(scalar, point, coefficient, modulus):
    result = None
    for bit in bin(scalar)[2:]:
        result = curve_add(result, result, coefficient, modulus)
        if bit == "1":
            result = curve_add(result, point, coefficient, modulus)
    return result


def finite_elliptic_screen():
    # Independently count each trace fibre and both odd-scalar outcomes.
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31)
    useful = outcomes = 0
    for p in primes:
        for a in range(p):
            curves = [[] for _ in range(p)]
            for x in range(p):
                for y in range(p):
                    curves[(y*y-x**3-a*x) % p].append((x, y))
            for b, points in enumerate(curves):
                if (4*a**3+27*b*b) % p == 0:
                    continue
                order = 1+len(points)
                assert (p+1-order)**2 <= 4*p
                if order % 4 == 2:
                    killed = sum(curve_multiple(order//2, pt, a, p) is None for pt in points)
                    assert killed == order//2-1 and len(points)-killed == order//2
                    useful += 1
                    outcomes += len(points)

    # Combine two independent triples by CRT. Also use a repeated prime.
    paired = split = 0
    for modulus in (35, 175):
        for a in range(5):
            for x in range(35):
                for y in range(35):
                    b = (y*y-x**3-a*x) % modulus
                    disc = 4*a**3+27*b*b
                    if gcd(disc, modulus) != 1:
                        continue
                    left = curve_multiple(9, (x%5,y%5), a, 5)
                    right = curve_multiple(9, (x%7,y%7), a, 7)
                    paired += 1
                    try:
                        result = curve_multiple(9, (x,y), a, modulus)
                    except CurveFactor as found:
                        divisor, = found.args
                        assert 1 < divisor < modulus and modulus % divisor == 0
                    else:
                        for p, expected in ((5,left),(7,right)):
                            reduced = None if result is None else tuple(v%p for v in result)
                            assert reduced == expected
                    if (left is None) != (right is None):
                        split += 1  # the else branch would have failed for this pair
    assert useful and split
    print("r08 curves, affine outcomes, CRT tests, opposite statuses", useful, outcomes, paired, split)


def finite_private_splits():
    # Use the Hasse window, order predicate and actual successive H.13 powers.
    q = 137
    for p, selected_order in ((107, 110), (127, 130)):
        assert selected_order > p+2 and 4*(selected_order-p)**2 < p
        assert selected_order % 4 == 2
        odd_primes = (3, 5, 7, 11, 13)
        odd_part = selected_order//2
        for ell in odd_primes:
            while odd_part % ell == 0:
                odd_part //= ell
        assert odd_part == 1 and min(p,q) > max(odd_primes)

        # At p choose one affine representative of each outcome.
        roots = [[] for _ in range(p)]
        for y in range(p):
            roots[y*y % p].append(y)
        representatives = {}
        for a in range(p):
            for b in range(p):
                if (4*a**3+27*b*b) % p == 0:
                    continue
                points = [(x,y) for x in range(p) for y in roots[(x**3+a*x+b) % p]]
                if 1+len(points) == selected_order:
                    for pt in points:
                        killed = curve_multiple(selected_order//2, pt, a, p) is None
                        representatives[killed] = a, pt
                    break
            if representatives:
                break
        assert set(representatives) == {False, True}
        for power in (1, 2):
            prime_power = p**power
            modulus = prime_power*q
            powers = []
            for ell in odd_primes:
                factor = ell
                while factor*ell <= 16*modulus**2:
                    factor *= ell
                powers.append(factor)
            def combine(at_p, at_q):
                return at_p + prime_power*((at_q-at_p)*pow(prime_power,-1,q) % q)
            for killed, (a, (x,y)) in representatives.items():
                # At q, (0,0) on y²=x³-x has order 2 and (0,1) on y²=x³+1 has order 3.
                aq, yq = (-1, 0) if killed else (0, 1)
                coefficient = combine(a,aq)
                point = combine(x,0), combine(y,yq)
                constant = (point[1]**2-point[0]**3-coefficient*point[0]) % modulus
                assert gcd(4*coefficient**3+27*constant**2,modulus) == 1
                try:
                    for factor in powers:
                        point = curve_multiple(factor,point,coefficient,modulus)
                except CurveFactor as found:
                    divisor, = found.args
                    assert 1 < divisor < modulus and modulus % divisor == 0
                else:
                    raise AssertionError("distinct prime-component statuses survived")
        print("r08 useful prime, order, companion and verified CRT splits", p, selected_order, q, 4)


def round_eight():
    # Exponents in the long/short window comparison and the private curve price.
    cutoff, line, zeta_bound = F(1,20), F(3,5), F(1,50)
    assert 2*cutoff-F(1,4) < -F(1,8)
    assert 2*(line-1+zeta_bound)+F(1,2) < -F(1,4)
    assert 2*F(1,8) > F(1,5) and F(1,5) > F(1,6)
    scalar, trials = F(3,4), F(17,25)
    assert 1/(2*scalar) == F(2,3) < trials
    assert (scalar+1/(2*scalar))**2-2 == (scalar-1/(2*scalar))**2
    tau = scalar+trials
    assert tau == F(143,100)
    m, k, t, slack = 128, F(34,25), F(103,200), F(1,10**5)
    claim = F(2169,1000)
    nodes = [i*t/m for i in range(1,m+1)]
    masses = [3*tau*t/m]*(m-1)
    masses.append((1-sum(3*w*w*a/2 for w,a in zip(nodes,masses)))/(3*t*t/2))
    assert min(masses) > 0 and sum(3*w*w*a/2 for w,a in zip(nodes,masses)) == 1
    private = 2/(9*t*t) + tau*(2*t/3+t/(2*m)-t/(6*m*m))
    b = claim-slack-private
    tail = F(0)
    for w, mass in reversed(list(zip(nodes,masses))):
        tail += mass
        assert b+slack+tail/3+tau*w == claim
    h = (F(1,2)+F(1,100*m))*3*k*t*t/2
    g = (b+(2+2*h)/(3*k*b)+3*slack)/(2*b-k/3)
    rows, margins, mean = lane_bounds(k,k,b,b,g,g,h,h,slack,
                                      ratio=RELAXED_RATIO,mean_rate=slack/k)
    assert mean == slack and margins["G.17"] > F(1,10) and margins["G.12"] > F(1,4)
    rows.update({"short probe construction": F(0), "retained signs": b,
                 "expanded signs": 2*b, "shape draws": b+slack+tail/3, "admissions": b+slack})
    assert max(rows.values()) == rows["products and root upper"] < claim
    print("r08 b, g, last mass, mean residual", b, g, masses[-1], mean)
    print("r08 margins", {name: str(value) for name, value in margins.items()})
    for name, value in rows.items():
        print("r08", name, value)
    print("r08 all private screens", claim, "gain", F("2.248355020065373")-claim)
    lane_finite(k,b,t,g,m,slack,640,True,ratio=RELAXED_RATIO,mean_rate=slack/k)
    assert tuple_guards(k,t,m,12288,range(1,m+1),nodes=nodes,masses=masses) == m
    finite_elliptic_screen()
    finite_private_splits()


def binary_product(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        b >>= 1
    return product


def binary_divmod(a, b):
    quotient = 0
    assert b
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        quotient ^= 1 << shift
        a ^= b << shift
    return quotient, a


def projected_relation(sequence, size):
    # Polynomial residues for X^(2*size), and the reversed observation stream.
    previous, current = 1 << (2*size), 0
    for bit in sequence:
        current = 2*current + bit
    left, right = 0, 1
    while current.bit_length() > size:
        quotient, remainder = binary_divmod(previous, current)
        previous, current = current, remainder
        left, right = right, left ^ binary_product(quotient, right)
    return right


def finite_sparse_dependencies():
    matrices = starts = detected = 0
    for size in (1, 2, 3, 4):
        # Exhaust every padded matrix through size 3. Size 4 adds long blocks.
        encodings = range(1 << (size*(size-1))) if size < 4 else (
            0, 1, 0x421, 0x842, 0xfff, 0x356, 0xb7a)
        for encoded in encodings:
            mask = (1 << size) - 1
            rows = [(encoded >> (i*size)) & mask for i in range(size)]
            assert rows[-1] == 0
            def multiply(vector):
                return sum(((row & vector).bit_count() % 2) << i for i,row in enumerate(rows))
            useful = 0
            for start in range(1 << size):
                powers = [start]
                for _ in range(2*size):
                    powers.append(multiply(powers[-1]))
                def apply(poly):
                    value = 0
                    for i in range(poly.bit_length()):
                        if (poly >> i) & 1:
                            value ^= powers[i]
                    return value
                minimal = next(poly for poly in range(1, 2 << size) if apply(poly) == 0)
                joint = 1
                for observer in range(1 << size):
                    stream = [(observer & v).bit_count() % 2 for v in powers[:-1]]
                    relation = projected_relation(stream, size)
                    brute = next(poly for poly in range(1, 2 << size)
                                 if all(sum(((poly >> j) & 1)*stream[i+j]
                                            for j in range(poly.bit_length())) % 2 == 0
                                        for i in range(size)))
                    assert relation == brute and binary_divmod(minimal, relation)[1] == 0
                    a, b = joint, relation
                    while b:
                        a, b = b, binary_divmod(a,b)[1]
                    joint = binary_product(binary_divmod(joint,a)[0], relation)
                assert joint == minimal
                if not joint & 1:
                    dependency = apply(joint >> 1)
                    assert dependency and multiply(dependency) == 0
                    useful += 1
            assert 2*useful >= 1 << size
            detected += useful
            starts += 1 << size
            matrices += 1
    print("r09 padded matrices, starts, starts exposing zero root", matrices, starts, detected)


def elliptic_floor():
    low, high = F("2.154630215299"), F("2.154630215300")
    tau_high = sqrt_above(F(2))
    tau_low = tau_high - F(1, 10**15)
    assert tau_low**2 < 2 < tau_high**2
    tl, th, anchor = F(".55497"), F(".55498"), F(".554974245335")
    kl, kh = F("1.36252"), F("1.36253")
    assert low*kh**2 > 4 > high*kl**2
    def private(t, price):
        return 2/(9*t*t) + 2*price*t/3
    def derivative(t, c, price):
        return 2*(2*price/3-4/(9*t**3))*(c-2*private(t, price))-2*t
    assert (high/2)**3 < 2*tau_low**2/3
    # Interval signs for the maximum location; both derivative factors are negative.
    assert 2*tau_high/3-4/(9*th**3) < 0
    assert 2*(2*tau_high/3-4/(9*tl**3))*(high-2*private(tl,tau_low)) > 2*tl
    assert 2*(2*tau_low/3-4/(9*th**3))*(low-2*private(th,tau_high)) < 2*th
    for c, price in ((low,tau_low),(high,tau_high)):
        u = private(anchor,price)
        envelope = 2*u*(c-u)-anchor**2
        if c == low:
            envelope += derivative(anchor,c,price)**2/4
        assert envelope > 0
        assert (envelope**2 > 16*c/9) == (c == high)
        print("r09 floor endpoint, signed square", c, envelope**2-16*c/9)
    ul, uh = private(th,tau_low), private(tl,tau_high)
    bl, bh = low-uh, high-ul
    hl, hh = 3*kl*tl**2/4, 3*kh*th**2/4
    gl = 3*(ul-(2+2*hh)/(3*kl*bl))/kh
    gh = 3*(uh-(2+2*hl)/(3*kh*bh))/kl
    assert 2*bl > kh/3 and 3*ul > 3*tau_high*th
    rows, margins, _ = lane_bounds(kl,kh,bl,bh,gl,gh,hl,hh,F(0),ratio=RELAXED_RATIO,
                                    mean_rate=F(0),shrink=F(13,50),top_price=tau_high,
                                    sparse_backend=True)
    assert margins["G.12"] > F(1,4) and margins["G.17"] > F(1,10)
    assert max(v for key,v in rows.items() if key != "raw near") < low
    assert 2*bh < low and 3*kh*th**2/2 < 1
    print("r09 limiting nonbinding public maximum", max(v for key,v in rows.items()
                                                          if key != "raw near"))


def finite_top_exceptional_roots():
    # One coefficient varied modulo the product of three test primes.
    primes = (11, 17, 31)
    modulus = 11*17*31
    points = [(a, b) for a in range(1, 8) for b in (37, 41)
              if gcd(2*b*(43*a-b),modulus) == 1]
    marked_counts = [0]*modulus
    for a, b in points:
        counts = {q: 0 for q in primes}
        for coefficient in range(modulus):
            value = a**3+b**3 + 2*(43*a-b)*coefficient*b**2
            marked = False
            for q in primes:
                if value % q == 0:
                    counts[q] += 1
                    marked = True
            marked_counts[coefficient] += marked
        assert all(counts[q]*q == modulus for q in primes)
    weighted = F(sum(marked_counts),modulus)
    bound = len(points)*sum(F(1,q) for q in primes)
    assert 0 < weighted <= bound
    threshold = F(len(points),3)
    heavy = sum(z > threshold for z in marked_counts)
    assert 0 < heavy and heavy*threshold <= modulus*weighted
    print("r09 toy top points, coefficients, marked incidences, heavy fields",
          len(points),modulus,sum(marked_counts),heavy)


def fine_elliptic_witness():
    claim, m, slack = F("2.154630215300"), 2**44, F(1,10**16)
    k, t = F("1.36252231180569"), F(".554974245334589")
    scalar, trials = F(".707106781186548"), F(".707106781186548")
    assert trials > 1/(2*scalar)
    price = scalar+trials
    private = 2/(9*t*t) + price*t*(F(2,3)+F(1,2*m)-F(1,6*m*m))
    step = t/m
    final_mass = 3*(private-price*t)
    interior = 3*price*step
    squares = (m-1)*m*(2*m-1)//6
    assert min(interior,final_mass) > 0
    assert 3*(step**2*interior*squares+t*t*final_mass)/2 == 1
    b = claim-slack-private
    h = (F(1,2)+F(1,100*m))*3*k*t*t/2
    g = (b+(2+2*h)/(3*k*b)+3*slack)/(2*b-k/3)
    shrink = F(13,50)
    rows, margins, mean = lane_bounds(k,k,b,b,g,g,h,h,slack,ratio=RELAXED_RATIO,
                                      mean_rate=slack/k,shrink=shrink,top_price=price,
                                      sparse_backend=True)
    rows.update({"short probes":F(0),"retained signs":b,"expanded signs":2*b,
                 "admissions":b+slack,"shape draws":b+slack+((m-1)*interior+final_mass)/3})
    assert b+slack+final_mass/3+price*t == claim
    assert interior/3 == price*step and rows["shape draws"] == claim-price*step
    assert mean == slack and margins["G.17"] > F(1,10) and margins["G.12"] > F(1,4)
    assert max(rows.values()) < claim and claim-rows["raw near"] > F(1,10**13)
    print("r09 fine witness private screens, raw near headroom", claim, claim-rows["raw near"])
    for name, value in rows.items():
        print("r09 fine", name, value)
    lane_finite(k,b,t,g,m,slack,1301,False,ratio=RELAXED_RATIO,mean_rate=slack/k,shrink=shrink)
    symbolic_tuple_guards(k,t,m,s=2**52,z_bits=91,mass_bits=46,price=price)


def round_nine():
    m, k, t, slack = 512, F(109,80), F(111,200), F(1,10**6)
    scalar, trials = F(7071,10000), F(7072,10000)
    assert trials > 1/(2*scalar)
    price, shrink = scalar+trials, F(13,50)
    claim = F(431,200)
    step = t/m
    nodes = [i*step for i in range(1,m+1)]
    private = 2/(9*t*t) + price*t*(F(2,3)+F(1,2*m)-F(1,6*m*m))
    masses = [3*price*step]*(m-1) + [3*(private-price*t)]
    b = claim-slack-private
    h = (F(1,2)+F(1,100*m))*3*k*t*t/2
    g = (b+(2+2*h)/(3*k*b)+3*slack)/(2*b-k/3)
    assert min(masses) > 0 and sum(3*w*w*a/2 for w,a in zip(nodes,masses)) == 1
    tail = F(0)
    for w, a in reversed(list(zip(nodes,masses))):
        tail += a
        assert b + slack + tail/3 + price*w == claim
    rows, margins, mean = lane_bounds(k,k,b,b,g,g,h,h,slack,ratio=RELAXED_RATIO,
                                      mean_rate=slack/k, shrink=shrink, top_price=price,
                                      sparse_backend=True)
    rows.update({"short probes": F(0), "retained signs": b, "expanded signs": 2*b,
                 "admissions": b+slack, "shape draws": b+slack+tail/3})
    assert mean == slack and margins["G.17"] > F(1,10) and margins["G.12"] > F(1,4)
    assert max(rows.values()) == rows["raw near"] < claim
    print("r09 fixed b,g,H", b,g,h)
    for name, value in rows.items():
        print("r09", name, value)
    print("r09 private screens", claim, "public headroom", claim-max(rows.values()))
    lane_finite(k,b,t,g,m,slack,800,True,ratio=RELAXED_RATIO,mean_rate=slack/k,shrink=shrink)
    assert tuple_guards(k,t,m,49152,range(1,m+1),nodes=nodes,masses=masses) == m
    fine_elliptic_witness()
    elliptic_floor()
    finite_sparse_dependencies()
    finite_top_exceptional_roots()


def finite_image_support():
    """Squared areas and lattice indices on the two-dimensional evaluation image."""
    from itertools import combinations, product

    pairs = [((2, 5), (3, 5)), ((3, 7), (4, 9)), ((13, 63), (17, 61))]
    for (a, b), (u, v) in pairs:
        d = 5
        points = [[x**i * y**(d-1-i) for i in range(d)] for x, y in ((a,b),(u,v))]
        left, right = points
        minors = [left[i]*right[j]-left[j]*right[i] for i,j in combinations(range(d), 2)]
        delta = abs(a*v-b*u)
        assert gcd(*minors) == delta
        assert abs(minors[0]) == delta*(b*v)**(d-2)
        widths = (1, 4, 2, 1, 3)
        aa, ab, bb = (sum(s*s*x*y for s,x,y in zip(widths, l, r))
                      for l,r in ((left,left),(left,right),(right,right)))
        assert aa*bb-ab*ab >= minors[0]**2
        support = {(sum(x*y for x,y in zip(left,c)), sum(x*y for x,y in zip(right,c)))
                   for c in product(*(range(-s,s+1) for s in widths))}
        # A finite set's mass under the comparison law is at most this rational.
        bound = F(len(support), (b*v)**(d-2))
        assert bound < 1
        print("r10 top pair, image index, support size, comparison mass bound",
              (a,b), (u,v), delta, len(support), bound)


def binary_discriminant(coefficients):
    """Sylvester determinant of f,f', divided by the signed leading coefficient."""
    d = len(coefficients)-1
    assert d >= 2 and coefficients[-1]
    derivative = [i*a for i,a in enumerate(coefficients) if i]
    matrix = []
    size = 2*d-1
    for poly, shifts in ((coefficients,d-1),(derivative,d)):
        for i in range(shifts):
            matrix.append([0]*i + poly[::-1] + [0]*(size-i-len(poly)))
    sign, previous = (-1)**(d*(d-1)//2), 1
    for col in range(size-1):
        pivot_row = next((i for i in range(col,size) if matrix[i][col]), None)
        if pivot_row is None:
            return 0
        if pivot_row != col:
            matrix[col], matrix[pivot_row] = matrix[pivot_row], matrix[col]
            sign = -sign
        pivot = matrix[col][col]
        for i in range(col+1,size):
            for j in range(col+1,size):
                num = matrix[i][j]*pivot-matrix[i][col]*matrix[col][j]
                assert num % previous == 0
                matrix[i][j] = num//previous
        previous = pivot
    num = sign*matrix[-1][-1]
    assert num % coefficients[-1] == 0
    return num//coefficients[-1]


def finite_form_changes():
    q, r = 13, 9
    for d in (3, 5, 7):
        degree = 2*d-2
        direction = [-2*r, 2*q] + [0]*(d-3) + [-2*r, 2*q]
        leading = 2**degree * (d-1)**(d-1) * (r**(d-1)+q**(d-1))**2
        assert abs(binary_discriminant(direction)) == leading
        values = []
        for j in range(degree+1):
            f = [i+1+j*v for i,v in enumerate(direction)]
            discriminant = binary_discriminant(f)
            assert abs(discriminant) <= factorial(2*d-1)*d**d*max(map(abs,f))**degree
            # X -> X+3Y followed separately by the determinant-minus-one swap.
            shear = [sum(comb(k,i)*3**(k-i)*f[k] for k in range(i,d+1))
                     for i in range(d+1)]
            assert discriminant == binary_discriminant(shear) == binary_discriminant(f[::-1])
            values.append(discriminant)
        for _ in range(degree):
            values = [b-a for a,b in zip(values,values[1:])]
        assert abs(values[0]) == factorial(degree)*leading
    print("r10 discriminant leading term, shear and swap checked in degrees 3, 5, 7")


def finite_near_scale(k, b, g, h, ratio, shrink):
    """Test the moving boundary and both probability exponents at an actual input scale."""
    n = 2**800+37
    mb = n.bit_length()
    target = ceil(k**3*n/mb)
    lo, hi = 0, 1 << ((target.bit_length()+2)//3)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**3 < target:
            lo = mid
        else:
            hi = mid
    d = hi+(hi % 2 == 0)
    assert (d-2)**3*mb < k**3*n <= d**3*mb
    t = d*mb
    eb = ceil(b*t/k)
    cutoff = isqrt(d)*eb
    log_m_low = (n-1)//d-1
    excess = int(ratio*h*n/d)-eb
    depth = 1
    while excess > 0:
        depth += 1
        excess = int(shrink*excess)
    conditioning_bits = 20*(depth+10)**6*t
    for excess in (1, 2, eb, cutoff-1, cutoff):
        width = ceil(g*eb+S*excess)
        assert 4*cutoff-2*width > 10*mb+2
        assert 4*cutoff-3*(eb+excess) > conditioning_bits
    fourth_root_hi = isqrt(isqrt(d))+1
    assert fourth_root_hi**4 > d
    saving = log_m_low//fourth_root_hi
    # A square, all 128 paths and widths, the monomial loss, and atom constants.
    union_bits = 2*(ceil(g*eb+S*cutoff)+2)+(128*depth).bit_length()+4*d+12
    assert saving-union_bits > 32*t
    assert h*log_m_low-union_bits > 32*t
    assert saving-(2*d).bit_length()-12 > 32*t
    print("r10 rounded scale guards at bit length 2^800+37, maximum depth", depth)


def round_ten():
    """Cost of listed rows under the proposed change of field. Transfer remains open."""
    k, b, t, slack = map(F, ("1.24", ".82", ".64", ".0001"))
    ratio, shrink, scalar, trials = map(F, (".65", ".29", ".7071", ".7072"))
    price, m = scalar+trials, 128
    assert 2*scalar*trials > 1
    h = (F(1,2)+F(1,100*m))*3*k*t*t/2
    g = (b+2/(3*k*b)+3*slack)/(2*b-k/3)
    rows, margins, mean = lane_bounds(k,k,b,b,g,g,h,h,slack,ratio=ratio,shrink=shrink,
                                      mean_rate=slack/k,top_price=price,sparse_backend=True,
                                      near_height=(0,0))
    nodes = [i*t/m for i in range(1,m+1)]
    cost = 2/(9*t*t)+price*t*(F(2,3)+F(1,2*m)-F(1,6*m*m))
    masses = [3*price*t/m]*(m-1) + [3*(cost-price*t)]
    assert min(masses) > 0 and sum(3*w*w*a/2 for w,a in zip(nodes,masses)) == 1
    tail = F(0)
    for w,a in reversed(list(zip(nodes,masses))):
        tail += a
        assert b+slack+tail/3+price*w == b+slack+cost
    rows.update({"private screens": b+slack+cost, "shape draws": b+slack+tail/3,
                 "admissions": b+slack, "short probes": F(0), "retained signs": b,
                 "expanded signs": 2*b})
    assert mean == slack and min(margins.values()) > 0
    assert max(rows.values()) == rows["raw near"] == F(56275187,28520000)
    assert rows["private screens"] == F(9075898051,4608000000)
    for name,value in rows.items():
        print("r10 separate-field rows only", name, value)
    print("r10 transition unpriced; factoring coefficient", F(21546302153,10**10))
    finite_near_scale(k,b,g,h,ratio,shrink)
    finite_image_support()
    finite_form_changes()


def finite_boundary():
    """Check the modular splice on two irreducible cubic forms, including inverse signs."""
    modulus = 17 * 19
    records = ((5, 3, (-1, -15, 12, 1), 4, 11, 5*887),
               (11, 8, (-3, -13, 10, 1), 1, 3, 3*5**2))
    images = []
    for qden, root_num, coeff, a, den, norm in records:
        def evaluate(x, y):
            return sum(c*x**(3-i)*y**i for i, c in enumerate(coeff))
        assert evaluate(root_num, qden) == modulus
        assert coeff[0] % 2 and evaluate(0, 1) % 2 and evaluate(1, 1) % 2
        assert evaluate(a, den) == norm and gcd(a, den) == 1
        assert root_num*den - qden*a == 13
        public_root = root_num * pow(qden, -1, modulus) % modulus
        assert evaluate(public_root, 1) % modulus == 0
        images.append((a-den*public_root) % modulus)
    old, aux = images
    parent = 887
    assert all(parent % i for i in range(2, isqrt(parent)+1))
    slope = 4*pow(11, -1, parent) % parent
    assert (-slope**3-15*slope**2+12*slope+1) % parent == 0
    assert gcd(56025, parent) == 1 and 4435 % parent**2 != 0
    # An upstream old atom at (81,1) has the same unique ideal to odd order.
    upstream_norm = -81**3-15*81**2+12*81+1
    assert slope == 81 and upstream_norm == -709*parent
    assert (upstream_norm*4435) % parent**2 == 0
    assert (upstream_norm*4435) % parent**3 != 0 and 75 % parent != 0
    for exponent in (-3, -1, 1, 2):
        # The rational 13 is replaced by -11 times the auxiliary image.
        correction = 5 * pow(11, -1, modulus) % modulus
        assert pow(correction, exponent, modulus) * pow(old, exponent, modulus) * pow(
            aux, -exponent, modulus) % modulus == 1
    # Exercise nonunique products in the widened rational numerator sieve.
    smooth = [1]
    for prime in (2, 3, 5, 7, 11, 13):
        previous = tuple(smooth)
        power = prime
        while power <= 175:
            smooth.extend(u*power for u in previous if u*power <= 175)
            power *= prime
    from collections import Counter
    products = Counter(w*b for w in smooth for b in (7, 11, 13))
    assert max(products.values()) > 1
    assert sum(v*v for v in products.values()) <= max(products).bit_length()*sum(products.values())
    # G.5 at M=52, V=18 gives denominator primes 11,13 and 59 <= w <= 117.
    # Compare counting in unit classes with enumerating primitive lattice points.
    numerators = {w for w in smooth if 59 <= w <= 117}
    qden = 43
    populations = 0
    for root_num in range(27, 40):
        for h in (7, 11, 13, 17):
            for s in range(h):
                if (root_num-qden*s) % h == 0:
                    continue
                pairs = {(w, den) for w in numerators for den in (11, 13)
                         if (w*den) % h and (w-(root_num-qden*s)*den) % (qden*h) == 0}
                direct = {(root_num*den-qden*a, den) for den in (11, 13) for a in range(1, den)
                          if den != h and gcd(a, den) == 1 and (a-s*den) % h == 0
                          and root_num*den-qden*a in numerators}
                assert pairs == direct
                populations += len(pairs)
    assert populations > 0
    print("r11 cubic splice: old ideal", (parent, slope), "rational prime", 13,
          "auxiliary norm", 75, "maximum test convolution multiplicity", max(products.values()),
          "unit-class incidences", populations)


def round_eleven():
    """Resolve old ideals in the old field, then clear its enlarged rational base."""
    k, b, t, slack = map(F, ("1.24", ".82", ".64", ".0001"))
    ratio, shrink, theta, g, aux_width = map(F, (".65", ".29", "1.6", "1.31", "1.61"))
    price, m = F(".7071")+F(".7072"), 128
    nodes = [i*t/m for i in range(1, m+1)]
    z = [3*k*w*w/2 for w in nodes]
    widths = [(F(1, 2)+F(1, 100*m))*u for u in z]
    h = widths[-1]
    rows, margins, mean = lane_bounds(k,k,b,b,g,g,h,h,slack,ratio=ratio,shrink=shrink,
                                      mean_rate=slack/k,top_price=price,sparse_backend=True,
                                      near_rational_cutoff=theta)
    rat = 1/(3*k*b)
    old_a = k*g/3+(1+2*h)*rat
    old_j = old_a+rat/theta
    aux_a = k*aux_width/3+rat
    aux_j = aux_a+rat
    margins.update({
        "near ratio monotone": shrink*(g+(1+2*h)/(k*k*b))-S,
        "numerator after removing modulus multiples": b-rat/theta,
        "old mean after two allowances": mean,
        "auxiliary mean after two allowances": (2*aux_width-theta)*b-aux_j-2*slack,
        "auxiliary G.18": (2*aux_width-theta)*b-rat,
        "auxiliary denominator above parents": aux_width-theta,
        "auxiliary G.38": (15*(1+aux_width*b*k*k)-33)/(32*k**3),
        "auxiliary G.32": aux_width*b/k,
        "auxiliary point floor": F(36,25)*k-aux_a-slack,
        "auxiliary joint floor": F(25,12)*k-aux_j-slack,
    })
    p17 = min((15*(1+v-u)-33*ratio*v)/32 for u,v in zip(z,widths))
    assert p17 == F(34837203,10**9) and margins["G.12"] == F(213369303,10**9)
    margins["G.17 bandwise"] = p17
    assert min(margins.values()) > 0
    private = 2/(9*t*t)+price*t*(F(2,3)+F(1,2*m)-F(1,6*m*m))
    masses = [3*price*t/m]*(m-1)+[3*(private-price*t)]
    assert min(masses) > 0 and sum(u*a/k for u,a in zip(z,masses)) == 1
    tail = 0
    for w, a in reversed(list(zip(nodes,masses))):
        tail += a
        assert tail/3+price*w == private
    rows.update({"private screens": b+slack+private, "shape draws": b+slack+tail/3,
                 "admissions": b+slack, "auxiliary raw": b+2*slack+aux_j,
                 "roughness test": theta*b,
                 "field bank and short probes": F(0), "retained signs": b, "expanded signs": 2*b})
    claim = F(40878769,19065000)
    assert rows["raw near"] == b+2*slack+old_j == max(rows.values()) == claim
    assert rows["auxiliary raw"] == F(8164847,3813000)
    assert F(429,200)-claim == F(1957,2383125)
    for name,value in rows.items():
        print("r11", name, value)
    for name,value in margins.items():
        print("r11 margin", name, value)
    # Rounding at both sides of the moving split and on every actual path.
    n = 2**800+37
    mb = n.bit_length()
    lo, hi = 0, 1 << ((mb+2)//3+1)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**3*mb < k**3*n:
            lo = mid
        else:
            hi = mid
    d = hi+(hi % 2 == 0)
    eb = ceil(b*d*mb/k)
    ec = ceil(theta*eb)
    lmu = F(n,d)
    cutoff = isqrt(d)*eb
    vlog = ceil(aux_width*eb)
    assert vlog > ec+6 and ec < n//2
    assert 4*cutoff-2*vlog > 12*mb
    assert 2*vlog-ec-ceil((aux_j+slack)*d*mb/k) > slack*d*mb/k
    high_log = ceil(h*lmu)
    max_depth = 0
    def check_step(e):
        w = ceil(g*eb+S*e)
        child = eb+int(shrink*e)
        assert child+6 <= w <= high_log and child < eb+e
        alg = k*(lmu+2*high_log+d*w+d+32*mb)/(3*d*child)
        rational = rat*(1+w/(lmu-2))
        allowed = k*S/(3*shrink) + rat*(1+S*ratio*h)
        if e <= cutoff:
            rational /= theta
            allowed = old_j
        assert alg+rational < allowed+slack
        assert 2*w-eb-e-ceil((allowed+slack)*d*mb/k) > slack*d*mb/k
        return child-eb
    for e in (1, cutoff, cutoff+1):
        check_step(e)
    for v in widths:
        e = int(ratio*v*lmu)-eb
        depth = 1
        while e > 0:
            e = check_step(e)
            depth += 1
        max_depth = max(max_depth, depth)
    print("r11 paths", m, "maximum depth", max_depth, "claimed coefficient", claim)
    finite_boundary()


def reject_chain_intervals(c, intervals):
    """Exclude the supplied base intervals under the necessary chain inequalities."""
    unit = F(1, 10**15)  # grid used by sqrt_above
    price_lower = sqrt_above(F(2))-unit
    anchor = F(".59472")
    value = 2/(9*anchor**2) + 2*price_lower*anchor/3
    slope = 2*price_lower/3 - 4/(9*anchor**3)
    assert slope < 0 and price_lower**2 < 2
    assert (c/2)**2 < 8*c/9 and c > 1+F(1,4)
    pending = [(bl, bh, 0) for bl, bh in intervals]
    leaves = depth = 0
    while pending:
        bl, bh, level = pending.pop()
        j_high = c-bl
        a_high = F(9,2)*bh*j_high**2
        d_low = (c-bh)/bh
        u = F(1)
        if a_high/2-d_low > 1:
            linear = a_high-d_low-1
            disc = linear**2-4*d_low
            assert disc > 0 and linear > 0
            u = (linear+sqrt_above(disc))/2
        height = 2*bh*j_high - F(2,3)*(sqrt_above(2*c*(1+1/u))-unit)
        if height <= 0 or value+slope*(sqrt_above(height)-anchor) > j_high:
            leaves += 1
            depth = max(depth, level)
            continue
        assert level < 32, (bl,bh)
        mid = (bl+bh)/2
        pending.extend(((bl,mid,level+1),(mid,bh,level+1)))
    return leaves, depth


def bridge_chain_floor():
    c = F("2.01789")
    leaves, depth = reject_chain_intervals(c, [(F(1,4), c-1)])
    assert (leaves,depth) == (1862,18)
    print("r12 excluded bridge-chain budget", c, "closed intervals", leaves, "maximum depth", depth)


def finite_chain_identity():
    """A quintic sends 7 to two occurrences of 7, each cleared by a cubic."""
    modulus = 323
    images = []
    for d, r, q, a, den, u, ell, multiple, norm in (
            (5,8,11,3,47,(-4,3),(16,-1),10267550743,3**11),
            (3,3,5,10,19,(2,-1),(2,-1),1,15)):
        def form(x,y):
            z, v = u[0]*x+u[1]*y, q*x-r*y
            return (modulus*z**d + z**(d-2)*v*v + v**d
                    + 2*multiple*v*(ell[0]*x+ell[1]*y)**(d-1))
        assert abs(u[0]*(-r)-u[1]*q) == 1
        # In the unimodular coordinates the reduction is X^d+X^(d-2)+1.
        binary = (1 << d) | (1 << (d-2)) | 1
        assert all(binary_divmod(binary,f)[1] for f in range(2,1 << (d//2+1)))
        root = r*pow(q,-1,modulus) % modulus
        assert form(r,q) == modulus and form(a,den) == norm and gcd(a,den) == 1
        assert form(root,1) % modulus == 0
        deriv = (form(root+modulus,1)-form(root,1))//modulus
        assert gcd(form(1,0)*deriv,modulus) == 1
        atom = (a-den*root) % modulus
        assert -q*atom % modulus == (r*den-q*a) % modulus
        images.append(atom)
    upper, lower = images
    assert -11*upper % modulus == 7**3 % modulus
    assert -5*lower % modulus == 7
    for e in (-3,-1,1,2):
        assert (pow(-11,e,modulus)*pow(upper,e,modulus)
                *pow(-5,-2*e,modulus)*pow(lower,-2*e,modulus)) % modulus == pow(7,e,modulus)
    print("r12 repeated label 7: quintic norm", 3**11, "two cubic norms 15; four signed powers")


def finite_aux_counts():
    """Single-parent cell counts when the three prime ranges overlap."""
    from collections import Counter
    q, m, width, parents = 53, 64, 24, (7,11,13,17,19)
    denominators = (13,17)
    def smooth(u):
        for p in (2,3,5,7,11,13,17):
            while u % p == 0:
                u //= p
        return u == 1
    observed = 0
    multiplicity = 0
    for p in parents:
        dens = [den for den in denominators if den != p]
        lo, hi = (m*width+16*p-1)//(16*p), m*width//(8*p)
        nums = [u for u in range(lo,hi+1) if smooth(u)]
        products = Counter(u*den for den in dens for u in nums)
        multiplicity = max(multiplicity, max(products.values(),default=0))
        for r in range(m//2+1,3*m//4+1):
            for left, right in ((lo,hi),(lo,(lo+hi)//2),((lo+hi)//2+1,hi)):
                residue = {(u,den) for den in dens for u in nums if left <= u <= right
                           and (p*u-r*den) % q == 0}
                direct = {((r*den-q*a)//p,den) for den in denominators for a in range(1,den)
                          if gcd(a,den) == 1 and den % p and (r*den-q*a) % p == 0
                          and left <= (r*den-q*a)//p <= right and smooth((r*den-q*a)//p)}
                assert residue == direct
                observed += len(direct)
    assert observed > 0 and multiplicity >= 2
    print("r12 individual-parent full and half cells",observed,"incidences; product multiplicity",multiplicity)


def rounded_chain_degree(n, coefficient):
    """Least eligible odd degree for the finite rational and bridge boxes."""
    mb = n.bit_length()
    target = coefficient**3*n
    lo,hi = 0,2
    while hi**3*mb < target:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3*mb < target:
            lo = mid
        else:
            hi = mid
    d = max(3,hi+(hi % 2 == 0))
    assert (d == 3 or (d-2)**3*mb < target) and target <= d**3*mb
    return d


def finite_chain_scales(k,b,g,h,q0,r,u,stages,slack,old_j,joint,m,local_root_budget=False,
                        ideal_levels=0):
    n = 2**800+37
    mb = n.bit_length()
    d = rounded_chain_degree(n,k)
    scale = F(d*mb,k)
    eb = ceil(b*scale)
    for parent,child,ka,ga in stages:
        da = rounded_chain_degree(n,ka)
        local_scale = F(da*mb,ka)
        sigma_bits = 4*isqrt(da)*eb
        mlog = F(n,da)
        w, yp, yc = ceil(ga*eb), ceil(parent*eb), ceil(child*eb)
        assert w > eb+6 and 2*w > yp and yc < yp and yp+2 < mlog
        assert sigma_bits > 2*w+20*mb and sigma_bits < mlog
        xlog = mlog+sigma_bits+da*w+32*mb+da
        rat = 1/(3*ka*b)
        algebraic = ka*xlog/(3*da*eb)
        rational = rat*(1+(w+1)/(mlog-2))/child
        assert algebraic+rational < joint+slack/4
        assert 2*w-yp-ceil((joint+slack)*local_scale) >= slack*local_scale
        assert 15*(mlog+da*(w-1)) > 33*(mlog+3*w+yp)+32*da
        assert 2*xlog < n-1 and yp*2 < n-1
    ml = F(n,d)
    split = isqrt(d)*eb
    old_rat = 1/(3*k*b)
    def step(excess):
        w = ceil(g*eb+S*excess)
        nxt = eb+int(r*excess)
        assert nxt+6 <= w <= ceil(h*ml) and nxt < eb+excess
        a = k*(ml+2*ceil(h*ml)+d*w+d+32*mb)/(3*d*nxt)
        rat = old_rat*(1+w/(ml-2))
        allowed = k*S/(3*r)+old_rat*(1+S*q0*h)
        if excess <= split:
            rat /= u
            allowed = old_j
        assert a+rat < allowed+slack and 2*w-eb-excess-ceil((allowed+slack)*scale) > slack*scale
        return nxt-eb
    for e in (1,2,split-1,split,split+1):
        step(e)
    # Integer endpoint enclosures cover every private band on this input.
    # Use the two bounds on log_2 M to avoid constructing N or M.
    ml_low = (n-1)//d-1
    v = h/(m*m)
    z = v/(F(1,2)+F(1,100*m))
    pr, ch, wl, wu = z*ml, q0*v*ml, v*ml_low, v*ml
    # The sibling gap f*i^2-(i-1)^2 is at least f. The period
    # guard is affine in i^2. These endpoint tests include rounding.
    f = 1-F(1,2*m)
    assert min(f*pr, f*pr-wu, f*pr-ch, pr/(2*m), 2*wl-pr) > 3
    assert ml_low > m*m*pr and ch > eb+2 and wl-ch > 7
    ep_num, ep_den = (255,513) if local_root_budget else (15,33)
    assert min(ep_num*ml_low,ep_num*ml_low+(ep_num*(wl-pr)-ep_den*ch)*m*m) > 0
    bands = range(1,m+1) if m <= 65536 else (1,2,m//8,m//2,m-1,m)
    for i in bands:
        previous = pr.numerator*(i-1)**2//pr.denominator
        i2 = i*i
        parent = pr.numerator*i2//pr.denominator
        lower = -(-(2*m-1)*parent//(2*m))
        child = ch.numerator*i2//ch.denominator
        low_width = -(-wl.numerator*i2//wl.denominator)
        high_width = -(-wu.numerator*i2//wu.denominator)
        assert max(previous,high_width,child) < lower < parent < min(2*low_width,ml_low)
        assert eb < child <= low_width-6 and ep_den*child < ep_num*(ml_low+low_width-parent)
    depths = []
    for i in (1,2,m//8,m//2,m-1,m):
        excess = int(q0*h*ml*i*i/(m*m))-eb
        depth = 1
        while excess > 0:
            depth += 1
            excess = step(excess)
        depths.append(depth)
    print("rounded auxiliary degrees",len(stages),"top boxes replayed",len(bands),"sampled old path depths",depths)
    if local_root_budget:
        first = int(q0*h*ml)
        second = eb+int(r*(first-eb))
        log_sigma_lower = 2*int(h*ml_low)
        # The maximum path starts at first. Its first update contributes
        # second to the conditional modulus; subsequent ceilings decrease.
        depth_bound = max(depths)+2
        # The auxiliary depth is separately included in the moment exponent.
        moment = (depth_bound+ideal_levels+10)**3
        assert log_sigma_lower-2*first-second > 20*moment**2*d*mb
        log_sigma_upper = 2*ceil(h*ml)+10*mb+4
        assert log_sigma_upper < 3*first


R20_RESIDUAL_TIMER = (F("1.946427657089792817269"), F("1.947"))


def ordered_private_rows(k, b, top, slack, bands, price, stops, residual_timer,
                         first_share=F(1, 2)):
    """Price each test at the start of its own prefix in (113)--(116)."""
    first_end, second_start, second_end = stops  # second_start is excluded
    assert 0 < first_end < second_start < second_end < bands
    step = top / bands
    rebate = price * step

    def squares(i):
        return i * (i + 1) * (2 * i + 1) // 6

    low_squares = (squares(first_end), squares(second_end) - squares(second_start))
    shares = (first_share, 1-first_share)
    residuals = [share - F(9, 2)*rebate*step**2*q for share, q in zip(shares, low_squares)]
    tails = [2*mu/(9*top**2) for mu in residuals]
    for share, mu, tail, q in zip(shares, residuals, tails, low_squares):
        assert 0 < mu < share < 1
        assert F(9, 2)*(rebate*step**2*q + tail*top**2) == share
    low_counts = (first_end, second_end - second_start)
    first_tail, second_tail = tails
    total = sum(low_counts)*rebate + sum(tails)
    # K/d tends to 3*total/k. The hard-input cutoff bounds omega(N)/d.
    top_exponent = 3*k*top**2/2
    assert 3*total/k - 1/top_exponent > 2
    # Uniform minimum z and alpha for the H.18 central offsets on both lists.
    assert 3*k*step**2/2 > F(1, 2**40)
    assert 6*min(rebate, *tails)/k > F(1, 2**17)
    inner, timer = residual_timer
    assert timer > inner
    first_upper, second_upper = [dyadic_root_above(mu, 3) for mu in residuals]
    offset = b + slack
    first_residual_work = low_counts[1]*rebate + sum(tails) + timer*first_upper
    second_ecm_work = (second_end + 1)*rebate + second_tail
    rows = {
        "shape draws": offset + total,
        "first lower harvest": offset + total + rebate,
        "first residual": offset + first_residual_work,
        "second lower harvest": offset + second_ecm_work,
        "second residual": offset + second_tail + timer*second_upper,
        "admissions": offset,
        "small-divisor split batch": F(201, 100)*top,
    }
    # Check both endpoints of each affine arrival law, including the join.
    for i in (1, first_end):
        assert offset + total - (i-1)*rebate + i*rebate == rows["first lower harvest"]
    for i in (second_start + 1, second_end):
        pending = second_tail + (second_end-i+1)*rebate
        assert offset + pending + i*rebate == rows["second lower harvest"]
    assert total - first_end*rebate - first_tail == second_tail + low_counts[1]*rebate
    print("ordered residual sizes, cube-root ceilings", residuals, first_upper, second_upper)
    return rows


def chain_witness(k,b,t,slack,claim,m,scalar,trials,tiers,grid,label,*,old_cutoff=None,
                  split_race=False,q0=F(".64"),local_root_budget=False,ideal_levels=0,
                  recursive_tail=None, residual_timer=R20_RESIDUAL_TIMER, ordered_stops=None,
                  first_share=F(1, 2)):
    r = F(".32")
    assert 2*scalar*trials > 1
    price = scalar+trials
    joint = claim-b-2*slack
    child = F(1)
    stages = []
    aux_margins = {}
    for j in range(1,tiers+1):
        ka = 2*(1+1/child)/(3*b*joint)
        ga = 3*joint/(2*ka)
        parent = F((grid*(2*ga-(joint+3*slack)/b))//1,grid)
        assert parent > child and ga > 1 and 2*ga > parent
        ra = 1/(3*ka*b)
        aa = ka*ga/3+ra
        assert aa+ra/child == joint
        gaps = {
            "mean after two allowances": (2*ga-parent)*b-joint-2*slack,
            "G.18 area": (2*ga-parent)*b-ra/child,
            "period L": (15*(1+ga*b*ka**2)-33)/(32*ka**3),
            "endpoint L": ga*b/ka,
            "G.57": F(15,4)-1/ka**3,
            "point floor": F(36,25)*ka-aa-slack,
            "joint floor": F(25,12)*ka-joint-slack,
        }
        assert gaps["mean after two allowances"] >= slack and min(gaps.values()) > 0
        for name, value in gaps.items():
            aux_margins[name] = min(value,aux_margins.get(name,value))
        stages.append((parent,child,ka,ga))
        print(label,"tier",j,"input/output",parent,child,"degree/width",ka,ga)
        child = parent
    u = child if old_cutoff is None else old_cutoff
    assert u >= child
    h = (F(1,2)+F(1,100*m))*3*k*t*t/2
    rat = 1/(3*k*b)
    g = (b+rat*(1+2*h+1/u)+3*slack)/(2*b-k/3)
    old_j = k*g/3+rat*(1+2*h+1/u)
    rows, margins, mean = lane_bounds(k,k,b,b,g,g,h,h,slack,ratio=q0,shrink=r,
                                      mean_rate=slack/k,top_price=price,sparse_backend=True,
                                      near_rational_cutoff=u,local_root_budget=local_root_budget)
    assert mean == slack and min(margins.values()) > 0
    assert r*(g+(1+2*h)/(k*k*b)) > S and b > rat/u
    z = 3*k*t*t/2
    f = 1-F(1,2*m)
    assert max(h,q0*h) < f*z < z < min(2*h,1)
    assert 2*m-1-F(m,2) > 0
    assert margins["G.17"] > 0 and 1+h-z >= 1-h
    rows.update({"short probe setup":F(0),"retained signs":b,"expanded signs":2*b})
    if split_race:
        rows["small-divisor split batch"] = F(0)
    else:
        rows["roughness sweep"] = u*b
    if ordered_stops is not None:
        assert recursive_tail is None and split_race
        rows.update(ordered_private_rows(k,b,t,slack,m,price,ordered_stops,residual_timer,
                                         first_share))
    else:
        step = t/m
        low_count = m-1 if recursive_tail is None else recursive_tail
        assert 1 <= low_count < m
        squares = low_count*(low_count+1)*(2*low_count+1)//6
        interior = 3*price*step
        last = (F(2,3)-step**2*interior*squares)/t**2
        private = last/3+price*(low_count+1)*step
        assert min(interior,last) > 0 and 3*(step**2*interior*squares+t*t*last)/2 == 1
        rows.update({"private screens":b+slack+private,"shape draws":b+slack+(low_count*interior+last)/3,
                     "admissions":b+slack})
        if recursive_tail is not None:
            mu = 3*last*t*t/4
            inner_coefficient, residual_slice = residual_timer
            assert 0 < mu < F(1,2) and inner_coefficient < residual_slice
            rows["residual factorization"] = b+slack+last/3+residual_slice*dyadic_root_above(mu,3)
            print(label,"top mass",last,"residual log-size fraction",mu)
        assert rows["shape draws"]+price*step == rows["private screens"]
    assert rows["raw near"] == b+2*slack+old_j
    assert max(value for name,value in rows.items() if name != "auxiliary raw") < claim
    if tiers:
        rows["auxiliary raw"] = b+2*slack+joint
        assert rows["auxiliary raw"] == claim
    for name,value in rows.items():
        print(label,name,value)
    for name,value in aux_margins.items():
        print(label,"least auxiliary margin",name,value)
    finite_chain_scales(k,b,g,h,q0,r,u,stages,slack,old_j,joint,m,local_root_budget,ideal_levels)
    return child, rows


def round_twelve():
    k,b,t,slack,claim = map(F,("1.2023",".82889",".59472","1e-8","2.0179"))
    m = 65536
    scalar,trials = F(".70710678"),F(".70710679")
    u, _ = chain_witness(k,b,t,slack,claim,m,scalar,trials,30,10**10,"r12")
    assert u == F(21811526577,10**10) and claim-F("2.01789") == F(1,10**5)
    symbolic_tuple_guards(k,t,m,s=2**24,z_bits=34,mass_bits=19,price=scalar+trials)
    finite_chain_identity()
    finite_aux_counts()
    bridge_chain_floor()
    print("r12 claimed coefficient",claim)


@dataclass(frozen=True)
class ClosedInterval:
    """Closed rational enclosures for the derivatives in section 17."""
    lo: F
    hi: F

    def __post_init__(self):
        assert self.lo <= self.hi

    @staticmethod
    def bounds(x):
        return (x.lo,x.hi) if isinstance(x,ClosedInterval) else (F(x),F(x))

    def __add__(self, x):
        l,h = self.bounds(x)
        return ClosedInterval(self.lo+l,self.hi+h)

    __radd__ = __add__

    def __neg__(self):
        return ClosedInterval(-self.hi,-self.lo)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        l,h = self.bounds(x)
        products = (self.lo*l,self.lo*h,self.hi*l,self.hi*h)
        return ClosedInterval(min(products),max(products))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo*self.hi > 0
        return ClosedInterval(1/self.hi,1/self.lo)

    def __truediv__(self, x):
        return self * ClosedInterval(*self.bounds(x)).reciprocal()

    def __rtruediv__(self, x):
        return self.reciprocal()*x


def chain_contact(c,x):
    """G, its first two x derivatives and its partial budget derivative."""
    j = 4/(9*x*x)+2*x/3
    b = c-j
    jp = F(2,3)-8/(9*x*x*x)
    jpp = 8/(3*x*x*x*x)
    height = 2*b*j-x*x/2
    hp = 2*(b-j)*jp-x
    hpp = 2*(b-j)*jpp-4*jp*jp-1
    y = 9*height*height/(8*c)
    yp = 9*height*hp/(4*c)
    ypp = 9*(hp*hp+height*hpp)/(4*c)
    d = j/b
    dp = c*jp/(b*b)
    dpp = c*(jpp+2*jp*jp/b)/(b*b)
    a = F(9,2)*b*j*j
    ap = F(9,2)*(2*b-j)*j*jp
    app = F(9,2)*((2*b-j)*j*jpp+(2*b-4*j)*jp*jp)
    gy = (2*y-1)*d-a+1
    g = (y-1)*(d*y-a)+y
    gx = gy*yp+(y-1)*(dp*y-ap)
    gxx = gy*ypp+2*d*yp*yp+2*yp*((2*y-1)*dp-ap)+(y-1)*(dpp*y-app)
    yc = 9*height*(4*c*j-height)/(8*c*c)
    gc = gy*yc+(y-1)*(-j*y/(b*b)-F(9,2)*j*j)
    return g,gx,gxx,gc,(b,j,height,y,a,d)


def round_thirteen():
    low,high = F("2.017895735481803"),F("2.017895735481804")
    cbox = ClosedInterval(low,high)
    ca = F("2.0179")
    bl,bh = F(".825"),F(".833")
    print("r13 exterior base exclusions",reject_chain_intervals(ca,[(F(1,4),bl),(bh,ca-1)]))
    xl,xh = F(".83"),F(".85")
    assert 4/(9*xl*xl)+2*xl/3 > high-bl > low-bh > 4/(9*xh*xh)+2*xh/3
    assert xh**3 < F(4,3)  # private charge is strictly decreasing here
    for i in range(100):
        box = ClosedInterval(xl+(xh-xl)*i/100,xl+(xh-xl)*(i+1)/100)
        _,_,curvature,change,(_,_,height,y,a,d) = chain_contact(cbox,box)
        assert curvature.lo > 10 and change.hi < -5
        assert height.lo > 0 and y.lo > 1 and y.hi < 2 and a.lo/2-d.hi > 1
    rootbox = ClosedInterval(F(".84105578"),F(".84105579"))
    assert chain_contact(cbox,rootbox.lo)[1].hi < 0 < chain_contact(cbox,rootbox.hi)[1].lo
    anchor = F(".841055785391258")
    g,gx,*_ = chain_contact(low,anchor)
    assert g-gx*gx/20 > 0 and chain_contact(high,anchor)[0] < 0
    # At the unique contact, every omitted ledger guard has strict room.
    *_,(b,j,_,y,_,_) = chain_contact(cbox,rootbox)
    u = 1/(y-1)
    a = F(9,2)*b*j*j
    lower_root = j/(b*u)
    contraction = a/((1+u)*(1+u))
    assert F(".65") < lower_root.lo <= lower_root.hi < F(".66")
    assert F(".52") < contraction.lo <= contraction.hi < F(".53")
    # Replay the projective identity on a rational map with two known roots.
    v = F(1)
    for depth in range(65):
        assert (2-v)/(v-F(2,3)) == 3*F(5,9)**depth
        v = 5*v/(1+v)-F(4,3)
    rad = 2*y/cbox
    k = ClosedInterval(sqrt_above(rad.lo)-F(1,10**15),sqrt_above(rad.hi))
    sqrt2 = sqrt_above(F(2))
    t = rootbox/ClosedInterval(sqrt2-F(1,10**15),sqrt2)
    h = 3*k*t*t/4
    rat = 1/(3*k*b)
    width = (b+rat*(1+2*h+1/u))/(2*b-k/3)
    q0,r = F(".64"),F(".32")
    for endpoint in (u.lo,u.hi):
        rows,_,_ = lane_bounds(k.lo,k.hi,b.lo,b.hi,width.lo,width.hi,h.lo,h.hi,F(0),
                               ratio=q0,shrink=r,mean_rate=F(0),top_price=sqrt2,
                               sparse_backend=True,near_rational_cutoff=endpoint)
        assert max(v for key,v in rows.items() if key != "raw near") < low
    assert r*(width+(1+2*h)/(k*k*b)).lo > S and (b-rat/u).lo > 0
    assert 2*h.hi < 1 and (b*u).hi < low and 2*b.hi < low
    assert j.lo > sqrt2*t.hi and u.lo > 1
    # All output ceilings from 1 through the fixed point, without interval loss
    # in the identity g_aux*b*k_aux^2 = 1+1/u_child.
    child = ClosedInterval(F(1),u.hi)
    ka = 2*(1+1/child)/(3*b*j)
    ga = 3*j/(2*ka)
    aa = j/2+1/(3*ka*b)
    assert ga.lo > 1 and 15*(2+1/u.hi) > 33 and F(15,4)*ka.lo**3 > 1
    assert aa.hi < F(36,25)*ka.lo and j.hi < F(25,12)*ka.lo
    print("r13 contact isolator",low,high,"100 curvature boxes; all limiting guards passed")
    # One finite, rational fixed program for the upper isolating endpoint.
    k,b,t = map(F,("1.20230915624015604",".828890696501763202",".594716249206336031"))
    scalar = F(".70710678118654752441")
    m = 2**58
    u,rows = chain_witness(k,b,t,F("1e-19"),high,m,scalar,scalar,64,10**24,"r13")
    symbolic_tuple_guards(k,t,m,s=2**70,z_bits=120,mass_bits=60,price=2*scalar)
    assert u == F(2181111311575699503276163,10**24)
    assert high-rows["private screens"] > F("2.4e-16")
    assert high-rows["raw near"] > F("4.8e-16")
    print("r13 final input ceiling",u,"finite rational bound",high,
          "improvement",ca-high)
    for key in ("raw near","private screens"):
        print("r13 headroom",key,high-rows[key])


def fixed_parent_cells():
    """Recover each divided numerator in its two congruences, including unit masks."""
    from collections import Counter
    Q, M, V = 101, 106, 36
    denoms = (19, 23)
    def smooth(u):
        for ell in (2, 3, 5, 7, 11):
            while u % ell == 0:
                u //= ell
        return u == 1
    total = masked = energy_checks = 0
    for p in (13, 17):
        low, high = ceil(F(M*V,16*p)), M*V//(8*p)
        for q in (5, 7, 11):
            mod = Q*q
            for first,last in ((low,high),(low,(low+high)//2),((low+high)//2+1,high)):
                nums = [u for u in range(first,last+1) if smooth(u) and u % q]
                masked += sum(smooth(u) and u % q == 0 for u in range(first,last+1))
                products = Counter(u*den for u in nums for den in denoms)
                assert sum(h*h for h in products.values()) <= (high*V).bit_length()*len(nums)*len(denoms)
                energy_checks += 1
                images = set()
                for r in range(M//2+1,3*M//4+1):
                    for root in range(q):
                        if (r-Q*root) % q == 0:
                            continue
                        t = (r-Q*root)*pow(p,-1,mod) % mod
                        assert t not in images
                        images.add(t)
                        transformed = {(u,den) for den in denoms for u in nums if (u-t*den) % mod == 0}
                        direct = set()
                        for den in denoms:
                            for a in range(1,den):
                                w = r*den-Q*a
                                if (a-root*den) % q or w % p or not p*first <= w <= p*last:
                                    continue
                                if gcd(a,den)==1 and smooth(w//p):
                                    direct.add((w//p,den))
                        assert direct == transformed
                        total += len(direct)
    assert total and masked
    print("r14 fixed-parent incidences across full/half cells",total,"masked multiples",masked,
          "energy tests",energy_checks)


def fixed_parent_identity():
    """One rational entry and its actual degree-one ideal cleanup in a cubic."""
    def form(x,y):
        return x**3-x*y*y+y**3
    N,Q,r = 557*6367,179,111
    p,q = 173,61
    assert form(r,Q) == N and gcd(Q*23,N) == 1
    # T^3+T+1 has no binary root; the integral cubic has discriminant -23.
    assert all(form(x,1) % 2 for x in (0,1)) and 23 % q
    root = r*pow(Q,-1,N) % N
    assert form(root,1) % N == 0 and gcd(3*root**2-1,N) == 1
    points = ((29,53),(27,83))
    norms = [form(a,b) for a,b in points]
    assert norms == [5*7*43*q,17**2*23*q]
    labels = [a*pow(b,-1,q) % q for a,b in points]
    assert labels[0] == labels[1] and form(labels[0],1) % q == 0
    atoms = [(a-b*root) % N for a,b in points]
    for (a,b),atom in zip(points,atoms):
        assert gcd(a,b) == gcd(atom,N) == 1 and (-Q*atom-r*b+Q*a) % N == 0
    w,d = (r*b-Q*a for a,b in points)
    assert w == 4*p and d == 2**2*3*5*73 and (norms[0]*norms[1]) % q**3 != 0
    unit = Q**2*pow(4*d,-1,N)*atoms[0]*atoms[1] % N
    for exponent in (-3,-1,1,2):
        assert pow(unit,exponent,N) == pow(p,exponent,N)
    print("r14 cubic: prime 173, common ideal",q,"at residue",labels[0],"lower demand 73")


def round_fourteen():
    k,b,t,slack,claim = map(F,("1.18",".774",".569",".0001","1.998"))
    v,h,ka,gt,gc = map(F,("2.58","1.50","1.05","2.90","1.55"))
    m = 1024
    scalar = F(".70711")
    u,rows = chain_witness(k,b,t,slack,claim,m,scalar,scalar,12,10**6,"r14",old_cutoff=v)
    assert u == F(1604370,10**6) and 1 < h < u < v < gt
    bridge_boxes("r14",k,b,u,v,h,ka,gt,gc,slack,claim,rows)
    assert rows["roughness sweep"] == F("1.99692")
    symbolic_tuple_guards(k,t,m,s=2**20,z_bits=22,mass_bits=11,price=2*scalar)
    fixed_parent_cells()
    fixed_parent_identity()
    assert F(504473933870451,250000000000000)-claim == F(4973933870451,250000000000000)
    print("r14 fixed rational coefficient",claim)


def bridge_boxes(label,k,b,u,v,h,ka,gt,gc,slack,claim,rows,*,row_prefix=""):
    assert 1 < h < u < v < gt and gc > h
    R = 1/(3*ka*b)
    rational = R/u
    assert b > rational and F(15,4)*ka**3 > 1
    surpluses = []
    for role,width,output,parent_area in (("entry",gt,h,v+h),("cleanup",gc,F(1),h)):
        point = (ka*width/3+R)/output
        joint = point+rational
        area = (2*width-parent_area)*b
        margins = {"mean after allowances":area-joint-2*slack,
                   "rational variance":area-rational,
                   "G.38":(15*(1+width*b*ka**2)-33)/(32*ka**3),
                   "G.32":width*b/ka,
                   "point floor":36*ka/25-point-slack,"joint floor":25*ka/12-joint-slack}
        assert min(margins.values()) > 0 and width > output
        surpluses.append(margins)
        key = row_prefix + role + " raw"
        rows[key] = b+joint+2*slack
        print(label,role,"point",point,"joint",joint,"raw",rows[key])
        for name,value in margins.items():
            print(label,role,name,value)
    assert max(rows.values()) == claim
    # Integer replay of the extra child modulus in the entry mean.
    n = 2**800+37
    mb = n.bit_length()
    d,da = rounded_chain_degree(n,k),rounded_chain_degree(n,ka)
    eb = ceil(b*d*mb/k)
    scale = da*mb/ka
    ml = F(n,da)
    sigma = 4*isqrt(da)*eb
    assert sigma > 3*ceil(h*eb)+2*ceil(gt*eb)+100*mb and sigma < ml
    assert ceil(gt*eb) > ceil(v*eb)+6 and ceil(gc*eb) > ceil(h*eb)+6
    assert ceil(h*eb) < ceil(u*eb) < ceil(v*eb) and ceil(v*eb)+3 < ml
    for width,output,debit in ((gt,h,ceil(v*eb)+ceil(h*eb)),(gc,F(1),ceil(h*eb))):
        w = ceil(width*eb)
        point = (ka*width/3+R)/output
        xlog = ml+sigma+da*w+da+32*mb
        assert 2*xlog < n-1
        assert ka*xlog/(3*da*ceil(output*eb))+rational*(1+(w+1)/(ml-2)) < point+rational+slack
        assert 2*w-debit-ceil((point+rational+slack)*scale) > slack*scale
        assert 15*(ml+da*(w-1)) > 33*(ml+3*w+debit)+32*da
    return surpluses


def enclosed_root(value):
    """Enclose a positive square root between an integer floor and ceiling."""
    low, high = ClosedInterval.bounds(value)
    assert low > 0
    scale = 10**30
    def integer_root(x):
        return isqrt((x.numerator * scale**2) // x.denominator)
    return ClosedInterval(F(integer_root(low),scale), F(integer_root(high)+1,scale))


def sweep_contact(c):
    base = (c-enclosed_root(c*c-8*enclosed_root(c)/3))/2
    joint = c-base
    radical = enclosed_root(2*(c+base))
    height = 2*base*joint-2*radical/3
    t = enclosed_root(height)
    sqrt2 = enclosed_root(F(2))
    private = 2/(9*t*t)+2*sqrt2*t/3
    slope = -4/(9*t*t*t)+2*sqrt2/3
    hb = -1-slope*(2*(c-2*base)-2/(3*radical))/(2*t)
    hc = 1-slope*(2*base-2/(3*radical))/(2*t)
    bp = (1/(3*enclosed_root(c))-base)/(c-2*base)
    assert slope.hi < 0 and hb.hi < -F(1,10) and hc.lo > 1 and bp.hi < 0
    return joint-private,base,joint,t


def round_fifteen():
    low, high = F("1.996390458118005"), F("1.996390458118006")
    assert sweep_contact(low)[0].hi < 0 < sweep_contact(high)[0].lo
    c = ClosedInterval(low,high)
    _,b,j,t = sweep_contact(c)
    v = c/b
    k = enclosed_root(2*(1+1/v)/c)
    h = 3*k*t*t/4
    rat = 1/(3*k*b)
    g = (b+rat*(1+2*h+1/v))/(2*b-k/3)
    q0,r = F(".64"),F(".32")
    for cutoff in (v.lo,v.hi):
        rows,_,_ = lane_bounds(k.lo,k.hi,b.lo,b.hi,g.lo,g.hi,h.lo,h.hi,F(0),
                               ratio=q0,shrink=r,mean_rate=F(0),top_price=enclosed_root(F(2)).hi,
                               sparse_backend=True,near_rational_cutoff=cutoff)
        assert max(val for name,val in rows.items() if name != "raw near") < low
    assert (r*(g+(1+2*h)/(k*k*b))).lo > S and (b-rat/v).lo > 0
    assert 2*h.hi < 1 and (j-enclosed_root(F(2))*t).lo > 0
    goal = F("1.60")
    cap = F("1.61")
    assert (j/b).lo > cap
    def reverse(u):
        return F(9,2)*b*j*j*u/(1+u)-j/b
    assert goal < reverse(goal).lo <= reverse(goal).hi < cap
    child = ClosedInterval(F(1),cap)
    ka = 2*(1+1/child)/(3*b*j)
    ga = 3*j/(2*ka)
    assert ga.lo > 1 and F(15,4)*ka.lo**3 > 1 and 15*(2+1/cap) > 33
    assert (j/2+1/(3*ka*b)).hi < F(36,25)*ka.lo and j.hi < F(25,12)*ka.lo
    kb,hb,ge,gc = map(F,("1.05","1.50","2.90","1.55"))
    R = 1/(3*kb*b)
    dR = R/goal
    assert b.lo > dR.hi and F(15,4)*kb**3 > 1 and hb < goal < cap < v.lo <= v.hi < ge
    for width,output,debit in ((ge,hb,v+hb),(gc,F(1),hb)):
        point = (kb*width/3+R)/output
        joint = point+dR
        assert joint.hi < j.lo and ((2*width-debit)*b-joint).lo > F(6,1000)
        assert (15*(1+width*b*kb**2)-33).lo > 0
        assert point.hi < 36*kb/25 and joint.hi < 25*kb/12
    print("r15 sweep contact isolated",low,high,"limiting guards passed")
    # Fixed rational program at the upper endpoint of the isolator.
    k,b,t,v = map(F,("1.177128874171770157207357",".764880344994701403204607",
                     ".563243457247951826910185","2.610068975078495006529345"))
    slack,scalar = F("1e-21"),F(".707106781186547524401")
    m,depth = 2**65,147
    u,rows = chain_witness(k,b,t,slack,high,m,scalar,scalar,depth,10**26,"r15",old_cutoff=v)
    assert u == F(160056108634853328865326203,10**26) and goal < u < cap
    bridge_boxes("r15",k,b,u,v,hb,kb,ge,gc,slack,high,rows)
    assert max(val for name,val in rows.items() if name != "auxiliary raw") < high
    assert rows["entry raw"] < F("1.977557") and rows["cleanup raw"] < F("1.981739")
    for name in ("private screens","roughness sweep","raw near"):
        assert high-rows[name] > F("4e-17")
    symbolic_tuple_guards(k,t,m,s=2**75,z_bits=133,mass_bits=67,price=2*scalar)
    assert max(rows.values()) == high and F("1.998")-high == F(804770940997,500000000000000)
    print("r15 fixed rational coefficient",high,"above limiting floor by less than",high-low)


def finite_bridge_substitution():
    """Substitute the second cubic into the first cubic's cleanup denominator."""
    modulus = 557*6367
    def atoms(field, points, prime, slope):
        Q,r,A,B,C = field
        def form(x,y):
            return x**3+A*x*x*y+B*x*y*y+C*y**3
        disc = A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C
        assert all(form(i,1) % 2 for i in (0,1))
        assert form(r,Q) == modulus and gcd(Q*disc,modulus) == 1 and disc % prime
        root = r*pow(Q,-1,modulus) % modulus
        assert form(root,1) % modulus == 0
        product = 1
        for a,den,w,norm in points:
            atom = (a-den*root) % modulus
            assert r*den-Q*a == w and form(a,den) == norm and norm % prime**2
            assert gcd(a,den) == 1 and den % prime and (a-slope*den) % prime == 0
            assert form(slope,1) % prime == 0 and norm % prime == 0
            assert gcd(atom*w,modulus) == 1 and (-Q*atom-w) % modulus == 0
            product = product*atom % modulus
        return product
    upper = atoms((179,111,0,-1,1),
                  ((29,53,4*173,5*7*43*61),(27,83,60*73,17**2*23*61)),61,4)
    lower = atoms((59,44,9,36,-15),
                  ((1,3,73,-53),(60,127,2**11,3*5*13*19*43*53)),53,18)
    expanded = 179**2*2**11*upper*pow(240*59**2*lower,-1,modulus)
    assert 59**2*lower % modulus == 73*2**11 % modulus
    for power in (-3,-1,1,2):
        assert pow(expanded,power,modulus) == pow(173,power,modulus)
    print("r16 two cubics: 173 substitutes 73 with negative sign; ideal labels (61,4), (53,18)")


def bridge_chain_exclusion():
    """Induct on cutoff ceilings at a fixed budget, then test the old height."""
    c,base,cap = map(F,("1.955",".824","5.85"))
    assert c/3 < base < c/2 and 9*(base*(c-base))**2 < 4*c
    size = 9*base*(c-base)**2
    assert size/2 < cap
    end = 1/(F(11,5)+1/cap)
    assert (1+1/cap)*end < 1
    bounds = []
    for i in range(1024):
        left, right = end*i/1024, end*(i+1)/1024
        bounds.append((size*right)**2*(1-left/cap)*(1-(1+1/cap)*left)
                      -size*left**2)
    assert max(bounds) < F("5.842") < cap
    t = enclosed_root(2*base*(c-base)-F(2,3)*enclosed_root(2*c*(1+1/cap)))
    two = enclosed_root(F(2))
    private = 2/(9*t*t)+2*two*t/3
    slope = -4/(9*t*t*t)+2*two/3
    residual = c-base-private
    derivative = -1-slope*(c-2*base)/t
    assert slope.hi < 0 and residual.hi < -F(1,2000) and derivative.hi < -F(7,10)
    print("r16 excluded",c,"invariant",cap,"1024 intervals, largest upper bound",max(bounds))


def round_sixteen():
    k,b,t,slack,scalar,claim = map(F,("1.105",".82",".651",".0001",".70711","1.96"))
    v = F("5.10")
    u,rows = chain_witness(k,b,t,slack,claim,4096,scalar,scalar,30,10**8,"r16",
                           old_cutoff=v,split_race=True)
    assert u == F("1.42230357")
    # Input ceiling, algebraic output, degree, entry width, cleanup width.
    banks = (("1.65","1.36","1.15","2.200","1.375"),
             ("2.40","1.45","1.04","2.620","1.457"),
             ("3.65","1.66",".95","3.656","1.666"),
             ("4.65","1.84",".90","4.661","1.850"),
             ("5.10","1.91",".88","5.113","1.924"))
    for i, bank in enumerate(banks,1):
        parent,h,ka,entry,cleanup = map(F,bank)
        prefix = f"bank {i} "
        bridge_boxes("r16 "+prefix,k,b,u,parent,h,ka,entry,cleanup,slack,claim,
                     rows,row_prefix=prefix)
        u = parent
    assert u == v and max(value for name,value in rows.items() if name != "auxiliary raw") < claim
    assert rows["auxiliary raw"] == claim == F(49,25)
    assert "roughness sweep" not in rows and b*v == F(2091,500)
    assert len(rows) == 28
    symbolic_tuple_guards(k,t,4096,s=2**20,z_bits=26,mass_bits=14,price=2*scalar)
    # H.5/H.14 exponents on the same rounded old scale, without materializing y.
    n = 2**800+37
    mb = n.bit_length()
    d = rounded_chain_degree(n,k)
    scale = F(d*mb,k)
    y_bits = 1+ceil(v*ceil(b*scale))
    rad = y_bits*y_bits.bit_length()
    ky = isqrt(rad)+int(isqrt(rad)**2 < rad)
    curve_bits = ceil(F(101,100)*ky)
    assert y_bits < n and (ky-1)**2 < rad <= ky**2
    assert ky >= 1200 and ky+curve_bits < slack*scale
    finite_bridge_substitution()
    bridge_chain_exclusion()
    prior = F(998195229059003,500000000000000)
    print("r16 old and private",rows["raw near"],rows["private screens"],
          "split levels",ky,curve_bits,"rows",len(rows),"coefficient",claim,
          "improvement",prior-claim)


def high_frequency_checks():
    """Power counting in the contour shift and a finite long-window subtraction."""
    sigma, height, product = F(3,5), F(1,20), F(1,50)
    long, short = F(1,4), F(1,2)
    amplitudes = (-long+2*height, product-long+height,
                  product-8*(1-short), 1-8*(1-short))
    vertical_square = 2*(sigma-1)+2*product+short
    assert vertical_square == -F(13,50) and max(2*x for x in amplitudes) < vertical_square
    assert 1+vertical_square < F(5,6)
    for y in (3,7,19):
        smooth = {1}
        for p in (2,3,5,7,11,13,17,19):
            if p > y:
                break
            for base in tuple(smooth):
                value = p*base
                while value <= 8192:
                    smooth.add(value)
                    value *= p
        for start in range(1024,2048,7):
            end = start+257
            divided = [sum(start < divisor*v <= end for v in smooth) for divisor in (2,4)]
            assert divided[0]-divided[1] == sum(start < v <= end and v % 4 == 2 for v in smooth)
    print("r17 contour amplitudes",amplitudes,"vertical square",vertical_square)


def bridge_endpoint_exclusion():
    """Upper cutoff invariant at the lower end of the r17 bracket."""
    c, a, cap = map(F,("1.95539",".823901486","5.8362"))
    j = c-a
    size = 9*a*j*j
    assert c/3 < a < c/2 and 9*(a*j)**2 < 4*c and size/2 < cap
    s = 1/cap
    z = 1/(F(11,5)+s)
    derivative_floor = 2-3*(1+2*s)*z-2/size
    assert derivative_floor > F(".09") and (1+s)*z < 1
    parent = (size*z)**2*(1-s*z)*(1-(1+s)*z)-size*z*z
    assert parent < F("5.83601") < cap
    width = enclosed_root(2*a*j-F(2,3)*enclosed_root(2*c*(1+s)))
    two = enclosed_root(F(2))
    private = 2/(9*width*width)+2*two*width/3
    slope = -4/(9*width*width*width)+2*two/3
    assert slope.hi < 0 and (j-private).hi < -F(1,100000)
    assert (-1-slope*(c-2*a)/width).hi < -F(7,10)
    print("r17 excluded",c,"cap",cap,"largest parent enclosure",parent)


def finite_root_incidences():
    """Count bad labels and root-conditioned squares on a finite cubic family."""
    def prime(n):
        return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))
    primes = [n for n in range(2,90) if prime(n)]
    def smooth(n,y):
        if n == 0:
            return False
        for q in primes:
            if q > y:
                break
            while n % q == 0:
                n //= q
        return n == 1
    Q,r,p = 101,69,97
    points = []
    for den in range(90,1000):
        if not prime(den) or den == Q:
            continue
        for a in range(1,(r*den-1)//Q+1):
            w = r*den-Q*a
            if w % p == 0 and smooth(w//p,43):
                points.append((a,den,w))
    squares, ordered_pairs, diagonals = {}, {}, {}
    repeated_labels = 0
    several_labels = lost_points = bad_incidences = 0
    for t in range(-5,6):
        def form(a,den):
            return a**3-a*den**2+den**3+t*(r*den-Q*a)*den**2
        by_label = {}
        for index,(a,den,w) in enumerate(points):
            value = abs(form(a,den))
            if not smooth(value,89):
                continue
            labels = [(q,a*pow(den,-1,q) % q) for q in primes
                      if q > 7 and w % q and value % q == 0]
            several_labels += len(labels) > 1
            bad = 0
            for label in labels:
                q,s = label
                assert form(s,1) % q == 0 and smooth(value//q,89)
                by_label.setdefault(label,[]).append(index)
                bad += (q+s+t) % 3 != 0
            lost_points += bad > 0
            bad_incidences += bad
        for label,indices in by_label.items():
            total = len(indices)
            repeated_labels += total*(total-1)
            squares[label] = squares.get(label,0)+total**2
            diagonals[label] = diagonals.get(label,0)+total
            pairs = sum(i != j for i in indices for j in indices)
            ordered_pairs[label] = ordered_pairs.get(label,0)+pairs
    for (q,s),square in squares.items():
        root_count = sum((s**3-s+1+t*(r-Q*s)) % q == 0 for t in range(-5,6))
        assert F(square,root_count) == F(diagonals[q,s]+ordered_pairs[q,s],root_count)
    assert len(points) == 352 and several_labels == 6 and repeated_labels == 2
    assert 0 < lost_points < bad_incidences
    print("r17 finite cubic incidences",several_labels,repeated_labels,lost_points,bad_incidences)


def bridge_contact(c):
    """Enclose the high fixed point and the old height/private residual."""
    b = (c-enclosed_root(c*c-8*enclosed_root(c)/3))/2
    j = c-b
    size = 9*b*j*j
    def parent(u):
        z = 1/(F(11,5)+1/u)
        h = F(6,5)*size*z*z
        return h*(F(11,5)*size*z*z)-size*z*z
    span = ClosedInterval(F(5),F("5.84"))
    z = 1/(F(11,5)+1/span)
    derivative = (4*F(66,25)*size*size*z*z*z-2*size*z)*(z/span)*(z/span)
    assert 0 < derivative.lo <= derivative.hi < F(1,2)
    assert parent(span.lo).lo > span.lo and parent(span.hi).hi < span.hi
    # The map is increasing. Round out after every endpoint evaluation.
    v = span
    scale = 10**26
    for _ in range(64):
        v = ClosedInterval(F((parent(v.lo).lo*scale)//1,scale),
                           F(ceil(parent(v.hi).hi*scale),scale))
    t = enclosed_root(2*b*j-F(2,3)*enclosed_root(2*c*(1+1/v)))
    sqrt2 = enclosed_root(F(2))
    private = 2/(9*t*t)+2*sqrt2*t/3
    slope = -4/(9*t*t*t)+2*sqrt2/3
    assert slope.hi < 0 and (-1-slope*(c-2*b)/t).hi < -F(7,10)
    s = 1/v
    assert (2-3*(1+2*s)/(F(11,5)+s)-2/size).lo > F(".09")
    assert size.hi/2 < v.lo and (3*b-c).lo > 0
    return j-private,b,j,size,v,t


CONTACT_START_BANKS = (("1.52","1.194","1.350","2.140","1.364"),
                       ("2","1.103","1.418","2.434","1.422"),
                       ("2.8",".991","1.566","3.159","1.570"),
                       ("3.7",".917","1.737","4.089","1.741"),
                       ("4.5",".886","1.861","4.804","1.865"),
                       ("5",".869","1.936","5.262","1.940"))


def limiting_bridge_guards():
    low,high = F("1.955393695276215"),F("1.955393695276216")
    for endpoint,lower,upper in ((low,-31485,-31484),(high,2562,2563)):
        residual = bridge_contact(endpoint)[0]
        assert lower <= residual.lo*10**19 <= residual.hi*10**19 <= upper
    c = ClosedInterval(low,high)
    _,b,j,size,v,t = bridge_contact(c)
    # Old height and equal-grid private limit.
    k = enclosed_root(2*(1+1/v)/c)
    h = 3*k*t*t/4
    R = 1/(3*k*b)
    g = (b+R*(1+2*h+1/v))/(2*b-k/3)
    ratio,shrink = F(".64"),F(".32")
    for cutoff in (v.lo,v.hi):
        rows,_,_ = lane_bounds(k.lo,k.hi,b.lo,b.hi,g.lo,g.hi,h.lo,h.hi,F(0),
                               ratio=ratio,shrink=shrink,mean_rate=F(0),
                               top_price=enclosed_root(F(2)).hi,sparse_backend=True,
                               near_rational_cutoff=cutoff)
        assert max(val for key,val in rows.items() if key != "raw near") < low
    assert (shrink*(g+(1+2*h)/(k*k*b))).lo > S and (b-R/v).lo > 0
    assert 2*h.hi < 1 and (j-enclosed_root(F(2))*t).lo > 0
    # Increase the ordinary budget by any sufficiently small fixed amount.
    goal = F("1.36")
    assert (j/b).lo > goal
    child = ClosedInterval(F(1),goal)
    ka = 2*(1+1/child)/(3*b*j)
    ga = 3*j/(2*ka)
    assert ga.lo > 1 and F(15,4)*ka.lo**3 > 1 and 15*(2+1/goal) > 33
    assert (j/2+1/(3*ka*b)).hi < F(36,25)*ka.lo and j.hi < F(25,12)*ka.lo
    assert (9*b*j/2-1/b).lo > 0  # minimum derivative of F(u) in j on u>=1
    # Strict starting banks; use the same rational widths for the whole isolator.
    u = goal
    for bank in CONTACT_START_BANKS:
        parent,ka,h,entry,cleanup = map(F,bank)
        r0 = 1/(3*ka*b)
        assert 1 < h < u < parent < entry and cleanup > h and b.lo > (r0/u).hi
        assert F(15,4)*ka**3 > 1
        for width,y,debit in ((entry,h,parent+h),(cleanup,F(1),h)):
            point = (ka*width/3+r0)/y
            joint = point+r0/u
            assert joint.hi < j.lo and ((2*width-debit)*b-joint).lo > 0
            assert width < 3*y and 8*y*b.lo > 2*point.hi
            assert point.hi < 36*ka/25 and joint.hi < 25*ka/12
            assert width*b.lo*ka**2 > F(6,5)
        u = parent
    # All limiting bridges from 5 to the stationary cutoff. Only the cleanup
    # period, two raw budgets and two width equalities need perturbation.
    u = ClosedInterval(F(5),F("5.84"))
    z = 1/(F(11,5)+1/u)
    ka = 1/(3*b*j*z)
    h = F(6,5)*size*z*z
    ge = F(66,25)*size*size*z*z*z*z-size*z*z
    r0 = 1/(3*ka*b)
    assert 1 < h.lo <= h.hi < u.lo and (b-r0/u).lo > 0
    assert (h*b-j).lo > 0 and ((ge-h)*b-j).lo > 0
    assert (ge*b*ka*ka).lo > F(6,5) and F(15,4)*ka.lo**3 > 1
    assert (j-r0/u).hi < F(36,25)*ka.lo and j.hi < F(25,12)*ka.lo
    assert ge.hi < 3*h.lo and h.hi < 3 and 8*b.lo > 2*j.hi
    print("r17 exact bridge contact isolated",low,high,"stationary cutoff",v.lo,v.hi)


def bridge_contact_witness():
    c = F("1.955393695276216")
    k,b,t,v = map(F,("1.094562737612830159885295",".823894452002228644954502",
                     ".661516828066160552720621","5.83611366502494976316034"))
    slack, eta, scalar = map(F,("1e-23","1e-22",".707106781186547524401"))
    bands,grid = 2**65,10**30
    u,rows = chain_witness(k,b,t,slack,c,bands,scalar,scalar,215,grid,"r17 close",
                           old_cutoff=v,split_race=True)
    assert u == F("1.361633844721269273628687634027")
    joint = c-b-2*slack
    margins = []
    for bank in range(1,38):
        if bank <= len(CONTACT_START_BANKS):
            parent,ka,h,ge,gc = map(F,CONTACT_START_BANKS[bank-1])
        else:
            ka = (F(11,5)+1/u)/(3*b*joint)+eta
            r0 = 1/(3*ka*b)
            gc = 3*(joint-r0*(1+1/u))/ka-slack
            h = gc-eta
            ge = 3*((joint-r0/u)*h-r0)/ka-slack
            parent = min(v,F((grid*(ge-eta))//1,grid))
        prefix = f"bank {bank} "
        margins.extend(bridge_boxes("r17 close "+prefix,k,b,u,parent,h,ka,ge,gc,
                                    slack,c,rows,row_prefix=prefix))
        for g,y in ((ge,h),(gc,F(1))):
            assert g < 3*y and 8*y*b > 2*(ka*g/3+1/(3*ka*b))/y
        u = parent
    assert u == v and len(rows) == 92
    assert rows["auxiliary raw"] == c == F(244424211909527,125000000000000)
    assert max(val for name,val in rows.items() if name != "auxiliary raw") < c
    assert min(m["G.38"] for m in margins) > slack
    assert min(m["mean after allowances"] for m in margins) > slack
    symbolic_tuple_guards(k,t,bands,s=2**74,z_bits=132,mass_bits=67,price=2*scalar)
    print("r17 close fixed program",c,"rows",len(rows),"improvement",F(49,25)-c)


def round_seventeen():
    k,b,t = map(F,("1.09458",".823885",".661500"))
    claim, slack, scalar = map(F,("1.9554","1e-9",".70710679"))
    cutoff, bands, tiers = F("5.835"), 2**20, 100
    u, rows = chain_witness(k,b,t,slack,claim,bands,scalar,scalar,tiers,10**14,"r17",
                            old_cutoff=cutoff,split_race=True)
    first_output = u
    assert first_output == F(68658936293937,50000000000000)
    joint = claim-b-2*slack
    surpluses = []
    grid = 10**6
    for bank in range(1,12):
        if bank == 1:
            degree = F("1.182")
        elif bank == 2:
            degree = F("1.055")
        else:
            degree = (F(11,5)+1/u)/(3*b*joint)+F("1e-6")
        rational = 1/(3*degree*b)
        cleanup = 3*(joint-rational*(1+1/u))/degree-F("1e-7")
        h = min(u,cleanup,2*cleanup-(joint+3*slack)/b)-F("1e-6")
        entry = 3*((joint-rational/u)*h-rational)/degree-F("1e-7")
        raw_parent = min(entry,2*entry-h-(joint+3*slack)/b)-F("1e-6")
        parent = min(cutoff,F((grid*raw_parent)//1,grid))
        prefix = f"bank {bank} "
        margins = bridge_boxes("r17 "+prefix,k,b,u,parent,h,degree,entry,cleanup,
                               slack,claim,rows,row_prefix=prefix)
        surpluses.extend(margins)
        for g,y in ((entry,h),(cleanup,F(1))):
            point = (degree*g/3+rational)/y
            assert g < 3*y and 8*y*b > 2*point
        print("r17 bridge",bank,"output",u,"parent",parent)
        u = parent
    assert u == cutoff and len(rows) == 40 and rows["auxiliary raw"] == claim
    largest = max((value,name) for name,value in rows.items() if name != "auxiliary raw")
    assert largest[0] < claim == F(9777,5000)
    assert largest == (claim-degree*F("1e-7")/(3*h),"bank 11 entry raw")
    assert min(record["G.38"] for record in surpluses) > F("1e-6")
    assert min(record["mean after allowances"] for record in surpluses) == F(172857,200000000000)
    assert F(49,25)-claim == F(23,5000) and claim-F("1.95539") == F(1,100000)
    for key in ("mean after allowances","G.38"):
        value,box = min((record[key],i) for i,record in enumerate(surpluses))
        print("r17 least",key,"bank",box//2+1,("entry","cleanup")[box%2],value)
    symbolic_tuple_guards(k,t,bands,s=2**28,z_bits=42,mass_bits=22,price=2*scalar)
    n = 2**800+37
    scale = F(rounded_chain_degree(n,k)*n.bit_length(),k)
    y_bits = 1+ceil(cutoff*ceil(b*scale))
    rad = y_bits*y_bits.bit_length()
    ky = isqrt(rad)+int(isqrt(rad)**2 < rad)
    assert (ky-1)**2 < rad <= ky**2 and y_bits < n
    assert ky >= 1200 and ky+ceil(F(101,100)*ky) < slack*scale
    high_frequency_checks()
    finite_root_incidences()
    bridge_endpoint_exclusion()
    limiting_bridge_guards()
    print("r17 ordinary output",first_output,"largest nonbinding row",largest,
          "private",rows["private screens"],"old",rows["raw near"],"coefficient",claim)
    bridge_contact_witness()


def finite_parent_reindex():
    """Compare parent-first and child-first counts in the same cubic field."""
    small = (2, 3, 5)
    children = (7, 11, 13)
    parents = (17, 19, 23, 29, 31)
    Q, r = 37, 23
    def smooth(value, primes):
        if value <= 0:
            return False
        for prime in primes:
            while value % prime == 0:
                value //= prime
        return value == 1

    hits = overlaps = multiple = 0
    for coefficient in range(-96, 97):
        def form(a, den):
            return a**3-a*den**2+den**3+coefficient*(r*den-Q*a)*den**2
        points = []
        for den in range(2, 240):
            if any(den % d == 0 for d in range(2, isqrt(den)+1)):
                continue
            for a in range(1, (r*den-1)//Q+1):
                value = abs(form(a, den))
                w = r*den-Q*a
                for p in parents+children:
                    if w % p == 0 and smooth(w//p, small):
                        assert form(r, Q) == 31333 and value % p != 0
                        overlaps += 1
                if smooth(w, small):
                    points.append((a, den, value))
        forward, reverse = {}, {}
        for ell in parents:
            for a, den, value in points:
                if value % ell or not smooth(value//ell, small+children):
                    continue
                assert form(a*pow(den,-1,ell) % ell, 1) % ell == 0
                labels = [q for q in children if value % q == 0]
                multiple += len(labels) > 1
                for q in labels:
                    label = (q, a*pow(den,-1,q) % q)
                    forward[label] = forward.get(label, F(0))+F(ell,ell+2)
                    hits += 1
        for q in children:
            for s in range(q):
                if form(s, 1) % q:
                    continue
                for a, den, value in points:
                    if (a-den*s) % q:
                        continue
                    for ell in parents:
                        if value % (q*ell) == 0 and smooth(value//(q*ell), small+children):
                            label = (q, s)
                            reverse[label] = reverse.get(label, F(0))+F(ell,ell+2)
        assert forward == reverse
    assert (hits, overlaps, multiple) == (28, 80288, 3)
    print("r18 cubic reindex: incidences, entry exclusions, multiple children",
          hits, overlaps, multiple)


def one_bank_witness(b,k,t,slack,cap,scalar,bands,v,q0,grid,levels,first,*,local_root_budget=False,
                     largest_old_row="private screens",label="r18",recursive_tail=None,
                     residual_timer=R20_RESIDUAL_TIMER, ordered_stops=None, first_share=F(1, 2)):
    _, rows = chain_witness(k,b,t,slack,cap,bands,scalar,scalar,0,grid,label,
                            old_cutoff=v,split_race=True,q0=q0,local_root_budget=local_root_budget,
                            ideal_levels=levels,recursive_tail=recursive_tail,
                            residual_timer=residual_timer,ordered_stops=ordered_stops,
                            first_share=first_share)
    if ordered_stops is None:
        symbolic_tuple_guards(k,t,bands,s=2**(bands.bit_length()+7),
                              z_bits=2*bands.bit_length()+1,mass_bits=bands.bit_length(),
                              price=2*scalar,recursive_tail=recursive_tail)
    joint = cap-b-2*slack
    degree = 4/(3*b*joint)
    rational = 1/(3*degree*b)
    def width(y):
        return 3*((joint-rational)*y-rational)/degree

    y = F(1)
    boxes = []
    while y < v:
        g = width(y)
        limit = min(g-slack, 2*g-(joint+3*slack)/b)
        parent = min(v, F((grid*limit)//1, grid))
        assert y < parent < g and len(boxes) < levels
        boxes.append((f"ideal {len(boxes)+1}", g, y, parent, parent))
        y = parent
    assert len(boxes) == levels and boxes[0][-1] == first
    boxes.append(("rational entry", width(v), v, v, 2*v))

    n = 2**800+37
    mb = n.bit_length()
    da = rounded_chain_degree(n,degree)
    eb = ceil(b*rounded_chain_degree(n,k)*mb/k)
    scale = da*mb/degree
    ml = F(n,da)
    sigma = 4*isqrt(da)*eb
    margins = []
    assert b > rational and F(15,4)*degree**3 > 1
    assert sigma > (3*ceil(v*eb)+2*ceil(width(v)*eb)+100*mb) and sigma < ml
    for role,g,y,parent,debit in boxes:
        a = (degree*g/3+rational)/y
        assert a+rational == joint and g < 2*y and 8*b*y > 2*a
        assert a+slack < 36*degree/25 and joint+slack < 25*degree/12
        assert 15*(1+g*b*degree**2) > 33
        margin = (2*g-debit)*b-joint-2*slack
        assert margin >= slack
        margins.append(margin)
        rows[role] = b+2*slack+a+rational
        w, yp, yc = ceil(g*eb), ceil(parent*eb), ceil(y*eb)
        charged_bits = yp+yc if role == "rational entry" else yp
        assert w > max(yp,yc)+6 and w+3 < ml
        xlog = ml+sigma+da*w+da+32*mb
        assert 2*xlog < n-1 and ceil(v*eb) < n-2
        assert degree*xlog/(3*da*yc)+rational*(1+(w+1)/(ml-2)) < joint+slack
        assert 2*w-charged_bits-ceil((joint+slack)*scale) > slack*scale
        assert 15*(ml+da*(w-1)) > 33*(ml+3*w+charged_bits)+32*da
        print(label,role,"child",y,"parent",parent,"width",g,"raw",rows[role])
    assert max(rows.values()) == cap
    box_names = {box[0] for box in boxes}
    largest_other = max(value for name,value in rows.items() if name not in box_names)
    assert largest_other == rows[largest_old_row]
    assert width(2)-width(1) > 1 and (width(1)-slack-1)*grid > 1
    assert (2*width(1)-(joint+3*slack)/b-1)*grid > 1
    print(label,"fixed coefficient",cap,"raw boxes",len(boxes),"least area surplus",min(margins))
    return rows


def round_eighteen():
    small, tight = F(3893,2000), F(389287,200000)
    for params,cap,scalar,bands,v,q0,grid,levels,first in (
            ((".84250",".976",".737","1e-8"), small,".70710679",2**18,1024,".64",
             10**8,22,"1.00003222"),
            ((".84262530",".9982",".73802","1e-11"), tight,".707106782",2**25,2**20,".66",
             10**12,40,"1.000000078526")):
        rows = one_bank_witness(*map(F,params),cap,F(scalar),bands,F(v),F(q0),grid,levels,F(first))
        assert rows["private screens"] > rows["shape draws"] > rows["raw near"]
        print("r18 old private and near", rows["private screens"],rows["raw near"])
    previous = F(244424211909527,125000000000000)
    assert previous-small == F(1111711909527,125000000000000)
    assert previous-tight == F(1119836909527,125000000000000)
    c = F("1.94642765")
    no_increase = c*c/2-4*enclosed_root(c)/3
    assert no_increase.lo > 0 and 2/(9*no_increase.hi) > c
    b0 = (c-enclosed_root(c*c-8*enclosed_root(c)/3))/2
    t0 = enclosed_root(2*b0*(c-b0)-2*enclosed_root(2*c)/3)
    rt2 = enclosed_root(F(2))
    deriv = -4/(9*t0*t0*t0)+2*rt2/3
    residual = c-b0-2/(9*t0*t0)-2*rt2*t0/3
    assert residual.hi < -F(2,10**8) and deriv.hi < 0
    assert (-1-deriv*(c-2*b0)/t0).hi < -F(94,100)
    assert tight-c == F(147,20000000)
    finite_parent_reindex()
    print("r18 excluded budget", c, "fixed witness", tight, "bracket width",tight-c)


def bank_contact(c):
    """Equation (30), taking positive roots and the smaller base branch."""
    rt2 = enclosed_root(F(2))
    b = (c-enclosed_root(c*c-8*enclosed_root(c)/3))/2
    j = c-b
    t = enclosed_root((4-2*rt2)*enclosed_root(c)/3)
    k = enclosed_root(2/c)
    residual = j-2/(9*t*t)-2*rt2*t/3
    return residual,b,j,t,k


def finite_mixed_rows():
    """Exhaust the kernel projection for two public and two private rows."""
    from itertools import product

    def span(rows):
        values = {0}
        for row in rows:
            values |= {entry ^ row for entry in values}
        return values

    for rows in product(range(4), repeat=4):
        rank = len(span(rows)).bit_length()-1
        public_rank = len(span(rows[:2])).bit_length()-1
        keys = []
        for mask in range(16):
            total = 0
            for i,row in enumerate(rows):
                if mask & (1 << i):
                    total ^= row
            if total == 0:
                keys.append(mask >> 2)
        assert len(set(keys)) == 2**(2-rank+public_rank)
        assert keys.count(0)*len(set(keys)) == len(keys)
    for modulus,omega in ((45,2),(105,3)):
        units = [x for x in range(modulus) if gcd(x,modulus) == 1]
        fibres = [[x for x in units if (x*x-a*a) % modulus == 0] for a in (2,11)]
        assert all(len(fibre) == 2**omega for fibre in fibres)
        for mask in (1,2,3):
            public = 8
            root = public*(2 if mask&1 else 1)*(11 if mask&2 else 1)
            splits = sum(1 < gcd(public*(x if mask&1 else 1)*(y if mask&2 else 1)-root,
                                 modulus) < modulus for x,y in product(*fibres))
            assert splits == (2**omega-2)*2**omega
    print("r19 mixed kernels: 256 matrices; CRT fibres at 45 and 105")


def finite_local_roots():
    # Enumerate every coefficient of a monic quadratic modulo 3*5*7.
    # The two optional parent factors can coincide at one or two slopes.
    size = 3*5*7
    for parents,rank_debit in (((),1),(((5,2),),5),(((5,2),(7,3)),35),
                               (((5,2),(5,2)),5),(((5,2),(5,4)),25)):
        equations = ((3,1),)+parents
        hits = sum(all((s*s+a*s+b) % p == 0 for p,s in equations)
                   for a in range(size) for b in range(size))
        assert hits*3*rank_debit == size*size
    print("r19 local coefficient roots: 5 CRT cases on 11025 quadratics each")


def round_nineteen():
    low, cap = F("1.946427657089792"), F("1.946427657089793")
    assert bank_contact(low)[0].hi < 0 < bank_contact(cap)[0].lo
    c = ClosedInterval(low,cap)
    _,b,j,t,k = bank_contact(c)
    rt2 = enclosed_root(F(2))
    pt = -4/(9*t*t*t)+2*rt2/3
    assert pt.hi < 0 and (-1-pt*(c-2*b)/t).hi < -F(".94")
    no_increase = c*c/2-4*enclosed_root(c)/3
    assert no_increase.lo > 0 and 2/(9*no_increase.hi) > cap
    h = 3*k*t*t/4
    rat = 1/(3*k*b)
    g = (b+rat*(1+2*h))/(2*b-k/3)
    # 1/v=0 at contact. Evaluate the limiting near quantities directly;
    # lane_bounds at a huge fixed cutoff encloses all other cost rows.
    q, shrink = F(".70"), F(".32")
    rows,margins,_ = lane_bounds(k.lo,k.hi,b.lo,b.hi,g.lo,g.hi,h.lo,h.hi,F(0),
                                 ratio=q,shrink=shrink,mean_rate=F(0),top_price=rt2.hi,
                                 sparse_backend=True,near_rational_cutoff=2**65,
                                 local_root_budget=True)
    assert max(value for name,value in rows.items()
               if name not in ("raw near","recognition near")) < low
    assert margins["G.17"] > F(".0012") and margins["conditioning"] > F(".15")
    assert (shrink*(g+(1+2*h)/(k*k*b))).lo > S
    assert h.hi < F(1,2) and (j-rt2*t).lo > 0
    ka = 4/(3*b*j)
    slope = 9*j/(4*ka)
    bottom = 3*j/(2*ka)
    assert bottom.lo > 1 and 1 < slope.lo <= slope.hi < 2
    assert (15*(1+bottom*b*ka*ka)).lo > 33 and F(15,4)*ka.lo**3 > 1
    assert b.lo > j.hi/4 and 8*b.lo > 3*j.hi/2
    assert (3*j/4).hi < 36*ka.lo/25 and j.hi < 25*ka.lo/12
    one_bank_witness(*map(F,(".84263054603",".99834919867",".73802843194","1e-12",
                             "1.94643271",".7071067812")),2**34,F(2**34),F(".659973337"),
                     10**16,59,F(10000000173403749,10**16),largest_old_row="recognition top",
                     label="r19 original guards")
    rows = one_bank_witness(*map(F,(".842642213371009990601261","1.013668298044794996773370",
                                     ".738131251976306480604599","1e-22")),cap,
                            F(".707106781186547524401"),2**65,F(2**65),q,10**25,112,
                            F(5000000000000002739982919,5000000000000000000000000),
                            local_root_budget=True,label="r19 local guards")
    assert rows["private screens"] > rows["raw near"] > rows["recognition near"]
    assert rows["recognition near"] > rows["shape draws"] > rows["recognition top"]
    assert cap-low == F(1,10**15)
    finite_mixed_rows()
    finite_local_roots()
    print("r19 one-bank contact bracket",low,cap,"fixed-witness gain",F(389287,200000)-cap)


def finite_point_orders():
    """Compare the index majorant with every affine point on small models."""
    from math import lcm

    def admissible(order):
        for p in (2, 3):
            while order % p == 0:
                order //= p
        return order in (1, 5, 7)

    models = triples = high_indices = continuations = point_only = 0
    for p in (5, 7, 11, 13, 17, 19):
        for a in range(p):
            curves = [[] for _ in range(p)]
            for x in range(p):
                for y in range(p):
                    curves[(y*y-x**3-a*x) % p].append((x, y))
            for b, points in enumerate(curves):
                if (4*a**3+27*b*b) % p == 0:
                    continue
                h = len(points)+1
                orders = []
                for point in points:
                    current = point
                    order = 1
                    while current is not None and order <= h:
                        current = curve_add(current, point, a, p)
                        order += 1
                    assert h % order == 0
                    orders.append(order)
                exponent = lcm(*orders)
                d = h//exponent
                assert exponent % d == 0 and (p+1-h)**2 <= 4*p
                for bound in (2, 3, 4):
                    high = sum(h//order > bound**2 for order in orders)
                    square_divisors = sum(h % (m*m) == 0
                                          for m in range(bound+1, isqrt(h)+1))
                    harmonic = sum((F(1,m) for m in range(bound+1,h+1)
                                    if h % m == 0), F(0))
                    assert F(high,h-1) <= F(h,h-1)*(square_divisors+harmonic)
                    if bound == 2:
                        high_indices += high
                for order in orders:
                    if admissible(order):
                        continuations += 1
                        point_only += not admissible(h)
                        if h//order <= 4:
                            assert any(h % i == 0 and admissible(h//i) for i in range(1,5))
                models += 1
                triples += len(points)
    assert high_indices and point_only
    print("r20 curves, triples, indices above 4, admissible points, only point admissible",
          models, triples, high_indices, continuations, point_only)


def finite_weighted_count():
    """Replay the two-colour Euler-product majorant, counting multiplicity."""
    from math import prod

    limit = 1024
    small, large = (2,3,5), (7,11,13)
    weight = F(1,2)
    # At exponent beta=1 all finite weights and both Euler products are rational.
    small_series = prod(F(p,p-1) for p in small)
    large_series = prod(1/(1-weight/p) for p in large)
    bounded_index = sum(F(1,i) for i in range(1,5))
    omega = {}
    for value in range(1,limit+1):
        rem = value
        factors = 0
        for p in small+large:
            while rem % p == 0:
                rem //= p
                factors += p in large
        if rem == 1:
            omega[value] = factors
    assert omega[49] == omega[77] == 2
    assert sum(weight**j / value for value,j in omega.items()) <= small_series*large_series
    for k in (0,1,2,4):
        witnesses = [(i,v) for i in range(1,5) for v,j in omega.items()
                     if i*v <= limit and j <= k]
        distinct = {i*v for i,v in witnesses}
        tilted = sum(F(limit,i*v)*weight**(omega[v]-k) for i,v in witnesses)
        assert len(distinct) <= len(witnesses) <= tilted
        assert tilted <= limit*weight**(-k)*bounded_index*small_series*large_series
    print("r20 tilted Euler-product count through",limit,"with four multiplicity caps")


def finite_public_coverage():
    """Test exchangeability and subspace domination with unequal row laws."""
    from itertools import product
    from math import prod

    def span(rows):
        result = {0}
        for row in rows:
            result |= {v ^ row for v in result}
        return result

    laws = (
        ((6,1,1,0), (2,2,3,1), F(3), F(1,8)),
        ((0,4,4,0), (0,1,7,0), F(7,4), F(0)),
        ((0,0,8,0), (0,0,6,2), F(1), F(1,4)),
    )
    for public, private, inflation, eta in laws:
        for size in range(3):
            for basis in product(range(4), repeat=size):
                space = span(basis)
                annihilators = [l for l in range(4)
                                if all((l & v).bit_count() % 2 == 0 for v in space)]
                for v in range(4):
                    assert (2*sum((l & v).bit_count() % 2 for l in annihilators)
                            == (v not in space)*len(annihilators))
                complement = set(range(4))-space
                assert (sum(private[v] for v in complement)
                        <= inflation*sum(public[v] for v in complement)+8*eta)
        total = omitted = private_miss = 0
        draws = 4
        for sample in product(range(4), repeat=draws+1):
            weight = prod(public[v] for v in sample)
            space = span(sample[:-1])
            omitted += weight*(sample[-1] not in space)
            total += weight
            private_miss += prod(public[v] for v in sample[:-1])*private[sample[-1]]*(
                sample[-1] not in space)
            essential = [v for i,v in enumerate(sample)
                         if v not in span(sample[:i]+sample[i+1:])]
            assert len(essential) <= 2 and len(span(essential)) == 2**len(essential)
        assert total == 8**(draws+1) and (draws+1)*omitted <= 2*total
        assert F(private_miss,total) <= inflation*F(omitted,total)+eta
    print("r20 subspace coverage: 3 pairs of laws, 1024 ordered samples each")


def finite_prescribed_solve():
    """Try every pair of two-by-two diagonals over F4 and every binary target."""
    from itertools import product

    # Polynomial basis 1,u with u^2=u+1.
    mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
    inverse = (None,1,3,2)
    def dot(x, y):
        return mul[x[0]][y[0]] ^ mul[x[1]][y[1]]

    def apply(matrix, x):
        return tuple(dot(row, x) for row in matrix)

    def scale(diag, x):
        return tuple(mul[a][b] for a,b in zip(diag, x))

    def trim(poly):
        while poly and poly[-1] == 0:
            poly.pop()
        return poly

    def shift_add(poly, factor, other, shift):
        length = len(other)+shift
        poly.extend([0]*max(0,length-len(poly)))
        for i,value in enumerate(other, shift):
            poly[i] ^= mul[factor][value]
        return trim(poly)

    def scalar_recurrence(stream):
        previous, current = [0,0,0,0,1], trim(list(reversed(stream)))
        left, right = [], [1]
        while len(current) > 2:
            while len(previous) >= len(current):
                shift = len(previous)-len(current)
                factor = mul[previous[-1]][inverse[current[-1]]]
                shift_add(previous,factor,current,shift)
                shift_add(left,factor,right,shift)
            previous, current = current, previous
            left, right = right, left
        return tuple(mul[x][inverse[right[-1]]] for x in right)

    # Exhaust the scalar recurrences of a two-dimensional operator over F4.
    # Independently test both recurrence equations for each candidate polynomial.
    recurrences = tuple(bits+(1,) for deg in range(3)
                        for bits in product(range(4),repeat=deg))
    for trace,det,first,second in product(range(4),repeat=4):
        third = mul[trace][second] ^ mul[det][first]
        fourth = mul[trace][third] ^ mul[det][second]
        stream = (first,second,third,fourth)
        def qualifies(f):
            for start in (0,1):
                residual = 0
                for j,x in enumerate(f):
                    residual ^= mul[x][stream[start+j]]
                if residual:
                    return False
            return True
        assert scalar_recurrence(stream) == next(f for f in recurrences if qualifies(f))

    diagonals = tuple(product(range(4), repeat=2))
    binary = tuple(product(range(2), repeat=2))
    successes = nonbinary = degeneracies = 0
    for rows in product(binary, repeat=2):
        transpose = tuple(zip(*rows))
        image = {apply(rows,x) for x in binary}
        rank = len(image).bit_length()-1
        good = 0
        for left,right in product(diagonals, repeat=2):
            def back(v):
                return scale(left,apply(transpose,scale(right,v)))
            def forward(v):
                return apply(rows,back(v))
            u, v = forward((1,0)), forward((0,1))
            trace = u[0] ^ v[1]
            det = mul[u[0]][v[1]] ^ mul[u[1]][v[0]]
            coefficient = (1,trace,det)[rank]
            if rank == 1:
                minors = 0
                for i,j in product(range(2), repeat=2):
                    if rows[i][j]:
                        minors ^= mul[right[i]][left[j]]
            elif rank == 2:
                minors = mul[mul[right[0]][right[1]]][mul[left[0]][left[1]]]
            else:
                minors = 1
            assert coefficient == minors
            if not coefficient:
                degeneracies += 1
                continue
            good += 1
            for target in image-{(0,0)}:
                # The nonzero part of the characteristic polynomial also annihilates
                # this vector. Use it here as an independent reconstruction oracle.
                if rank == 1:
                    preimage = scale((inverse[trace],)*2,target)
                else:
                    at = forward(target)
                    preimage = scale((inverse[det],)*2,tuple(
                        x ^ mul[trace][y] for x,y in zip(at,target)))
                solution = back(preimage)
                assert forward(preimage) == target
                assert apply(rows,tuple(x & 1 for x in solution)) == target
                successes += 1
                nonbinary += max(solution) > 1
        assert good and F(256-good,256) <= F(2*rank,4)
    assert nonbinary and degeneracies
    print("r20 prescribed solve: 4096 matrix/diagonal cases; covered nonzero targets,",
          "nonbinary solutions, degenerate draws",successes,nonbinary,degeneracies)


def round_twenty():
    cap = F(1946427657089793,10**15)
    b = F(".842642213371009990601261")
    fixed = F("1.946427657089792817269")
    rows = one_bank_witness(b,F("1.013668298044794996773370"),
                            F(".738131251976306480604599"),F("1e-22"),fixed,
                            F(".707106781186547524401"),2**65,F(2**65),F(".70"),
                            10**25,119,F(2000000000000000000086053,2*10**24),
                            local_root_budget=True,label="r20 fixed")
    assert 0 < fixed-rows["private screens"] < F(3,10**22)
    assert cap-fixed == F(182731,10**21)
    inflation, price = F(".005"), F("1.09")
    conditional = {
        "one private target": max(b,cap-b),
        "public sampling": b+inflation+price,
        "prescribed solve": 2*b+inflation,
        "products and verified roots": 35*(b+inflation)/17,
    }
    assert max(conditional.values()) == conditional["public sampling"]
    assert conditional["public sampling"] == F("1.937642213371009990601261") < F("1.94")
    assert max(cap-b+b, 2*b, 35*b/17) == cap
    for scalar in (F(1,2),F(7,10),F(3,4),F(1)):
        reciprocal = 1/(2*scalar)
        assert (scalar+reciprocal)**2 == 2+(scalar-reciprocal)**2
    ratio = F(443,500)
    excess_capacity = 1-ratio**2
    assert excess_capacity == F(53751,250000)
    for scalar in (F(1,2),F(7,10),F(3,4)):
        trials = (1-excess_capacity)/(2*scalar)
        assert (scalar+trials)**2 == 2*ratio**2+(scalar-trials)**2
    finite_point_orders()
    finite_weighted_count()
    finite_public_coverage()
    finite_prescribed_solve()
    print("r20 conditional public-sampler ledger", {k:str(v) for k,v in conditional.items()})
    print("r20 fixed coefficient",fixed,"gain over r19",cap-fixed)


def finite_residual_gate():
    """One required prime per occupied band; audit both signs and all rejected tails."""
    from itertools import product

    low, top = (2, 3), (7, 11, 13)
    accepted = set()
    calls = oversized = 0
    for coordinate in range(-600, 601):
        value = abs(coordinate)
        if not value:
            continue
        for divisor in low:
            if value % divisor:
                continue
            residual = value//divisor
            if residual > 11:
                oversized += 1
                continue
            calls += 1
            if residual in top:
                accepted.add(coordinate)
    expected = {sign*p*q for sign,p,q in product((-1,1),low,top) if q <= 11}
    assert accepted == expected and oversized and calls > len(accepted)
    assert all(x not in accepted for x in (0, 2*5, 2*7*7, 3*13, 2*2*7))
    print("r21 signed coordinate gate: calls, oversized skips, accepted",calls,oversized,len(accepted))


def finite_scalar_menu():
    """Replay the smooth/rough split using exact weights on an overlapping list."""
    from math import prod

    limit, index_cap, threshold = 4096, 4, 16
    small = (2,3,5)
    lists = ((7,11), (7,13), (11,17), (19,), ())
    def rough_part(value):
        for p in small:
            while value % p == 0:
                value //= p
        return value

    small_case, large_case, hits = set(), set(), set()
    harmonic_bound = F(0)
    for support in lists:
        large_divisors = set()
        for order in range(1,limit+1):
            rough = rough_part(order)
            rest = rough
            for p in support:
                while rest % p == 0:
                    rest //= p
            if rest != 1:
                continue
            for index in range(1,min(index_cap,limit//order)+1):
                hits.add(index*order)
                if rough <= threshold:
                    small_case.add(index*order)
            if threshold < rough == order:
                large_divisors.add(rough)
        multiples = {h for d in large_divisors for h in range(d,limit+1,d)}
        large_case.update(multiples)
        reciprocal = sum((F(1,d) for d in large_divisors),F(0))
        assert len(multiples) <= limit*reciprocal
        # Tilt by 1/2, bounding sqrt(p)/p upwards at each prime.
        tilted = prod(1/(1-F(isqrt(p)+1,p)) for p in support)
        assert 4*reciprocal <= tilted
        harmonic_bound += limit*reciprocal
    assert hits <= small_case | large_case and len(large_case) <= harmonic_bound
    assert hits-small_case and small_case-large_case and 7**3 in hits
    print("r21 order menu: covered group sizes, small and large covers",len(hits),
          len(small_case),len(large_case))


def round_twenty_one():
    cap, b, k, top = map(F,("1.946",".844","1.014",".7375"))
    rows = one_bank_witness(b,k,top,F("1e-8"),cap,F(".70710679"),2**18,F(2**20),
                            F(".70"),10**10,33,F(5002329483,5000000000),
                            local_root_budget=True,recursive_tail=249615,label="r21")
    old = F("1.946427657089792817269")
    assert old-cap == F(427657089792817269,10**21)
    assert rows["residual factorization"] < rows["private screens"] < cap
    assert rows["private screens"] == F(549007039192826653547431029553,282186545451780538368000000000)
    assert rows["residual factorization"] == F(109794513248801028838257189437,56437309090356107673600000000)
    discount = F("0.8857")
    assert (1-discount)**2 == F(1306449,10**8)
    for a in (F(0),F(1,7),1-discount,F(3,4)):
        for x in (F(1,5),F(1,2),F(9,10)):
            assert (1-a)**2-x*(1-a*a/(1-x)) == (x-(1-a))**2/(1-x)
    finite_residual_gate()
    finite_scalar_menu()
    print("r21 fixed coefficient and gain",cap,old-cap)


def finite_projected_coverage():
    """Exhaust a law whose public rows miss every private row in full space."""
    from itertools import product

    # The public law is uniform on the even-weight plane of F_2^3.
    # Flip its last bit for the private law. Dropping that bit identifies the laws.
    public = (0, 3, 5, 6)
    private = tuple(v ^ 4 for v in public)
    def span(rows):
        values = {0}
        for row in rows:
            values |= {v ^ row for v in values}
        return values

    checked = mixed = 0
    for draws in product(public, repeat=3):
        space = span(draws)
        projected = {v & 3 for v in space}
        for targets in product(private, repeat=2):
            assert all(v not in space for v in targets)
            private_masks = {0}
            if targets[0] ^ targets[1] in space:
                private_masks.add(3)
            if all(v & 3 in projected for v in targets):
                assert 3 in private_masks
            # Construct the augmented image for each selector, including zero.
            for selector in range(4):
                augmented = list(draws) + [
                    v | (((selector >> j) & 1) << 3) for j, v in enumerate(targets)]
                consistent = 8 in span(augmented)
                assert consistent == any((selector & mask).bit_count() % 2
                                         for mask in private_masks)
                mixed += consistent
                checked += 1
    assert checked == 4096 and 0 < mixed < checked
    print("r22 quotient and selector: augmented systems, consistent", checked, mixed)

    # The same shared W is used for all eight targets. Weight the four private
    # records unequally. In projection each atom is dominated with K = 3/2.
    span_counts = {frozenset({0}): 1}
    public_count = 18  # 4*K*D in ambient dimension three
    for _ in range(public_count):
        counts = {}
        for space, count in span_counts.items():
            for row in public:
                enlarged = space | {v ^ (row & 3) for v in space}
                counts[enlarged] = counts.get(enlarged, 0) + count
        span_counts = counts
    assert sum(span_counts.values()) == 4**public_count
    misses = too_few = F(0)
    for space, count in span_counts.items():
        weight = F(count, 4**public_count)
        covered = F(sum(n for v, n in zip(private, (1, 2, 3, 2)) if v & 3 in space), 8)
        misses += weight*(1-covered)
        too_few += weight*((1-covered)**8 + 8*covered*(1-covered)**7)
    assert 0 < misses <= F(3, 2)*2/(public_count+1)
    assert 0 < too_few <= 8*misses/7 < F(2, 3)
    print("r22 projected laws: ordered public samples", 4**public_count,
          "possible spans", len(span_counts))

    # E.6 ordinary atom in Q(cuberoot(-2)). Changing one probe changes the
    # all-label parity while preserving every numerical prime and ideal label.
    modulus, prime = 23*31, 727
    assert all(prime % d for d in range(2, isqrt(prime)+1))
    assert 3**3+2*7**3 == modulus and 7-3*2 == 1 and 1+2*2**3 == 17
    assert 7*(1-2*3*pow(7, -1, modulus)) % modulus == 1
    roots = (357, 718)
    assert all((t**3+2) % prime == 0 and 3*t*t % prime for t in roots)
    assert [pow((1-2*t) % prime, (prime-1)//2, prime) for t in roots] == [1, prime-1]


def round_twenty_two():
    cap, b, k, top = map(F, ("1.94571", ".84432", "1.01386", ".73804"))
    rows = one_bank_witness(b, k, top, F("1e-8"), cap, F(".70710679"), 2**18,
                            F(2**20), F(".70"), 10**10, 37, F(5000021247, 5000000000),
                            local_root_budget=True, recursive_tail=249425, label="r22")
    assert F(973, 500) - cap == F(29, 100000)
    assert rows["residual factorization"] < rows["private screens"] < cap
    assert rows["private screens"] == F(134242220817937100979800593583790331171,
                                        68994124176862568849080320000000000000)
    mu = F(298817972802390517279215653552158363, 2251799813685248000000000000000000000)
    upper = F(547678277, 2**30)
    assert (upper-F(1, 2**30))**3 < mu < upper**3
    assert rows["residual factorization"] == b+F("1e-8")+4*mu/(9*top**2)+F("1.947")*upper
    # Exact multi-field box from the public-row model. The capped pool law
    # below is empirical; its parity coverage is an additional hypothesis.
    degree, width, rational, algebraic, fields = map(
        F, ("1.4135", ".955265", ".92797", ".82767", ".10030"))
    registry = max(rational, algebraic+fields)
    r_loss = 1/(3*degree*rational)
    a_loss = (1/degree+degree*width)/(3*algebraic)
    supply_margin = 2*width-r_loss-a_loss+fields-registry
    assert supply_margin == F(21110390371003, 2171285632827300000) > 0
    model = (2*width, 2*width-r_loss+fields, 2*registry, 35*registry/17)
    assert max(model) == F(191053, 100000) and model[1] < model[0]
    assert a_loss < 36*degree/25 and r_loss+a_loss-fields < 25*degree/12
    assert width*degree**2 > F(6, 5) and 1/degree**3 < F(15, 4)
    defect, scan, conditional_cap = map(F, (".80", "1.910535", "1.91054"))
    assert max(defect, b, algebraic+fields) <= registry
    conditional = {
        "private runs": defect+max(b, cap-b),
        "field and probe setup": fields,
        "capped pool scans": scan,
        "pool resampling": scan,
        "augmented solve": 2*registry,
        "products and verified roots": 35*registry/17,
    }
    assert conditional["private runs"] == F(190139, 100000)
    assert max(model) < max(conditional.values()) == scan < conditional_cap < F(1923, 1000)
    finite_projected_coverage()
    print("r22 conditional sampler charges", {name: str(v) for name, v in conditional.items()})
    print("r22 relaxed public model", [str(v) for v in model], "supply surplus", supply_margin)
    print("r22 fixed coefficient", cap)


def finite_old_field_pool():
    """Keep numerical smoothness, modular evaluation and good ideal slopes explicit."""
    def valuations(number):
        exponents = {}
        trial = 2
        while trial * trial <= number:
            while number % trial == 0:
                exponents[trial] = exponents.get(trial, 0) + 1
                number //= trial
            trial += 1
        if number > 1:
            exponents[number] = 1
        return exponents

    modulus, field_prime, field_root = 713, 7, 3
    evaluation = field_root * pow(field_prime, -1, modulus) % modulus
    assert (evaluation**3 + 2) % modulus == 0
    old = {}
    for y in range(2, 33):
        if valuations(y) != {y: 1}:
            continue
        for x in range(1, y):
            rational = field_prime*x - field_root*y
            norm = x**3 + 2*y**3
            if gcd(rational*norm, modulus) != 1:
                continue
            if max(valuations(abs(rational)), default=1) > 17:
                continue
            norm_factors = valuations(norm)
            if max(norm_factors, default=1) > 23:
                continue
            assert field_prime*(x-y*evaluation)*pow(rational, -1, modulus) % modulus == 1
            labels = set()
            for prime, multiplicity in norm_factors.items():
                # The cubic discriminant is -108. Every good factor is prime to y.
                if prime > 3 and multiplicity % 2:
                    slope = x*pow(y, -1, prime) % prime
                    assert (slope**3 + 2) % prime == 0 and 3*slope**2 % prime
                    labels.add((prime, slope))
            old[x, y] = labels
    assert old == {(1, 2): {(17, 9)}, (1, 3): {(5, 2), (11, 4)}, (4, 7): {(5, 2)}}
    images = {frozenset()}
    for row in old.values():
        images |= {v ^ row for v in images}
    assert len(images) == 8
    print("r23 cubic scan: retained records", len(old), "projected rank", 3)


def finite_prefix_and_support():
    # Each original time cap corresponds to some completed prefix in this slot.
    comparisons = 0
    for size in range(1, 65):
        lengths = sorted({size} | {1 << j for j in range(size.bit_length())})
        masses = [sum((F(1, len(lengths)*n) for n in lengths if i <= n), F(0))
                  for i in range(1, size+1)]
        assert sum(masses) == 1
        for prefix in range(1, size+1):
            assert min(masses[:prefix]) >= F(1, 2*len(lengths)*prefix)
            comparisons += 1

    # Nonuniform private laws on three labels. For every subspace capturing 3/4
    # of the law, build the support from a basis of its actual private atoms.
    # Test (41) for a uniformly selected odd label, with zero as the empty row.
    all_spaces = {frozenset({0})}
    for row in range(1, 8):
        all_spaces |= {space | {v ^ row for v in space} for space in all_spaces}
    assert len(all_spaces) == 16
    tests = 0
    for mask in range(1, 1 << 8):
        rows = [x for x in range(8) if mask >> x & 1]
        total = sum(x+1 for x in rows)
        law = {x: F(x+1, total) for x in rows}
        labels = [sum((p/x.bit_count() for x,p in law.items() if x >> j & 1), F(0))
                  for j in range(3)]
        q, collision = sum(labels), sum(p*p for p in labels)
        for space in all_spaces:
            inside = [x for x in rows if x in space]
            mass = sum(law[x] for x in inside)
            if mass < F(3, 4):
                continue
            generated, support = {0}, 0
            for x in inside:
                if x not in generated:
                    generated |= {v ^ x for v in generated}
                    support |= x
            assert all(x & ~support == 0 for x in inside)
            assert support.bit_count() <= (len(space).bit_length()-1)*max(x.bit_count() for x in rows)
            assert max(F(0), q-F(1, 4))**2 <= support.bit_count()*collision
            tests += 1
    print("r23 prefix lengths tested", comparisons, "private law/subspace checks", tests)

    # In a three-bit registry put mass 3/4 on the line {0,1}. For each
    # realized image, exactly its cardinality of the 2^8 syndromes are solvable.
    weights = {0: 1, 1: 5, 2: 1, 4: 1}
    samples = 8
    span_counts = {frozenset({0}): 1}
    for _ in range(samples):
        next_counts = {}
        for space, count in span_counts.items():
            for x, weight in weights.items():
                new_space = space | {v ^ x for v in space}
                next_counts[new_space] = next_counts.get(new_space, 0)+weight*count
        span_counts = next_counts
    assert sum(span_counts.values()) == 8**samples
    consistent = F(sum(count*len(space) for space, count in span_counts.items()),
                   8**samples * 2**samples)
    assert 0 < consistent < 2*F(5, 8)**samples
    print("r23 exact projected syndrome probability", consistent)


def round_twenty_three():
    k, b, top, r, e = map(F, ("1.01386", ".84432", ".73804", ".92797", ".955265"))
    h_top = (F(1, 2)+F(1, 100*2**18))*3*k*top**2/2
    rational_loss = 1/(3*k*r)
    t_min, eps = F(".23"), F(1, 200)
    theta_min = 1+2*h_top+k*k*t_min
    ap_margin = (F(1, 2)-eps)*theta_min-1-eps
    assert ap_margin > F(".017") and 2-k/(3*b) > 0
    a_max = ((1+2*h_top)/k+k*e)/(3*b)
    supply = max(2*t_min, 2*e-rational_loss-a_max)
    assert supply == F(10019380030060444178014093, 21691405399854940160000000)
    assert 2*t_min < supply < F(".462") and F(".47")-supply > F(".008")
    assert b*2**20 > 2*e and 3 > 2*e
    registry, defect, pool_cap = map(F, (".92797", ".80", ".47"))
    assert pool_cap < defect < F(".81")
    assert 8*F(5, 8)**8 < F(1, 4) and 2*defect == F("1.60")
    costs = {
        "separate scans and prefix merges": F(382107, 200000),
        "private rows": defect+max(b, F(194571, 100000)-b),
        "field setup": F(".10030"),
        "augmented solve": 2*registry,
        "products and verified roots": F(35, 17)*registry,
    }
    claim = F(95527, 50000)
    assert costs["private rows"] == F(190139, 100000)
    assert costs["augmented solve"] == F(92797, 50000)
    assert costs["products and verified roots"] == F(649579, 340000)
    assert claim-max(costs.values()) == F(1, 200000)
    finite_old_field_pool()
    finite_prefix_and_support()
    print("r23 main-field expected count exponent", supply, "Markov saving", pool_cap-supply)
    print("r23 smallest log-M progression margin", ap_margin)
    print("r23 conditional costs", {name: str(value) for name, value in costs.items()})
    print("r23 standing coefficient", F(194571, 100000), "under (38)", claim)


def finite_value_fibres():
    # F = X^3 + 2Y^3 + 2(7X-3Y)(aX^2+bXY+cY^2).
    # Condition on F(1,2)=0 mod p and retain F(3,7)=713.
    counts = {}
    for p in (5, 11, 13, 17, 19):
        forms = set()
        bad = 0
        for b in range(p):
            for c in range(p):
                a = (-17*pow(2, -1, p)-2*b-4*c) % p
                coeffs = tuple(t % p for t in
                               (1+14*a, 14*b-6*a, 14*c-6*b, 2-6*c))
                A, B, C, D = coeffs
                assert (A+2*B+4*C+8*D) % p == 0
                assert (27*A+63*B+147*C+343*D-713) % p == 0
                disc = B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D
                bad += A*disc % p == 0
                forms.add(coeffs)
        assert len(forms) == p**2 and 0 < bad < p**2 and bad <= 5*p
        counts[p] = F(bad, p**2)
    print("r24 conditional cubic bad-prime probabilities", counts)


def finite_tail_records():
    from itertools import combinations, combinations_with_replacement

    def factor(value):
        factors = {}
        for p in range(2, isqrt(value)+1):
            while value % p == 0:
                factors[p] = factors.get(p, 0)+1
                value //= p
        if value > 1:
            factors[value] = 1
        return factors

    # A small arithmetic catalogue. It isolates the terminal norm predicate
    # and the field labels; it does not simulate the private sampler.
    points = {}
    parent_at = {}
    for y in range(2, 70):
        if factor(y) != {y: 1}:
            continue
        for x in range(1, y):
            norm = x**3+2*y**3
            if gcd((7*x-3*y)*norm, 713) != 1:
                continue
            factors = factor(norm)
            parents = [p for p in factors if p > 43]
            if len(parents) != 1 or parents[0] > 8*43 or factors[parents[0]] != 1:
                continue
            labels = {}
            for p, power in factors.items():
                if 3 < p <= 43:
                    slope = x*pow(y, -1, p) % p
                    assert (slope**3+2) % p == 0 and 3*slope**2 % p
                    labels[p, slope] = power
            points[x, y] = labels
            parent = parents[0]
            parent_at[x, y] = (parent, x*pow(y, -1, parent) % parent)
    assert len(points) == 38
    assert sum(any(power > 1 for power in labels.values()) for labels in points.values()) == 8
    assert {s for labels in points.values() for p, s in labels if p == 43} == {9, 11, 23}

    def det(left, right):
        return left[0]*right[1]-left[1]*right[0]

    for left, right in combinations(points, 2):
        shared = points[left].keys() & points[right].keys()
        assert shared == {label for label in points[left] if det(left, right) % label[0] == 0}

    # Give each unordered triple equal weight, with its middle occurrence
    # negative. Recover the exact field parity from signed valuations.
    marginal = {}
    set_counts = {}
    marked_mass = {}
    for picks in combinations_with_replacement(points, 3):
        odd_points = sorted(pt for pt in set(picks) if picks.count(pt) % 2)
        totals = {}
        for sign, pt in zip((1, -1, 1), picks):
            for label, power in points[pt].items():
                totals[label] = totals.get(label, 0)+sign*power
        mark = odd_points[0]
        tail = {label for label, power in points[mark].items() if power == 1}
        survivors = frozenset(label for label in tail if totals[label] % 2)
        losses = sum(det(mark, pt) % p == 0
                     for pt in odd_points if pt != mark for p, _ in tail)
        assert len(survivors) >= len(tail)-losses
        set_counts[survivors] = set_counts.get(survivors, 0)+1
        for label in survivors:
            marginal[label] = marginal.get(label, F(0))+F(1, len(survivors))
            key = mark, label
            marked_mass[key] = marked_mass.get(key, F(0))+F(1, len(survivors))
    total = sum(set_counts.values())
    assert total == comb(len(points)+2, 3)
    q = sum(marginal.values())/total
    assert 0 < q == 1-F(set_counts[frozenset()], total) < 1
    collision = sum((mass/total)**2 for mass in marginal.values())
    from_pairs = sum(F(n1*n2*len(s1 & s2), len(s1)*len(s2)*total**2)
                     for s1, n1 in set_counts.items() if s1
                     for s2, n2 in set_counts.items() if s2)
    assert 0 < collision == from_pairs < q*q
    diagonal = sum((weight/total)**2 for weight in marked_mass.values())
    max_load = max(sum(key[1] == label for key in marked_mass) for label in marginal)
    cross = sum(left*right/total**2
                for (p, i), left in marked_mass.items()
                for (r, j), right in marked_mass.items() if p != r and i == j)
    assert diagonal + cross == collision and cross <= (max_load-1)*diagonal
    parent_mass = {}
    cell_counts = {}
    for (point, _), weight in marked_mass.items():
        parent = parent_at[point]
        parent_mass[parent] = parent_mass.get(parent, F(0))+weight/total
        cell_counts[parent] = cell_counts.get(parent, 0)+1
    parent_collision = sum(mass**2 for mass in parent_mass.values())
    assert sum(parent_mass.values()) == q
    assert parent_collision/max(cell_counts.values()) <= diagonal <= parent_collision
    print("r26 cubic parent collision", parent_collision, "largest occupied cell count",
          max(cell_counts.values()))
    print("r25 completed fixture: identical", diagonal, "distinct", cross, "load", max_load)
    print("r24 terminal cubic records", len(points), "signed triples", total,
          "selection mass", q, "common-label probability", collision)


def finite_pinned_parities():
    from itertools import combinations, product

    # Take a public dependence of the syndromes. Vary the hidden roots of
    # the selected squares independently and count every product in its fibre.
    modulus = 23*31
    for syndromes in product(range(4), repeat=3):
        for mask in range(1, 8):
            selected = [i for i in range(3) if mask >> i & 1]
            syndrome = 0
            for i in selected:
                syndrome ^= syndromes[i]
            if syndrome == 0:
                break
        assert syndrome == 0 and selected
        counts = {1: 1}
        target = 1
        for i in selected:
            value = (i+2)**2
            roots = [x for x in range(modulus) if x*x % modulus == value]
            next_counts = {}
            for x, weight in counts.items():
                for root in roots:
                    y = x*root % modulus
                    next_counts[y] = next_counts.get(y, 0)+weight
            counts = next_counts
            target = target*value % modulus
        assert len(counts) == 4 and len(set(counts.values())) == 1
        assert all(x*x % modulus == target for x in counts)

    # Check every observation mask on one active block through order seven.
    for mask in range(255):
        even, odd = {}, {}
        for x in range(256):
            counts = odd if x.bit_count() % 2 else even
            observed = x & mask
            counts[observed] = counts.get(observed, 0)+1
        assert even == odd and set(even.values()) == {2**(7-mask.bit_count())}
    # On six blocks, consider every projected defect spanned by two vectors.
    # The private odd-pair law is obtained by choosing four active blocks first.
    pairs = {}
    for active in combinations(range(6), 4):
        for i, j in combinations(active, 2):
            pair = (1 << i) | (1 << j)
            pairs[pair] = pairs.get(pair, 0)+1
    assert set(pairs.values()) == {6}
    for s, t in product(range(64), repeat=2):
        witnesses = [x for x in range(64) if (x & s).bit_count() % 2 == 0
                     and (x & t).bit_count() % 2 == 0 and 2 <= x.bit_count() <= 4]
        assert witnesses
        x = witnesses[0]
        hit = F(sum(n for pair, n in pairs.items() if (pair & x).bit_count() % 2),
                sum(pairs.values()))
        a = x.bit_count()
        assert hit == F(2*a*(6-a), 6*5) > F(1, 8)
    print("r24 pinned syndrome triples", 4**3, "block masks", 255,
          "ordered defect generator pairs", 64**2)


def round_twenty_four():
    b, k, top, z, slack = map(F, (".84432", "1.01386", ".73804", ".81", "1e-8"))
    height = (F(1, 2)+F(1, 100*2**18))*3*k*top**2/2
    rational = 1/(3*k*b)
    g = (b+(1+2*height+F(1, 2**20))*rational+3*slack)/(2*b-k/3)
    theta = 1+2*height+k*k*g*b
    algebraic = theta/(3*k*b)
    all_atoms = 2*g*b-algebraic
    weak = 2*g*b-algebraic*b/z
    assert weak == F(203852155872048603950715947, 255564246281932800000000000)
    assert all_atoms-z < F(".035") < weak < F(".798") < F(".799") < F(".80")
    assert b-weak > F(".046") and F(".799")-weak > F(".001")
    assert (F(1, 2)-F(1, 200))*theta-1-F(1, 200) > F(".39")
    assert (F(".32")*3 < 1 <= F(".32")*4) and g > 1 and 2*g*b < 3*z
    sample, defect, cap = map(F, (".4025", ".80", "1.94571"))
    assert 2*sample-defect == z-2*sample == F(".005")
    assert max(b, cap-b) == F(110139, 100000)
    assert sample+max(b, cap-b) == F(150389, 100000)
    # Exact iid distinct-label probabilities with unequal integer masses.
    from itertools import combinations, product
    tests = 0
    for weights in product(range(1, 5), repeat=4):
        for j in range(2, 5):
            distinct = 0
            for indices in combinations(range(4), j):
                term = factorial(j)
                for index in indices:
                    term *= weights[index]
                distinct += term
            assert F(distinct, sum(weights)**j) <= F(factorial(4), factorial(4-j)*4**j)
            tests += 1
    finite_value_fibres()
    finite_tail_records()
    finite_pinned_parities()
    print("r24 catalogue exponents: all", all_atoms, "square or bad", all_atoms-z,
          "weak", weak, "profile saving", b-weak)
    print("r24 distinct-label checks", tests, "diagnostic cost", sample+max(b, cap-b),
          "standing", cap, "conditional on original (38)", F(95527, 50000))



def finite_terminal_lattice():
    from itertools import combinations

    # The gcd of the maximal minors is the index in the integer image.
    # Its successive ratios test the spacing after earlier exact values.
    def determinant(rows):
        if not rows:
            return 1
        return sum((-1)**i * value * determinant(
            [row[:i] + row[i+1:] for row in rows[1:]])
                   for i, value in enumerate(rows[0]))

    points = [(1, 2), (2, 5), (1, 3), (3, 7), (3, 8), (5, 11)]
    tests = 0
    for size in range(1, 5):
        for sample in combinations(points, size):
            evaluations = [[x**i * y**(5-i) for i in range(6)] for x, y in sample]
            index = gcd(*(abs(determinant([[row[i] for i in cols] for row in evaluations]))
                          for cols in combinations(range(6), size)))
            predicted = 1
            for (x, y), (u, v) in combinations(sample, 2):
                predicted *= abs(x*v-y*u)
            assert index == predicted
            tests += 1
    print("r25 exact affine image indices", tests)


def finite_effective_rank():
    from itertools import product
    # (ideal1, ideal2,private-only, norm1,norm2), two norm identities.
    records = [0b01001, 0b10010]
    private = 0b00100
    full_support = [0, private]
    for row in records:
        full_support += [value ^ row for value in full_support]
    assert len(set(full_support)) == 8
    full_zero_tests = [a for a in range(32)
                       if all((a & v).bit_count() % 2 == 0 for v in full_support)]
    assert set(full_zero_tests) == {0, 0b01001, 0b10010, 0b11011}
    # Use the two public vectors and the private vector as a basis.
    # H has dimension one, h=2. Check the full moment sum outside H.
    public = [1, 2]
    draws = 4
    exceptional = {0, 4}
    union = sum(F(sum((a & row).bit_count() % 2 == 0 for row in public), 2)**draws
                for a in range(8) if a not in exceptional)
    assert union == F(1, 4)
    failures = 0
    for samples in product(public, repeat=draws):
        annihilator = [a for a in range(8)
                       if all((a & row).bit_count() % 2 == 0 for row in samples)]
        if set(annihilator) - exceptional:
            failures += 1
            continue
        span = {0, 1, 2, 3}
        for left, right in product(range(8), repeat=2):
            assert any(x in span for x in (left, right, left ^ right))
    assert F(failures, 2**draws) == F(1, 8) <= union
    print("r25 effective rank: ambient identities", len(full_zero_tests),
          "union", union, "exact miss", F(failures, 2**draws))


def round_twenty_five():
    z, k, b, top, xi = map(F, (".84", "1.01386", ".84432", ".73804", "1e-8"))
    h = (F(1, 2)+F(1, 100*2**18))*3*k*top**2/2
    r = 1/(3*k*b)
    g = (b+(1+2*h+F(1, 2**20))*r+3*xi)/(2*b-k/3)
    theta = 1+2*h+k*k*g*b
    ab, az = theta/(3*k*b), theta/(3*k*z)
    s, weak = 2*g*b-ab, 2*g*b-az
    assert ab+z > az and 2*g*b > 2*b > b+z
    codegree = 4*b+5*(s-b-z)
    sparse = 2*b+400*(weak-b)
    load = 2*b+3000*(s-z-F(".005"))
    assert codegree < F("-.82") and sparse < F("-.57") and load < F("-.34")
    joint = ab+r/2**20
    per_call = joint+xi-(2*g-1)*b
    assert per_call == -2*xi and xi+per_call == -xi
    assert F(".815")-F(".005") == F(".81")
    slot, scan, private = map(F, (".10030", "1.910535", "1.10139"))
    dimension, allowance, claim = map(F, (".92797", ".80", "1.91054"))
    assert b+slot < private and b > allowance and slot < b
    costs = [scan-slot+slot, allowance+private, 2*dimension, 35*dimension/17]
    assert costs == [F(382107, 200000), F(190139, 100000), F(92797, 50000), F(649579, 340000)]
    assert claim-max(costs) == F(1, 200000)
    assert private+F(".81") == F(191139, 100000)
    # Enumerate every four-record pilot, retaining membership once per label.
    # Each row type has probability 1/4. The final two types share a mark.
    from itertools import product
    rows = [(0, ()), (1, (0,)), (2, (0, 1)), (2, (1, 2))]
    inclusion = [F(sum(i in labels for _, labels in rows), 4) for i in range(3)]
    pilot_checks = 0
    for pilot in product(range(4), repeat=4):
        flagged = {i for i in range(3) if sum(i in rows[j][1] for j in pilot) >= 2}
        masses = {}
        for point, labels in rows:
            retained = set(labels)-flagged
            for i in retained:
                masses[point, i] = masses.get((point, i), F(0))+F(1, 4*len(retained))
        by_label = [sum(v for (_, j), v in masses.items() if j == i) for i in range(3)]
        assert all(mass <= r for mass, r in zip(by_label, inclusion))
        diagonal = sum(v*v for v in masses.values())
        distinct = sum(v*w for (a, i), v in masses.items()
                       for (b0, j), w in masses.items() if a != b0 and i == j)
        assert diagonal+distinct == sum(v*v for v in by_label)
        assert sum(by_label) == F(sum(bool(set(labels)-flagged) for _, labels in rows), 4)
        pilot_checks += 1
    print("r25 fixed-pilot readouts", pilot_checks, "pilot cost", private+F(".81"))
    # Start a child after its generating atom. Compare the copied ceiling
    # transitions with membership in the terminal parent's exact interval.
    edges = 0
    base = 32
    for start in range(1, 193):
        levels = [start]
        while levels[-1] > 0:
            levels.append(8*levels[-1]//25)
        last = levels[-2]
        for level in range(len(levels)-1):
            ceiling = base << levels[level]
            for threshold in {base, base << last, ceiling}:
                for child in (threshold-1, threshold, threshold+1):
                    if child > ceiling:
                        continue
                    active = next((i for i in range(level, len(levels)-1)
                                   if child > base << levels[i+1]), None)
                    assert (active == len(levels)-2) == (base < child <= base << last)
                    edges += 1
    print("r25 pass-through boundary checks", edges)
    finite_terminal_lattice()
    finite_effective_rank()
    print("r25 exponents: five points", codegree, "weak parents", sparse,
          "single label", load, "per-call saving", -per_call, "per-run saving", -xi-per_call)
    print("r25 standing", F(194571, 100000), "conditional on effective rank", claim,
          "costs", costs)


def finite_full_pool():
    from itertools import combinations, product

    def span(rows):
        values = {0}
        for row in rows:
            values |= {value ^ row for value in values}
        return values

    # The same support can be poorly covered by sampling its indices.
    pool = [1]*15 + [2]
    assert 2 in span(pool)
    rare_miss = F(sum(not (row & 2) for row in pool), len(pool))**4
    assert rare_miss == F(50625, 65536) > F(1, 4)

    # W=<1>, A=<1,2>, h=2. Only one of the four private types lies in A.
    public = [1, 1]
    private = [3, 4, 8, 12]
    w = span(public)
    space = span([1, 2])
    assert len(span(public + private)) // len(w) == 8
    assert len(space) // len(w) == 2 and F(sum(v in space for v in private), 4) == F(1, 4)
    met = 0
    for rows in product(private, repeat=4):
        if sum(row in space for row in rows) < 2:
            continue
        met += 1
        # Compute the XOR of each nonempty private subset, then test membership
        # in the actual public span. No column names outside the records are needed.
        def dependent(indices):
            value = 0
            for i in indices:
                value ^= rows[i]
            return value in w

        assert any(dependent(indices) for size in range(1, 5)
                   for indices in combinations(range(4), size))
    tail = sum(comb(4, j)*F(1, 4)**j*F(3, 4)**(4-j) for j in range(2, 5))
    assert F(met, 4**4) == tail == F(67, 256)
    print("r26 full-pool checks: rare public miss", rare_miss,
          "private concentration fixture", tail)


def finite_visit_retries():
    from itertools import product

    # A verified candidate has two children. A visited success followed by
    # a failure can retry. A factor stops immediately. Enumerate two trials.
    left = ("visited", "clear", "fail", "factor")
    right = ("clear", "fail", "fail", "factor")
    counts = dict.fromkeys(left, 0)
    restored = 0
    for l1, r1, l2, r2 in product(left, right, left, right):
        outcome = "fail"
        for lval, rval in ((l1, r1), (l2, r2)):
            if lval == "factor" or (lval != "fail" and rval == "factor"):
                outcome = "factor"
                break
            if lval != "fail" and rval != "fail":
                outcome = lval
                break
        counts[outcome] += 1
        restored += l1 == "visited" and r1 == "fail" and outcome == "clear"
    retry = F(1, 4) + F(2, 4)*F(2, 4)
    no_visit = F(1, 4)*F(1, 4)*(1+retry)
    success = F(2, 4)*F(1, 4)*(1+retry)
    assert F(counts["clear"], 256) == no_visit == F(3, 32)
    assert F(counts["clear"]+counts["visited"], 256) == success == F(3, 16)
    assert F(counts["fail"], 256) == retry**2 and restored == 2
    assert no_visit/success == F(1, 2)
    print("r26 capped local traces", sum(counts.values()), "no-visit mass", no_visit,
          "completed mass", success, "visit discarded before clear success", restored)


def round_twenty_six():
    delta, width, rational, base, claim = map(F, (".10030", ".955265", ".92797",
                                                   ".84432", "1.91054"))
    old = F(10019380030060444178014093, 21691405399854940160000000)
    auxiliary = 4/(3*base*(F("1.94571")-base-2*F("1e-8")))
    exponents = []
    for degree, cutoff in ((auxiliary, base), (F("1.4135"), F(".82767"))):
        rprice = 1/(3*degree*rational)
        small = delta+2*F(".54")-rprice
        large = delta+2*width-rprice-(1/degree+degree*width)/(3*cutoff)
        assert 2-degree/(3*cutoff) > 0 and small < large
        assert F(99, 200)*(1+degree**2*F(".54"))-F(201, 200) > F(".02")
        exponents.append(max(small, large))
    assert exponents == [F(241860163399338754009823113531, 256148463562087486476600000000),
                         F(251863629885640073, 271410704103412500)]
    cap = F(".945")
    assert cap-max(*exponents, delta+old) > F(".00078")
    assert F(".58")-(delta+old) > F(".017")
    excess = 3*F("1e-8")+1/(2**20*3*F("1.01386")*base)
    assert excess == F(4122865284697, 10272267302400000000)
    parent_union = 2*base + 4_000_000*(excess-F(".000001"))
    assert parent_union < F("-.70") < -delta
    assert F(".815")-F(".000001") == F(".814999")
    assert F(".705")+delta-(F(".80")+F(".005")) == F(".00030")
    assert 2*(2**64)-1 < 2**65
    private = F(".80")+F(".009")+F("1.10139")
    costs = [F("1.910535"), private, 2*cap, (2+F(1, 64))*cap]
    assert costs == [F(382107, 200000), F(191039, 100000), F(189, 100), F(24381, 12800)]
    assert claim-max(costs) == F(1, 200000)
    finite_visit_retries()
    finite_full_pool()
    print("r26 full-scan expected exponents", *exponents, "count cap", cap)
    print("r26 parent catalogue factorial union exponent", parent_union)
    print("r26 costs", *costs, "conditional on (51)", claim, "standing", F(194571, 100000))


def finite_tilted_shapes():
    from collections import Counter
    from itertools import combinations
    from math import prod

    # Positive coordinate products and four sign pairs. Use the unit square
    # classes of 15. The coordinate limit is a separate toy size bound.
    bands = ((7, 11, 13, 17, 19, 23), (37, 41, 67, 71))
    ceilings = (32, 128)
    quotas = (2, 1)
    divisor = 2
    limit = 12000
    squares = {1, 4}
    root_count = 4
    weights = {}
    visits = {}
    totals = []
    means = []
    for primes, ceiling in zip(bands, ceilings):
        for p in primes:
            cells = (ceiling // p).bit_length() - 1
            weights[p] = F(1, (1 << (cells // divisor)) * p)
            visits[p] = F(p % 5, 5)
        total = sum(weights[p] for p in primes)
        totals.append(total)
        means.append(sum(weights[p] * visits[p] for p in primes) / total)
    assert len({weights[p]*p for p in weights}) > 1
    unrestricted = sum(F(1, p) for p in bands[0])
    for representative in (1, 2, 7, 11):
        cls = {representative*s % 15 for s in squares}
        assert root_count * sum(F(1, p) for p in bands[0] if p % 15 in cls) <= 2*unrestricted
    upper = prod(z**k for z, k in zip(ceilings, quotas))
    inflation = 1
    while inflation**divisor * limit < upper:
        inflation *= 2
    cover = 8*limit**2 * inflation**2 * unrestricted / totals[0]
    cover *= prod(t**(2*k) / factorial(k)**2 for t, k in zip(totals, quotas))
    products = []
    for pair in combinations(bands[0], 2):
        for p in bands[1]:
            factors = pair + (p,)
            if prod(factors) <= limit:
                products.append((prod(factors), factors, prod(visits[q] for q in factors)))
    count = 0
    weighted = F(0)
    occurrences = Counter()
    for u, left, weight_u in products:
        for v, right, weight_v in products:
            if gcd(u, v) != 1:
                continue
            ratio = u * pow(v, -1, 15)
            signs = 2*sum((sign*ratio) % 15 in squares for sign in (-1, 1))
            multiplicity = signs * root_count
            count += multiplicity
            weighted += multiplicity * weight_u * weight_v
            for p in left + right:
                occurrences[p] += multiplicity
    assert (count, weighted) == (1280, F(73088, 15625))
    assert weighted <= cover * means[0]**3 * means[1]**2
    for primes, k, total in zip(bands, quotas, totals):
        for p in primes:
            assert 0 < occurrences[p] <= cover * 2*k*weights[p]/total
    print("r27 signed shape count with fibres", count, "weighted count", weighted)


def finite_reached_children():
    from itertools import product

    # Outcomes per raw trial: rejection, factor, verified list (1,1,2),
    # and verified list (2). A failure at child 1 retries the parent.
    lists = ((), (), (1, 1, 2), (2,))
    for raw, candidates in ((2, 2), (3, 1)):
        reached = {1: 0, 2: 0}
        tape_count = 4**raw * 2**(2*raw)
        for tape in product(range(4), repeat=raw):
            for bits in product((0, 1), repeat=2*raw):
                used = 0
                for i, outcome in enumerate(tape):
                    if used == candidates or outcome == 1:
                        break
                    if not lists[outcome]:
                        continue
                    used += 1
                    for j, child in enumerate(lists[outcome]):
                        reached[child] += 1
                        if child == 1 and not bits[2*i+j]:
                            break
                    else:
                        break
        cap = min(F(raw), F(candidates)/F(1, 2))
        for child, total in reached.items():
            multiplicity = F(sum(seq.count(child) for seq in lists), 4)
            assert 0 < F(total, tape_count) <= multiplicity*cap
        print("r27 reached child masses", raw, candidates,
              *(F(reached[t], tape_count) for t in (1, 2)), "tape multiplier", cap)


def finite_pilot_parent_bound():
    from collections import Counter
    from itertools import combinations

    # Each entry is one raw outcome of the same bank. None has no row,
    # parent zero skips the last box, and parent 1 has only a broad label.
    rows = [None, None, (0, ()), (1, (0,)), (2, (1,)), (3, (1, 2)),
            (4, (2,)), (5, (3,)), (5, (3,)), (6, (4,)), (7, (5,)), (8, (6,))]
    reached = Counter(row[0] for row in rows if row and row[0])
    reached[2] += 1  # an abandoned call
    loads = sorted(reached.values(), reverse=True)
    narrow = set(range(1, 7))
    assert all(len({p for p, labels in filter(None, rows) if i in labels}) <= 2 for i in narrow)
    positive = 0
    for size in range(8):
        for labels in combinations(range(7), size):
            flagged = set(labels)
            escaped = sum(bool(set(row[1]) - flagged) for row in rows if row)
            parent_cap = 2*len(flagged & narrow)
            lower = len(list(filter(None, rows)))-1-1-sum(loads[:parent_cap])
            assert escaped >= lower
            positive += lower > 0
    assert positive > 2
    print("r27 pilot parent test", 2**7, "flag sets,", positive, "positive lower bounds")


def finite_slot_quotient():
    # Formal bits: shared 1,2,4; private slots (8,16), (32,64); extra 128.
    # Duplicate local projections generate a pure shared vector in W.
    public = (1 ^ 8, 1 ^ 4 ^ 8, 2 ^ 32, 1 ^ 128)
    def reduce_row(row):
        for pivot, lift in ((8, 1), (32, 2), (128, 1)):
            if row & pivot:
                row ^= pivot | lift
        return row & ~4

    public_span = {0}
    for row in public:
        public_span |= {x ^ row for x in public_span}
    assert {x for x in range(256) if reduce_row(x) == 0} == public_span
    local_rows = ((1, 2 ^ 8, 16 ^ 8, 16 ^ 2),
                  (0, 1 ^ 32, 64 ^ 1, 64 ^ 32))
    samples = [(reduce_row(row), F(weight, 4))
               for rows, weight in zip(local_rows, (F(1, 3), F(2, 3))) for row in rows]
    def extend(space, row):
        return space | frozenset(x ^ row for x in space)

    spaces = {frozenset([0])}
    for row in (1, 2, 16, 64):
        # Include all possible graphs over the new bit.
        previous = spaces.copy()
        for subspace in previous:
            for offset in range(row):
                if offset & ~(1 | 2 | 16 | 64) == 0:
                    spaces.add(extend(subspace, row ^ offset))
    assert len(spaces) == 67
    def mass(space):
        return sum(weight for row, weight in samples if row in space)

    direct = [max(mass(sp) for sp in spaces if len(sp) <= 2**k) for k in range(5)]
    graphs = [F(0)] * 5
    # A one-dimensional local image is specified by the shared value
    # on its generator modulo E. None chooses the zero-dimensional image.
    from itertools import product
    for shared in (sp for sp in spaces if all(x < 4 for x in sp)):
        for lifts in product((None, 0, 1, 2, 3), repeat=2):
            combined = shared
            for bit, lift in zip((16, 64), lifts):
                if lift is not None:
                    combined = extend(combined, bit ^ lift)
            rank = len(shared).bit_length()-1 + sum(lift is not None for lift in lifts)
            assert len(combined) == 2**rank
            for budget in range(rank, 5):
                graphs[budget] = max(graphs[budget], mass(combined))
    assert direct == graphs == [F(1, 6), F(5, 12), F(3, 4), F(11, 12), F(1)]
    print("r27 quotient maximal mass at ranks zero through four", *direct)


def round_twenty_seven():
    delta, h, rarity = map(F, (".10030", ".80", ".009"))
    eligible_slots = delta - rarity
    local_dimension = h + rarity - delta
    assert (eligible_slots, local_dimension) == (F(913, 10000), F(7087, 10000))
    assert F(".58") < local_dimension
    assert local_dimension-F(".81") == -F(1013, 10000) < -rarity
    xi = F("1e-8")
    assert -F(".815")+2*xi == -F(40749999, 50000000)
    z, k, b, top = map(F, (".844318", "1.01386", ".84432", ".73804"))
    high = (F(1, 2)+F(1, 100*2**18))*3*k*top**2/2
    g = (b+(1+2*high+F(1, 2**20))/(3*k*b)+3*xi)/(2*b-k/3)
    ab = (1+2*high+k*k*g*b)/(3*k*b)
    az = ab*b/z
    s = 2*g*b-ab
    order = 4_000_000
    catalogue = (4*b+5*(s-b-z), 2*b+order*(2*g*b-az-b),
                 2*b+order*(s-z-F(".000003")))
    assert ab+z > az and 2*g*b > 2*b > b+z
    assert all(x < y for x, y in zip(catalogue, (F("-.84"), -7, F("-.70"))))
    assert max(catalogue)+delta < F("-.60")
    assert F(".81")+F(".000003") == F(810003, 1000000)
    print("r27 narrow tail catalogue union exponents", *catalogue)
    scan = F(".10030") + F("1.810235")
    charges = (scan, h+rarity+F("1.10139"), 2*F(".945"), F(129, 64)*F(".945"))
    assert charges == (F(382107, 200000), F(191039, 100000), F(189, 100), F(24381, 12800))
    assert F(95527, 50000)-max(charges) == F(1, 200000)
    finite_tilted_shapes()
    finite_reached_children()
    finite_pilot_parent_bound()
    finite_slot_quotient()
    print("r27 necessary slot and local dimension exponents", eligible_slots, local_dimension,
          "standing", F(194571, 100000), "conditional", F(95527, 50000))


def finite_parent_opportunities():
    from itertools import product

    # 0 rejects rationally, 1 exits with a factor, 2 fails the algebraic
    # test, 3 launches a child. Its failure retries the parent.
    for raw_cap, opportunity_cap in ((3, 1), (4, 2)):
        total = 0
        for tape in product(range(4), repeat=raw_cap):
            for successful in product((False, True), repeat=raw_cap):
                used = 0
                for i, outcome in enumerate(tape):
                    if outcome == 1 or used == opportunity_cap:
                        break
                    if outcome >= 2:
                        used += 1
                    if outcome == 3:
                        total += 1
                        if successful[i]:
                            break
        mass = F(total, 8**raw_cap)
        assert 0 < mass <= F(opportunity_cap, 2)
        print("r28 child launches per top tape", raw_cap, opportunity_cap, mass)


def finite_large_children():
    from itertools import product

    primes = (2, 3, 5, 7, 11, 13, 17)
    verified = deficient = 0
    for exponents in product(range(3), repeat=len(primes)):
        for exceptional in (set(), {7}, {11, 13}):
            active = {p for p, e in zip(primes, exponents) if p > 5 and e % 2 and p not in exceptional}
            has_exception = any(p > 5 and (e == 2 or (e and p in exceptional))
                                for p, e in zip(primes, exponents))
            norm = 1
            for p, e in zip(primes, exponents):
                norm *= p**e
            verified += 1
            if len(active) < 2:
                deficient += 1
                if not has_exception:
                    multiplier = next(iter(active), 1)
                    smooth = norm // multiplier
                    for p in primes[:3]:
                        while smooth % p == 0:
                            smooth //= p
                    assert smooth == 1 and multiplier <= 17**2
    print("r28 smooth cofactor classification", deficient, "deficient of", verified)


def finite_bank_selected_targets():
    from itertools import product

    # The second state copies its label. The other two launch one child
    # with a bank-specific row of raw probabilities (missing mass fails).
    kernels = (
        ((3, 0, 1), (0, 4, 0), (3, 0, 0)),
        ((0, 0, 3), (0, 4, 0), (1, 0, 3)),
    )
    profile = (F(1, 3),) * 3
    start = (F(1, 2), F(1, 3), F(1, 6))
    def forward(mass, kernel):
        return tuple(sum(mass[i]*kernel[i][j]/4 for i in range(3)) for j in range(3))

    terminal = [forward(forward(start, kernel), kernel) for kernel in kernels]
    choices = []
    for targets in product(range(3), repeat=2):
        tests = [tuple(F(int(j == target)) for j in range(3)) for target in targets]
        mass = sum(law[target] for law, target in zip(terminal, targets))/2
        for _ in range(2):
            # Move an indicator backwards in each realized bank, keeping
            # its correlation with that bank's transport in the integral.
            next_tests = []
            profile_second = F(0)
            test_second = F(0)
            for w, kernel in zip(tests, kernels):
                incoming = forward(profile, kernel)
                profile_second += sum(x*x/p for x, p in zip(incoming, profile))/2
                test_second += sum(p*x*x for p, x in zip(profile, w))/2
                next_tests.append(tuple(sum(kernel[i][j]*w[j]/4 for j in range(3))
                                        for i in range(3)))
            integral = sum(sum(p*x for p, x in zip(profile, w)) for w in next_tests)/2
            assert integral**2 <= profile_second*test_second
            tests = next_tests
        assert mass == sum(sum(p*x for p, x in zip(start, w)) for w in tests)/2
        choices.append((mass, targets))
    independent = max(m for m, (i, j) in choices if i == j)
    adaptive = max(m for m, _ in choices)
    assert adaptive == sum(max(law) for law in terminal)/2 > independent
    print("r28 fixed and bank-selected target maxima", independent, adaptive)


def finite_window_deletions():
    # Fix F(0)=1 and F(1)=0 in the cubic coefficient fibre over each prime.
    # Count singular forms and zero leading coefficients on the joint event.
    counts = []
    for p in (7, 11, 13):
        bad = 0
        for a in range(p):
            for b in range(p):
                c = (-1-a-b) % p
                discriminant = b*b*c*c-4*a*c**3-4*b**3-27*a*a+18*a*b*c
                bad += a*discriminant % p == 0
        assert F(bad, p**3) <= F(5, p**2)
        counts.append(bad)
    print("r28 exceptional cubic counts on the evaluation fibres", *counts)


def finite_spoiled_witnesses():
    from itertools import product

    # Each vertex is weak, has an external witness, or points to a different
    # selected vertex. Weak and external vertices have identical cut scores.
    n = 5
    choices = [(-1,) + tuple(j for j in range(n) if j != i) for i in range(n)]
    least = n
    patterns = 0
    for targets in product(*choices):
        best = 0
        total = 0
        for red in range(1 << n):
            kept = sum(bool(red & (1 << i)) and (j < 0 or not red & (1 << j))
                       for i, j in enumerate(targets))
            best = max(best, kept)
            total += kept
        assert 4*total >= n * (1 << n) and 4*best >= n
        least = min(least, best)
        patterns += 1
    assert (patterns, least) == (3125, 2)
    print("r28 spoiled leaf witnesses", patterns, "patterns, least maximum cut", least)


def round_twenty_eight():
    k, b, q0, r, slope, xi = map(F, ("1.01386", ".84432", ".70", ".32", ".51", "1e-8"))
    quota = F("1.10139")
    assert k*slope/(3*r) < b
    loss = (k*(1-q0/8)/(3*r*q0), k*(slope-r/8)/(3*r*r))
    gap0, gap1 = (x-quota for x in loss)
    assert (gap0, gap1) == (F(18501317, 67200000), F(17270899, 38400000))
    assert min(gap0, gap1/2-xi) - F(".10") - F(".10030") > 0
    assert b-2*xi > F(".83") > F(".815")
    cover_price = (F(".83")-F(".810003"))/2
    assert cover_price == F(19997, 2000000)
    def transport_saving(cover, steps):
        saving = b-cover
        for _ in range(steps):
            saving = saving/2-xi
        assert saving == (b-cover+2*xi)/2**steps-2*xi
        return saving
    pilot_saving = transport_saving(F(".810003"), 20)
    rank_saving = transport_saving(F(".708703"), 3)
    assert pilot_saving > F("1e-8") and transport_saving(F(".810003"), 21) < 0
    assert rank_saving > F(".0169") > F(".012") > F(".009")
    m = 500000
    assert 4*m == 2000000 and 2*m*xi-F(".009") == F(1, 1000)
    assert F(".70870") + F(".000003") == F(".708703")
    scan = F(".10030") + F("1.810235")
    charges = (scan, F(".80")+F(".009")+quota, 2*F(".945"), F(129, 64)*F(".945"))
    assert charges == (F(382107, 200000), F(191039, 100000), F(189, 100), F(24381, 12800))
    assert F(95527, 50000)-max(charges) == F(1, 200000)
    finite_parent_opportunities()
    finite_large_children()
    finite_bank_selected_targets()
    finite_window_deletions()
    finite_spoiled_witnesses()
    print("r28 breadth savings before/after transport", gap0, gap1/2-xi,
          "top-origin pilot cover saving", cover_price, "rare loss", 2*m*xi)
    print("r28 pilot and rank transport savings", pilot_saving, rank_saving)
    print("r28 full-pool charges", *charges, "conditional", F(95527, 50000),
          "standing", F(194571, 100000))


def finite_combined_slopes():
    from collections import Counter

    # The two points have the same CRT slope (2 mod 3 and 1 mod 5).
    # Their determinant has a second factor of 3 after division by 15.
    modulus, period = 15, 12
    points = (11, 101)
    phase_count = Counter()
    accepted = 0
    for c in range(modulus * period):
        for e in range(modulus * period):
            def value(t):
                return 1 + c*t + e*t*t
            both_roots = value(2) % 3 == 0 and value(1) % 5 == 0
            values = tuple(value(t) for t in points)
            assert both_roots == all(v % modulus == 0 for v in values)
            if both_roots:
                phase_count[tuple(v // modulus % period for v in values)] += 1
                accepted += 1
    reduced_period = (points[1] - points[0]) // modulus
    assert accepted == (modulus * period)**2 // modulus
    assert set(phase_count) == {(i, j) for i in range(period) for j in range(period)
                                if (i - j) % reduced_period == 0}
    assert len(set(phase_count.values())) == 1
    print("r29 two-root residue pairs, phases, lifts per phase",
          accepted, len(phase_count), min(phase_count.values()))


def finite_weighted_retries():
    from functools import lru_cache

    # Equiprobable raw outcomes. A failed sibling discards a window hit.
    # An algebraic rejection spends an opportunity, but no candidate.
    outcomes = ("raw reject", "test reject", "child fail after hit",
                "child fail", "factor", "plain success", "hit success", "two hits")
    weights = {"plain success": F(1), "hit success": F(1, 2), "two hits": F(1, 4)}
    trial_weight = sum(weights.values()) / len(outcomes)
    trial_absorption = F(1 + len(weights), len(outcomes))

    @lru_cache(None)
    def visit(draws, opportunities, candidates):
        if min(draws, opportunities, candidates) == 0:
            return F(0), F(0)
        weighted = absorbed = F(0)
        for outcome in outcomes:
            if outcome in weights or outcome == "factor":
                weighted += weights.get(outcome, 0)
                absorbed += 1
            else:
                dw, da = visit(draws - 1, opportunities - (outcome != "raw reject"),
                               candidates - outcome.startswith("child fail"))
                weighted += dw
                absorbed += da
        return weighted / len(outcomes), absorbed / len(outcomes)

    tested = 0
    for draws in range(1, 8):
        for opportunities in range(1, draws + 1):
            for candidates in range(1, opportunities + 1):
                weighted, absorbed = visit(draws, opportunities, candidates)
                assert weighted == absorbed * trial_weight / trial_absorption
                assert 0 < absorbed < 1
                tested += 1
    print("r29 weighted retry caps and ratio", tested, trial_weight / trial_absorption)


def round_twenty_nine():
    from math import comb

    degree, base, top = map(F, ("1.01386", ".84432", ".73804"))
    grid, last = 2**18, 249425
    mesh = top / grid
    mass = 3 * F("1.41421358") * mesh
    terminal_mass = (F(2, 3) - mass * mesh**2 * last*(last + 1)*(2*last + 1)/6)/top**2
    height = (F(1, 2) + F(1, 100*grid)) * 3*degree*top**2/2
    parent = F(".32") * F(".70") * height
    width = F(".51") * parent
    margins = (2*width-parent, (15*(1+width)-33*parent)/32, 2*height-parent)
    assert all(x > y for x, y in zip(margins, map(F, (".0018", ".39", ".73"))))
    assert base - degree*F(".51")/(3*F(".32")) == F(489131, 1600000)
    assert terminal_mass == F(298817972802390517279215653552158363,
                              919921655691500917987737600000000000)
    assert terminal_mass > F(".32") > F(".009")
    xi = F("1e-8")
    saving = (base-F(".810003")+2*xi)/8-2*xi
    assert saving > F(".00428")
    for threshold in range(2, 16):
        for count in range(threshold, 101):
            assert count <= threshold * comb(count, threshold)
    charges = (F(".10030")+F("1.810235"), F(".809")+F("1.10139"),
               2*F(".945"), F(129, 64)*F(".945"))
    assert charges == (F(382107, 200000), F(191039, 100000), F(189, 100), F(24381, 12800))
    assert F(95527, 50000) - max(charges) == F(1, 200000)
    finite_combined_slopes()
    finite_weighted_retries()
    print("r29 area, principal-row and Gaussian margins", *margins)
    print("r29 shape saving, three-box pilot-cover saving", terminal_mass, saving)
    print("r29 charges", *charges, "conditional", F(95527, 50000), "standing", F(194571, 100000))


def finite_first_parent_order():
    from itertools import combinations, product
    from math import comb, prod

    # A local result is failure, factor, or the ordered list of retained
    # terminal births. Only the first birth of a successful tree is read.
    children = ((None, "factor", (), ("deep in cover",), ("early",)),
                ((), ("early",), ("deep in cover",), ("deep outside",)))

    def first_trial(order):
        outcomes = []
        for draw in product(*order):
            births = ()
            for child in draw:
                if child is None or child == "factor":
                    births = child
                    break
                births += child
            outcomes.append(births)
        return outcomes

    capped_masses = []
    for order in (children, children[::-1]):
        raw = first_trial(order)
        empty_prefix = F(1)
        first_mass = F(0)
        for i, law in enumerate(order):
            local_first = F(law.count(("deep in cover",)), len(law))
            suffix_success = prod(F(sum(isinstance(x, tuple) for x in later), len(later))
                                  for later in order[i+1:])
            first_mass += empty_prefix * local_first * suffix_success
            empty_prefix *= F(law.count(()), len(law))
        retry = F(raw.count(None), len(raw))
        for cap in range(1, 4):
            hits = 0
            for trials in product(raw, repeat=cap):
                accepted = next((out for out in trials if out is not None), None)
                hits += isinstance(accepted, tuple) and accepted[:1] == ("deep in cover",)
            assert F(hits, len(raw)**cap) == first_mass * sum(retry**i for i in range(cap))
        capped_masses.append(F(hits, len(raw)**cap))
    assert capped_masses == [F(31,100), F(31,125)]
    # Four possible first points at one deep parent. The other three
    # visits have distinct parents. All points have disjoint labels.
    first_counts = [0]*36
    early_in_cover = total = 0
    for deep_point in range(4):
        for parents in combinations(range(4,36), 3):
            total += 1
            first_counts[deep_point] += 1
            early_in_cover += any(p < 7 for p in parents)
    high = {i for i,count in enumerate(first_counts) if F(count,total) >= F(2*4,128)}
    assert high == set(range(4)) and sum(first_counts[i] for i in high) == total
    assert F(early_in_cover,total) == 1-F(comb(29,3),comb(32,3))
    print("r30 three-cap first-parent masses", *capped_masses,
          "abstract pilot rows and flagged first labels", total, len(high))


def finite_old_projection_lift():
    from itertools import combinations

    # Two old bits, one for each slot. Retain both other coordinates.
    def span(generators):
        result = {0}
        for row in generators:
            result |= {row ^ other for other in result}
        return result

    old_mask = 3
    tight = 0
    for public in combinations(range(16), 2):
        full_public = span(public)
        projected_public = {row & ~old_mask for row in full_public}
        public_kernel = len(full_public) // len(projected_public)
        for private in combinations((1, 5, 9, 13, 2, 6, 10, 14), 3):
            full = span(public + private)
            projected = {row & ~old_mask for row in full}
            full_index = len(full) // len(full_public)
            projected_index = len(projected) // len(projected_public)
            kernel = sum((row & ~old_mask) == 0 for row in full)
            assert full_index * public_kernel == projected_index * kernel
            assert kernel <= 4
            tight += full_index == 4 and projected_index == 1
    assert tight
    print("r30 full-space lift, two-slot cases tight with projected deficit zero", tight)


def round_thirty():
    old, degree, top, slack = map(F, (".75", "1.023", ".655", "1e-8"))
    price_half = F(".70710679")
    bands, cutoff = 2**18, F(2**20)
    _, rows = chain_witness(degree, old, top, slack, F("1.91"), bands,
                            price_half, price_half, 0, 10**10, "r30 old",
                            old_cutoff=cutoff, split_race=True, q0=F(".64"),
                            ideal_levels=37)
    symbolic_tuple_guards(degree, top, bands, s=2**26, z_bits=39,
                          mass_bits=19, price=2*price_half)
    # The old schedule is priced per run. The final solve is priced below.
    run_rows = ("raw near", "raw far", "raw top", "recognition near",
                "recognition far", "recognition top", "private screens",
                "shape draws", "admissions")
    old_attempt = max(rows[key] - old for key in run_rows)
    assert old_attempt == rows["raw near"]-old == F(6720023077418534761, 5827741286400000000)
    old_fields, extra_fields, defect = map(F, (".003", ".10030", ".76"))
    assert old + extra_fields - defect == F(".09030")
    assert defect - old - old_fields == F(7, 1000)
    aux, extra, rational = map(F, (".84432", ".82767", ".92797"))
    assert old < aux and old*cutoff < aux*cutoff
    registry = max(rational, old_fields+aux, extra_fields+extra)
    sample = F(".94")
    assert defect < registry == rational < sample
    directory = max(old_fields+aux, extra_fields+extra, rational)
    private = defect + max(old_attempt, F("1.10139"), directory)
    aux_width = F(".958")
    aux_degree = 4/(3*aux*F("1.10138998"))
    count_model_surplus = (2*aux_width-1/(3*aux_degree*rational)
                           -(1/aux_degree+aux_degree*aux_width)/(3*aux)-aux)
    assert count_model_surplus == F(901771665316791085324223531, 256148463562087486476600000000)
    scan = max(F("1.910535"), old_fields+2*aux_width+F(".00001"))
    charges = (scan, private, 2*sample, F(129,64)*sample)
    assert charges == (F(191901,100000), F(11149106455082534761,5827741286400000000),
                       F(47,25), F(6063,3200))
    assert F(48,25) - max(charges) == F(99,100000)
    rare_rank, inverse_mass = F(".756"), F(".009")
    assert old_fields+old < rare_rank and old_fields-inverse_mass == -F(".006")
    rare_charge = rare_rank+inverse_mass+max(old_attempt, F("1.10139"), directory)
    assert rare_charge == F(11178245161514534761,5827741286400000000) < scan
    finite_first_parent_order()
    finite_old_projection_lift()
    print("r30 projected old columns", old_fields+old, "auxiliary count-model excess", count_model_surplus)
    print("r30 scan, collection, solve, reconstruction", *charges,
          "rare collection", rare_charge, "conditional", F(48,25), "standing", F(194571,100000))


def finite_restricted_repeats():
    from itertools import product

    # Two old bits and one paid shared bit. Public rows may alter the
    # shared bit. The top two bits are local to different auxiliary fields.
    public = (4 | 8 | 16, 8 | 32)
    public_span = {0, *public, public[0] ^ public[1]}
    old = {0, 1, 2, 3, 4, 5, 6, 7}
    paid_span = {w ^ o for w in public_span for o in old}
    records = ((0, 1 | 16), (0, 4 | 8), (0, 8), (0, 1), (1, 2 | 32))
    weights = (1, 2, 1, 1, 2)
    draws = 5
    denominator = sum(weights)**draws
    for single_slot in (False, True):
        atoms = {}
        for (slot, row), weight in zip(records, weights):
            if single_slot and slot:
                continue
            key = min(row ^ w for w in paid_span)
            atoms[key] = atoms.get(key, F(0)) + F(weight, sum(weights))
        mean = sum(draws*p - 1 + (1-p)**draws for p in atoms.values())
        repeat_sum = 0
        repeat_square_sum = 0
        tight_positive = 0
        for indices in product(range(len(records)), repeat=draws):
            earliest = {}
            pairs = []
            weight = 1
            for pos, idx in enumerate(indices):
                slot, row = records[idx]
                weight *= weights[idx]
                if single_slot and slot:
                    continue
                key = min(row ^ w for w in paid_span)
                if key in earliest:
                    first = earliest[key]
                    pairs.append(row ^ records[indices[first]][1])
                else:
                    earliest[key] = pos
            repeats = len(pairs)
            repeat_sum += weight * repeats
            repeat_square_sum += weight * repeats**2
            image = set(public_span)
            for pair in pairs:
                assert pair in paid_span
                if single_slot:
                    assert not pair & 2
                image |= {v ^ pair for v in image}
            spent = (len(image)//len(public_span)).bit_length()-1
            assert spent <= (2 if single_slot else 3)
            tight_positive += spent == (2 if single_slot else 3) and repeats > spent
        assert mean == F(repeat_sum, denominator)
        assert 0 <= F(repeat_square_sum, denominator)-mean**2 <= draws
        mass = sum(atoms.values())
        assert mean >= (draws*mass)**2 / (4*(len(atoms)+draws*mass))
        assert tight_positive
        print("r31 repeat draws, slot restriction, exact mean, tight lifts",
              draws, single_slot, mean, tight_positive)


def finite_graph_couplings():
    from itertools import product

    size = 5
    bit = [1 << i for i in range(size)]
    edges = [x ^ y for x, y in product(bit, repeat=2)]
    assert edges.count(0) == size
    assert all(edges.count(edge) == 2 for edge in set(edges)-{0})
    # Generate every subspace spanned by differences. A general subspace
    # contains the same edges as the span of the differences it contains.
    spaces = {frozenset({0})}
    for edge in set(edges):
        spaces |= {space | frozenset(x ^ edge for x in space) for space in spaces}
    for space in spaces:
        rank = len(space).bit_length()-1
        assert sum(edge in space for edge in edges) <= size + rank*(rank+1)
    forests = 0
    for sequence in product(edges, repeat=3):
        span = {0}
        for edge in sequence:
            span |= {x ^ edge for x in span}
        # A triple of distinct nonloop edges can also form a triangle.
        cycle = 0 in sequence or len(set(sequence)) < 3 or sequence[0]^sequence[1]^sequence[2] == 0
        assert cycle == (len(span) < 8)
        forests += not cycle
    print("r31 marginal fixture, subspaces, forests among ordered triples", len(spaces), forests)


def finite_window_cancellation():
    from itertools import combinations

    # Low two bits are the window, the next two are high ideals, and
    # the top bit is shared. Include public pairs with equal high part.
    def span(columns):
        space = {0}
        for col in columns:
            space |= {v ^ col for v in space}
        return space

    def window_rank(space):
        projected = {v & 15 for v in space}
        high = {v & 12 for v in projected}
        window = {v for v in projected if v < 4}
        assert len(projected) == len(high)*len(window)
        return len(window).bit_length()-1

    cases = gained = strict = 0
    for cols in combinations(range(4, 16), 3):
        public = span(cols)
        for private in combinations((1, 5, 10, 17, 23), 2):
            full = span(cols + private)
            bound = window_rank(full)-window_rank(public)
            deficit = len(full).bit_length()-len(public).bit_length()
            assert 0 <= bound <= deficit
            gained += bound > 0
            strict += bound < deficit
            cases += 1
    assert gained and strict
    print("r31 high-ideal cancellation cases, positive bounds, strict bounds", cases, gained, strict)


def finite_middle_ideals():
    # Primitive cubic norms. Include the denominator-prime exception,
    # simple odd valuations, discriminant primes, and even valuations.
    seen = set()
    tested = 0
    for a, b, c, d in ((1, 0, 0, -2), (1, 0, 6, 1), (7, 1, 0, 1)):
        disc = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
        for y in (3, 5, 7, 11, 13, 17, 19):
            for x in range(1, y):
                value = abs(((a*x+b*y)*x+c*y*y)*x+d*y**3)
                if not value:
                    continue
                remainder = value
                factors = {}
                divisor = 2
                while divisor*divisor <= remainder:
                    while remainder % divisor == 0:
                        factors[divisor] = factors.get(divisor, 0)+1
                        remainder //= divisor
                    divisor += 1
                if remainder > 1:
                    factors[remainder] = 1
                above = {p: v for p, v in factors.items() if p > 5}
                odd_good = []
                for prime, val in above.items():
                    if y == prime:
                        assert a % prime == 0
                        seen.add("denominator")
                    elif a*disc % prime == 0:
                        seen.add("exceptional")
                    else:
                        root = x*pow(y, -1, prime) % prime
                        assert ((a*root+b)*root**2+c*root+d) % prime == 0
                        assert (3*a*root**2+2*b*root+c) % prime
                        if val % 2:
                            odd_good.append(prime)
                            seen.add("odd")
                        else:
                            seen.add("even")
                if not odd_good and above:
                    assert any(val >= 2 or a*disc % p == 0 for p, val in above.items())
                tested += 1
    assert seen == {"denominator", "exceptional", "odd", "even"}
    print("r31 primitive cubic norms and all four prime cases", tested)


def round_thirty_one():
    old, aux, ko = map(F, (".75", ".84432", "1.023"))
    ka = 4/(3*aux*F("1.10138998"))
    v = 2**20
    assert aux-old == F(1179, 12500)
    for n in (2**48-1, 2**48, 2**192+1, 2**800+37):
        exponents = []
        for base, degree in ((old, ko), (aux, ka)):
            d = rounded_chain_degree(n, degree)
            exact = base*d*n.bit_length()/degree
            power = ceil(exact)
            assert power-1 < exact <= power
            exponents.append(power)
        eo, ea = exponents
        assert eo < ea < v*eo < v*ea

    r, e, slots = map(F, (".92797", ".958", ".003"))
    R = 1/(3*ka*r)
    def count(degree, cutoff, width, split):
        rational = 1/(3*degree*r)
        assert F(99,200)*(1+split*degree**2)-F(201,200) > F(".0008")
        assert 2-degree/(3*cutoff) > 0
        main = 2*width-rational-(1/degree+degree*width)/(3*cutoff)
        assert 2*split-rational < main
        return main

    sa = slots + count(ka, aux, e, F(".54"))
    sf = F(".10030") + count(F("1.4135"), F(".82767"), F(".955265"), F(".54"))
    assert sa == F(217941487810744760126676935531, 256148463562087486476600000000)
    assert sf == F(251863629885640073, 271410704103412500)
    assert F(".86")-sa > F(".009") and F(".932")-sf > F(".004")
    sample = F(".94")
    assert max(F(".86")+slots, F(".932")) < F(".933") < sample

    z = F(".758")
    sz = count(ka, z, e, F(".502"))
    assert sz > max(2*F(".502")-R, sa-slots-z)
    assert slots+sz == F(174248138849332801789338990083, 229960838757890746102500000000)
    assert slots+sz+F(".00017") < F(".7579") < z
    assert z+slots == F(".761")

    private, paid = F(".76"), old+slots
    assert (private-paid, 2*private-paid) == (F(".007"), F(".767"))
    rate = private-slots
    assert (rate-old, 2*rate-old) == (F(".007"), F(".764"))
    assert min(rate, 2*rate-F(".763")) > old > private/2
    assert private-F(".80") == -F(".04")
    assert 2*(F(".756")-F(".80")) == -F(".088")
    j = F(6720023077418534761, 5827741286400000000)
    costs = (slots+F("1.91601"), private+max(j, F("1.10139"), r),
             2*sample, F(129,64)*sample)
    assert costs == (F(191901,100000), F(11149106455082534761,5827741286400000000),
                     F(47,25), F(6063,3200))
    assert F(48,25)-max(costs) == F(99,100000)
    finite_restricted_repeats()
    finite_graph_couplings()
    finite_middle_ideals()
    finite_window_cancellation()
    print("r31 ordinary count upper coefficients", sa, sf, "no upper odd ideal", slots+sz)
    print("r31 costs", *costs, "conditional", F(48,25), "standing", F(194571,100000))


def finite_rational_fibres():
    from itertools import combinations

    points = [(x, y) for y in (3, 5, 7, 11) for x in range(1, y)]
    environments = [(prime, offset) for prime in (29, 31, 37)
                    for offset in range(1, prime)]
    compatible = nonunit = 0
    for (x, y), (u, v) in combinations(points, 2):
        determinant = abs(x*v-u*y)
        fibres = {}
        for prime, offset in environments:
            first, second = prime*x-offset*y, prime*u-offset*v
            fibres.setdefault(first, []).append(second)
            common = gcd(first, second)
            assert determinant % common == 0  # primitive environment
            if any(common % p == 0 for p in (5, 7, 11)):
                compatible += 1
        for first, values in fibres.items():
            assert len(values) == len(set(values))
            assert len({value % determinant for value in values}) == 1
            assert max(values)-min(values) <= F(37-29, y)*determinant
            nonunit += len(values) > 1 and gcd(values[0], determinant) > 1
    assert compatible and nonunit
    print("r32 rational fibres, shared-prime observations and nonunit multiple-value fibres",
          compatible, nonunit)


def finite_public_cancellation():
    from itertools import combinations

    # Entries list shared rational factors above the extra-family cutoff.
    # The first two records have small denominators. Local bits distinguish
    # fields even where the numerical rational prime is the same.
    high_factors = [(17, 23), (), (), (17, 17), (23,), (29, 31),
                    (29,), (37,), (41,), (43,)]
    high_primes = sorted({p for factors in high_factors for p in factors})
    tag_bit = {p: 1 << i for i, p in enumerate(high_primes)}
    selections = nontrivial = 0
    for drop in ((), (4,), (5,), (6,), (3, 6)):
        retained = [i for i in range(len(high_factors)) if i not in drop]
        late = [i for i in retained if i >= 2]
        for paid in combinations(high_primes, 2):
            small_primes = set(high_factors[0])
            marked = {i for i in retained if i < 2}
            for i in late:
                factors = high_factors[i]
                other = {p for j in late if j != i for p in high_factors[j]}
                if (not factors or len(set(factors)) != len(factors)
                        or set(factors) & other):
                    marked.add(i)
                elif factors[0] in small_primes or factors[0] in paid:
                    marked.add(i)
            cover = sum(1 << i for i in marked)
            space = {(0, 0)}
            for i in retained:
                tags = 0
                for p in high_factors[i]:
                    if p not in paid:
                        tags ^= tag_bit[p]
                space |= {(t ^ tags, a ^ (1 << i)) for t, a in space}
            for tags, local in space:
                if tags == 0:
                    assert local & ~cover == 0
                    nontrivial += local != 0
            selections += len(space)
    assert nontrivial
    print("r32 stacked cancellations, subset tests and nonempty zero-tail combinations",
          selections, nontrivial)


def round_thirty_two():
    aux, extra, rat, extra_rat = map(F, (".84432", ".82767", ".935", ".92797"))
    degree = 4/(3*aux*F("1.10138998"))
    slope = 2-degree/(3*aux)
    width = (aux + 1/(3*degree*rat) + 1/(3*degree*aux))/slope + F(".0001")
    assert width == F(88295723954710426751784307963, 92521043156999579650000000000)
    def raw_count(r):
        return 2*width - 1/(3*degree*r) - (1/degree+degree*width)/(3*aux)

    ordinary = raw_count(rat)
    assert ordinary == F(291372567157618409107, 345038718334223475000)
    assert ordinary-aux == slope*F(".0001") > 0
    assert F(".86")-ordinary > F(".015") and 2*width < 3
    small = F("1.08")-1/(3*degree*rat)
    no_high = raw_count(extra_rat)
    squares, pairs = ordinary-extra_rat, 2*ordinary-extra_rat
    assert no_high == F(1261230320177831160293246079769909, 1496867583940948749097631250000000)
    assert max(small, squares, pairs) < no_high < F(".8426") < F(".8428") < F(".843") < aux
    assert pairs < F(".761") and F("1.08") > rat
    assert F(99,200)*(1+F(".54")*degree**2)-F(201,200) > F(".02")
    sample, private, old = map(F, (".94", ".757", ".75"))
    assert old < F(".752") and F(".752")+F(".005") == private
    assert private-old == F(".007") and 2*private-old == F(".764")
    j = F(6720023077418534761, 5827741286400000000)
    directory = max(aux, F(".10030")+extra, rat, extra_rat)
    assert directory == rat < sample
    aux_scan = 2*width+F(".00001")
    assert aux_scan < F("1.909")
    costs = (max(aux_scan, F("1.910535")), private+max(j, F("1.10139"), directory),
             2*sample, F(129,64)*sample)
    cap = F(382107,200000)
    assert costs == (cap, F(11131623231223334761,5827741286400000000),
                     F(47,25), F(6063,3200))
    assert max(costs[1:]) < cap < F(".756")+F(".009")+j
    # Conditional failure of each adaptive uniform choice is bounded even
    # when its range depends on preceding choices. The family bit is exact.
    for bits in (4, 5, 8):
        sizes = (3, 7, 5)
        failures = [(1-F(s, 2**((s-1).bit_length())))**(bits**2) for s in sizes]
        exhaustion = 1-(1-failures[0])*(1-failures[1])*(1-failures[2])
        assert exhaustion <= sum(failures) <= 3*F(1,2)**(bits**2)
    finite_rational_fibres()
    finite_public_cancellation()
    print("r32 upper exponents in (79)", small, no_high, squares, pairs)
    print("r32 costs", *costs, "conditional", cap, "standing", F(194571,100000))


def finite_direct_entry():
    # The old terminal and the auxiliary entry have distinct field tags.
    # This local fixture uses the same cubic in both for an exact identity.
    bound, width, prime, field_prime, offset = 4096, 131072, 4111, 524287, 262175
    def norm(x, y):
        return x**3 + x*y**2 + y**3

    modulus = norm(offset, field_prime)
    field_root = offset * pow(field_prime, -1, modulus) % modulus
    assert norm(field_root, 1) % modulus == 0
    def prime_test(n):
        return n >= 2 and all(n % h for h in range(2, isqrt(n)+1))

    primes = [h for h in range(2, bound+1) if prime_test(h)]
    def smooth_factors(value):
        factors = []
        assert value > 0
        for h in primes:
            while value % h == 0:
                factors.append(h)
                value //= h
        return factors if value == 1 else None

    assert prime_test(prime) and prime_test(field_prime)
    slope = offset * pow(field_prime, -1, prime) % prime
    def strip(y):
        low = (offset*y-field_prime*width//8+field_prime-1)//field_prime
        high = (offset*y-field_prime*width//16)//field_prime
        return range(low+(slope*y-low) % prime, high+1, prime)

    # Earlier fields have legal raw ranks that spend no algebraic quota.
    even_y = width//2+2
    reject_x = strip(even_y)[0]
    assert even_y % prime and not prime_test(even_y)
    assert (field_prime*reject_x-offset*even_y) % prime == 0

    labels = {}
    eligible = joint = 0
    for y in range(width//2+1, 3*width//4+1):
        if not prime_test(y):
            continue
        for x in strip(y):
            w = offset*y-field_prime*x
            assert w % prime == 0 and gcd(x, y) == 1
            cofactor = w//prime
            if smooth_factors(cofactor) is None:
                continue
            eligible += 1
            factors = smooth_factors(norm(x, y))
            if factors is None:
                continue
            joint += 1
            window = [q for q in factors if q > bound//2]
            if len(window) != 1:
                continue
            q = window[0]
            root = x*pow(y, -1, q) % q
            assert (root**3+root+1) % q == 0 and 31 % q != 0
            assert gcd(field_prime*w*norm(x, y), modulus) == 1
            atom = (x-y*field_root) % modulus
            assert -field_prime * atom * pow(cofactor, -1, modulus) % modulus == prime
            labels[(q, root)] = (x, y, cofactor)

    # Fix one old last atom producing this demand exactly once.
    (old_label, old_root), (ox, oy, cofactor) = next(iter(labels.items()))
    assert (ox-old_root*oy) % old_label == 0
    assert cofactor % prime and max(smooth_factors(norm(ox, oy)//old_label)) <= bound//2
    assert len(labels) == 4
    offsets = (0, 3, 11)
    for fixed_siblings in offsets:
        windows = [fixed_siblings ^ (1 << i) for i in range(len(labels))]
        differences = {0}
        for row in windows[1:]:
            differences |= {other ^ row ^ windows[0] for other in differences}
        assert len(differences) == 2**(len(labels)-1)
    print("r33 cubic entry: rational eligible, direct, distinct unit labels, difference rank",
          eligible, joint, len(labels), len(labels)-1)


def round_thirty_three():
    bo, ko, t, slack = map(F, (".75", "1.023", ".655", "1e-8"))
    bands, v = 2**18, 2**20
    z = 3*ko*t*t/2
    height = (F(1, 2)+F(1, 100*bands))*z
    ratio = F(".64")
    ro = 1/(3*ko*bo)
    g = (bo+(1+2*height+F(1,v))*ro+3*slack)/(2*bo-ko/3)
    theta = 1+2*height+ko**2*g*bo
    near = ko*g/3+(1+2*height+F(1,v))*ro
    old_attempt = near+2*slack
    assert (2*g-1)*bo-near == 3*slack
    assert 2*g*bo < 2 and 2*height-z > F("5e-8") and 1+height-z > 0
    s = 2*g*bo-theta/(3*ko*bo)
    weak = s-1/(12*ko)
    assert weak == F(78787252363613,117849600000000) < F(".669") < bo
    assert F(99,200)*theta-F(201,200) > F(".30")
    top_norm = ko/(3*ratio)
    assert top_norm == F(341,640) < bo
    b, j = F(".84432"), F("1.10138998")
    k = 4/(3*b*j)
    rational = 1/(3*k*b)
    width = 3*((j-rational)*v-rational)/k
    direct = k*width/3+rational
    assert direct == (j-rational)*v == F(338347001856,390625)
    area = 2*b*width-bo*v-b-rational-direct
    assert area > 1407740 and b*width > bo*v and b > rational
    assert 15*(1+k*k*b*width) > 33 and b*width/k > 0
    assert 2*1100000*b > 2*direct+1  # one permissible radius exponent C_R
    debit = direct-bo*v-F("1.10139")
    assert debit == F(996690292017,12500000) > 79735
    sample = F(".94")
    charges = (F(382107,200000), F(".757")+old_attempt,
               2*sample, F(129,64)*sample)
    assert F("1.10139") < old_attempt
    assert charges == (F(382107,200000), F(11131623231223334761,5827741286400000000),
                       F(47,25), F(6063,3200))
    assert F(".757") < F(".843") < b and max(charges) == charges[0]
    finite_direct_entry()
    print("r33 old weak, direct norm, double-debit mean, rarity", weak, direct, area, debit)
    print("r33 charges", *charges, "conditional", max(charges), "standing", F(194571,100000))


def finite_ordinary_cleanup():
    from itertools import combinations

    # One ordinary rational entry and one compensating ideal atom.
    base, ceiling, width = 251, 997, 2048
    field_prime, offset = 8191, 4769
    demand, child, slope = 617, 521, 8
    entry, cleanup = (488, 1103), (449, 1033)

    def norm(x, y):
        return x**3 + x*y*y + y**3

    def factor(n):
        result = []
        for prime in range(2, ceiling+1):
            while n % prime == 0:
                result.append(prime)
                n //= prime
        assert n == 1
        return result

    modulus = norm(offset, field_prime)
    root = offset * pow(field_prime, -1, modulus) % modulus
    assert norm(root, 1) % modulus == 0
    atoms = []
    for (x, y), divisor in ((entry, demand), (cleanup, 1)):
        w = offset*y - field_prime*x
        assert width//2 < y <= 3*width//4 and gcd(x, y) == 1
        assert all(y % m for m in range(2, isqrt(y)+1))
        assert field_prime*width//16 <= w <= field_prime*width//8
        assert w % divisor == 0 and max(factor(w//divisor)) <= base
        assert [q for q in factor(norm(x, y)) if q > base] == [child]
        assert x*pow(y, -1, child) % child == slope
        assert norm(slope, 1) % child == 0 and 31 % child
        assert gcd(w*norm(x, y)*field_prime, modulus) == 1
        atom = -field_prime*(x-y*root)*pow(w//divisor, -1, modulus) % modulus
        assert atom == divisor
        atoms.append(atom)
    assert atoms[0]*pow(atoms[1], -1, modulus) % modulus == demand
    assert (entry[0]*cleanup[1]-cleanup[0]*entry[1]) % child == 0

    # All primitive ranks at the p-slope, including composite denominators.
    rational_slope = offset*pow(field_prime, -1, demand) % demand
    points = []
    for y in range(width//2+1, 3*width//4+1):
        if y % demand == 0:
            continue
        low = (offset*y-field_prime*width//8+field_prime-1)//field_prime
        high = (offset*y-field_prime*width//16)//field_prime
        for x in range(low+(rational_slope*y-low) % demand, high+1, demand):
            if gcd(x, y) == 1:
                points.append((x, y))
    assert entry in points
    repeated_fibres = 0
    for q in (17, 47, 137, child):
        fibres = {}
        for x, y in points:
            if y % q:
                fibres.setdefault(x*pow(y, -1, q) % q, []).append((x, y))
        for fibre in fibres.values():
            assert len(fibre) <= 1 + width**2//(demand*q)
            for (x, y), (a, den) in combinations(fibre, 2):
                assert x*den != a*y and (x*den-a*y) % (demand*q) == 0
            repeated_fibres += len(fibre) >= 2
    assert repeated_fibres
    print("r34 cubic ordinary entry and cleanup", demand, child, slope,
          "primitive entry ranks", len(points), "repeated fibres", repeated_fibres)


def finite_repeat_bins():
    # Raw mass per slot, including the two retained types and excluded outcomes.
    from itertools import product

    slots = (((1, 0), (1, 1), (2, 1), (3, 0), "thin", None),
             ((1, 0), (1, 0), (3, 1), (4, 1), None, None))
    draws = 4
    records = [record for slot in slots for record in slot if record is not None]
    row_supply = F(len(records), sum(map(len, slots)))
    classes = sorted({record[0] for record in records if record != "thin"})
    masses = {c: F(sum(r != "thin" and r[0] == c for r in records), len(records))
              for c in classes}
    expectation = sum(draws*p-1+(1-p)**draws for p in masses.values())
    repeats = 0
    for sample in product(records, repeat=draws):
        occupied = [r[0] for r in sample if r != "thin"]
        repeats += len(occupied)-len(set(occupied))
    assert expectation == F(repeats, len(records)**draws)
    bins = {}
    for c, mass in masses.items():
        upper = F(1)
        while mass <= upper/2:
            upper /= 2
        bins.setdefault(upper, []).append(c)
    for group in bins.values():
        theta = sum(masses[c] for c in group)
        contribution = sum(draws*masses[c]-1+(1-masses[c])**draws for c in group)
        assert contribution <= min(draws*theta, draws**2*theta**2/len(group))
        raw = [F(sum(isinstance(r, tuple) and r[0] in group and r[1] == kind
                     for r in slot), len(slot)) for slot in slots for kind in (0, 1)]
        assert sum(raw) == len(slots)*row_supply*theta
        assert max(raw) >= row_supply*theta/2
    print("r34 exact repeat expectation after thinning", expectation, "mass bins", len(bins))


def finite_cleanup_convolution():
    # The missing probability in each law pays for a local factor or failure.
    group = range(4)
    laws = ((F(1, 3), F(1, 4), F(0), F(1, 6)),
            (F(0), F(2, 5), F(1, 5), F(0)),
            (F(1, 8), F(1, 4), F(0), F(1, 16)))
    combined = [F(1), F(0), F(0), F(0)]
    spectrum = [F(1)] * len(group)
    for law in laws:
        combined = [sum(combined[x ^ y]*law[y] for y in group) for x in group]
        for char in group:
            transform = sum((-1)**((char & y).bit_count())*law[y] for y in group)
            spectrum[char] *= transform**2
    collision = sum(p*p for p in combined)
    assert collision == sum(spectrum)/len(group)
    for mask in range(1, 1 << len(group)):
        family = [x for x in group if mask & (1 << x)]
        for shift in group:
            mass = sum(combined[x ^ shift] for x in family)
            assert mass**2 <= len(family)*collision
    print("r34 three cleanup calls, collision subprobability", collision)


def round_thirty_four():
    b, joint, v = F(".84432"), F("1.10138998"), 2**20
    degree = 4/(3*b*joint)
    rational = 1/(3*degree*b)
    width = 3*((joint-rational)*v-rational)/degree
    old_attempt = F(6720023077418534761, 5827741286400000000)
    entry_cap, sample = F("1.10139"), F(".757")
    endpoint = 1+degree**2*b*width
    thin_price = (degree*width/3+rational)/(v//4)
    assert endpoint == 3*v and thin_price == 3*joint
    assert F(99,200)*endpoint - F(201,200) > 1
    saving = thin_price-entry_cap-old_attempt
    assert saving == F(1223441704754636011,1165548257280000000) > F("1.049")
    assert saving > F(".9") > sample
    geometry = min(b*v/4, 2*b*width-F(".75")*v)
    repeat_saving = geometry-2*(entry_cap+sample)
    assert b*width > b*v > F(".75")*v
    assert geometry == b*v/4 and repeat_saving == F("221329.70530")
    assert sample-F(".75") == F(".007") and 2*sample-F(".75") == F(".764")
    assert 2*sample-2 < 0
    scan, private, solve, lift = F(382107,200000), sample+old_attempt, 2*F(".94"), F(129,64)*F(".94")
    assert (private, solve, lift) == (F(11131623231223334761,5827741286400000000),
                                      F(47,25), F(6063,3200))
    assert max(scan, private, solve, lift) == scan
    finite_ordinary_cleanup()
    finite_repeat_bins()
    finite_cleanup_convolution()
    print("r34 one-point thin price, raw slot saving, repeated prime saving",
          thin_price, saving, repeat_saving)
    print("r34 charges", scan, private, solve, lift, "standing", F(194571,100000))


def finite_signed_rational_requests():
    from collections import Counter
    from itertools import product

    # Two terminal addresses use the same parent. They have opposite signs.
    # One later cleanup coin per surviving numerical request can abort the row.
    width, field_prime, offset, parent, slope = 18, 5003, 2017, 7, 2
    candidates = []
    seen = {}
    for y in (2, 3, 5, 11, 13, 17):
        for x in range(1, y):
            value = abs(field_prime*x - offset*y)
            assert 0 < value < width**4
            p = value
            for divisor in range(2, width**2+1):
                while p % divisor == 0:
                    p //= divisor
            if p == 1:
                continue
            # The remaining cofactor is a single first-power prime by size.
            assert field_prime % p and p not in seen
            seen[p] = (x, y)
            if (x-slope*y) % parent == 0:
                candidates.append((value, p))
    assert len(seen) == 22 and len(candidates) == 4
    # Enumerate two H.2-style trials. Include a raw rejection and a factor exit.
    reject, factor = -1, -2
    ranks = (reject, factor, *range(len(candidates)))

    def terminal(draws):
        return next((rank for rank in draws if rank != reject), reject)

    outcomes = Counter(terminal(draws) for draws in product(ranks, repeat=2))
    raw_total = len(ranks)**4
    empty = distinct = returned_broad = F(0)
    for i, j in product(range(len(candidates)), repeat=2):
        raw = F(outcomes[i]*outcomes[j], raw_total)
        numerator, first = candidates[i]
        denominator, second = candidates[j]
        shared = gcd(numerator, denominator)
        correction = F(numerator, denominator)
        if i == j:
            assert correction == 1
            empty += raw
        else:
            assert first != second and gcd(shared, first*second) == 1
            assert correction.numerator % first == correction.denominator % second == 0
            assert numerator % (first*first) and denominator % (second*second)
            distinct += raw
            # Explicitly enumerate two local cleanup tapes, success on 2/3 each.
            for left, right in product(range(3), repeat=2):
                if left and right:
                    returned_broad += raw/9
    assert empty == F(49, 324) and distinct == 3*empty
    assert returned_broad == distinct*F(4, 9) == F(49, 243)
    assert empty+distinct == (1-F(outcomes[reject]+outcomes[factor], len(ranks)**2))**2
    # Threshold the unconditioned local product on each old provisional.
    for cap in (F(0), F(1, 3), F(4, 9), F(1, 2), F(1)):
        returned_tail = sum(mass for success, mass in ((F(1), empty),
                            (F(4, 9), returned_broad)) if success <= cap)
        assert returned_tail <= (empty+distinct)*cap
    print("r35 signed leaves: unique large primes, entry-free raw, two-request raw, returned",
          len(seen), empty, distinct, returned_broad)


def round_thirty_five():
    degree, base, top, q0, shrink = map(F, ("1.023", ".75", ".655", ".64", ".32"))
    bands, ceiling, xi = 2**18, 2**20, F("1e-8")
    height = (F(1, 2)+F(1, 100*bands))*3*degree*top**2/2
    x = q0*height
    parent = shrink*x
    width = S*parent
    assert 2*width-parent > F(".0013")
    assert (15*(1+width)-33*parent)/32 > F(".415")
    assert 2*height-parent > F(".59")
    assert 2*height > max(2*x, (1+2*shrink)*x, 3*degree*top**2/2)
    assert base-degree*S/(3*shrink) == F(6609, 32000)
    breadth = degree*(1-q0/8)/(3*shrink*q0), degree*(S-shrink/8)/(3*shrink**2)
    assert breadth == (F(7843, 5120), F(16027, 10240))
    rat = 1/(3*degree*base)
    g = (base+(1+2*height+F(1, ceiling))*rat+3*xi)/(2*base-degree/3)
    near = degree*g/3+(1+2*height+F(1, ceiling))*rat
    attempt = near+2*xi
    assert (2*g-1)*base-attempt == xi and min(breadth) > attempt
    assert 2*g*base < 4 and base > F(".669")
    price = F("1.41421358")
    last = (2/(3*top**2)
            - price*top*(bands-1)*bands*(2*bands-1)/(2*bands**3))
    assert last == F(44407983489887752244864953, 70757696415989760000000000)
    witnesses, sample = 10**8, F(".757")
    birth_saving = 2*last-F(1, 5)
    assert 2*last > F("1.25") and birth_saving > witnesses*xi == 1
    assert min(birth_saving, witnesses*xi, F(".9"))-sample == F(".143")
    charges = F(382107, 200000), sample+attempt, 2*F(".94"), F(129, 64)*F(".94")
    assert charges[1:] == (F(11131623231223334761, 5827741286400000000),
                           F(47, 25), F(6063, 3200))
    assert max(charges) == charges[0] and F(".005") < F(".007") < witnesses*xi
    finite_signed_rational_requests()
    print("r35 marked-parent transport: breadth prices, last-band mass", *breadth, last)
    print("r35 too few births, all conflicts, broad batch loss exponents",
          birth_saving, witnesses*xi, F(".9")-sample)
    print("r35 charges", *charges, "standing", F(194571, 100000))


def finite_aux_bottom_catalogue():
    from collections import Counter
    from itertools import combinations, product

    # Enumerate the H.2 strip once, before choosing any window coordinates.
    field_prime, offset, width = 8191, 4769, 2048
    base, ceiling, lower = 251, 997, 40
    modulus = offset**3 + offset*field_prime**2 + field_prime**3

    def prime(n):
        return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

    primes = [p for p in range(2, ceiling+1) if prime(p)]

    def factors_through(value, cutoff):
        factors = Counter()
        for p in primes:
            if p > cutoff or value == 1:
                break
            while value % p == 0:
                factors[p] += 1
                value //= p
        return factors if value == 1 else None

    records = []
    for y in range(width//2+1, 3*width//4+1):
        if not prime(y):
            continue
        low = (offset*y-field_prime*width//8+field_prime-1)//field_prime
        high = (offset*y-field_prime*width//16)//field_prime
        for x in range(low, high+1):
            numerator = offset*y-field_prime*x
            norm = x**3 + x*y*y + y**3
            if gcd(numerator*norm*field_prime, modulus) != 1:
                continue
            if factors_through(numerator, base) is None:
                continue
            factors = factors_through(norm, ceiling)
            if factors is None:
                continue
            parents = [p for p in factors.elements() if p > base]
            if len(parents) != 1:
                continue
            labels = {p: (p, x*pow(y, -1, p) % p) for p in factors}
            assert all((root**3+root+1) % p == 0 for p, root in labels.values())
            # The discriminant is -31. The entire window here is above 31.
            window = {labels[p]: power for p, power in factors.items() if lower < p <= base}
            records.append(((x, y), labels[parents[0]], window))

    counts = Counter(label for _, _, window in records for label in window)
    second = sum(count**2 for count in counts.values())
    assert (len(records), len(counts), second) == (7, 11, 14)
    pairs = 0
    for ((x, y), parent, left), ((a, den), other, right) in combinations(records, 2):
        det = abs(x*den-a*y)
        for q, root in left.keys() & right.keys():
            assert det > 0 and det % q == 0
            if parent == other:
                assert det % (parent[0]*q) == 0
            pairs += 1
    assert 2*pairs+sum(counts.values()) == second and pairs == 1

    # In a second cubic the double-modulus case is nonempty.
    def second_norm(x, y):
        return -x**3+19*x*y*y-7*y**3

    second_modulus = second_norm(534, 1021)
    shared_parent, shared_tail = 137, 7
    points = ((126, 353), (105, 317))
    for x, y in points:
        numerator = 534*y-1021*x
        norm = abs(second_norm(x, y))
        assert prime(y) and gcd(x, y) == 1 and 256 < y <= 384
        assert 1024*512//16 <= numerator <= 1024*512//8
        assert gcd(numerator*norm*1021, second_modulus) == 1
        assert factors_through(numerator, 113) is not None
        factors = factors_through(norm, shared_parent)
        assert factors is not None
        assert [p for p in factors.elements() if p > 113] == [shared_parent]
        assert factors[shared_tail] == 1 and gcd(4*19**3-27*7**2, 137*7) == 1
        assert x*pow(y, -1, shared_parent) % shared_parent == 12
        assert x % shared_tail == 0
    (x, y), (a, den) = points
    assert x*den-a*y == 3*shared_parent*shared_tail
    coordinates = tuple(counts)
    covers = 0
    for bits in range(1 << len(coordinates)):
        cover = {label for i, label in enumerate(coordinates) if bits & (1 << i)}
        incidence = sum(counts[label] for label in cover)
        assert incidence**2 <= len(cover)*second
        marked = {parent for _, parent, window in records
                  if window.keys() & cover or 1 not in window.values()}
        for _, parent, window in records:
            if parent not in marked:
                assert any(power == 1 and label not in cover for label, power in window.items())
        covers += 1

    # Exhaust the occupancy deletion inequality, including high earliest representatives.
    # The second coordinate of each parity class represents a shared correction.
    law = (((0, 1), False), ((0, 1), True), ((1, 1), True), ((1, 0), False))
    loss = endpoint_pairs = 0
    for draws in product(law, repeat=4):
        classes = [c for c, _ in draws]
        kept = [c for c, high in draws if not high]
        delta = (len(classes)-len(set(classes))) - (len(kept)-len(set(kept)))
        affected = sum(c == d and (hi or hj) for (c, hi), (d, hj) in combinations(draws, 2))
        assert 0 <= delta <= affected
        loss += delta
        endpoint_pairs += affected
    print("r36 cubic bottom records, window labels, second moment, coincident pairs, covers",
          len(records), len(counts), second, pairs, covers)
    print("r36 second cubic: shared parent, simple window prime, determinant",
          shared_parent, shared_tail, x*den-a*y)
    print("r36 joint repeat deletion, affected equal pairs",
          F(loss, len(law)**4), F(endpoint_pairs, len(law)**4))


def round_thirty_six():
    b, joint, xi, z = map(F, (".84432", "1.10138998", "1e-8", ".8435"))
    degree = 4/(3*b*joint)
    rational = joint/4
    g = 3*(joint-2*rational)/degree
    h = (min(g-xi, 2*g-(joint+3*xi)/b)//xi)*xi
    w = b*g
    assert h == F("1.00000424") and w > b*h and 2*w > b*(h+1)
    endpoint = 1+degree**2*w
    assert endpoint == 3 and F(99, 200)*endpoint-F(201, 200) == F(".48")
    algebraic = endpoint*rational
    whole = 2*w-rational-algebraic/h
    thin = max(2*w-rational-algebraic*b/z, whole-z)
    second = max(whole, 2*whole-z)
    paired = 2*whole-b-z
    assert thin < F(".8436") and second < F(".84522") and paired < F(".001")
    cover = (F(".843")+F(".84522"))/2
    marked = F(".8442")
    assert cover == F(".84411") and max(cover, F(".8436"), F(".001")) < marked
    assert b-marked == F(".00012") and F(".752") < F(".843")
    occurrence = F("1.10139")
    saving = 2*w-b*h-occurrence
    assert saving == F(7015712052891561, 390625000000000000000000) > xi
    order, draws = 2*10**8, F(".757")
    assert order*xi == 2 and order*xi-2*draws == F(".486")
    assert order*xi > F(".005") and F(".75") < draws
    attempt = F(6720023077418534761, 5827741286400000000)
    charges = F(382107, 200000), draws+attempt, 2*F(".94"), F(129, 64)*F(".94")
    assert charges[1:] == (F(11131623231223334761, 5827741286400000000),
                           F(47, 25), F(6063, 3200))
    assert max(charges) == charges[0] and occurrence < attempt
    finite_aux_bottom_catalogue()
    print("r36 thin, incidence second moment and double-parent incidence exponents",
          thin, second, paired)
    print("r36 parent cover, per-address saving, expected repeat loss exponent",
          cover, saving, 2*draws-order*xi)
    print("r36 charges", *charges, "standing", F(194571, 100000))


def finite_singleton_tests():
    from itertools import product

    # Three ideal coordinates, three singleton rational tags, a marked ideal
    # and one paid old coordinate. Mix in a marked row, an extra row and zero.
    weights = (2, 3, 1, 2, 1, 3)
    private = [(5 ^ (1 << i)) | ((i % 2) << 7) for i in range(3)]
    pools = 0
    for masks in product(range(8), repeat=3):
        public = [mask | (1 << (3 + j)) for j, mask in enumerate(masks)]
        public += [1 << 6, 1 << 7, 0]
        for i in range(3):
            ideal = 1 << i
            tags = [1 << (3 + j) for j, mask in enumerate(masks) if mask & ideal]
            witness = ideal | sum(tags)
            assert witness.bit_count() == 1 + len(tags) and witness >> 7 == 0
            assert all((witness & row).bit_count() % 2 == 0 for row in public)
            for j in range(1, 3):
                if i:
                    assert (witness & (private[0] ^ private[j])).bit_count() % 2 == (i == j)
            ideal_mass = sum(w for w, row in zip(weights, public) if row & ideal)
            total_tag_mass = 0
            for tag in tags:
                tag_mass = sum(w for w, row in zip(weights, public) if row & tag)
                joint = sum(w for w, row in zip(weights, public) if row & tag and row & ideal)
                assert joint == tag_mass > 0
                total_tag_mass += tag_mass
            assert ideal_mass == total_tag_mass
        pools += 1
    return pools


def finite_batch_selector():
    from itertools import product

    # A nontrivial public span. Bit 2 is an old coordinate retained in the solve.
    public_span = {0, 3}
    row_types = (3, 4, 8, 12, 16)
    draws, cap = 3, 2
    conditional_scores = {}
    nullities = set()
    for rows in product(row_types, repeat=draws):
        sums = [0]
        for row in rows:
            sums += [value ^ row for value in sums]
        relations = [i for i, value in enumerate(sums) if value in public_span]
        consistent = sum(any((i & selector).bit_count() % 2 for i in relations)
                         for selector in range(2**draws))
        image_size = len({min(value ^ public for public in public_span) for value in sums})
        rank = image_size.bit_length() - 1
        assert 2**rank == image_size
        score = F(consistent, 2**draws)
        assert score == 1 - F(1, 2**(draws - rank))
        nullities.add(draws - rank)
        conditional_scores[rows] = score
    assert nullities == set(range(draws + 1))
    mean_selector = sum(conditional_scores.values()) / len(conditional_scores)

    # Check the score against a traversal of capped raw attempts. Include
    # factor-only, row-only, mixed and zero-supply branches.
    for row_mass, factor_mass in ((F(1, 2), F(1, 6)), (F(0), F(1, 4)),
                                  (F(2, 3), F(0)), (F(0), F(0))):
        supply = row_mass + factor_mass
        miss = 1 - supply

        def walk(prefix, left):
            if len(prefix) == draws:
                return conditional_scores[prefix]
            if left == 0:
                return F(0)
            score = factor_mass + miss * walk(prefix, left - 1)
            if row_mass:
                score += row_mass * sum(walk(prefix + (row,), cap)
                                        for row in row_types) / len(row_types)
            return score

        actual = walk((), cap)
        if not supply:
            assert actual == 0
            continue
        p = row_mass / supply
        ideal = 1 - p**draws * (1 - mean_selector)
        retained = 1 - miss**cap
        row = retained * p
        factor = retained * (1 - p)
        assert actual == factor * sum(row**i for i in range(draws)) + row**draws * mean_selector
        assert 0 <= ideal - actual <= draws * miss**cap
    return len(conditional_scores), mean_selector


def round_thirty_seven():
    b, r, sample, private = map(F, (".84432", ".935", ".94", ".757"))
    k = 4 / (3 * b * F("1.10138998"))
    slope = 2 - k / (3 * b)
    width = (b + 1/(3*k*r) + 1/(3*k*b)) / slope + F(".0001")
    ordinary = 2*width - 1/(3*k*r) - (1/k + k*width)/(3*b)
    weight, cap = F(1, 5000), F(".84449")
    assert F("1.08") - 1/(3*k*r) < ordinary < cap < b + weight
    assert ordinary - b == F(9895298733368939, 69007743666844695000)
    assert b - (cap - weight) == F(3, 100000)
    assert max(private, F(".80"), F(".843")) < b
    old_price = F(6720023077418534761, 5827741286400000000)
    costs = (max(2*width + F(".00001"), 2*F(".955265") + F(".000005"), sample),
             private + max(old_price, F("1.10139"), r), 2*sample, F(129, 64)*sample)
    assert costs == (F(382107, 200000), F(11131623231223334761, 5827741286400000000),
                     F(47, 25), F(6063, 3200))
    assert max(costs) == costs[0] < F(194571, 100000)
    print("r37 sparse weight, incidence excess, discarded-label exponent",
          weight, ordinary-b, cap-weight)
    print("r37 singleton pools, batch outcomes and conditional selector mean",
          finite_singleton_tests(), *finite_batch_selector())
    print("r37 charges", *costs, "standing", F(194571, 100000))


def finite_short_vector_exits():
    # Count every eligible short multiple, even if the tie rule picks another.
    inputs = (35, 55, 77, 105, 175, 231, 275)
    total_blocks = 0
    overlapping = False
    for modulus in inputs:
        bound = isqrt(2 * modulus - 1) + 1
        blocks = 1 << modulus.bit_length()
        roots = [z for z in range(1, modulus) if gcd(z, modulus) == 1]
        coordinate_bad = set()
        incidence = 0
        for divisor in range(2, bound + 1):
            if modulus % divisor:
                continue
            reduced = modulus // divisor
            primes = [q for q in range(2, reduced + 1) if reduced % q == 0
                      and all(q % a for a in range(2, isqrt(q) + 1))]
            prime_count = len(primes)
            multiples = range(-(bound // divisor), bound // divisor + 1)
            incidences_here = 0
            all_lifts = 0
            for v in multiples:
                if not v or gcd(v, reduced) != 1:
                    continue
                for u in multiples:
                    if not u or gcd(u, reduced) != 1:
                        continue
                    residue = u * pow(v, -1, reduced) % reduced
                    hits = {z for z in roots if (z*z*v-u) % reduced == 0}
                    assert hits == {z for z in roots if z*z % reduced == residue}
                    assert len(hits) <= divisor * 2**prime_count
                    all_lifts += divisor * sum(z*z % reduced == residue for z in range(reduced))
                    coordinate_bad.update(hits)
                    incidences_here += len(hits)
            assert incidences_here <= 4*(bound // divisor)**2 * divisor * 2**prime_count
            incidence += incidences_here
            # (G.7) is used only after this exact square-character identity.
            signed_units = [x for x in multiples if x and gcd(x, reduced) == 1]
            character_sums = []
            for mask in range(1 << prime_count):
                total = 0
                for x in signed_units:
                    sign = 1
                    for i, q in enumerate(primes):
                        if mask & (1 << i) and pow(x, (q-1)//2, q) != 1:
                            sign = -sign
                    total += sign
                character_sums.append(total)
            assert all_lifts == divisor * sum(z*z for z in character_sums)
            assert incidences_here <= all_lifts
        # Independent traversal by raw block. For a short denominator w use
        # the least absolute representative of z^2 w; it fits iff any u fits.
        direct = set()
        for z in range(1, modulus):
            if gcd(z, modulus) > 1:
                direct.add(z)
                continue
            for w in range(1, bound + 1):
                residue = z*z*w % modulus
                if gcd(w, modulus) > 1 and min(residue, modulus-residue) <= bound:
                    direct.add(z)
                    break
        nonunits = {z for z in range(1, modulus) if gcd(z, modulus) > 1}
        assert direct == coordinate_bad | nonunits
        assert F(len(direct), blocks) <= F(len(nonunits) + incidence, blocks)
        overlapping |= incidence > len(coordinate_bad) > 0
        total_blocks += blocks
    assert overlapping
    return len(inputs), total_blocks


def finite_other_rows():
    from itertools import product

    # Bits 0..2 are good ideal labels. A public row carrying bit 1
    # also has the sole tail bit. The last two bits are shared and old.
    public = (0, 1, 2 | 8, 1 | 2 | 8)
    base_window = 1
    row_types = (0, 1 | 16, 2, 4, 2 | 4, 2 | 32, 4 | 16)
    weights = (1, 1, 2, 2, 3, 2, 1)
    h = 3
    total = sum(weights)**h
    dependent = kept_dependent = bad_mass = selector = F(0)
    strict_loss = False
    for indices in product(range(len(row_types)), repeat=h):
        rows = [row_types[i] for i in indices]
        mass = F(1, total)
        sums = [0]
        for idx, row in zip(indices, rows):
            mass *= weights[idx]
            sums += [previous ^ row for previous in sums]
        kernel = {mask for mask, value in enumerate(sums) if value in public}
        high = 0
        bad = 0
        for i, row in enumerate(rows):
            cover = base_window
            for j, other in enumerate(rows):
                if j != i:
                    cover |= other & 7
            escapes = bool((row & 7) & ~cover)
            if escapes:
                assert all(mask & (1 << i) == 0 for mask in kernel)
            # Synthetic visit flags include false positives. Charge every
            # covered high row even when it has no part in a dependence.
            if escapes or row == 2:
                high |= 1 << i
                if not escapes:
                    bad += 1
        kept_kernel = {mask for mask in kernel if mask & high == 0}
        assert bad or kept_kernel == kernel
        strict_loss |= bool(bad and kept_kernel != kernel)
        dependent += mass * (len(kernel) > 1)
        kept_dependent += mass * (len(kept_kernel) > 1)
        bad_mass += mass * bad
        selector += mass * (1 - F(1, len(kernel)))
    assert strict_loss and 0 < kept_dependent <= dependent < 1
    assert kept_dependent / 2 <= selector <= kept_dependent + bad_mass
    # Check (97) with both capped and unlimited retries, before normalizing.
    for rho, phi in ((F(0), F(1, 3)), (F(1, 10), F(1, 2)), (F(1, 4), F(0))):
        supply = rho + phi
        p = rho / supply
        a = 1 - (1 - supply)**2
        direct = sum((a*p)**i * a*(1-p) for i in range(h))
        capped = direct + (a*p)**h * selector
        ideal = 1-p**h + p**h * selector
        assert 0 <= ideal-capped <= h*(1-supply)**2
        assert 1-p**h + p**h*kept_dependent/2 <= ideal
        assert ideal <= 1-p**h + p**h*(kept_dependent + bad_mass)
        if rho:
            assert p**h/rho == p**(h-1)/supply <= 1/supply
    return len(row_types)**h, dependent, kept_dependent, selector


def finite_ray_count():
    # Count raw nonprimitive points by primitive direction in each
    # dyadic band. Check the determinant bound at each combined slope.
    width, floor = 96, 3
    bands = 0
    repeated = False
    for parent, prime in ((5, 7), (11, 13), (13, 23)):
        for parent_slope, field_slope in ((1, 0), (2, 3), (3, 2), (1, 1)):
            lower = floor
            while lower < width:
                rays = set()
                raw = 0
                for y in range(1, width + 1):
                    if y % parent == 0 or y % prime == 0:
                        continue
                    for x in range(1, y):
                        if (x-parent_slope*y) % parent or (x-field_slope*y) % prime:
                            continue
                        divisor = gcd(x, y)
                        reduced_y = y // divisor
                        if lower < reduced_y <= 2*lower:
                            rays.add(F(x, y))
                            raw += 1
                rays = sorted(rays)
                spacing = F(parent*prime, 4*lower**2)
                assert all(b-a >= spacing for a, b in zip(rays, rays[1:]))
                assert len(rays) <= 1 + 1/spacing
                assert raw <= len(rays)*F(width, lower)
                repeated |= raw > len(rays) > 0
                lower *= 2
                bands += 1
    assert repeated
    return bands


def round_thirty_eight():
    width = (F(1, 2) + F(1, 100 * 2**18)) * 3 * F("1.023") * F(".655")**2 / 2
    assert width == F(690318383751909, 2097152000000000)
    assert F(".66") - 2*width == F(1741776248091, 1048576000000000)
    assert 2*width < F(".66") < 1
    assert F(".51") * F(".64") * width < width
    assert F(".757") < F(".843") and F(".757") - 2 == -F(1243, 1000)
    rough = F(".84432") * 2**20
    assert 2*F(".956") + F(".10030") < 20 < rough
    assert F(-1, 2) + 3*F(1, 48) == -F(7, 16)
    # (97)--(100) add no program operations to the audited charges (77).
    costs = (2*F(".955265") + F(".000005"),
             F(".757") + F(6720023077418534761, 5827741286400000000),
             2*F(".94"), F(129, 64)*F(".94"))
    assert max(costs) == costs[0] == F(382107, 200000) < F(194571, 100000)
    assert max(costs) < 10
    print("r38 old width, prime-size margin, costs", width, F(".66")-2*width, *costs)
    print("r38 short-vector inputs and root blocks", *finite_short_vector_exits())
    print("r38 dyadic ray counts", finite_ray_count())
    print("r38 batches, full and retained dependence probabilities, selector mean",
          *finite_other_rows())


def finite_old_rank_counts():
    def floor_sum(n, modulus, step, intercept):
        # Sum floor((step*i + intercept)/modulus) for 0 <= i < n.
        total = 0
        while n:
            quot, step = divmod(step, modulus)
            total += quot*n*(n-1)//2
            quot, intercept = divmod(intercept, modulus)
            total += quot*n
            top = step*n + intercept
            if top < modulus:
                break
            n, intercept = divmod(top, modulus)
            step, modulus = modulus, step
        return total

    def rank_count(width, prime, slope):
        scale, field_prime, offset = 100, 97, 69
        lower = (scale*width + 15)//16
        upper = scale*width//8
        lo, hi = width//2 + 1, 3*width//4
        step = offset - field_prime*slope
        modulus = field_prime*prime

        def subtotal(stride):
            start = (lo+stride-1)//stride
            n = max(0, hi//stride-start+1)
            x = step*stride*start
            return (floor_sum(n, modulus, step*stride, x-lower)
                    - floor_sum(n, modulus, step*stride, x-upper-1))

        return subtotal(1) - subtotal(prime)

    small = 0
    nonprimitive = empty = 0
    for width in (16, 29, 64, 95):
        for prime in (5, 17, 37, 101):
            counts = [0]*prime
            for y in range(width//2+1, 3*width//4+1):
                if y % prime == 0:
                    continue
                for x in range(1, y):
                    if 100*width <= 16*(69*y-97*x) <= 2*100*width:
                        counts[x*pow(y, -1, prime) % prime] += 1
                        nonprimitive += gcd(x, y) > 1
            for slope, count in enumerate(counts):
                assert rank_count(width, prime, slope) == count
                small += 1
                empty += count == 0
    assert empty and nonprimitive

    # At the large prime both an empty strip and a regular slope occur.
    # A nonzero vector shorter than 4096*p/V at these regular slopes
    # would have |s*y|+|x| < p, hence x=s*y, forcing y=0.
    prime, width = 2**31-1, 2**29
    cutoff = F(4096*prime, width)
    assert rank_count(width, prime, 0) == 0
    for slope in (2**15, 2**16, 2**16+1):
        assert cutoff < slope and (slope+1)*cutoff < prime
        assert rank_count(width, prime, slope)*32768*prime >= width**2
    return small, nonprimitive, empty


def finite_stopped_rank_hazards():
    # Two stages, two attempts at each. Padding consumes an attempt.
    # A denominator-only upper mark may continue to a different box.
    # Cross-check the stopped-hazard sum against whole tapes of rank bits.
    from itertools import product

    boxes = (("row", "den", "num"), ("fail", "den", "row", "num"))
    ever = [0, 0, 0]
    expected = [F(0), F(0)]
    for tape in product(range(4), repeat=4):
        stage = used = 0
        marked = [False, False]
        factor = False
        for rank in tape:
            choices = boxes[stage]
            for sign, flags in enumerate(({"num"}, {"num", "den"})):
                if not marked[sign]:
                    expected[sign] += F(sum(v in flags for v in choices), 4)
            event = choices[rank] if rank < len(choices) else "fail"
            marked[0] |= event == "num"
            marked[1] |= event in {"den", "num"}
            # The second box inverts its denominator.
            factor = event == "num" or (stage == 1 and event == "den")
            used += 1
            if factor or (used == 2 and event != "row"):
                break
            if event == "row":
                stage += 1
                used = 0
                if stage == len(boxes):
                    break
        for i, event in enumerate((marked[0], factor, marked[1])):
            ever[i] += event
    probabilities = tuple(F(x, 4**4) for x in ever)
    assert expected[0]/4**4 == probabilities[0]
    assert expected[1]/4**4 == probabilities[2]
    assert probabilities[0] < probabilities[1] < probabilities[2]
    return probabilities


def finite_pilot_span_race():
    from itertools import product

    # Public span {0,1}. Bit 8 is old and bit 4 is shared.
    # Remove either bit and a concrete pair below changes rank.
    values = (2, 3, 6, 10)
    weights = (1, 2, 3, 4)
    assert (values[0] ^ values[-1]) == 8 and (values[0] ^ values[2]) == 4
    public = {0, 1}
    h = 3
    law = list(product(range(len(values)), repeat=h))
    denominator = sum(weights)**h
    streams = []
    for tape in law:
        mass = 1
        span = public.copy()
        first = h
        prefix = []
        for j, index in enumerate(tape):
            mass *= weights[index]
            row = values[index]
            prefix.append(span)
            if first == h and row in span:
                first = j
            span = span | {v ^ row for v in span}
        streams.append((tape, mass, first, prefix))

    pilot_hits = double_hits = test_hits = clipped = 0
    pilot_first = test_first = ties = 0
    product_answer = F(0)
    for _, mass, first, prefix in streams:
        pilot_hits += mass*(first < h)
        miss = F(1)
        total_mass = F(0)
        for span in prefix:
            prob = F(sum(w for v, w in zip(values, weights) if v in span), sum(weights))
            miss *= 1-prob
            total_mass += prob
        product_answer += mass*(1-miss)
        clipped += mass*min(1, total_mass)
        for other, other_mass, _, _ in streams:
            second = next((j for j, k in enumerate(other) if values[k] in prefix[j]), h)
            joint = mass*other_mass
            test_hits += joint*(second < h)
            double_hits += joint*(first < h and second < h)
            pilot_first += joint*(first < second)
            test_first += joint*(second < first)
            ties += joint*(first == second < h)
    assert pilot_first == test_first and pilot_first and ties
    assert product_answer/denominator == F(test_hits, denominator**2)
    dep = F(pilot_hits, denominator)
    independent_hit = F(test_hits, denominator**2)
    union = dep + independent_hit - F(double_hits, denominator**2)
    assert union == F(pilot_first+test_first+ties, denominator**2)
    assert union/2 <= min(dep, independent_hit) <= max(dep, independent_hit) <= union
    assert clipped/denominator/2 <= independent_hit <= clipped/denominator
    return len(streams)**2, dep, independent_hit, clipped/denominator


def round_thirty_nine():
    top_height = (F(1, 2) + F(1, 100*2**18))*3*F("1.023")*F(".655")**2/2
    rational = 1/(3*F("1.023")*F(".75"))
    g = (F(".75")+rational*(1+2*top_height+F(1, 2**20))+3*F("1e-8"))/(2*F(".75")-F("1.023")/3)
    assert g > F(".51")
    old = 2*F("1e-8") + F("1.023")*g/3 + rational*(1+2*top_height+F(1, 2**20))
    base, cutoff = F(".84432"), F(".935")
    degree = 4/(3*base*F("1.10138998"))
    width = (base + 1/(3*degree*cutoff) + 1/(3*degree*base))/(2-degree/(3*base)) + F(".0001")
    costs = (max(2*F(".955265")+F(".000005"), 2*width+F(".00001"), F(".94")),
             F(".757") + max(old, F("1.10139"), F(".935")),
             2*F(".94"), F(129, 64)*F(".94"))
    assert costs == (F(382107, 200000), F(11131623231223334761, 5827741286400000000),
                     F(47, 25), F(6063, 3200))
    assert max(costs) == costs[0] < F(194571, 100000)
    assert F(2) - 1/F(".51") == F(2, 51)
    assert 102*F(2, 51) == 4 and 3*250000+4 < F(".84432")*2**20
    assert old < 2 and 3*102 == 306
    print("r39 charges, in operation order", *costs)
    print("r39 small rank counts, nonprimitive points, empty strips", *finite_old_rank_counts())
    print("r39 stopped lower mark, actual factor, upper mark", *finite_stopped_rank_hazards())
    print("r39 paired batches, full dependence, independent hit, clipped mass", *finite_pilot_span_race())
    return costs


def finite_entry_sieve():
    """Check the signed progression expansion before dropping its unit mask."""
    from itertools import combinations
    from math import prod

    limit = 30030
    mask = bytearray([1])*(limit+1)
    mask[0] = 0
    for prime in range(2, limit+1):
        if prime <= 23 or not mask[prime]:
            continue
        # Mark multiples of every prime above the smoothness bound.
        if all(prime % d for d in range(2, isqrt(prime)+1)):
            mask[prime::prime] = bytes(limit//prime)
    smooth = [x for x in range(1, limit+1) if mask[x]]
    cases = strict = 0
    for modulus in (10, 21, 22):
        interval = [q for q in (3, 5, 7, 11, 13, 17) if gcd(q, modulus) == 1]
        units = [r for r in range(modulus) if gcd(r, modulus) == 1]
        for order in (2, 4):
            direct = [0]*modulus
            misses = [0]*modulus
            for x in smooth:
                if gcd(x, modulus) != 1:
                    continue
                hits = sum(x % q == 0 for q in interval)
                weight = sum((-1)**j*comb(hits, j) for j in range(order+1))
                assert (hits == 0) <= weight <= (hits == 0) + comb(hits, order)
                direct[x % modulus] += weight
                misses[x % modulus] += hits == 0
            expanded = [0]*modulus
            principal = F(0)
            for j in range(order+1):
                for subset in combinations(interval, j):
                    divisor = prod(subset)
                    counts = [0]*modulus
                    for y in smooth:
                        if y > limit//divisor:
                            break
                        counts[y % modulus] += 1
                    for residue in units:
                        expanded[residue] += (-1)**j*counts[residue*pow(divisor, -1, modulus) % modulus]
                    principal += F((-1)**j*sum(counts[r] for r in units), len(units))
            assert direct == expanded and sum(expanded) == len(units)*principal
            strict += sum(direct[r] > misses[r] for r in units)
            cases += len(units)
    assert mask[2*3*5*7*11*13] and not mask[29] and strict > 0
    return cases, strict


def finite_entry_absorption():
    """Run every padded tape. Two fields may exhaust before a completion."""
    from itertools import product

    # Eight verified candidates, with seven births. Nine in-range ranks,
    # one immediate gcd, and seven padded ranks. A child can still exhaust.
    outcomes = [(rank, child) for rank in range(16) for child in range(8)]
    statuses = []
    for rank, child in outcomes:
        if rank == 8:
            statuses.append("factor")
        elif rank < 7 and child < 7:
            statuses.append("birth")
        elif rank == 7:
            statuses.append("miss")
        else:
            statuses.append("retry")
    from collections import Counter
    counts = Counter(statuses)
    marginal = Counter()
    for tape in product(counts, repeat=3):
        weight = counts[tape[0]]*counts[tape[1]]*counts[tape[2]]
        # Two ranks in the first try. The second field returns an ordinary
        # unmarked row at any nonpadding, nonfactor success.
        stop = next((s for s in tape[:2] if s != "retry"), "retry")
        if stop == "retry":
            stop = "miss" if tape[2] == "birth" else tape[2]
        marginal[stop] += weight
    denom = len(statuses)**3
    tilted = F(2*marginal["miss"]+marginal["birth"], 2*denom)
    first_absorbs = 1-F(counts["retry"], len(statuses))**2
    assert first_absorbs >= F(1, 2) and tilted < F(7, 8)
    assert sum(marginal.values()) == denom and all(marginal.values())
    return first_absorbs, tilted


def finite_old_demand_transport():
    """The auxiliary failure set is shared by all points in an old slot."""
    from itertools import combinations
    demands = (17, 19, 23, 29, 31, 37, 41, 43)
    parents = ((17, 17, 17, 19), (19, 23, 29, 31, 37),
               (17, 31, 37, 41, 41, 43, 43))
    profile = (F(3, 8), F(1, 8), F(1, 2))
    fields = tuple(combinations(demands, 2))
    marked = mean_fraction = F(0)
    for bad in fields:
        for points, weight in zip(parents, profile):
            fraction = F(sum(p in bad for p in points), len(points))
            mean_fraction += weight*fraction/len(fields)
            marked += weight*(fraction > F(1, 4))/len(fields)
    assert mean_fraction == F(1, 4) and 0 < marked < 4*mean_fraction
    return len(fields), mean_fraction, marked


def round_forty(costs):
    base, joint, xi = F(".84432"), F("1.10138998"), F("1e-8")
    v = 2**20
    degree = 4/(3*base*joint)
    rational = joint/4
    def width(y):
        return 3*((joint-rational)*y-rational)/degree
    first = (min(width(1)-xi, 2*width(1)-(joint+3*xi)/base)//xi)*xi
    assert 1+F("1e-6") < first == F("1.00000424")
    assert 1+degree**2*base*width(v) == 3*v
    assert F(201, 200) < F(99, 200)*3*v and F(2, v) < F(1, 4)
    assert base-3*rational == F(3655503, 200000000)
    assert base-F(".8442") == F(3, 25000)
    eta = F(44407983489887752244864953, 70757696415989760000000000)
    assert 32*eta > 18 and F(7, 8)**8 < F(1, 2)
    assert 10**8*xi == 1 and 1-F(".757") == F(243, 1000)
    assert F(".32")**2 < F(1, 8) and 306*F(2, 3) == 204 < 250 < 306
    assert max(costs) == F(382107, 200000) < F(194571, 100000)
    print("r40 entry interval, square saving, marked-set saving",
          first, base-3*rational, base-F(".8442"))
    print("r40 progression cases, strict Bonferroni overcounts", *finite_entry_sieve())
    print("r40 first-try absorption and total tilted return", *finite_entry_absorption())
    print("r40 shared fields, old irregular fraction, marked profile", *finite_old_demand_transport())
    print("r40 four operation costs", *costs, "established", F(194571, 100000))


def finite_recovery_restarts():
    """Run two paid attempts. Branch cost may depend on the returned outcome."""
    from itertools import product

    for fast_hits in range(5):
        attempts = []
        for fast, gate, recovery in product(range(4), range(4), range(2)):
            success = fast < fast_hits
            price = 2 + fast  # includes the verified fast attempt
            if not success:
                price += 2  # both gate bits
                if gate == 0:
                    price += (9, 17)[recovery]  # includes the failed recovery
                    success = recovery == 0
            attempts.append((success, price))
        success_mass = F(sum(ok for ok, _ in attempts), len(attempts))
        mean_price = F(sum(price for _, price in attempts), len(attempts))
        fast_mass = F(fast_hits, 4)
        assert success_mass == fast_mass + (1-fast_mass)/8
        assert mean_price == F(7, 2) + (1-fast_mass)*(2+F(13, 4))
        spent = both_failed = 0
        for (ok1, price1), (ok2, price2) in product(attempts, repeat=2):
            spent += price1 if ok1 else price1+price2
            both_failed += not (ok1 or ok2)
        pairs = len(attempts)**2
        assert F(both_failed, pairs) == (1-success_mass)**2
        assert F(spent, pairs) / (1-F(both_failed, pairs)) == mean_price/success_mass
    return 5 * pairs


def round_forty_one():
    cap, previous, epoch = F("1.9457"), F("1.94571"), F(382107, 200000)
    base, degree, top = map(F, (".84434021", "1.01385783", ".73806225"))
    slack, scalar, timer = map(F, ("1e-10", ".7071067812", "1.945711"))
    bands, occupied, first = 2**28, 255358431, F(100000008785959, 10**14)
    rows = one_bank_witness(base, degree, top, slack, cap, scalar, bands, F(2**30),
                            F(".70"), 10**14, 53, first, local_root_budget=True,
                            recursive_tail=occupied, residual_timer=(previous, timer),
                            label="r41 recovery")
    # Reconstruct the residual law directly from its share of the log allocation.
    step = top/bands
    square_sum = occupied*(occupied+1)*(2*occupied+1)//6
    mu = F(1, 2) - F(9, 2)*scalar*step**3*square_sum
    upper = F(547948635, 2**30)
    assert (upper-F(1, 2**30))**3 < mu < upper**3
    assert rows["residual factorization"] == base+slack+4*mu/(9*top**2)+timer*upper
    assert rows["residual factorization"] < rows["private screens"] < cap-F(2, 10**8)
    assert sum(cost == cap for cost in rows.values()) == 54
    delta = cap-epoch
    assert delta == F(7033, 200000) and previous-cap == F(1, 100000)
    assert timer-previous == F(1, 10**6)
    assert F(49, 64)/(F(49, 64)+F(1, 8)) == F(49, 57)
    assert F(49, 114) > F(1, 4)
    print("r41 residual dyadic upper, gate debit, full coefficient", upper, delta, cap)
    print("r41 enumerated two-attempt tapes", finite_recovery_restarts())


def finite_ordered_coordinates():
    """Count mixed square ratios before and after deleting shared top primes."""
    from itertools import product

    modulus = 2003*2011
    small_first, small_second = (3, 5, 7), (11, 13)
    top = (17, 19, 23, 29, 31)
    populations = (small_first, top, small_second, top)
    def char(value, mask):
        result = 1
        for bit, prime in enumerate((2003, 2011)):
            if mask & (1 << bit):
                result *= 1 if pow(value, (prime-1)//2, prime) == 1 else -1
        return result

    character_count = 0
    for mask in range(4):
        term = 1
        for pool in populations:
            term *= sum(char(p, mask) for p in pool)
        character_count += term
    ratios = set()
    square = shared = 0
    for f, t, s, u in product(*populations):
        x, y = f*t, s*u
        assert 16*max(x, y)**2 < modulus
        if any(char(x*y, mask) != 1 for mask in (1, 2)):
            continue
        square += 1
        if t == u:
            shared += 1
            continue
        ratio = x*pow(y, -1, modulus) % modulus
        assert gcd(x, y) == 1 and ratio not in ratios
        roots = [sum(z*z % p == ratio % p for z in range(1, p)) for p in (2003, 2011)]
        assert roots == [2, 2]
        ratios.add(ratio)
    assert character_count == 4*square and square == shared + len(ratios)
    assert 0 < shared < square

    # On every pair compare the actual sequential gates with the unrestricted
    # divisor-product cover. The size gate alone buys no top-prime rebate.
    limit = 420
    def gates(value, primes):
        low = next((p for p in primes if value % p == 0), None)
        quotient = value//low if low is not None else 0
        size_ok = 1 <= quotient <= max(top)
        return low is not None, size_ok, size_ok and quotient in top

    counts = [0]*5
    for x, y in product(range(1, limit+1), repeat=2):
        xl, xs, xf = gates(x, small_first)
        yl, _, yf = gates(y, small_second)
        for i, passes in enumerate((xl, xl and xs, xf, xf and yl, xf and yf)):
            counts[i] += passes
    def cover(*pools):
        from math import prod
        return sum(limit//prod(labels) for labels in product(*pools))
    assert counts[0] <= cover(small_first)*limit
    assert counts[2] <= cover(small_first, top)*limit
    assert counts[3] <= cover(small_first, top)*cover(small_second)
    assert counts[4] <= cover(small_first, top)*cover(small_second, top)
    assert all(a > b > 0 for a,b in zip(counts,counts[1:]))
    print("r42 mixed tuple square/shared/primitive, prefix counts", square, shared, len(ratios), counts)


def round_forty_two():
    cap = F(7773, 4000)
    rows = one_bank_witness(
        F(".85032"), F("1.002"), F(".7377"), F("1e-8"), cap, F(".707107"),
        2**18, F(2**20), F(".715"), 10**12, 36, F(1000017396543, 10**12),
        local_root_budget=True, largest_old_row="second lower harvest", label="r42",
        ordered_stops=(207703, 215542, 259336), residual_timer=(F("1.94571"), F("1.94572")))
    assert sum(v == cap for v in rows.values()) == 37
    assert rows["raw near"] < rows["first lower harvest"] < rows["second lower harvest"]
    assert rows["second lower harvest"] < cap - F(5, 100000)
    assert rows["small-divisor split batch"] == F(1482777, 10**6)
    assert F("1.9457") - cap == F(49, 20000)
    # Replay each occupied lower index independently of the Faulhaber sums.
    step = F(".7377") / 2**18
    for indices, numerator in ((range(1, 207704), 455611777),
                               (range(215543, 259337), 569044062)):
        square_sum = sum(i*i for i in indices)
        mu = F(1, 2) - F(9, 2)*F("1.414214")*step**3*square_sum
        assert F(numerator-1, 2**30)**3 < mu < F(numerator, 2**30)**3
    finite_ordered_coordinates()


def finite_rectangular_decoder():
    """Compare scaled Gauss reduction on every unit square to a direct rectangle scan."""
    from collections import Counter

    modulus = 89*97
    upper_x, upper_y = 4, 128
    assert 16*upper_x*upper_y <= modulus
    roots = Counter(h*h % modulus for h in range(modulus) if gcd(h, modulus) == 1)
    assert set(roots.values()) == {4}
    direct = {}
    for x in range(1, upper_x+1):
        for y in range(1, upper_y+1):
            if gcd(x, y) != 1 or gcd(x*y, modulus) != 1:
                continue
            square = x*pow(y, -1, modulus) % modulus
            assert square not in direct
            direct[square] = (x, y)

    def shortest(square, x_scale, y_scale):
        a, b = (x_scale*modulus, 0), (x_scale*square, y_scale)
        def dot(v, w):
            return v[0]*w[0] + v[1]*w[1]
        while True:
            if dot(b, b) < dot(a, a):
                a, b = b, a
            norm = dot(a, a)
            cross = dot(a, b)
            if 2*abs(cross) <= norm:
                break
            multiple = (2*cross+norm)//(2*norm)
            b = (b[0]-multiple*a[0], b[1]-multiple*a[1])
        assert a[0] % x_scale == 0 and a[1] % y_scale == 0
        x, y = a[0]//x_scale, a[1]//y_scale
        return (-x, -y) if y < 0 else (x, y)

    hits = ordinary_misses = long_denominators = participating_blocks = 0
    for square, fibre in roots.items():
        x, y = shortest(square, upper_y, upper_x)
        assert (x-square*y) % modulus == 0
        accepted = 0 < x <= upper_x and 0 < y <= upper_y and gcd(x, y) == gcd(x*y, modulus) == 1
        assert ((x, y) if accepted else None) == direct.get(square)
        if accepted:
            hits += 1
            participating_blocks += fibre
            long_denominators += y*y > modulus
            ordinary_misses += shortest(square, 1, 1) != (x, y)
    assert hits == len(direct.keys() & roots.keys())
    assert participating_blocks == 4*hits and min(long_denominators, ordinary_misses) > 0
    print("r43 squares, decoded, roots, long denominators, ordinary misses",
          len(roots), hits, participating_blocks, long_denominators, ordinary_misses)


def round_forty_three():
    cap, base, degree, top = map(F, ("1.94315", ".85058", "1.00508", ".73778"))
    share, slack, scalar = F(".435337"), F("1e-8"), F(".707107")
    bands = 2**18
    stops = (198236, 205102, 259158)
    inner, timer = F(7773, 4000), F("1.94326")
    rows = one_bank_witness(
        base, degree, top, slack, cap, scalar, bands, F(2**20), F(".71437"),
        10**12, 36, F(200005312249, 200000000000), local_root_budget=True,
        largest_old_row="second residual", label="r43", ordered_stops=stops,
        first_share=share, residual_timer=(inner, timer))
    assert inner-cap == F(1, 10000) and timer-inner == F(1, 100000)
    assert sum(v == cap for v in rows.values()) == 37
    assert rows["small-divisor split batch"] == F(7414689, 5000000)
    assert rows["raw near"] < rows["first residual"] < rows["second residual"] < cap-F(8, 10**6)
    # Direct lower-group allocation sums and strict neighboring dyadic bounds.
    step = top/bands
    rebate = 2*scalar*step
    a, b, d = stops
    tails = []
    for budget, indices, num in ((share, range(1, a+1), 435971433),
                                (1-share, range(b+1, d+1), 569953169)):
        lower = F(9, 2)*rebate*step**2*sum(i*i for i in indices)
        mu = budget-lower
        assert F(num-1, 2**30)**3 < mu < F(num, 2**30)**3
        tails.append(2*mu/(9*top**2))
    assert rows["first residual"] == base+slack+(d-b)*rebate+sum(tails)+timer*F(435971433, 2**30)
    assert rows["second residual"] == base+slack+tails[1]+timer*F(569953169, 2**30)
    # H.18 all-band check at n=2**h. Work with exponents, never with n.
    h_exp = 2**30
    assert 1 < degree < 2 and h_exp % 4 == 0
    assert 3*(h_exp//4)+(h_exp+1).bit_length() < h_exp
    assert 3*(h_exp//2-1) > h_exp+3  # leaves room to round the degree
    assert 3*degree*step**2/2 > F(1, 2**40)
    assert 3*min(rebate, *tails)/degree > F(1, 2**18)
    assert h_exp-58 > 4 and h_exp//2-41 > (24*bands).bit_length()
    assert h_exp//4-19 > 24*bands
    assert F(2+4+3, 24*bands) < F(1, 2*bands)
    h = (F(1, 2)+F(1, 100*bands))*3*degree*top**2/2
    child = F(".71437")*h
    assert F(255, 512)*(1-h)-F(513, 512)*child > F(3, 10**6)
    kept = F(3, 4)-F(1, 16)
    assert (1-kept)/kept == F(5, 11) < F(1, 2)
    for n in (41, 1001, 1000001, 2**800+37):
        log_x = (share*(n-1))//1-2
        log_y = ((1-share)*(n-1))//1-2
        assert n-6 <= log_x+log_y <= n-5
        for budget, log_side, tail in zip((share, 1-share), (log_x, log_y), tails):
            mu = F(9, 2)*top**2*tail
            log_gate = (mu*log_side/budget)//1
            assert 0 <= log_gate <= mu*(n-1) and log_gate < log_side
    finite_rectangular_decoder()


def two_timer_capacity_upper(room, mass_rate, timer):
    """Relax the prefix charges (120) at upper endpoints for J and A."""
    d = 1 / (mass_rate * timer**3)
    price = F(9, 4)

    def bracket(positive):
        lo, hi = F(0), F(2)
        assert positive(lo) and not positive(hi)
        for _ in range(38):
            mid = (lo + hi) / 2
            if positive(mid):
                lo = mid
            else:
                hi = mid
        return lo, hi

    def gain_increasing(x):
        z = d*x*x
        return 3/timer**3 > price*(5*z + 7*z*z + 3*z**3)

    lo, hi = bracket(gain_increasing)
    # Bound the positive and subtracted terms of the peak separately.
    first_gain = (hi/timer)**3 - price*(d*lo**5 + d**2*lo**7 + d**3*lo**9/3)
    _, last = bracket(lambda y: y + d*y**3 < room)
    return first_gain + F(3, 4)*last**3 + (last/timer)**3


def two_timer_floor(budget):
    """Cover every base interval; split a cell only if its upper test needs it."""
    sqrt_2c_lo = sqrt_above(2*budget) - F(1, 10**15)
    sqrt_c_lo = sqrt_above(budget) - F(1, 10**15)
    assert sqrt_2c_lo**2 <= 2*budget and sqrt_c_lo**2 <= budget
    # Old cutoff one: even the maximum size per rebate cannot pay one input.
    assert F(9, 2)*budget*(budget**2/2 - 4*sqrt_c_lo/3) < 1
    pending = [(F(0), budget)]
    area_exclusions = 0
    capacity_bounds = []
    while pending:
        left, right = pending.pop()
        vertex = min(right, max(left, budget/2))
        product = vertex*(budget-vertex)
        if 9*product**2 <= 4*budget:
            area_exclusions += 1
            continue
        mass_rate = F(9, 2)*(2*product - 2*sqrt_2c_lo/3)
        assert mass_rate > 0
        bound = two_timer_capacity_upper(budget-left, mass_rate, budget)
        if bound < 1:
            capacity_bounds.append(bound)
            continue
        assert right-left > F(1, 2**36), (left, right, bound)
        mid = (left+right)/2
        pending.extend(((left, mid), (mid, right)))
    worst = max(capacity_bounds)
    assert worst <= F(999999975187, 10**12)
    print("r44 excluded budget, area leaves, capacity leaves, upward mass in 1e-12 units",
          budget, area_exclusions, len(capacity_bounds), ceil(10**12*worst))


def finite_two_timer_capacity():
    """Optimize the discrete prefix schedule without differentiating a gain."""
    room, rate, timer = F("1.09"), F("2.45"), F("1.94315")
    ticks = 160
    step = room/ticks
    ordinary = [F(0)]
    for i in range(ticks):
        ordinary.append(ordinary[-1] + step*min(rate, F(9, 4)*(i*step)**2))

    def terminal(i, j):
        return min(rate*(j-i)*step, (i*step/timer)**3)

    # best[y] includes one first completion and all ordinary work through y.
    best = [F(0)]
    for y in range(1, ticks+1):
        jump = max(ordinary[x]+terminal(x, y) for x in range(y+1))
        best.append(max(jump, best[-1]+ordinary[y]-ordinary[y-1]))
    single = max(ordinary[y]+terminal(y, ticks) for y in range(ticks+1))
    double = max(best[y]+terminal(y, ticks) for y in range(ticks+1))
    upper = two_timer_capacity_upper(room, rate, timer)
    assert single < double <= upper < double + F(1, 50)
    print("r44 discrete two-timer optimum", double, "ticks", ticks)


def round_forty_four():
    cap = F("1.9431417")
    rows = one_bank_witness(
        F(".85058"), F("1.00508"), F(".73778"), F("1e-8"), cap,
        F(".707107"), 2**18, F(2**20), F(".71437"), 10**12,
        38, F(100000160939, 100000000000), local_root_budget=True,
        largest_old_row="second residual", label="r44",
        ordered_stops=(198236, 205102, 259158), first_share=F(".435337"),
        residual_timer=(F(7773, 4000), F("1.94326")))
    assert sum(value == cap for value in rows.values()) == 39
    assert rows["second residual"] < cap - F(8, 10**8)
    floor = F("1.9431365")
    assert cap-floor == F(13, 2500000) and F(38863, 20000)-cap == F(83, 10**7)
    two_timer_floor(floor)
    finite_two_timer_capacity()


if __name__ == "__main__":
    assert KLO**3 < LIMIT_CUBE < KHI**3
    assert (F(7, 3) / 3) ** 3 < F(1, 2) < LIMIT_CUBE
    k, b, g, high = WITNESS
    certificate(k, k, b, b, g, high, JACOBI)
    certificate(KLO, KHI, KLO, KHI, F(123, 80), F(".19"), SCHOOLBOOK)
    fk, fb, fg, fh = FAST_WITNESS
    certificate(fk, fk, fb, fb, fg, fh, FAST)
    for bits in (192, 257, 380):
        finite(fk, fb, fg, fh, FAST, bits)
        finite(k, b, g, high, JACOBI, bits)
        finite(KHI, KHI, F(123, 80), F(".19"), SCHOOLBOOK, bits)
    finite_signs()
    finite_block_signs()
    finite_probe_arithmetic()
    finite_polynomial_powers()
    broad = F(571, 250)
    private_lower = F(13867, 10000)
    assert broad / 2 < private_lower and private_lower**3 < F(8, 3)
    assert broad * private_lower * (broad - private_lower) < F(128, 45)
    assert F(913, 400) < broad and F(913, 400) - F(4563, 2000) == F(1, 1000)
    floor_certificate(F(4659, 2000), True)
    floor_certificate(F(4563, 2000), False)
    round_five()
    round_six()
    round_seven()
    round_eight()
    round_nine()
    round_ten()
    round_eleven()
    round_twelve()
    round_thirteen()
    round_fourteen()
    round_fifteen()
    round_sixteen()
    round_seventeen()
    round_eighteen()
    round_nineteen()
    round_twenty()
    round_twenty_one()
    round_twenty_two()
    round_twenty_three()
    round_twenty_four()
    round_twenty_five()
    round_twenty_six()
    round_twenty_seven()
    round_twenty_eight()
    round_twenty_nine()
    round_thirty()
    round_thirty_one()
    round_thirty_two()
    round_thirty_three()
    round_thirty_four()
    round_thirty_five()
    round_thirty_six()
    round_thirty_seven()
    round_thirty_eight()
    round_forty(round_thirty_nine())
    round_forty_one()
    round_forty_two()
    round_forty_three()
    round_forty_four()
