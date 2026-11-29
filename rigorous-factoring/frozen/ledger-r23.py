"""Rounds r03--r23. Exact certificates and finite replays. Run with python3 -IB."""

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


def chain_witness(k,b,t,slack,claim,m,scalar,trials,tiers,grid,label,*,old_cutoff=None,
                  split_race=False,q0=F(".64"),local_root_budget=False,ideal_levels=0,
                  recursive_tail=None):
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
    step = t/m
    low_count = m-1 if recursive_tail is None else recursive_tail
    assert 1 <= low_count < m
    squares = low_count*(low_count+1)*(2*low_count+1)//6
    interior = 3*price*step
    last = (F(2,3)-step**2*interior*squares)/t**2
    private = last/3+price*(low_count+1)*step
    assert min(interior,last) > 0 and 3*(step**2*interior*squares+t*t*last)/2 == 1
    rows.update({"private screens":b+slack+private,"shape draws":b+slack+(low_count*interior+last)/3,
                 "admissions":b+slack,
                 "short probe setup":F(0),"retained signs":b,"expanded signs":2*b})
    if recursive_tail is not None:
        mu = 3*last*t*t/4
        assert 0 < mu < F(1,2) and F("1.946427657089792817269") < F("1.947")
        rows["residual factorization"] = b+slack+last/3+F("1.947")*dyadic_root_above(mu,3)
        print(label,"top mass",last,"residual log-size fraction",mu)
    if split_race:
        rows["small-divisor split batch"] = F(0)
    else:
        rows["roughness sweep"] = u*b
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
                     largest_old_row="private screens",label="r18",recursive_tail=None):
    _, rows = chain_witness(k,b,t,slack,cap,bands,scalar,scalar,0,grid,label,
                            old_cutoff=v,split_race=True,q0=q0,local_root_budget=local_root_budget,
                            ideal_levels=levels,recursive_tail=recursive_tail)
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
