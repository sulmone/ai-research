"""Independent exact cost and margin checks for rounds 03 through 09."""

from collections import Counter, deque
from fractions import Fraction as Q
from math import gcd, isqrt


X, SHRINK, SLOPE = Q(8, 125), Q(17, 100), Q(51, 100)
SLACK = Q(1, 10_000)
FRACTION = 1 - Q(1, 2**16)
GRH_ERROR = Q(1, 32)
ENDPOINT_FLOOR = (1 + GRH_ERROR) / (Q(1, 2) - GRH_ERROR)
FLOOR_CUBE = (1 + ENDPOINT_FLOOR) / 6


def ceil(value):
    return -((-value.numerator) // value.denominator)


def upper_sqrt(value):
    scale = 2**64
    lower = isqrt(value.numerator * scale**2 // value.denominator)
    upper = Q(lower + 1, scale)
    assert Q(lower, scale) ** 2 <= value < upper**2
    return upper


def private_rows(k_min, k_max, b, multi):
    left, right = (Q(57, 250), Q(571, 1000)) if multi else (Q(81, 200), Q(557, 1000))
    w = [(left * (511 - i) + right * i) / 511 for i in range(512)]
    z = [3 * wi**2 / 2 for wi in w]  # z_h / kappa
    increments = [z[0]] + [hi - lo for lo, hi in zip(z, z[1:])]

    # Find the common zero-slack row by summation by parts of the mass budget.
    common = (1 + 6 * sum(dz * wi for dz, wi in zip(increments, w))) / (3 * z[-1])
    tails = [3 * (common - 2 * wi) for wi in w]
    masses = [lo - hi for lo, hi in zip(tails, tails[1:] + [0])]
    assert min(masses) > 0
    assert sum(zi * mass for zi, mass in zip(z, masses)) == 1

    counts = Counter()
    band_gaps = {}
    previous = 0
    for zi in z:
        lo, hi = k_min * zi, k_max * zi
        if multi:
            assert (lo <= Q(127, 1000)) == (hi <= Q(127, 1000))
            assert (lo <= Q(223, 1000)) == (hi <= Q(223, 1000))
            width = Q(13 if hi <= Q(127, 1000) else 23 if hi <= Q(223, 1000) else 43, 200)
        else:
            width = Q(19, 100)
        counts[width] += 1
        margins = (
            width - X, FRACTION * lo - max(previous, width, X),
            2 * width - hi, 1 - hi, 2 * width - X,
            (Q(1, 2) - GRH_ERROR) * (1 + width - hi) - (1 + GRH_ERROR) * X - Q(1, 4),
        )
        assert min(margins) > 0
        band_gaps[width] = tuple(map(min, zip(band_gaps.get(width, margins), margins)))
        previous = hi
    for width, size in sorted(counts.items()):
        print('width, count, minimum margins', width, size, *band_gaps[width])

    charges = [b + SLACK + tail / 3 + (2 + SLACK) * wi for tail, wi in zip(tails, w)]
    assert max(charges) == charges[-1]
    return charges[-1], b + SLACK + tails[0] / 3, counts


def verify(k_min, k_max, b_min, b_max, g, high, multi):
    p_min, p_max = k_min**2 * b_min, k_max**2 * b_max
    rloss = 1 / (3 * k_min * b_min)
    width_ratio = g + (1 + 2 * high) / p_min
    low_ratio = g + (1 + 2 * high) / p_max
    near = k_max * width_ratio / 3
    far = k_max * SLOPE / (3 * SHRINK)
    near_joint = near + rloss
    far_joint = far + (1 + SLOPE * X) * rloss
    geom = (2 * g - 1) * b_min
    private, draws, widths = private_rows(k_min, k_max, b_max, multi)
    assert list(widths.values()) == ([124, 151, 237] if multi else [512])
    assert high == max(widths)
    assert low_ratio > SLOPE / SHRINK
    largest_top_joint = k_max * high / (3 * X) + rloss
    smallest_near_joint = k_min * low_ratio / 3 + 1 / (3 * k_max * b_max)
    assert max(far_joint, largest_top_joint) < smallest_near_joint

    margins = {
        'absolute mean after quota slack': geom - near_joint - SLACK - k_max / 50,
        'internal rational variance': geom - (1 + SLOPE * X) * rloss,
        'internal smooth progression below -1/4': Q(1, 2) - GRH_ERROR - (1 + GRH_ERROR) * X - Q(1, 4),
        'internal q/M': 1 - X,
        'internal area excess slope': 2 * SLOPE - 1,
        'internal width vs base': g - 1,
        'internal width vs child excess slope': SLOPE - SHRINK,
        'largest internal width vs cap': high - SLOPE * X,
        'Gaussian conditioning': 2 * high - 3 * X,
        'G.57 height': Q(15, 4) - (1 + 2 * high) / k_min**3,
        'raw height': Q(1, 2) - high,
        'G.32 endpoint': 2 * high / k_max**3 + g * b_min / k_max,
        'G.38 excess slope': (Q(1, 2) - GRH_ERROR) * SLOPE,
        'point quota vs printed floor': Q(36, 25) * k_min - near - SLACK,
        'joint quota vs printed floor': Q(25, 12) * k_min - near_joint - SLACK,
    }
    if multi:
        margins['G.38 base'] = (Q(1, 2) - GRH_ERROR) * (1 + 2 * high + g * p_min - ENDPOINT_FLOOR) / k_max**3
    else:
        assert (1 + 2 * high + g * FLOOR_CUBE) == ENDPOINT_FLOOR
        assert (ENDPOINT_FLOOR + 1) / (3 * FLOOR_CUBE) == 2
    assert all(gap > 0 for gap in margins.values()), margins

    admission = b_max + SLACK
    with_quota = admission + SLACK
    test_internal = Q(201, 100) * upper_sqrt(2 * SHRINK * X / (3 * k_min))
    test_top = Q(201, 100) * upper_sqrt(2 * X / (3 * k_min))
    assert 3**100 < 2**159
    probe_length = 2 * k_max / 3
    rows = {
        'trial and setup': b_max,
        'shape draws': draws,
        'admitted trees': admission,
        'private screens': private,
        'near raw': with_quota + near_joint,
        'far raw': with_quota + far_joint,
        'near recognition': with_quota + near + test_internal,
        'far recognition': with_quota + far + test_internal,
        'H.6 probes': 4 * probe_length,
        'retained characters': b_max + (2 if multi else 3) * probe_length,
        'assembly': 2 * b_max,
        'binary dependence': Q(5, 2) * b_max,
        'products and integral root': Q(259, 100) * b_max,
    }
    for width in widths:
        a_top = k_max * width / (3 * X)
        rows[f'top {width} raw'] = with_quota + a_top + rloss
        rows[f'top {width} recognition'] = with_quota + a_top + test_top
    for name, value in (*margins.items(), *rows.items()):
        print(name, value)
    if multi:
        assert near_joint == Q(532909, 363300)
        assert margins['absolute mean after quota slack'] == Q(60733, 18165000)
        assert margins['G.38 base'] == Q(8961, 98000)
        assert rows['near raw'] == Q(5295226, 2270625)
        assert rows['retained characters'] == Q(1219, 600)
        assert private == Q(364796287830651971, 156372524010000000)
        winner = rows.pop('H.6 probes')
        assert private == max(rows.values()) < winner == Q(7, 3)
        assert winner - private == Q(72934859348029, 156372524010000000)
        assert Q(2479, 1000) - winner == Q(437, 3000)
        print('maximum and runner-up gap', winner, winner - private)
    else:
        assert max(v for key, v in rows.items() if key not in ('near raw', 'retained characters')) < 3 * k_min
    return near_joint


def terminal_rounding(k, b, g, high, joint):
    # Check the one-bit excess and both sides of the moving-depth boundary.
    # n = bit(N); the two bounds bracket log2(M) for every such N.
    n = 2**233 + 71
    mb = n.bit_length()
    lo, hi = 1, 2**80
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 * mb >= k**3 * n:
            hi = mid
        else:
            lo = mid
    d = hi | 1
    assert (d - 2)**3 * mb < k**3 * n <= d**3 * mb
    t = d * mb
    e_b = ceil(b * t / k)
    low_m = (n - 1) // d
    high_m = Q(n, d)
    split = isqrt(d) * e_b
    largest_excess = int(X * high_m) - e_b
    for excess in (1, 2, 5, 6, split, split + 1, largest_excess):
        e_y = e_b + int(SHRINK * excess)
        e_v = ceil(g * e_b + SLOPE * excess)
        assert e_b <= e_y < e_b + excess and e_v >= e_y + 6
        assert (e_y == e_b) == (excess < 6)
        assert 2 * e_v - e_b - excess - ceil((joint + SLACK) * t / k) > Q(t, 50)
        # Check leading majorants with finite overhead, not smooth counts.
        log_value_low = low_m + 2 * ceil(high * low_m) + d * e_v
        assert 15 * log_value_low > 33 * (high_m + 3 * e_v)
        assert log_value_low > high_m + 5 * e_v


def verify_round_four():
    k, b, g, high, x, r = map(Q, ('1.119', '.7905', '1.458', '.25792', '.09487', '.22'))
    eps = Q(1, 100000)
    first, last = Q('.23784'), Q('.55435')
    w_grid = [((511 - i) * first + i * last) / 511 for i in range(512)]
    z_grid = [3 * k * w**2 / 2 for w in w_grid]
    increments = [z_grid[0]] + [bb - aa for aa, bb in zip(z_grid, z_grid[1:])]
    u = (k + 6 * sum(dz * w for dz, w in zip(increments, w_grid))) / (3 * z_grid[-1])
    tail = [3 * (u - 2 * w) for w in w_grid]
    alpha = [(aa - bb) / k for aa, bb in zip(tail, tail[1:] + [0])]
    assert min(alpha) > 0 and sum(aa * zz for aa, zz in zip(alpha, z_grid)) == 1
    assert all(k * aa == 6 * (w_grid[i + 1] - w_grid[i]) for i, aa in enumerate(alpha[:-1]))

    counts = Counter()
    bands = []
    previous = 0
    width_grid = []
    for z in z_grid:
        width = next(v for endpoint, v in (
            (Q('.189'), Q('.09491')), (Q('.335'), Q('.17')), (1, high)
        ) if z <= endpoint)
        width_grid.append(width)
        counts[width] += 1
        bands.append((
            width - x, FRACTION * z - max(previous, x, width),
            2 * width - z, 1 - z, 2 * width - x,
            Q(15, 32) * (1 + width - z) - Q(33, 32) * x - Q(1, 4),
        ))
        previous = z
    top_gaps = tuple(map(min, zip(*bands)))
    assert tuple(counts.values()) == (158, 180, 174)
    assert min(top_gaps) > 0
    assert top_gaps[:3] == (Q(1, 25000), Q(154474907071, 4096000000000000),
                            Q(24292867, 800000000000))
    assert top_gaps[4:] == (Q(1899, 20000), Q(151278601, 5120000000000))
    print('r04 top counts and gaps', counts, *(str(gap) for gap in top_gaps))

    rational = 1 / (3 * k * b)
    near = k * g / 3 + (1 + 2 * high) * rational
    far = k * SLOPE / (3 * r)
    top = k * high / (3 * x)
    assert near > max(far, top)
    near_joint = near + rational
    far_joint = far + rational * (1 + SLOPE * x)
    top_joint = top + rational
    assert near_joint > max(far_joint, top_joint)
    assert (near_joint, far_joint, top_joint) == (
        Q(3959016908389, 2653708500000), Q(147091876391, 116763174000),
        Q(8754194928184, 6293933134875),
    )

    value = (1 + 2 * high) / k**3 + g * b / k
    period = 1 / k**3
    margins = {
        'absolute mean, including quota and threshold': (2 * g - 1) * b - near_joint - eps - k / 50,
        'internal rational variance': (2 * g - 1) * b - rational * (1 + SLOPE * x),
        'internal G.12 past 1/4': (15 - 33 * x - 8) / 32,
        'internal q/M': 1 - x,
        'internal own area excess': 2 * SLOPE - 1,
        'internal width over base': g - 1,
        'internal width over child excess': SLOPE - r,
        'global width cap': high - SLOPE * x,
        'Gaussian conditioning': 2 * high - 3 * x,
        'G.57 height': Q(15, 4) - (1 + 2 * high) / k**3,
        'raw height': Q(1, 2) - high,
        'G.38 base': (15 * value - 33 * period) / 32,
        'G.38 excess': 15 * SLOPE / 32,
        'G.32 base': value - period,
        'G.32 excess': SLOPE,
        'printed point quota': Q(36, 25) * k - near - eps,
        'printed joint quota': Q(25, 12) * k - near_joint - eps,
    }
    assert min(margins.values()) > 0
    for name, expected in (
        ('absolute mean, including quota and threshold', Q(868144979, 2653708500000)),
        ('internal rational variance', Q(2970917886683, 2653708500000)),
        ('Gaussian conditioning', Q(23123, 100000)),
        ('G.57 height', Q(4984720795, 1868224212)),
        ('raw height', Q(1513, 6250)),
        ('G.38 base', Q(759016908389, 2989158739200)),
        ('G.32 base', Q(1959016908389, 1401168159000)),
    ):
        assert margins[name] == expected
    for name, margin in margins.items():
        print('r04 margin', name, margin)

    arity = 2**17
    assert (2 * arity - 1)**17 < arity**18
    probe_power = 2 + Q(18, 17)
    probe_bits = 2 * k / 3
    assert 3**100 < 2**159
    private = [b + eps + t / 3 + (2 + eps) * w for t, w in zip(tail, w_grid)]
    assert max(private) == private[-1]
    incurred = b + 2 * eps
    rows = {
        'trial and setup': b,
        'shape draws': b + eps + tail[0] / 3,
        'tree admission': b + eps,
        'private': max(private),
        'near raw': incurred + near_joint,
        'far raw': incurred + far_joint,
        'new construction': probe_power * probe_bits,
        'retained signs': b + 2 * probe_bits,
        'assembly': 2 * b,
        'dependence': Q(5, 2) * b,
        'products and root upper bound': Q(259, 100) * b,
    }
    for label, point, child in (
        ('near', near, r * x), ('far', far, r * x),
        *((f'top {width}', k * width / (3 * x), x) for width in counts),
    ):
        rows[f'{label} recognition upper bound'] = incurred + point + Q(201, 100) * upper_sqrt(2 * child / (3 * k))
        if child == x:
            rows[f'{label} raw'] = incurred + point + rational
    for name, coefficient in rows.items():
        print('r04 cost', name, coefficient)
    ranked = sorted(rows, key=rows.get, reverse=True)
    assert ranked[:2] == ['retained signs', 'private']
    assert rows['retained signs'] == Q(913, 400) and Q(7, 3) - rows['retained signs'] == Q(61, 1200)
    assert rows['private'] == Q(1318708235595798586695367, 577753254339282000000000)
    assert rows['retained signs'] - rows['private'] == Q(13567433612578304633, 577753254339282000000000)
    assert rows['near raw'] == Q(6056826551809, 2653708500000)
    assert rows['new construction'] == Q(4849, 2125)

    for size in (192, 257, 380):
        n = 2**size + 37
        d = verify_schedule(n, k, b, g, high, x, r, near_joint, eps)
        verify_top_rounding(n, d, x, z_grid, width_grid)


def verify_schedule(n, k, b, g, high, x, r, joint, eps):
    mb = n.bit_length()
    lo, hi = 1, 2**(mb // 3 + 2)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 * mb < k**3 * n:
            lo = mid
        else:
            hi = mid
    d = hi | 1
    assert (d - 2)**3 * mb < k**3 * n <= d**3 * mb
    t = d * mb
    base = ceil(b * t / k)
    m_lo, m_hi = (n - 1) // d, Q(n, d)
    split = isqrt(d) * base

    def check(e):
        width = ceil(g * base + SLOPE * e)
        child = base + int(r * e)
        assert base <= child < base + e and (child == base) == (e < 5)
        assert child + 6 <= width <= ceil(high * m_lo)
        assert 2 * width - base - e - ceil((joint + eps) * t / k) > Q(t, 50)
        endpoint = m_lo + 2 * ceil(high * m_lo) + d * width
        assert 15 * endpoint > 33 * (m_hi + 3 * width)
        assert endpoint > m_hi + 5 * width
        return child - base

    for e in (1, 2, 3, 4, 5, split, split + 1):
        check(e)
    e = int(x * n / d) - base
    depth = 0
    while e:
        e = check(e)
        depth += 1
    assert depth == {193: 59, 258: 78, 381: 116}[mb]
    print('r04 finite schedule', mb - 1, depth)
    return d


def verify_top_rounding(n, d, x, z_grid, width_grid):
    m_lo, m_hi = (n - 1) // d, Q(n, d)
    child = int(x * n / d)
    previous = 0
    for z, v in zip(z_grid, width_grid):
        parent = int(z * n / d)
        lower = ceil(FRACTION * parent)
        v_lo, v_hi = ceil(v * m_lo), ceil(v * m_hi)
        assert lower > max(previous, v_hi, child)
        assert lower < parent < 2 * v_lo and parent + 1 < m_lo
        assert v_lo >= child + 6
        cofactor = m_lo + v_lo - parent - 3
        assert 15 * cofactor - 33 * child > 8 * m_hi
        previous = parent


def verify_probe_boundaries():
    reductions = corrections = checked_inverses = 0
    moduli = list(range(3, 256, 2))
    for bits in (32, 129, 257):
        moduli.extend(((1 << (bits - 1)) + 1, (1 << bits) - 1))
    for p in moduli:
        dx = 1 << (2 * p.bit_length())
        h = dx // p
        samples = {0, 1, p - 1, p, p + 1, dx - 1, (p - 1)**2}
        for quotient in (2, p - 2, (dx - 2) // p):
            samples.update(quotient * p + offset for offset in (-1, 0, 1))
        for z in samples:
            assert 0 <= z < dx
            q = z * h // dx
            exact_q, exact_r = divmod(z, p)
            assert exact_q - q in (0, 1)
            remainder = z - q * p
            if remainder >= p:
                remainder -= p
                corrections += 1
            assert remainder == exact_r
            reductions += 1
        for a in range(min(p, 16)):
            candidate_inverse = pow(a, p - 2, p)
            if a * candidate_inverse % p == 1:
                assert gcd(a, p) == 1
                assert candidate_inverse == pow(a, -1, p)
                checked_inverses += 1
    assert corrections > 0 and checked_inverses > 0
    print('r04 reduction boundary cases, corrections, accepted inverses',
          reductions, corrections, checked_inverses)


def upper_root(value, degree, bits):
    scale = 1 << bits
    numerator = value.numerator * scale**degree
    divisor = value.denominator
    lo, hi = 0, 1
    while hi**degree * divisor <= numerator:
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**degree * divisor <= numerator:
            lo = mid
        else:
            hi = mid
    assert lo**degree * divisor <= numerator < hi**degree * divisor
    return Q(hi, scale)


def floor_check(c, old_probes, bits, tangent=False):
    tau = Q(201, 100)

    def excludes(bl, bh, kl, kh):
        upper_u = c - bl
        kh = min(kh, 3 * upper_u / 4, 3 * c / 8 if old_probes else kh)
        if kl > kh or 3 * upper_u**3 < 8:
            return True
        maximizer = min(max(c / 2, bl), bh)

        def f(k):
            return c * k + k**2 / 50 + 4 / k

        def derivative(k):
            return c + k / 25 - 4 / k**2

        if derivative(kl) >= 0:
            lower_f = f(kl)
        elif derivative(kh) <= 0:
            lower_f = f(kh)
        elif tangent:
            center = (kl + kh) / 2
            lower_f = f(center) + min(derivative(center) * (kl - center),
                                      derivative(center) * (kh - center))
        else:
            lower_f = f(kl) - 4 / kl + 4 / kh
        upper_t2 = 2 * maximizer * (c - maximizer) - lower_f / 3
        if upper_t2 <= 0:
            return True
        upper_t = min(upper_u / 2, upper_root(upper_t2, 2, bits))
        peak = 2 * upper_u / (3 * tau)
        for i in range(25):
            integral = upper_t**2 * (Q(9, 2) * upper_u - 6 * upper_t)
            if integral < 1:
                return True
            if i == 24:
                break
            upper_y = min(peak, upper_root((integral - 1) / 3, 3, bits))
            upper_from_top = upper_root(6 * upper_y**2 * (upper_u - tau * upper_y) / kl, 2, bits)
            if upper_from_top >= upper_t:
                return False
            upper_t = upper_from_top
        return False

    assert Q(8, 3) / c**2 > Q(1, 4) and 3 * c / 4 < 2
    pending = deque([(Q(0), c, Q(1, 4), Q(2), 0)])
    depths = Counter()
    while pending:
        bl, bh, kl, kh, depth = pending.popleft()
        if excludes(bl, bh, kl, kh):
            depths[depth] += 1
            continue
        assert depth < 48, (c, bl, bh, kl, kh)
        if bh - bl >= kh - kl:
            mid = (bl + bh) / 2
            pending.extend(((bl, mid, kl, kh, depth + 1), (mid, bh, kl, kh, depth + 1)))
        else:
            mid = (kl + kh) / 2
            pending.extend(((bl, bh, kl, mid, depth + 1), (bl, bh, mid, kh, depth + 1)))
    counts = sum(depths.values()), max(depths)
    print('r04 closed floor tree', c, old_probes, bits, tangent, *counts)
    return counts


def run_floor_checks():
    broad, p = Q(571, 250), Q(13867, 10000)
    assert broad / 2 < p and 3 * p**3 < 8
    assert broad * p * (broad - p) < Q(128, 45)
    assert Q(913, 400) < broad and Q(913, 400) - Q(4563, 2000) == Q(1, 1000)
    for c, old, expected in ((Q(4659, 2000), True, (230, 25)),
                             (Q(4563, 2000), False, (759, 27))):
        assert floor_check(c, old, 30) == expected
        floor_check(c, old, 41, tangent=True)



LANE_RATIO = Q(31, 50)
LANE_SHRINK = Q(6, 25)
BUDGET_R05 = Q(225318319, 100000000)


def phi(t):
    return Q(2, 9) / t**2 + 4 * t / 3


def scaled_private_mass(t, bands):
    step = t / bands
    square_sum = (bands - 1) * bands * (2 * bands - 1) // 6
    return (1 - 9 * step**3 * square_sum) / (Q(3, 2) * t**2)


def screen_increment(t, bands, slack):
    last = scaled_private_mass(t, bands)
    return slack + last / 3 + (2 + slack) * t


def lane_cost_box(k, b, g, h, slack, *, ratio=LANE_RATIO,
                  shrink=LANE_SHRINK, top_price=Q(201, 100), sparse=False):
    """Bound all public charges on an exact parameter box."""
    kl, ku = k
    bl, bu = b
    gl, gu = g
    hl, hu = h
    x = ratio * hu
    rat = 1 / (3 * kl * bl)
    rat_lower = 1 / (3 * ku * bu)
    point = ku * gu / 3 + (1 + 2 * hu) * rat
    point_lower = kl * gl / 3 + (1 + 2 * hl) * rat_lower
    joint = point + rat
    far = ku * SLOPE / (3 * shrink)
    top = ku / (3 * ratio)
    far_joint = far + rat * (1 + SLOPE * x)
    top_joint = top + rat
    value = (1 + 2 * hl) / ku**3 + gl * bl / ku
    # Correlate the height and period through the same k for G.38.
    power_saving = (15 * (1 + 2 * hl + gl * bl * kl**2) - 33) / (32 * ku**3)
    margins = {
        'G.12 past 1/4': (15 - 33 * x) / 32 - Q(1, 4),
        'G.17 past 1/10': (15 * (1 - hu) - 33 * x) / 32 - Q(1, 10),
        'coefficient conditioning': 2 * hl - 3 * x,
        'height': Q(15, 4) - (1 + 2 * hu) / kl**3,
        'raw value': Q(1, 2) - hu,
        'internal width cap': hl - SLOPE * x,
        'internal q/M': 1 - x,
        'width over base': gl - 1,
        'width over child excess': SLOPE - shrink,
        'own area excess': 2 * SLOPE - 1,
        'G.38 base': power_saving,
        'G.38 excess': 15 * SLOPE / 32,
        'G.32 base': value - 1 / ku**3,
        'G.32 excess': SLOPE,
        'rational variance': (2 * gl - 1) * bl - rat * (1 + SLOPE * x),
        'point floor': Q(36, 25) * kl - point - slack,
        'joint floor': Q(25, 12) * kl - joint - slack,
        'far/top point ordering': point_lower - max(far, top),
        'far/top joint ordering': point_lower + rat_lower - max(far_joint, top_joint),
        'terminal reversibility': 2 * bl - ku / 3,
    }
    assert min(margins.values()) > 0
    quota = bu + 2 * slack
    price = Q(201, 100)
    assert 3**100 < 2**159
    rows = {
        'near raw': quota + joint,
        'far raw': quota + far_joint,
        'top raw': quota + top_joint,
        'near recognition': quota + point,
        'far recognition': quota + far + price * upper_sqrt(2 * shrink * x / (3 * kl)),
        'top recognition': quota + top + top_price * upper_sqrt(2 * x / (3 * kl)),
        'trial division and setup': bu,
        'assembly': 2 * bu,
        'dependence': (2 if sparse else Q(5, 2)) * bu,
        'product and verified root upper bound': (Q(35, 17) if sparse else Q(259, 100)) * bu,
    }
    return rows, margins, joint


def verify_lane_witness(k, b, t, g, bands, slack, short):
    dz = Q(3, 2) * k * (t / bands)**2
    width_ratio = Q(1, 2) + Q(1, 100 * bands)
    f = 1 - Q(1, 2 * bands)
    h = width_ratio * dz * bands**2
    # f*i**2-(i-1)**2 is increasing on [1,bands].
    top_margins = {
        'sibling separation': f * dz,
        'band length': (1 - f) * dz,
        'parent over denominator': (f - width_ratio) * dz,
        'parent over child': (f - LANE_RATIO * width_ratio) * dz,
        'width over child': (1 - LANE_RATIO) * width_ratio * dz,
        'own area': (2 * width_ratio - 1) * dz,
        'incoming area': (2 - LANE_RATIO) * width_ratio * dz,
        'parent below M': 1 - dz * bands**2,
    }
    assert min(top_margins.values()) > 0
    rows, margins, joint = lane_cost_box((k, k), (b, b), (g, g), (h, h), slack)
    mean_margin = (2 * g - 1) * b - joint - slack - k / 50
    assert mean_margin > (Q(6, 10**9) if short else Q(9, 10**5))
    last = scaled_private_mass(t, bands)
    assert last > 0
    assert screen_increment(t, bands, slack) == phi(t) + t / bands - t / (3 * bands**2) + slack * (1 + t)
    # Each adjacent screen increases by slack*t/bands. The first
    # screen exceeds even the full draw quota by (2+slack)*t/bands.
    rows.update({
        'admissions': b + slack,
        'shape attempts': b + slack + (last + 6 * t * (bands - 1) / bands) / 3,
        'last private screen': b + screen_increment(t, bands, slack),
        'probe construction': 0 if short else (2 + Q(18, 17)) * (2 * k / 3),
        'retained signs': b if short else b + 4 * k / 3,
    })
    expected = BUDGET_R05 if short else Q(61763103447793637, 27213465600000000)
    winner = 'last private screen' if short else 'near raw'
    assert rows[winner] == expected
    runner_up = max(value for name, value in rows.items() if name != winner)
    assert expected > runner_up
    for name, margin in (margins | {'absolute mean': mean_margin}).items():
        print('r05', 'short' if short else 'long', 'margin', name, margin)
    for name, value in rows.items():
        print('r05', 'short' if short else 'long', 'row', name, value)
    print('r05 winner', winner, expected, 'gap above next charged row', expected - runner_up)
    print('r05 least top power', min(top_margins.values()))
    return joint


def verify_lane_rounding(k, b, t0, g, bands, slack, joint, bits):
    n = 2**bits + 37
    mb = n.bit_length()
    # Integer cube root followed by a test for the least qualifying odd degree.
    target = ceil(k**3 * n / mb)
    low, high = 0, 1 << ((target.bit_length() + 2) // 3 + 1)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**3 < target:
            low = mid
        else:
            high = mid
    d = high | 1
    assert (d - 2)**3 < target <= d**3
    t = d * mb
    base = ceil(b * t / k)
    split = isqrt(d) * base
    m_lo, m_hi = (n - 1) // d, Q(n, d)
    dz = Q(3, 2) * k * (t0 / bands)**2
    v = (Q(1, 2) + Q(1, 100 * bands)) * dz
    x = LANE_RATIO * v
    full_width = ceil(v * bands**2 * m_lo)
    f = 1 - Q(1, 2 * bands)
    assert min((f * dz) * m_hi, (1-f) * dz * m_hi,
               (f * dz - x) * m_hi, f * dz * m_hi - v * m_hi) > 2
    assert 2 * v * m_lo - dz * m_hi > 1
    assert v * m_lo - x * m_hi > 6
    overhead = 24 * mb + d + 32
    full_upper = ceil(v * bands**2 * m_hi)
    assert m_hi + 2 * full_upper + overhead <= 15 * d * t // 4
    assert 2 * (15 * d * t // 4 + d * full_upper) <= n - 1

    def advance(excess):
        width_bits = ceil(g * base + SLOPE * excess)
        new_excess = int(LANE_SHRINK * excess)
        assert 0 <= new_excess < excess
        assert base + new_excess + 6 <= width_bits <= full_width
        assert 2 * width_bits - base - excess - ceil((joint + slack) * t / k) > Q(t, 50)
        log_value = m_lo + 2 * full_width + d * width_bits
        assert 15 * log_value > 33 * (m_hi + 3 * width_bits)
        assert log_value > m_hi + 5 * width_bits
        return new_excess

    for excess in (1, 2, 3, 4, 5, split, split + 1):
        assert (advance(excess) == 0) == (excess <= 4)
    total = 0
    for index in (1, 2, bands // 8, bands // 2, bands - 1, bands):
        parent = int(dz * index**2 * m_hi)
        parent_lower = ceil(f * parent)
        child = int(x * index**2 * m_hi)
        vlo, vhi = (ceil(v * index**2 * endpoint) for endpoint in (m_lo, m_hi))
        assert max(int(dz * (index-1)**2 * m_hi), vhi, child) < parent_lower < parent
        assert parent < min(2 * vlo, m_lo) and vlo - child >= 6
        assert 15 * (m_lo + vlo - parent - 3) - 33 * child > Q(16, 5) * m_hi
        excess = child - base
        assert excess > split
        while excess:
            total += 1
            excess = advance(excess)
    print('r05 finite replay', bits, total)
    return total


def verify_lane_infimum():
    low, high = BUDGET_R05 - Q(1, 10**8), BUDGET_R05
    tl, tu = Q(58005, 10**5), Q(58007, 10**5)
    kl, ku = Q(131707, 10**5), Q(131710, 10**5)
    ta, ka = Q(58005841, 10**8), Q(131708231, 10**8)

    def dm(c, t):
        return 2 * (Q(4, 3) - Q(4, 9) / t**3) * (c - 2 * phi(t)) - 2 * t

    def df(c, k):
        return c + k / 25 - 4 / k**2

    def difference(c):
        u = phi(ta)
        return 2 * u * (c - u) - ta**2 - (c * ka + ka**2 / 50 + 4 / ka) / 3

    assert (high / 2)**3 < Q(8, 3)
    for endpoint in (low, high):
        assert dm(endpoint, tl) > 0 > dm(endpoint, tu)
        assert df(endpoint, kl) < 0 < df(endpoint, ku)
    low_upper = difference(low) + dm(low, ta)**2 / 4 + Q(25, 6) * df(low, ka)**2
    high_lower = difference(high)
    assert low_upper < 0 < high_lower
    assert tu**3 < Q(1, 3) and 2 * phi(tu) > ku / 3
    ul, uu = phi(tu), phi(tl)
    bl, bu = low - uu, high - ul
    hl, hu = 3 * kl * tl**2 / 4, 3 * ku * tu**2 / 4
    gl = 3 * (ul - (2 + 2 * hu) / (3 * kl * bl)) / ku
    gu = 3 * (uu - (2 + 2 * hl) / (3 * ku * bu)) / kl
    assert 0 < bl <= bu and 0 < gl <= gu
    rows, _, _ = lane_cost_box((kl, ku), (bl, bu), (gl, gu), (hl, hu), Q(0))
    assert max(value for name, value in rows.items() if name != 'near raw') < low
    print('r05 infimum signs', low_upper, high_lower)
    print('r05 infimum bracket', low, high)


def verify_round_five():
    t = Q('.580058414489')
    bands = 2**28
    slack = Q(1, 10**13)
    b = BUDGET_R05 - screen_increment(t, bands, slack)
    witnesses = [
        (Q('1.317082313337'), b, t, Q('1.3911149621'), bands, slack, True),
        (Q('1.095'), Q('.809'), Q('.556'), Q('1.4163'), 2**16, Q(1, 10**8), False),
    ]
    for k, base, t, g, bands, slack, short in witnesses:
        joint = verify_lane_witness(k, base, t, g, bands, slack, short)
        for bits in ((640, 761) if short else (384, 503)):
            verify_lane_rounding(k, base, t, g, bands, slack, joint, bits)
    assert Q(913, 400) - BUDGET_R05 == Q(2931681, 10**8)
    assert Q(61763103447793637, 27213465600000000) < Q(4563, 2000)
    # log(2)>1/2 suffices at the lower endpoint for all T>=1.
    assert Q(127, 2) > 20
    verify_lane_infimum()


R06_BUDGET = Q(22483550201, 10**10)
R06_RATIO = Q(3, 5)


def r06_private_grid(k, t, bands):
    step = t / bands
    previous_mass = 3 * step**3 * (bands - 1) * bands * (2 * bands - 1) / 2
    last = (1 - previous_mass) / (3 * t**2 / 2)
    assert 0 < previous_mass < 1 and last > 0
    total = last + 6 * step * (bands - 1)
    common_screen = total / 3 + 2 * step
    assert common_screen == last / 3 + 2 * t
    assert common_screen == phi(t) + step * (1 - Q(1, 3 * bands))
    z = 3 * k * step**2 / 2
    v = (Q(1, 2) + Q(1, 100 * bands)) * z
    return z, v, last, total, common_screen


def r06_degree(n, k):
    # Find the least qualifying odd degree directly on the odd integers.
    threshold = ceil(k**3 * n / n.bit_length())
    lo, hi = 0, 1 << ((threshold.bit_length() + 2) // 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (2 * mid + 1)**3 < threshold:
            lo = mid
        else:
            hi = mid
    d = 2 * hi + 1
    assert (d - 2)**3 < threshold <= d**3
    return d


def r06_tuples(n, d, k, t, bands, indices):
    z, _, last, _, _ = r06_private_grid(k, t, bands)
    fitted = 0
    for index in indices:
        parent = z * index**2
        mass = parent * (last if index == bands else 6 * t / bands) / k
        assert 0 < mass <= 1
        e = int(parent * n / d)
        lower = ceil((1 - Q(1, 2 * bands)) * e)
        length = int(mass * ((n - 1) // 2 - 2))
        count = ceil(Q(length, e))
        ell = count.bit_length()
        slots = count + ceil(Q(count, ell))
        offset = slots * e - length
        span = int(Q(2 * offset, slots)) + 2
        assert offset <= slots * span // 2 <= offset + slots
        assert 2 * ell * (span + 1) >= e
        fitted += span + 1 <= e - lower
    return fitted


def r06_replay(k, b, t, g, bands, slack, rate, bits, joint, *,
               shrink=LANE_SHRINK, all_top_boxes=False, check_old_tuples=True):
    n = 2**bits + 37
    d = r06_degree(n, k)
    scale = d * n.bit_length()
    base = ceil(b * scale / k)
    z, v, _, _, _ = r06_private_grid(k, t, bands)
    x = R06_RATIO * v
    f = 1 - Q(1, 2 * bands)
    ml, mu = (n - 1) // d, Q(n, d)
    largest_lo, largest_hi = (ceil(v * bands**2 * endpoint) for endpoint in (ml, mu))
    overhead = 24 * n.bit_length() + d + 32
    assert mu + 2 * largest_hi + overhead <= 15 * d * scale // 4
    assert 2 * (15 * d * scale // 4 + d * largest_hi) <= n - 1
    assert 2 * largest_lo - 3 * x * bands**2 * mu > 0
    # The first band gives the uniform lower bounds. The last band
    # gives the smallest progression saving and the largest top width.
    assert min(f * z, (1-f) * z, f*z-v, f*z-x) * mu > 2
    assert 2*v*ml-z*mu > 1 and v*ml-x*mu > 6
    assert x*mu > base + 1 and z*bands**2*mu < ml - 1
    assert 15 * (ml + (v*ml-z*mu)*bands**2 - 3) - 33*x*mu*bands**2 > Q(16, 5)*mu
    samples = (1, 2, bands // 8, bands // 2, bands - 1, bands)
    for index in range(1, bands+1) if bands == 1024 or all_top_boxes else samples:
        sq = index**2
        parent = int(z * sq * mu)
        child = int(x * sq * mu)
        band_lo = ceil(f * parent)
        vlo, vhi = (ceil(v * sq * endpoint) for endpoint in (ml, mu))
        assert max(int(z * (index-1)**2 * mu), vhi, child) < band_lo < parent
        assert parent < min(2 * vlo, ml) and base < child <= vlo - 6
    split = isqrt(d) * base
    rat = 1 / (3 * k * b)

    def advance(excess, local_x):
        width = ceil(g * base + SLOPE * excess)
        child = base + int(shrink * excess)
        assert base <= child < base + excess and child + 6 <= width <= largest_lo
        assert 2 * width - base - excess - ceil((joint + slack) * scale / k) > rate * scale
        low_value = ml + 2 * largest_lo + d * width
        assert 15 * low_value > 33 * (mu + 3 * width) and low_value > mu + 5 * width
        algebraic = k * (mu + 2 * largest_hi + d * width + overhead) / (3 * d * child)
        rational = rat * (1 + width / Q(ml))
        cap = joint if excess <= split else k * SLOPE / (3 * shrink) + rat * (1 + SLOPE * local_x)
        assert algebraic + rational < cap + slack
        return child - base

    total, depth = 0, 0
    for index in samples:
        local_x = x * index**2
        for excess in (1, 2, 3, 4, 5, split, split+1):
            assert (advance(excess, local_x) == 0) == (shrink * excess < 1)
        excess = int(local_x * mu) - base
        near = far = 0
        while excess:
            near += excess <= split
            far += excess > split
            excess = advance(excess, local_x)
        assert near and far
        total += near + far
        depth = max(depth, near + far)
    # The recurrence is monotone in the initial cutoff. The maximum
    # depth is on the last band, which is among the samples.
    a = (depth + 11)**3
    assert rate * scale > 6 * a * n.bit_length()
    assert 2 * largest_lo - 3 * x * bands**2 * mu > 20 * a**2 * scale
    if check_old_tuples:
        assert r06_tuples(n, d, k, t, bands, (1,)) == 0
    print('endpoint replay', bits, total, 'maximum internal depth', depth)
    return total


def r06_infimum():
    lo, hi = Q('2.2483550200'), R06_BUDGET
    tl, tu = Q('.58050'), Q('.58053')
    kl, ku = Q('1.33381'), Q('1.33384')
    anchor = Q('.580511862170')
    assert (hi / 2)**3 < Q(8, 3) and tu**3 < Q(1, 3)
    assert hi * kl**2 < 4 < lo * ku**2

    def derivative(c, t):
        return 2 * (Q(4, 3) - Q(4, 9) / t**3) * (c - 2 * phi(t)) - 2 * t

    for c in (lo, hi):
        assert derivative(c, tl) > 0 > derivative(c, tu)
    u = phi(anchor)
    lower_at_hi = 2 * u * (hi - u) - anchor**2
    upper_at_lo = 2 * u * (lo - u) - anchor**2 + derivative(lo, anchor)**2 / 4
    assert min(upper_at_lo, lower_at_hi) > 0
    # Compare to 4 sqrt(c)/3 by squaring positive quantities.
    low_sign = 9 * upper_at_lo**2 - 16 * lo
    high_sign = 9 * lower_at_hi**2 - 16 * hi
    assert low_sign < 0 < high_sign
    print('r06 isolating signs after squaring', low_sign, high_sign)
    ul, uu = phi(tu), phi(tl)
    assert 2 * ul > ku / 3
    bl, bu = lo - uu, hi - ul
    hl, hu = 3 * kl * tl**2 / 4, 3 * ku * tu**2 / 4
    gl = 3 * (ul - (2+2*hu)/(3*kl*bl)) / ku
    gu = 3 * (uu - (2+2*hl)/(3*ku*bu)) / kl
    assert 0 < bl <= bu and 1 < gl <= gu and 2 * hu < 1
    rows, margins, _ = lane_cost_box((kl, ku), (bl, bu), (gl, gu), (hl, hu), Q(0), ratio=R06_RATIO)
    assert min(margins.values()) > 0
    assert max(value for name, value in rows.items() if name != 'near raw') < lo
    assert bu < lo
    print('r06 isolating interval', lo, hi)


def verify_round_six():
    big_k, big_t, big_g = map(Q, ('1.333821002214', '.580511862170', '1.37950382481'))
    big_m, big_slack = 2**35, Q(1, 10**14)
    _, _, _, _, private = r06_private_grid(big_k, big_t, big_m)
    big_b = R06_BUDGET - private - big_slack * (1 + big_t)
    cases = (
        (big_k, big_b, big_t, big_g, big_m, big_slack, Q(1, 10**11), (649, 777), (1195, 1441)),
        (Q('1.334'), Q('.815'), Q('.581'), Q('1.380'), 1024, Q(1, 10**7), Q(1, 10**4), (352, 447), (663, 847)),
    )
    for k, b, t, g, bands, slack, rate, sizes, depths in cases:
        z, v, last, total, common = r06_private_grid(k, t, bands)
        h = v * bands**2
        x = R06_RATIO * v
        f = 1 - Q(1, 2 * bands)
        top = (f*z, (1-f)*z, f*z-v, f*z-x, v-x, 2*v-z, 2*v-x, 1-z*bands**2)
        assert min(top) > 0
        rows, margins, joint = lane_cost_box((k, k), (b, b), (g, g), (h, h), slack, ratio=R06_RATIO)
        mean = (2*g-1)*b - joint - slack
        assert k * rate < mean < k / 50
        assert mean - k * rate > (Q(3, 10**11) if bands == big_m else Q(3, 10**4))
        shape = b + slack + total / 3
        first_screen = b + slack + common + slack * t / bands
        final_screen = b + slack + common + slack * t
        assert first_screen - shape == (2 + slack) * t / bands
        assert final_screen - first_screen == (bands - 1) * slack * t / bands
        rows.update({'admissions': b+slack, 'shape attempts': shape, 'last private screen': final_screen,
                     'probe construction': Q(0), 'retained signs': b})
        winner = 'last private screen' if bands == big_m else 'near raw'
        expected = R06_BUDGET if bands == big_m else Q(1877803133208461, 834977280000000)
        if bands == big_m:
            assert expected - rows['near raw'] > Q(3, 10**11)
        assert rows.pop(winner) == expected > max(rows.values())
        print('r06 grid', bands, 'max', winner, expected)
        print('r06 mean power', mean, 'above rate', mean - k*rate, 'least top power', min(top))
        for name, value in margins.items():
            print('r06 margin', name, value)
        for name, value in rows.items():
            print('r06 row', name, value)
        for size, depth in zip(sizes, depths):
            assert r06_replay(k, b, t, g, bands, slack, rate, size, joint) == depth
        if bands == 1024:
            n = 2**32768 + 37
            assert r06_tuples(n, r06_degree(n, k), k, t, bands, range(1, bands+1)) == bands
        else:
            # Bounds at n=2**s without materializing the bit length.
            s = 2**45
            assert 1 < k < 2 and s % 4 == 0 and s//4 > (s+1).bit_length()
            assert z > Q(1, 2**80) and min(last, 6*t/bands)/k > Q(1, 2**40)
            assert s - 120 > 6 and s//4 - 43 > 24*bands
            assert s//2 - 81 > (12*bands).bit_length()
    assert Q(1877803133208461, 834977280000000) < Q(2249, 1000)
    assert BUDGET_R05 - R06_BUDGET == Q(48281699, 10**10)
    r06_infimum()


def r07_recurrence(count):
    """Enclose each optimal score by scaled integers, with outward rounding."""
    scale = 10**20
    lo = hi = scale
    intervals = [(Q(lo, scale), Q(hi, scale))]
    for _ in range(1, count):
        numerator = 4 * scale**3
        lo = scale - ceil(Q(numerator, 27 * lo**2))
        hi = scale - numerator // (27 * hi**2)
        assert 2 * scale < 3 * lo <= 3 * hi <= 3 * scale
        intervals.append((Q(lo, scale), Q(hi, scale)))
    return intervals


def r07_envelope(c, t, score):
    u = Q(2, 9) / t**2 + 2 * score * t
    slope = 2 * score - Q(4, 9) / t**3
    return 2 * u * (c - u) - t**2, 2 * slope * (c - 2 * u) - 2 * t


def r07_signs():
    def jacobi_reference(value, modulus):
        symbol = 1
        for prime in range(3, modulus + 1, 2):
            while modulus % prime == 0:
                residue = pow(value, (prime - 1) // 2, prime)
                symbol *= -1 if residue == prime - 1 else residue
                modulus //= prime
        assert modulus == 1
        return symbol

    def binary_symbol(a, p):
        sign = 1
        while a:
            while a % 2 == 0:
                a //= 2
                if p % 8 in (3, 5):
                    sign = -sign
            if a < p:
                if a % 4 == p % 4 == 3:
                    sign = -sign
                a, p = p, a
            a -= p
        return sign if p == 1 else 0

    count = corrections = 0
    for p in range(3, 160, 2):
        s = p.bit_length()
        base = 1 << s
        reciprocal = (base * base) // p
        assert reciprocal * p <= base**2 < (reciprocal + 1) * p

        def reduce(z):
            nonlocal corrections
            assert 0 <= z < base**2
            estimate = (z * reciprocal) // base**2
            quotient, residue = divmod(z, p)
            assert quotient - estimate in (0, 1)
            provisional = z - estimate * p
            corrections += provisional >= p
            result = provisional - (p if provisional >= p else 0)
            assert result == residue
            return result

        def read_coordinate(a):
            bits = format(abs(a), 'b')
            padding = (-len(bits)) % s
            bits = '0' * padding + bits
            r = 0
            for block in range(0, len(bits), s):
                r = reduce(r * base + int(bits[block:block+s], 2))
            return p - r if a < 0 and r else r

        values = (0, -p, -1, base**2 - 1, -(base**11 + 3),
                  base**23 - base**9 + 1, p * (base**17 + 1))
        residues = {a: read_coordinate(a) for a in values}
        for a, ar in residues.items():
            for b, br in residues.items():
                for root in (0, 1, p // 2, p - 1):
                    signed = ar - reduce(br * root)
                    normalized = signed + (p if signed < 0 else 0)
                    assert normalized == (a - b * root) % p
                    assert binary_symbol(normalized, p) == jacobi_reference(a - b * root, p)
                    count += 1
    assert corrections > 0
    for k, b, front, expected in (
        (Q('1.119'), Q('.7905'), Q(28369, 34000), Q(913, 400)),
        (Q('1.095'), Q('.809'), Q(14483, 17000), Q(2269, 1000)),
    ):
        p = 2 * k / 3
        assert b + p / 17 == front
        assert max(Q(18, 17) * p, front) < 2 * p
        assert b + 2 * p == expected
        print('r07 repaired retained-sign row', expected)
    print('r07 signed block cases', count, 'one-correction reductions', corrections)


def r07_tuple(n, d, m, z, alpha):
    assert 0 < z * alpha <= 1
    e = int(z * n / d)
    budget = int(z * alpha * ((n - 1) // 2 - 2))
    count = ceil(Q(budget, e))
    bits = count.bit_length()
    slots = count + ceil(Q(count, bits))
    offset = slots * e - budget
    span = 2 * (offset + slots) // slots
    central = slots * span // 2
    assert offset <= central <= offset + slots
    assert 2 * bits * (span + 1) >= e
    return span + 1 <= e // (2 * m)


def r07_program(c, k, t, m, slack, nodes=None):
    z_last = 3 * k * t**2 / 2
    width = Q(1, 2) + (Q(1, 100 * m) if nodes is None else Q(1, 10**10))
    f = 1 - Q(1, 2 * m)
    ratio = R06_RATIO
    if nodes is None:
        z, v, last, total, zero_slack = r06_private_grid(k, t, m)
        assert z * m**2 == z_last and v == width * z
        # d/di [f*i^2 - (i-1)^2] is smallest at i=m.
        assert 2 - 2 * (1-f) * m > 0
        assert min(f * z, (1-f) * z, (f-width)*z, (f-ratio*width)*z,
                   (1-ratio)*v, 2*v-z, (2-ratio)*v, 1-z_last) > 0
        first = t / m
    else:
        assert len(nodes) == m and nodes[-1] == t
        z_nodes = [3 * k * w**2 / 2 for w in nodes]
        previous = Q(0)
        for z in z_nodes:
            v = z * width
            x = v * ratio
            assert max(previous, v, x) < f*z < z < min(2*v, 1)
            assert x < v and 2*v > x
            previous = z
        earlier = [6*(right-left) for left, right in zip(nodes, nodes[1:])]
        remaining = 1 - sum(a * z / k for a, z in zip(earlier, z_nodes))
        last = remaining * k / z_last
        masses = earlier + [last]
        assert min(masses) > 0 and sum(a*z/k for a, z in zip(masses, z_nodes)) == 1
        total = sum(masses)
        zero_slack = last / 3 + 2*t
        prior = [Q(0)] + nodes[:-1]
        mesh_score = sum(w*(w**2-p**2) for p, w in zip(prior, nodes)) / t**3
        assert zero_slack == Q(2, 9)/t**2 + 2*t*mesh_score
        n = 2**12288 + 37
        d = r06_degree(n, k)
        assert all(r07_tuple(n, d, m, z, a/k) for z, a in zip(z_nodes, masses))
        first = nodes[0]

    b = c - zero_slack - slack * (1 + t)
    if nodes is not None:
        base = ceil(b * d * n.bit_length() / k)
        previous = 0
        for z in z_nodes:
            parent = int(z * n / d)
            band_start = ceil(f * parent)
            child = int(ratio * width * z * n / d)
            min_width = ceil(width * z * ((n - 1) // d))
            max_width = ceil(width * z * n / d)
            assert max(previous, max_width, child) < band_start < parent
            assert parent < min(2*min_width, (n - 1) // d)
            assert base < child and child + 6 <= min_width
            previous = parent
        print('r07 fitted private tuples and top boxes', m, 'first node', nodes[0])

    high = width * z_last
    terminal_value = (2 + 2 * high) / (3 * k * b)
    assert 0 < b and 0 < 2 * b - k / 3
    g = (b + terminal_value + 3 * slack) / (2 * b - k / 3)
    rows, margins, joint = lane_cost_box((k, k), (b, b), (g, g),
                                         (high, high), slack, ratio=ratio)
    assert min(margins.values()) > 0
    assert (2*g - 1)*b - joint - slack - k*(slack/k) == slack
    shape = b + slack + total / 3
    first_screen = shape + (2 + slack) * first
    last_screen = b + slack + last / 3 + (2 + slack) * t
    if nodes is not None:
        tail = Q(0)
        for w, a in reversed(list(zip(nodes, masses))):
            tail += a
            assert b + slack + tail / 3 + (2 + slack)*w == c - slack*(t-w)
    else:
        penultimate = b + slack + (last + 6*t/m)/3 + (2 + slack)*(t-t/m)
        assert last_screen - penultimate == slack*t/m > 0
    assert last_screen == c and c-first_screen == slack*(t-first) > 0
    rows.update({'admissions': b+slack, 'shape': shape, 'first screen': first_screen,
                 'short probe setup': Q(0), 'point signs': b, 'expanded signs': 2*b})
    assert max(rows.values()) < c
    for label, row in rows.items():
        # Print a certified lower bound for each headroom.
        units = int((c-row) * 10**24)
        print('r07', m, label, 'headroom floor in units of 1e-24:', units)
    print('r07 exact maximum', m, last_screen)
    return b, g, joint, rows['near raw']


def verify_round_seven():
    assert 3**100 < 2**159 and R06_RATIO == Q(3, 5)
    r07_signs()
    for m, c, t, k in (
        (160, Q(9, 4), Q('.580615'), Q(4, 3)),
        (409, Q('2.249'), Q('.580553'), Q('1.33363')),
    ):
        assert (c/2)**3 < Q(8, 3)
        scores = r07_recurrence(m)
        value, slope = r07_envelope(c, t, scores[m-2][0])
        tangent = value + slope**2/4
        gap = 16*c/9 - tangent**2
        assert tangent > 0 and gap > 0
        print('r07 exclusion', m-1, 'squared gap lower bound in units of 1e-12:',
              int(gap * 10**12))
        nodes = [t]
        for _, score_hi in reversed(scores[:-1]):
            nodes.append(Q(int(10**20 * nodes[-1] * 2 / (3 * score_hi)), 10**20))
        r07_program(c-Q(1, 10**7), k, t, m, Q(1, 10**10), nodes[::-1])

    c = Q(2248355020065373, 10**15)
    t = Q('.580511862169963678')
    k = Q('1.333821002213583581')
    m, slack = 2**54, Q(1, 10**20)
    b, g, joint, raw = r07_program(c, k, t, m, slack)
    assert c - raw > Q(1, 10**15)
    assert R06_BUDGET - c == Q(34627, 10**15)
    assert r06_replay(k, b, t, g, m, slack, slack/k, 1301, joint) == 2424
    _, _, last, _, _ = r06_private_grid(k, t, m)
    assert 3*k*(t/m)**2/2 > Q(1, 2**112)
    assert min(last, 6*t/m)/k > Q(1, 2**56)
    s = 2**66
    assert 1 < k < 2 and s//4 > (s+1).bit_length()
    assert s - 112 - 56 > 6
    assert s//2 - 113 >= (12*m).bit_length()
    assert s//4 - 59 >= 24*m

    left = c - Q(1, 10**15)
    low_value, low_slope = r07_envelope(left, t, Q(2, 3))
    high_value, _ = r07_envelope(c, t, Q(2, 3))
    upper = low_value + low_slope**2/4
    assert upper > 0 and high_value > 0
    low_signed, high_signed = 9*upper**2 - 16*left, 9*high_value**2 - 16*c
    assert low_signed < 0 < high_signed
    print('r07 bracket signed square floors in units of 1e-17:',
          low_signed * 10**17 // 1, high_signed * 10**17 // 1)

    tl, th, kl, kh = map(Q, ('.58050', '.58053', '1.33381', '1.33384'))
    for end in (left, c):
        assert r07_envelope(end, tl, Q(2, 3))[1] > 0
        assert r07_envelope(end, th, Q(2, 3))[1] < 0
    assert th**3 < Q(1, 3) and c*kl**2 < 4 < left*kh**2
    ul, uh = phi(th), phi(tl)
    assert 2*ul > c and 2*ul - kh/3 > 0
    penalty_lo = 16*tl*(2*ul-c)/(9*(2*uh-kl/3))
    penalty_hi = 16*th*(2*uh-left)/(9*(2*ul-kh/3))
    assert Q('.263') < penalty_lo <= penalty_hi < Q('.264')


def verify_round_eight():
    # Powers of X in the smooth-order transfer, with the logarithms paid
    # from strict slack where required.
    cutoff_height = Q(1, 20)
    long_width, short_width = Q(1, 4), Q(1, 2)
    left_line, product_loss, decay = Q(3, 5), Q(1, 50), 8
    low = 2 * cutoff_height - long_width
    inner_join = product_loss - long_width + cutoff_height
    outer_join = product_loss - decay * (1 - short_width)
    tail = 1 - decay * (1 - short_width)
    square_integral = 2 * (left_line - 1 + product_loss) + short_width
    assert low == -Q(3, 20) < -Q(1, 8)
    assert inner_join == -Q(9, 50)
    assert outer_join == -Q(199, 50) and tail == -3
    assert square_integral == -Q(13, 50)
    log_measure_power = -Q(1, 5)
    assert max(2 * low, 2 * inner_join, 2 * outer_join,
               2 * tail, square_integral) < log_measure_power
    assert Q(5, 6) - (1 + log_measure_power) == Q(1, 30)
    scalar, trial = Q(3, 4), Q(17, 25)
    assert trial - 1 / (2 * scalar) == Q(1, 75)
    price = scalar + trial
    k, top, slack, bands = Q(34, 25), Q(103, 200), Q(1, 100_000), 128
    claim = Q(2169, 1000)

    # Solve for the common screen increment by summation by parts.
    # Each equalized tail is three times (increment minus price times w).
    points = [top * i / bands for i in range(1, bands + 1)]
    scaled_sizes = [3 * w**2 / 2 for w in points]
    deltas = [hi - lo for lo, hi in zip([Q(0)] + scaled_sizes, scaled_sizes)]
    increment = (1 + 3 * price * sum(dw * w for dw, w in zip(deltas, points))) / (
        3 * scaled_sizes[-1])
    tails = [3 * (increment - price * w) for w in points]
    masses = [a - b for a, b in zip(tails, tails[1:] + [Q(0)])]
    assert min(masses) > 0
    assert sum(a * z for a, z in zip(masses, scaled_sizes)) == 1
    assert all(a == 3 * price * top / bands for a in masses[:-1])
    b = claim - slack - increment
    assert b == Q(261965039136407, 312872140800000)
    for index, w in enumerate(points):
        assert b + slack + sum(masses[index:]) / 3 + price * w == claim

    width_fraction = Q(1, 2) + Q(1, 100 * bands)
    band_fraction = 1 - Q(1, 2 * bands)
    sizes = [k * z for z in scaled_sizes]
    height = width_fraction * sizes[-1]
    g = (b + (2 + 2 * height) / (3 * k * b) + 3 * slack) / (2 * b - k / 3)
    rows, margins, joint = lane_cost_box((k, k), (b, b), (g, g),
                                         (height, height), slack, ratio=R06_RATIO)
    assert (2 * g - 1) * b - joint - slack == 2 * slack
    assert (2 * g - 1) * b - joint - slack - k * (slack / k) == slack
    rows.update({'admissions': b + slack, 'shape draws': b + slack + tails[0]/3,
                 'short probe construction': Q(0), 'retained signs': b,
                 'expanded signs': 2 * b})
    backend = rows['product and verified root upper bound']
    assert max(rows.values()) == backend == Q(67848945136329413, 31287214080000000)
    assert backend < claim
    gain = Q(2248355020065373, 10**15) - claim
    assert gain == Q(79355020065373, 10**15)

    previous = Q(0)
    top_gaps = []
    n = 2**640 + 37
    d = r06_degree(n, k)
    base = ceil(b * d * n.bit_length() / k)
    previous_integer = 0
    for z in sizes:
        v = width_fraction * z
        x = R06_RATIO * v
        top_gaps.extend((band_fraction*z-previous, band_fraction*z-v,
                         band_fraction*z-x, (1-band_fraction)*z, 2*v-z,
                         2*v-x, v-x, 1-z))
        parent = int(z*n/d)
        child = int(x*n/d)
        low_width = ceil(v*((n - 1)//d))
        high_width = ceil(v*n/d)
        assert max(previous_integer, high_width, child) < ceil(band_fraction*parent) < parent
        assert base < child <= low_width - 6
        assert parent < min(2*low_width, (n - 1)//d)
        previous, previous_integer = z, parent
    assert min(top_gaps) == (2 * width_fraction - 1) * sizes[0] > 0
    assert r06_replay(k, b, top, g, bands, slack, slack/k, 640, joint) == 1231
    n = 2**12288 + 37
    d = r06_degree(n, k)
    assert all(r07_tuple(n, d, bands, z, mass/k) for z, mass in zip(sizes, masses))
    print('r08 b, g, H, last mass', b, g, height, masses[-1])
    print('r08 minimum top power', min(top_gaps), 'mean power in Lambda_d units', slack/k)
    for name, margin in margins.items():
        print('r08 margin', name, margin)
    for name, coefficient in rows.items():
        print('r08 public row', name, coefficient)
    print('r08 product row headroom', claim - backend)
    print('r08 maximum of 128 private rows', claim, 'gain', gain)


R09_SHRINK = Q(13, 50)
R09_LOWER = Q('2.154630215299')
R09_UPPER = Q('2.154630215300')


def verify_round_nine_program(c, k, top, bands, slack, scalar, trials):
    trial_margin = trials - 1 / (2 * scalar)
    assert trial_margin > 0
    price = scalar + trials
    step = top / bands
    first_size = 3 * step**2 / 2
    # Obtain the last mass from normalization, independently of the formula for I.
    interior_mass = 3 * price * step
    squares = (bands - 1) * bands * (2 * bands - 1) // 6
    last_mass = (1 - first_size * squares * interior_mass) / (first_size * bands**2)
    assert min(interior_mass, last_mass) > 0
    increment = last_mass / 3 + price * top
    assert increment == 2 / (9 * top**2) + price * top * (
        Q(2, 3) + Q(1, 2 * bands) - Q(1, 6 * bands**2))
    b = c - slack - increment
    draw = b + slack + ((bands - 1) * interior_mass + last_mass) / 3
    assert draw + price * step == c and interior_mass / 3 == price * step
    assert b + slack + last_mass / 3 + price * top == c

    z = k * first_size
    width_ratio = Q(1, 2) + Q(1, 100 * bands)
    v = width_ratio * z
    x = R06_RATIO * v
    h = v * bands**2
    f = 1 - Q(1, 2 * bands)
    assert 2 - 2 * (1 - f) * bands == 1  # Minimum derivative of the sibling gap.
    top_gaps = (f*z, (1-f)*z, f*z-v, f*z-x, 2*v-z, 2*v-x, v-x, 1-z*bands**2)
    assert min(top_gaps) > 0
    assert 0 < R09_SHRINK < SLOPE < 1 and 2 * SLOPE > 1
    g = (b + (2 + 2*h)/(3*k*b) + 3*slack) / (2*b - k/3)
    rows, margins, joint = lane_cost_box((k,k), (b,b), (g,g), (h,h), slack,
        ratio=R06_RATIO, shrink=R09_SHRINK, top_price=price, sparse=True)
    assert (2*g-1)*b - joint - slack == 2*slack
    assert (2*g-1)*b - joint - slack - k*(slack/k) == slack
    rows.update({'shape draws': draw, 'admissions': b+slack, 'short probes': Q(0),
                 'retained signs': b, 'expanded signs': 2*b})
    search_aux = [value for name, value in rows.items() if name != 'shape draws']
    assert max(search_aux) == rows['near raw']
    assert c - rows['near raw'] > Q(1, 10**13) and max(rows.values()) < c

    small = bands == 512
    count = r06_replay(k, b, top, g, bands, slack, slack/k, 800 if small else 1301,
        joint, shrink=R09_SHRINK, all_top_boxes=small, check_old_tuples=False)
    assert count == (1629 if small else 2589)
    if small:
        n = 2**49152 + 37
        degree = r06_degree(n, k)
        for i in range(1, bands + 1):
            mass = last_mass if i == bands else interior_mass
            assert b + slack + (last_mass + (bands-i)*interior_mass)/3 + price*i*step == c
            assert r07_tuple(n, degree, bands, z*i*i, mass/k)
    else:
        # Bound every rounded tuple with integer exponent comparisons. Never build n.
        exponent = 2**52  # n = 2**exponent; bit(n) = exponent+1.
        assert z > Q(1, 2**91) and min(last_mass, interior_mass)/k > Q(1, 2**46)
        assert 1 < k < 2 and exponent//4 > (exponent+1).bit_length()+1
        cutoff_exponent = exponent//2 - 92
        count_exponent = exponent//4 - 49
        # n**(1/4) < d <= n**(1/2), E >= z*n/(2*d), and count >= alpha*d/8.
        assert (12*bands).bit_length() <= cutoff_exponent
        assert count_exponent >= 24 * bands and count_exponent >= 4
        # For l = bit(count), the tuple span is at most 6E/l+3 <= E/(2m).
    assert min(margins.values()) > 0
    print('r09', bands, 'b, g, H', b, g, h)
    print('r09', bands, 'least top gap, trial surplus, residual mean', min(top_gaps), trial_margin, slack)
    for name, coefficient in rows.items():
        print('r09', bands, name, coefficient)
    print('r09', bands, 'maximum private screen', c, 'near raw headroom', c-rows['near raw'])


def verify_round_nine_floor():
    a_hi = upper_sqrt(Q(2))
    a_lo = a_hi - Q(1, 2**64)
    low, high = R09_LOWER, R09_UPPER
    tl, th, anchor = Q('.55497'), Q('.55498'), Q('.554974245335')
    kl, ku = Q('1.36252'), Q('1.36253')
    assert a_lo**2 < 2 < a_hi**2 and (high / 2)**3 < 2 * a_lo**2 / 3
    assert high * kl**2 < 4 < low * ku**2

    def tail(t, price):
        return 2 / (9 * t**2) + 2 * price * t / 3

    def slope(t, price):
        return 2 * price / 3 - 4 / (9*t**3)

    assert slope(th, a_hi) < 0
    assert 2 * slope(tl, a_hi) * (high - 2*tail(tl, a_lo)) - 2*tl > 0
    assert 2 * slope(th, a_lo) * (low - 2*tail(th, a_hi)) - 2*th < 0
    for c, price in ((low, a_lo), (high, a_hi)):
        u = tail(anchor, price)
        envelope = 2*u*(c-u) - anchor**2
        if c == low:
            derivative = 2 * slope(anchor, price) * (c - 2*u) - 2*anchor
            envelope += derivative**2 / 4
        assert envelope > 0
        signed_square = 9 * envelope**2 - 16*c
        assert (signed_square < 0 if c == low else signed_square > 0)
        print('r09 signed floor residual', c, signed_square)

    ul, uu = tail(th, a_lo), tail(tl, a_hi)
    bl, bu = low-uu, high-ul
    hl, hu = 3*kl*tl**2/4, 3*ku*th**2/4
    g_numerator_lower = ul - (2+2*hu)/(3*kl*bl)
    assert g_numerator_lower > 0
    gl = 3*g_numerator_lower/ku
    gu = 3*(uu-(2+2*hl)/(3*ku*bu))/kl
    assert ul > a_hi * th and 2*bl > ku/3 and 2*hu < 1
    assert 9*ul**2*low > 1  # The derivative of the optimized envelope is positive.
    rows, margins, _ = lane_cost_box((kl,ku), (bl,bu), (gl,gu), (hl,hu), Q(0),
        ratio=R06_RATIO, shrink=R09_SHRINK, top_price=a_hi, sparse=True)
    rows.update({'short probes': Q(0), 'retained signs': bu, 'expanded signs': 2*bu,
                 'admissions': bu})
    assert min(margins.values()) > 0
    for name, coefficient in rows.items():
        if name != 'near raw':
            assert coefficient < Q('2.112327') < low
            print('r09 floor box', name, coefficient)


def verify_scalar_stopping_rule():
    # All recurrences of order four, including X^4 and (X^2+X+1)^2.
    # Vary the initial four bits independently, so the zero stream is included.
    h = 4
    for recurrence in range(1 << h):
        for initial in range(1 << h):
            stream = initial
            for j in range(h):
                parity = ((stream >> j) & recurrence).bit_count() % 2
                stream |= parity << (h+j)
            encoded = sum(((stream >> j) & 1) << (2*h-1-j) for j in range(2*h))
            a, b = 1 << (2*h), encoded
            old_cofactor, cofactor = 0, 1
            while b.bit_length() > h:
                while a.bit_length() >= b.bit_length():
                    shift = a.bit_length() - b.bit_length()
                    a ^= b << shift
                    old_cofactor ^= cofactor << shift
                a, b = b, a
                old_cofactor, cofactor = cofactor, old_cofactor
            brute = next(q for q in range(1, 2**(h+1)) if all(
                ((stream >> j) & q).bit_count() % 2 == 0 for j in range(h)))
            assert cofactor == brute
    print('r09 scalar Euclid checked on 256 order-four recurrence and initial-state pairs')


def verify_round_nine():
    verify_round_nine_program(Q(431, 200), Q(109, 80), Q(111, 200), 512,
                              Q('1e-6'), Q('.7071'), Q('.7072'))
    fine_scalar = Q('.707106781186548')
    verify_round_nine_program(R09_UPPER, Q('1.36252231180569'), Q('.554974245334589'),
                              2**44, Q('1e-16'), fine_scalar, fine_scalar)
    assert Q(2169, 1000) - R09_UPPER == Q(143697847, 10**10)
    verify_round_nine_floor()
    verify_scalar_stopping_rule()


if __name__ == '__main__':
    assert ENDPOINT_FLOOR == Q(11, 5) and FLOOR_CUBE == Q(8, 15)
    assert Q(7, 9)**3 < Q(1, 2) < FLOOR_CUBE
    k, b, g, high = Q(7, 8), Q(173, 200), Q(34, 25), Q(43, 200)
    joint = verify(k, k, b, b, g, high, True)
    terminal_rounding(k, b, g, high, joint)
    low, high = Q(81096, 100000), Q(81097, 100000)
    assert low**3 < FLOOR_CUBE < high**3
    verify(low, high, low, high, Q(123, 80), Q(19, 100), False)
    verify_round_four()
    verify_probe_boundaries()
    run_floor_checks()
    verify_round_five()
    verify_round_six()
    verify_round_seven()
    verify_round_eight()
    verify_round_nine()
