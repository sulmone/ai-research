"""Independent exact cost and margin checks for rounds 03 through 39."""

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, gcd, isqrt, floor, prod
from functools import reduce
from operator import xor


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


def verify_round_ten():
    """Audit the priced schedule only. The transfer has no submitted cost."""
    kappa, base, endpoint = Q(31, 25), Q(41, 50), Q(16, 25)
    shrink, ratio, slack = Q(29, 100), Q(13, 20), Q(1, 10000)
    scalar, trials = Q(7071, 10000), Q(7072, 10000)
    price = scalar + trials
    assert trials > 1 / (2 * scalar)

    bands = 128
    nodes = [endpoint * i / bands for i in range(1, bands + 1)]
    parent = [3 * kappa * w**2 / 2 for w in nodes]
    width = [(Q(1, 2) + Q(1, 100 * bands)) * z for z in parent]
    child = [ratio * v for v in width]
    lower = 1 - Q(1, 2 * bands)
    top_gaps = []
    for z, v, x, previous in zip(parent, width, child, [Q(0)] + parent):
        top_gaps.extend((lower*z - max(previous, v, x), (1-lower)*z,
                         2*v-z, v-x, 2*v-x, 1-z))
    assert min(top_gaps) > 0
    height, x_max = width[-1], child[-1]
    assert height == Q(595293, 1562500)

    # Normalize the stages from their actual sizes, then charge every arrival.
    sizes = [z / kappa for z in parent]
    mass = [3 * price * (right - left) for left, right in zip(nodes, nodes[1:])]
    mass.append((1 - sum(size * a for size, a in zip(sizes, mass))) / sizes[-1])
    assert min(mass) > 0 and sum(size*a for size, a in zip(sizes, mass)) == 1
    draws = base + slack + sum(mass) / 3
    screens = [base + slack + sum(mass[i:]) / 3 + price*w
               for i, w in enumerate(nodes)]
    assert set(screens) == {Q(9075898051, 4608000000)}
    assert draws + price * nodes[0] == screens[0]

    # Match the terminal count surplus while using the narrow height only
    # in the near box. At the far end the dE term supplies the height.
    rational = 1 / (3 * kappa * base)
    g = (base + 2*rational + 3*slack) / (2*base - kappa/3)
    assert g == Q(56278039, 46772800)
    near = kappa*g/3 + rational
    far = kappa*SLOPE/(3*shrink)
    top = max(kappa*v/(3*x) for v, x in zip(width, child))
    joint = near + rational
    joint_far = far + rational*(1 + SLOPE*x_max)
    joint_top = top + rational
    mean = (2*g-1)*base - joint - 2*slack
    assert mean == slack
    p12 = (15 - 33*x_max) / 32
    p17 = min((15*(1+v-z) - 33*x)/32
              for z, v, x in zip(parent, width, child))
    p17_conservative = (15*(1-height) - 33*x_max) / 32
    assert 0 < p12 < Q(1, 4) and 0 < p17 < Q(1, 10)
    assert 0 < p17_conservative <= p17
    margins = {
        'G.12': p12,
        'G.17': p17,
        'G.17 conservative': p17_conservative,
        'wide three-modulus conditioning': 2*height - 3*x_max,
        'wide height': Q(15, 4) - (1+2*height)/kappa**3,
        'raw value': Q(1, 2) - height,
        'internal width cap': height - SLOPE*x_max,
        'internal q over M': 1 - x_max,
        'width over base': g-1,
        'width over child excess': SLOPE-shrink,
        'own area excess': 2*SLOPE-1,
        'G.38 near base': (15*(1+g*base*kappa**2)-33)/(32*kappa**3),
        'G.38 far base': (15*(1+2*height+g*base*kappa**2)-33)/(32*kappa**3),
        'G.38 excess': 15*SLOPE/32,
        'G.32 near base': g*base/kappa,
        'G.32 far base': 2*height/kappa**3 + g*base/kappa,
        'G.32 excess': SLOPE,
        'rational variance': (2*g-1)*base - rational*(1+SLOPE*x_max),
        'point floor': Q(36, 25)*kappa - near - slack,
        'joint floor': Q(25, 12)*kappa - joint - slack,
        'point ordering': near - max(far, top),
        'joint ordering': joint - max(joint_far, joint_top),
        'terminal reversibility': 2*base - kappa/3,
        'terminal mean after all slack': mean,
    }
    assert min(margins.values()) > 0

    quota = base + 2*slack
    rows = {
        'near raw': quota + joint,
        'far raw': quota + joint_far,
        'top raw': quota + joint_top,
        'near recognition': quota + near,
        'far recognition': quota + far + Q(201, 100)*upper_sqrt(2*shrink*x_max/(3*kappa)),
        'top recognition': quota + top + price*upper_sqrt(2*x_max/(3*kappa)),
        'trial division and setup': base,
        'admission': base + slack,
        'shape draws': draws,
        'private screens': screens[0],
        'short probes': Q(0),
        'retained signs': base,
        'expanded signs': 2*base,
        'assembly': 2*base,
        'dependence': 2*base,
        'products and root': Q(35, 17)*base,
    }
    assert max(rows.values()) == rows['near raw'] == Q(56275187, 28520000)
    assert Q(79, 40) - rows['near raw'] == Q(51813, 28520000)

    n = 2**800 + 37
    degree = r06_degree(n, kappa)
    t = degree * n.bit_length()
    base_bits = ceil(base*t/kappa)
    boundary = isqrt(degree) * base_bits
    max_depth = 0
    for x in child:
        excess = int(x*n/degree) - base_bits
        assert excess > boundary
        depth = 1
        while excess:
            next_excess = int(shrink*excess)
            width_bits = ceil(g*base_bits + SLOPE*excess)
            assert 0 <= next_excess < excess
            assert 2*width_bits > base_bits+excess
            assert width_bits > base_bits+next_excess+6
            depth += 1
            excess = next_excess
        max_depth = max(max_depth, depth)
    assert max_depth == 300
    # Both bounds are monotone in the excess, with worst case at K_0.
    for excess in (1, boundary):
        width_bits = ceil(g*base_bits + SLOPE*excess)
        assert 4*boundary - 2*width_bits - 2 > 2*boundary
        assert 2*(4*boundary - 3*(base_bits+excess)) >= boundary
        assert boundary//2 > 20*(max_depth+10)**6*t + 10*n.bit_length()

    print('r10 least top gap', min(top_gaps))
    for name, value in margins.items():
        print('r10 margin', name, value)
    for name, value in rows.items():
        print('r10 priced row', name, value)
    print('r10 maximum rounded depth', max_depth)
    print('r10 inherited r09 coefficient', R09_UPPER)


def verify_r11_bridge():
    """Exercise a negative old atom and a squared rational prime."""
    modulus = 323
    old, auxiliary = (5, 3), (11, 8)
    old_root = old[1] * pow(old[0], -1, modulus) % modulus
    aux_root = auxiliary[1] * pow(auxiliary[0], -1, modulus) % modulus

    def old_norm(a, b):
        return -a**3 - 15*a*a*b + 12*a*b*b + b**3

    def aux_norm(a, b):
        return -3*a**3 - 13*a*a*b + 10*a*b*b + b**3

    assert old_norm(3, 5) == aux_norm(8, 11) == modulus
    assert old_norm(old_root, 1) % modulus == aux_norm(aux_root, 1) % modulus == 0
    q, p = 305999, 13
    assert all(q % factor for factor in range(2, isqrt(q) + 1))
    assert gcd(q, 56025) == 1  # old discriminant, up to sign
    slope = 10 * pow(73, -1, q) % q
    assert old_norm(10, 73) == 3*q
    assert old_norm(slope, 1) % q == 0
    assert old_norm(slope, 1) % q**2 != 0
    # A pass-through retains this field and slope, and adds no atom.
    assert [q <= cutoff for cutoff in (2*q, q, 5)] == [True, True, False]
    assert 3*73 - 5*10 == p**2 and 8*3 - 11 == p
    assert aux_norm(1, 3) == 3*5**2
    old_image = (10 - 73*old_root) % modulus
    auxiliary_image = (1 - 3*aux_root) % modulus
    assert gcd(old_image*auxiliary_image*old_norm(slope, 1), modulus) == 1
    assert -11*auxiliary_image % modulus == p
    for signed_old in (-3, -1, 1, 2):
        # Keep the two known denominator primes in the rational part.
        aux_exponent = -2*signed_old
        factor = (pow(-5, signed_old, modulus)
                  * pow(-11, aux_exponent, modulus))
        assert (factor * pow(old_image, signed_old, modulus)
                * pow(auxiliary_image, aux_exponent, modulus)) % modulus == 1
        assert (signed_old + signed_old) % 2 == 0  # incoming and active q
        assert aux_exponent % 2 == 0


def verify_round_eleven():
    kappa, base, theta = Q(31, 25), Q(41, 50), Q(8, 5)
    old_width, aux_width = Q(131, 100), Q(161, 100)
    shrink, ratio, allowance = Q(29, 100), Q(13, 20), Q(1, 10000)
    scalar, trials = Q(7071, 10000), Q(7072, 10000)
    price = scalar + trials
    assert 2*scalar*trials > 1
    bands, step = 128, Q(1, 200)
    nodes = [step * i for i in range(1, bands + 1)]
    parent = [3*kappa*w*w/2 for w in nodes]
    widths = [z/2 + z/(100*bands) for z in parent]
    children = [ratio*v for v in widths]
    lower = 1 - Q(1, 2*bands)
    height, x_max = widths[-1], children[-1]
    top_margins = [
        gap for z, v, x, previous in zip(parent, widths, children, [Q(0)] + parent)
        for gap in (lower*z-max(previous, v, x), (1-lower)*z, 2*v-z, v-x, 2*v-x, 1-z)
    ]
    assert min(top_margins) == Q(93, 12800000000)
    # Solve normalization directly using exact band volumes.
    volumes = [z/kappa for z in parent]
    mass = [3*step*price] * (bands - 1)
    mass.append((1 - sum(a*v for a, v in zip(mass, volumes))) / volumes[-1])
    assert min(mass) > 0
    screens = [base+allowance+sum(mass[i:])/3+price*w for i, w in enumerate(nodes)]
    assert set(screens) == {Q(9075898051, 4608000000)}

    rational = 1/(3*kappa*base)
    near_point = kappa*old_width/3 + rational*(1+2*height)
    far_point = kappa*SLOPE/(3*shrink)
    top_point = max(kappa*v/(3*x) for v, x in zip(widths, children))
    aux_point = kappa*aux_width/3 + rational
    near_joint = near_point + rational/theta
    far_joint = far_point + rational*(1+SLOPE*x_max)
    top_joint = top_point + rational
    aux_joint = aux_point + rational
    old_area = (2*old_width-1)*base
    aux_area = (2*aux_width-theta)*base
    old_mean = old_area-near_joint-2*allowance
    aux_mean = aux_area-aux_joint-2*allowance
    assert old_mean == Q(80477, 19065000)
    assert aux_mean == Q(135011, 19065000)
    p12 = (15-33*x_max)/32
    p17 = min((15*(1+v-z)-33*x)/32 for z, v, x in zip(parent, widths, children))
    assert (p12, p17) == (Q(213369303, 10**9), Q(34837203, 10**9))
    margins = {
        'old mean after allowances': old_mean,
        'auxiliary mean after allowances': aux_mean,
        'G.12': p12,
        'G.17, bandwise': p17,
        'minimum top geometry': min(top_margins),
        'three-modulus conditioning': 2*height-3*x_max,
        'wide form height': Q(15, 4)-(1+2*height)/kappa**3,
        'wide raw height': Q(1, 2)-height,
        'internal width cap': height-SLOPE*x_max,
        'root over M': 1-x_max,
        'internal width at E=0': old_width-1,
        'internal width above child, excess': SLOPE-shrink,
        'internal own area, excess': 2*SLOPE-1,
        'old G.32 base': 2*height/kappa**3+old_width*base/kappa,
        'old G.38 base': (15*(1+2*height+old_width*base*kappa**2)-33)/(32*kappa**3),
        'old G.32 excess': SLOPE,
        'old G.38 excess': 15*SLOPE/32,
        'old near endpoint monotonicity': shrink*(old_width+(1+2*height)/(kappa**2*base))-SLOPE,
        'old numerator deletion': base-rational/theta,
        'old near rational variance': old_area-rational/theta,
        'old far rational variance': old_area-rational*(1+SLOPE*x_max),
        'old point floor': Q(36, 25)*kappa-max(near_point, far_point, top_point)-allowance,
        'old joint floor': Q(25, 12)*kappa-max(near_joint, far_joint, top_joint)-allowance,
        'old joint ordering': near_joint-max(far_joint, top_joint),
        'old point ordering': near_point-max(far_point, top_point),
        'auxiliary denominator above rational parent': aux_width-theta,
        'auxiliary G.18': aux_area-rational,
        'auxiliary G.32': aux_width*base/kappa,
        'auxiliary G.38': (15*(1+aux_width*base*kappa**2)-33)/(32*kappa**3),
        'auxiliary point floor': Q(36, 25)*kappa-aux_point-allowance,
        'auxiliary joint floor': Q(25, 12)*kappa-aux_joint-allowance,
    }
    assert min(margins.values()) > 0
    quota = base+2*allowance
    rows = {
        'old near raw': quota+near_joint,
        'old far raw': quota+far_joint,
        'old top raw': quota+top_joint,
        'old near recognition': quota+near_point,
        'old far recognition': quota+far_point+Q(201, 100)*upper_sqrt(2*shrink*x_max/(3*kappa)),
        'old top recognition': quota+top_point+price*upper_sqrt(2*x_max/(3*kappa)),
        'auxiliary raw with both tests': quota+aux_joint,
        'roughness': theta*base,
        'field bank and short probes': Q(0),
        'admission': base+allowance,
        'shape draws': base+allowance+sum(mass)/3,
        'private screens': screens[0],
        'retained signs': base,
        'expanded signs': 2*base,
        'assembly': 2*base,
        'dependence': 2*base,
        'products and roots': Q(35, 17)*base,
    }
    bound = Q(40878769, 19065000)
    assert rows['auxiliary raw with both tests'] == Q(8164847, 3813000)
    assert rows['old near raw'] == max(rows.values()) == bound
    assert Q(429, 200)-bound == Q(1957, 2383125)
    assert all(value < bound for name, value in rows.items() if name != 'old near raw')

    n = 2**800 + 37
    degree = r06_degree(n, kappa)
    t = degree*n.bit_length()
    scale = t/kappa
    base_bits = ceil(base*scale)
    rough_bits = ceil(theta*base_bits)
    boundary = isqrt(degree)*base_bits
    aux_bits = ceil(aux_width*base_bits)
    assert aux_bits > rough_bits+6
    assert 4*boundary-2*aux_bits > 3*boundary
    assert 2*aux_bits-rough_bits-ceil((aux_joint+allowance)*scale) > allowance*scale
    high_bits = ceil(height*Q(n, degree))
    assert rough_bits < n//2
    assert 4*boundary+aux_bits*degree+Q(n, degree) < n//2
    # log_2(2X) with extra bits for fixed factors and O(log n) padding.
    aux_alg = kappa*(Q(n, degree)+4*boundary+degree*aux_bits+32*n.bit_length())/(3*degree*base_bits)
    assert aux_alg < aux_point+allowance/2

    def next_excess(excess):
        width_bits = ceil(old_width*base_bits+SLOPE*excess)
        child_excess = int(shrink*excess)
        assert base_bits+child_excess+6 <= width_bits <= high_bits
        assert 0 <= child_excess < excess
        algebraic = kappa*(Q(n, degree)+2*high_bits+degree*width_bits+32*n.bit_length())/(
            3*degree*(base_bits+child_excess))
        numerator = rational*(1+width_bits/Q(n, degree))
        if excess <= boundary:
            numerator /= theta
            price = near_joint
        else:
            price = far_joint
        assert algebraic+numerator < price+allowance
        assert 2*width_bits-base_bits-excess-ceil((price+allowance)*scale) > allowance*scale
        return child_excess

    for excess in (1, boundary, boundary+1):
        next_excess(excess)
    depths = []
    for x in children:
        excess = int(x*n/degree)-base_bits
        depth = 1
        while excess:
            excess = next_excess(excess)
            depth += 1
        depths.append(depth)
    assert max(depths) == 300
    verify_r11_bridge()
    for name, value in rows.items():
        print('r11 row', name, value)
    for name, value in margins.items():
        print('r11 margin', name, value)
    print('r11 rounded paths', len(depths), 'maximum depth', max(depths))
    print('r11 maximum', bound)


def r12_sqrt_bounds(x):
    scale = 2**80
    index = isqrt(x.numerator * scale**2 // x.denominator)
    lower, upper = Q(index, scale), Q(index + 1, scale)
    assert lower**2 <= x < upper**2
    return lower, upper


def verify_r12_floor():
    budget = Q(201789, 100000)
    assert (budget / 2)**2 < 8 * budget / 9
    assert Q(4, 3) > 1  # Cube of the minimum of the private charge.
    root_two, _ = r12_sqrt_bounds(Q(2))
    witness = Q(59472, 100000)
    linear = 2 * root_two / 3
    tangent_value = 2 / (9 * witness**2) + linear * witness
    tangent_derivative = linear - 4 / (9 * witness**3)
    assert tangent_derivative < 0
    intervals = deque([(Q(1, 4), budget-1, 0)])
    leaves = [0, 0]
    max_depth = 0
    while intervals:
        left, right, depth = intervals.popleft()
        profit = budget - left
        amplitude = 9 * right * profit**2 / 2
        offset = budget / right - 1
        cutoff = Q(1)
        if amplitude > 2 * (1 + offset):
            trace = amplitude - offset - 1
            assert 1 - trace + offset < 0
            cutoff = (trace + r12_sqrt_bounds(trace**2-4*offset)[1]) / 2
            assert cutoff > 1 and amplitude*cutoff/(1+cutoff)-offset <= cutoff
        # Maximise b(c-b) exactly on this interval. This is tighter than
        # taking each factor at its separate endpoint.
        vertex = min(right, max(left, budget / 2))
        radical = r12_sqrt_bounds(2*budget*(1+1/cutoff))[0]
        height = 2*vertex*(budget-vertex) - 2*radical/3
        if height <= 0:
            leaves[0] += 1
        elif tangent_value + tangent_derivative*(r12_sqrt_bounds(height)[1]-witness) > profit:
            leaves[1] += 1
        else:
            assert depth < 32, (left, right)
            middle = (left + right)/2
            intervals.extend([(left, middle, depth+1), (middle, right, depth+1)])
            continue
        max_depth = max(max_depth, depth)
    print('r12 floor excludes', budget, 'height/tangent leaves', *leaves, 'depth', max_depth)


def verify_r12_overlap():
    # Direct primitive-point enumeration versus congruence enumeration for
    # a different box from the submitted replay.
    M, V, modulus = 128, 48, 101
    eligible_primes = (29, 31)
    counts = Counter()
    for parent in (13, 17, 23, 29, 31, 43, 59):
        prime_denominators = [q for q in eligible_primes if q != parent]
        lower, upper = ceil(Q(M*V, 16*parent)), M*V//(8*parent)
        cofactors = []
        for value in range(lower, upper+1):
            remainder = value
            for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
                while remainder % prime == 0:
                    remainder //= prime
            if remainder == 1:
                cofactors.append(value)
        for left, right in ((lower, upper), (lower, (lower+upper)//2),
                            ((lower+upper)//2+1, upper)):
            nums = [v for v in cofactors if left <= v <= right]
            products = Counter(v*q for v in nums for q in prime_denominators)
            counts['product multiplicity'] = max(counts['product multiplicity'],
                                                 max(products.values(), default=0))
            for rnum in range(M//2+1, 3*M//4+1):
                census = {(v, q) for q in prime_denominators for v in nums
                          if (rnum*q-parent*v)%modulus == 0}
                direct = set()
                for q in prime_denominators:
                    for a in range(1, q):
                        v, rem = divmod(rnum*q-modulus*a, parent)
                        if rem == 0 and v in nums and gcd(a, q) == 1:
                            direct.add((v, q))
                assert census == direct
                for v, q in census:
                    counts['incidences'] += 1
                    counts['repeated input prime'] += v % parent == 0
                    counts['denominator below input'] += q < parent
                    counts['denominator above input'] += q > parent
    assert counts['product multiplicity'] > 1 and min(counts.values()) > 0
    print('r12 overlap', dict(counts))

    modulus = 323
    atoms = []
    for degree, rnum, q, a, den, z_coeffs, extra_coeffs, multiplier, norm in (
            (5, 8, 11, 3, 47, (-4, 3), (16, -1), 10267550743, 177147),
            (3, 3, 5, 10, 19, (2, -1), (2, -1), 1, 15)):
        def form(x, y):
            z = z_coeffs[0]*x + z_coeffs[1]*y
            v = q*x-rnum*y
            extra = extra_coeffs[0]*x + extra_coeffs[1]*y
            return modulus*z**degree + z**(degree-2)*v**2 + v**degree + 2*multiplier*v*extra**(degree-1)

        root = rnum*pow(q, -1, modulus) % modulus
        assert form(rnum, q) == modulus and form(root, 1) % modulus == 0
        assert form(a, den) == norm and gcd(a, den) == 1
        derivative = (form(root+modulus, 1)-form(root, 1))//modulus
        assert gcd(q*form(1, 0)*derivative*norm, modulus) == 1
        atoms.append((a-den*root) % modulus)
    top, bottom = atoms
    assert -11*top % modulus == 7**3 % modulus and -5*bottom % modulus == 7
    for exponent in (-7, -1, 1, 5):
        # Repeated child label, including a negative incoming demand.
        left = pow(-11*top, exponent, modulus)*pow(-5*bottom, -2*exponent, modulus)
        assert left % modulus == pow(7, exponent, modulus)


def verify_round_twelve():
    k, b, end, ratio, shrink = map(Q, ('1.2023', '.82889', '.59472', '.64', '.32'))
    xi, c, bands = Q(1, 10**8), Q(20179, 10000), 65536
    scalar, trials = Q('.70710678'), Q('.70710679')
    assert 2*scalar*trials > 1
    price = scalar + trials
    allowance = c - b - 2*xi
    stages = []
    tier_gaps = {}
    u = Q(1)
    for _ in range(30):
        reciprocal_loss = (1+1/u)/(3*b)
        degree = 2*reciprocal_loss/allowance
        width = 3*(allowance-reciprocal_loss/degree)/degree
        area_ceiling = 2*width-(allowance+3*xi)/b
        v = Q((area_ceiling*10**10)//1, 10**10)
        assert v <= area_ceiling < v+Q(1, 10**10)
        assert v > u
        rat = 1/(3*degree*b*u)
        point = 1/(3*degree*b) + degree*width/3
        assert point + rat == allowance
        gaps = {
            'denominator above base': width-1,
            'variance in Lambda': (2*width-v)*b-rat,
            'mean after two allowances in Lambda': (2*width-v)*b-point-rat-2*xi,
            'G.38 in local L': (15*(degree**-3+width*b/degree)-33*degree**-3)/32,
            'G.32 in local L': width*b/degree,
            'field height in local L': Q(15, 4)-degree**-3,
            'point density': Q(36, 25)*degree-point-xi,
            'joint density': Q(25, 12)*degree-allowance-xi,
        }
        assert min(gaps.values()) > 0 and gaps['mean after two allowances in Lambda'] >= xi
        for name, gap in gaps.items():
            tier_gaps[name] = min(gap, tier_gaps.get(name, gap))
        stages.append((u, v, degree, width))
        u = v
    assert u == Q(21811526577, 10**10)
    z = 3*k*end**2/2
    width_fraction = Q(1, 2)+Q(1, 100*bands)
    H = width_fraction*z
    x = ratio*H
    f = 1-Q(1, 2*bands)
    R = 1/(3*k*b)
    g = (b+(1+2*H+1/u)*R+3*xi)/(2*b-k/3)
    near_point = k*g/3+(1+2*H)*R
    far_point, top_point = k*SLOPE/(3*shrink), k/(3*ratio)
    near_joint = near_point+R/u
    far_joint, top_joint = far_point+R*(1+SLOPE*x), top_point+R
    assert (2*g-1)*b-near_joint == 3*xi
    old_gaps = {
        'near/far point ordering': near_point-far_point,
        'near/top point ordering': near_point-top_point,
        'near/far joint ordering': near_joint-far_joint,
        'near/top joint ordering': near_joint-top_joint,
        'near variance': (2*g-1)*b-R/u,
        'far variance': (2*g-1)*b-R*(1+SLOPE*x),
        'area after two allowances': (2*g-1)*b-near_joint-2*xi,
        'G.12': (15-33*x)/32,
        'G.17': min(Q(15, 32), (15*(1+H-z)-33*x)/32),
        'top band area': (2*H-z)/bands**2,
        'top minimum cutoffs': min(f*z-H, H-x, (1-f)*z)/bands**2,
        'adjacent bands': f*z/bands**2,
        'private parent below Q': 1-z,
        'top raw height': Q(1, 2)-H,
        'root conditioning': 2*H-3*x,
        'G.57': Q(15, 4)-(1+2*H)/k**3,
        'internal width cap': H-SLOPE*x,
        'internal width above base': g-1,
        'width/child gap slope': SLOPE-shrink,
        'area slope': 2*SLOPE-1,
        'near price monotonicity': shrink*(g+(1+2*H)/(k*k*b))-SLOPE,
        'near unit mask': b-R/u,
        'G.32 in L': 2*H/k**3+g*b/k,
        'G.38 in L': (15*((1+2*H)/k**3+g*b/k)-33/k**3)/32,
        'G.32 excess slope': SLOPE,
        'G.38 excess slope': 15*SLOPE/32,
        'point density': Q(36, 25)*k-near_point-xi,
        'joint density': Q(25, 12)*k-near_joint-xi,
    }
    assert min(old_gaps.values()) > 0 and 2*b > k/3
    # Solve the band normalisation by summing the first m-1 volumes.
    step = end/bands
    interior = 3*price*step
    volume_sum = (bands-1)*bands*(2*bands-1)*step**2/4
    last = (1-interior*volume_sum)/(3*end**2/2)
    assert min(interior, last) > 0
    private_increment = last/3+price*end
    assert private_increment == ((bands-1)*interior+last)/3+price*step
    # Uniform tuple guards irrespective of rounding in the intermediate bands.
    tuple_exponent = 2**24  # n = 2**tuple_exponent
    assert z/bands**2 > Q(1, 2**34) and min(interior, last)/k > Q(1, 2**19)
    assert z*last/k <= 1 and z*interior/k < 1
    assert tuple_exponent-34-19 > 6
    assert tuple_exponent//2-35 > (12*bands).bit_length()
    assert tuple_exponent//4-22 > 24*bands
    pad = b+2*xi
    rows = {
        'bank setup and short probes': Q(0),
        'small prime table': b,
        'roughness sweep': u*b,
        'private admissions': b+xi,
        'private shape draws': b+xi+private_increment-price*step,
        'private screens': b+xi+private_increment,
        'old near raw': pad+near_joint,
        'old far raw': pad+far_joint,
        'old top raw': pad+top_joint,
        'old near recognition': pad+near_point,
        'old far recognition': pad+far_point+Q(201, 100)*r12_sqrt_bounds(2*shrink*x/(3*k))[1],
        'old top recognition': pad+top_point+price*r12_sqrt_bounds(2*x/(3*k))[1],
        'auxiliary raw with both recognitions': pad+allowance,
        'retained signs and sparse labels': b,
        'expanded sign allowance': 2*b,
        'assembly': 2*b,
        'dependence': 2*b,
        'products and roots': Q(35, 17)*b,
    }
    assert rows['old near raw'] == Q(182448692261346106764743295671, 90415311487667963596800000000)
    assert rows['private screens'] == Q(1347089707032301243733683487893, 667571067153285120000000000000)
    assert rows['roughness sweep'] == Q(1807935626440953, 10**15)
    assert rows['products and roots'] == Q(580223, 340000)
    ordered = sorted(rows, key=rows.get)
    assert ordered[-3:] == ['old near raw', 'private screens', 'auxiliary raw with both recognitions']
    assert rows[ordered[-2]] < rows[ordered[-1]] == c
    assert c-Q(40878769, 19065000) == -Q(4815011, 38130000)

    n = 2**800+37
    mb = n.bit_length()
    old_d = r06_degree(n, k)
    base_bits = ceil(b*old_d*mb/k)
    split = isqrt(old_d)*base_bits
    for output, entry, local_k, local_g in stages:
        d = r06_degree(n, local_k)
        t = Q(d*mb, 1)/local_k
        M_lo, M_hi = Q(n-1, d)-1, Q(n, d)
        V = ceil(local_g*base_bits)
        parent, child = ceil(entry*base_bits), ceil(output*base_bits)
        sigma = 4*isqrt(d)*base_bits
        assert base_bits+1 < V and V*2 > parent > child
        assert V+2 < M_lo and ceil(u*base_bits)+1 < M_lo
        assert sigma > 2*V+20*mb and sigma+32*(d+mb) < M_lo
        height = M_hi+sigma+32*(d+mb)
        assert height < Q(15, 4)*d*d*mb and height+d*V < (n-1)//2
        # One integer lower enclosure for the retained endpoint and one
        # upper enclosure for the longest possible period.
        endpoint = M_lo+d*(V-1)-16*(parent+mb+d)
        period = M_hi+3*V+8
        assert 15*endpoint > 33*period
        assert 2*V-parent-ceil((allowance+xi)*t) > xi*t
    low, high = Q(n-1, old_d)-1, Q(n, old_d)
    previous = 0
    for i in range(1, bands+1):
        fraction = Q(i*i, bands*bands)
        top_e = int(z*fraction*high)
        child_e = int(x*fraction*high)
        width_low = ceil(H*fraction*low)
        width_high = ceil(H*fraction*high)
        assert max(previous, width_high, child_e) < ceil(f*top_e) < top_e
        assert top_e < 2*width_low and width_low >= child_e+6
        assert base_bits < child_e and top_e+2 < low
        previous = top_e
    depths = []
    old_t = Q(old_d*mb, 1)/k
    for excess in (1, 2, split-1, split, split+1,
                   int(x*high/bands**2)-base_bits, int(x*high)-base_bits):
        depth = 0
        while excess:
            width = ceil(g*base_bits+SLOPE*excess)
            child = int(shrink*excess)
            assert child < excess and width >= base_bits+child+6
            price_cap = near_joint if excess <= split else far_joint
            assert 2*width-base_bits-excess-ceil((price_cap+xi)*old_t) > xi*old_t
            excess = child
            depth += 1
        depths.append(depth)
    print('r12 rounded top boxes', bands, 'auxiliary scales', len(stages), 'old path lengths', depths)
    verify_r12_overlap()
    verify_r12_floor()
    for name, value in rows.items():
        print('r12 row', name, value, 'slack', c-value)
    for name, value in old_gaps.items():
        print('r12 old margin', name, value)
    for name, value in tier_gaps.items():
        # Long exact denominators can be avoided here by printing a
        # conservative lower margin rounded down to a decimal grid.
        lower = Q((value*10**12)//1, 10**12)
        assert 0 < lower <= value
        print('r12 minimum tier margin (lower bound)', name, lower)
    print('r12 maximum', c)


@dataclass(frozen=True)
class R13Range:
    lo: Q
    hi: Q

    @staticmethod
    def point(value):
        return value if isinstance(value, R13Range) else R13Range(Q(value), Q(value))

    def __add__(self, other):
        other = self.point(other)
        return R13Range(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return R13Range(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -self.point(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.point(other)
        endpoints = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return R13Range(min(endpoints), max(endpoints))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.point(other)
        assert other.lo * other.hi > 0
        return self * R13Range(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return self.point(other) / self

    def sqrt(self):
        return R13Range(r12_sqrt_bounds(self.lo)[0], r12_sqrt_bounds(self.hi)[1])


@dataclass(frozen=True)
class R13Jet:
    """Coefficients through degree two in a formal perturbation."""

    val: R13Range
    first: R13Range
    second: R13Range

    @staticmethod
    def lift(value, first=0):
        if isinstance(value, R13Jet):
            return value
        return R13Jet(*(R13Range.point(x) for x in (value, first, 0)))

    def __add__(self, other):
        other = self.lift(other)
        return R13Jet(self.val+other.val, self.first+other.first, self.second+other.second)

    __radd__ = __add__

    def __neg__(self):
        return R13Jet(-self.val, -self.first, -self.second)

    def __sub__(self, other):
        return self + -self.lift(other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.lift(other)
        return R13Jet(self.val*other.val, self.first*other.val+self.val*other.first,
                      self.second*other.val+self.first*other.first+self.val*other.second)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.lift(other)
        v0 = self.val / other.val
        v1 = (self.first-v0*other.first) / other.val
        v2 = (self.second-v0*other.second-v1*other.first) / other.val
        return R13Jet(v0, v1, v2)

    def __rtruediv__(self, other):
        return self.lift(other) / self


def r13_private(x):
    return 4/(9*x*x) + 2*x/3


def r13_contact(budget, x):
    j = r13_private(x)
    base = budget-j
    height = 2*base*j-x*x/2
    y = 9*height*height/(8*budget)
    amplitude, offset = 9*base*j*j/2, j/base
    return (y-1)*(offset*y-amplitude)+y, (j, base, height, y, amplitude, offset)


def r13_exterior(budget):
    assert (budget/2)**2 < 8*budget/9 and Q(4, 3) > 1
    anchor = Q('.59472')
    low_root = r12_sqrt_bounds(Q(2))[0]
    slope = (2*low_root-4/(3*anchor**3))/3
    intercept = 2/(9*anchor**2) + 2*low_root*anchor/3 - slope*anchor
    assert slope < 0
    pending = [(Q(1, 4), Q('.825'), 0), (Q('.833'), budget-1, 0)]
    leaves = 0
    max_depth = 0
    while pending:
        lo, hi, depth = pending.pop()
        a, d = 9*hi*(budget-lo)**2/2, budget/hi-1
        u = Q(1)
        if a/2-d > 1:
            trace = a-d-1
            u = (trace+r12_sqrt_bounds(trace**2-4*d)[1])/2
            assert u > 1 and a*u/(1+u)-d <= u
        vertex = min(hi, max(lo, budget/2))
        height = 2*vertex*(budget-vertex)-2*r12_sqrt_bounds(2*budget*(1+1/u))[0]/3
        if height <= 0 or intercept+slope*r12_sqrt_bounds(height)[1] > budget-lo:
            leaves += 1
            max_depth = max(max_depth, depth)
        else:
            assert depth < 24
            mid = (lo+hi)/2
            pending.extend(((lo, mid, depth+1), (mid, hi, depth+1)))
    print('r13 independent exterior exclusion', leaves, 'leaves, depth', max_depth)


def r13_old_rows(base, k, h, width, cutoff, tau, safety):
    rat = 1/(3*k*base)
    x = Q('.64')*h
    shrink = Q('.32')
    near, far, top = k*width/3+(1+2*h)*rat, k*SLOPE/(3*shrink), k/(3*Q('.64'))
    near_joint, far_joint, top_joint = near+rat/cutoff, far+(1+SLOPE*x)*rat, top+rat
    pad = base+2*safety
    rows = {
        'bank setup and short probes': Q(0), 'small prime table': base,
        'roughness sweep': base*cutoff, 'private admissions': base+safety,
        'old near raw': pad+near_joint, 'old far raw': pad+far_joint,
        'old top raw': pad+top_joint, 'old near recognition': pad+near,
        'old far recognition': pad+far+Q('2.01')*(2*shrink*x/(3*k)).sqrt(),
        'old top recognition': pad+top+tau*(2*x/(3*k)).sqrt(),
        'retained signs and sparse labels': base, 'expanded sign allowance': 2*base,
        'assembly': 2*base, 'dependence': 2*base, 'products and roots': Q(35, 17)*base,
    }
    gaps = {
        'width algebra': 2*base-k/3, 'internal width': width-1,
        'near versus far point': near-far, 'near versus top point': near-top,
        'near versus far joint': near_joint-far_joint, 'near versus top joint': near_joint-top_joint,
        'near variance': (2*width-1)*base-rat/cutoff,
        'far variance': (2*width-1)*base-(1+SLOPE*x)*rat,
        'near unit mask': base-rat/cutoff,
        'near price monotonicity': shrink*(width+(1+2*h)/(k*k*base))-SLOPE,
        'width above its child': SLOPE-shrink, 'area slope': 2*SLOPE-1,
        'top height': Q(1, 2)-h, 'root conditioning': 2*h-3*x,
        'internal width cap': h-SLOPE*x,
        'old G.12': (15-33*x)/32,
        'old G.57': Q(15, 4)-(1+2*h)/(k*k*k),
        'old G.32': 2*h/(k*k*k)+width*base/k,
        'old G.38': (15*((1+2*h)/(k*k*k)+width*base/k)-33/(k*k*k))/32,
        'old point floor': Q(36, 25)*k-near-safety,
        'old joint floor': Q(25, 12)*k-near_joint-safety,
    }
    assert all(R13Range.point(value).lo > 0 for value in gaps.values()), gaps
    return rows, near_joint


def r13_isolate(low, high):
    budgets = R13Range(low, high)
    left, right = Q('.83'), Q('.85')
    assert right**3 < Q(4, 3)
    assert r13_private(left) > high-Q('.825') > low-Q('.833') > r13_private(right)
    curvatures, budget_derivatives = [], []
    for i in range(100):
        cell = R13Range(left+(right-left)*i/100, left+(right-left)*(i+1)/100)
        xjet, params = r13_contact(R13Jet.lift(budgets), R13Jet.lift(cell, 1))
        cjet, _ = r13_contact(R13Jet.lift(budgets, 1), R13Jet.lift(cell))
        _, b, h, y, a, d = (param.val for param in params)
        assert min(b.lo, h.lo, y.lo-1, 2-y.hi, (a/2-d).lo-1) > 0
        curvatures.append(2*xjet.second.lo)
        budget_derivatives.append(cjet.first.hi)
    assert min(curvatures) > 10 and max(budget_derivatives) < -5
    bracket = R13Range(Q('.84105578'), Q('.84105579'))
    edge = [r13_contact(R13Jet.lift(budgets), R13Jet.lift(x, 1))[0].first
            for x in (bracket.lo, bracket.hi)]
    assert edge[0].hi < 0 < edge[1].lo
    anchor = Q('.841055785391258')
    at_low = r13_contact(R13Jet.lift(low), R13Jet.lift(anchor, 1))[0]
    assert at_low.val.lo == at_low.val.hi and at_low.first.lo == at_low.first.hi
    lower_minimum = at_low.val.lo-at_low.first.lo**2/20
    upper_test = r13_contact(high, anchor)[0]
    assert lower_minimum > Q('8e-16') and upper_test < -Q('1e-15')
    _, (j, b, _, y, a, d) = r13_contact(budgets, bracket)
    u = 1/(y-1)
    small = d/u
    contraction = a/((1+u)*(1+u))
    assert Q('.65') < small.lo <= small.hi < Q('.66')
    assert Q('.52') < contraction.lo <= contraction.hi < Q('.53')
    k = (2*y/budgets).sqrt()
    h = 3*k*bracket*bracket/8
    width = (1+j/b)/2
    rows, _ = r13_old_rows(b, k, h, width, u, R13Range.point(2).sqrt(), Q(0))
    assert all(R13Range.point(v).hi < low for key, v in rows.items() if key != 'old near raw')
    assert (j-bracket).lo > 0 and (15*(1-h)-33*Q('.64')*h).lo > 0
    output = R13Range(Q(1), u.hi)
    degree = 2*(1+1/output)/(3*b*j)
    auxiliary_width = 3*j/(2*degree)
    point = j/2+1/(3*degree*b)
    assert min((auxiliary_width-1).lo, 15*(2+1/u.hi)-33,
               Q(15, 4)-1/degree.lo**3, (auxiliary_width*b/degree).lo,
               (Q(36, 25)*degree-point).lo, (Q(25, 12)*degree-j).lo, point.lo) > 0
    print('r13 curvature > 10, budget derivative < -5; signed endpoint and limiting guard checks pass')


def r13_rounding(k, base, h, z, bands, u, g, xi, near, joint, stages,
                 expected_depths=(256, 257, 322, 325, 326, 326), label='r13',
                 top_ratio=Q('.64'), top_epsilon=Q(1, 32)):
    n = 2**800+37
    mb = n.bit_length()
    d = r06_degree(n, k)
    scale = Q(d*mb)/k
    eb = ceil(base*scale)
    for output, input_cutoff, local_k, width in stages:
        degree = r06_degree(n, local_k)
        scale_j = Q(degree*mb)/local_k
        m_lo, m_hi = Q(n-1, degree)-1, Q(n, degree)
        v = ceil(width*eb)
        child, parent = ceil(output*eb), ceil(input_cutoff*eb)
        sigma = 4*isqrt(degree)*eb
        assert eb+1 < v and child < parent < 2*v
        assert max(v+2, ceil(u*eb)+1) < m_lo
        assert sigma > 2*v+20*mb
        height = m_hi+sigma+32*(mb+degree)
        assert height < Q(15, 4)*degree**2*mb and 2*(height+degree*v) < n-1
        assert 15*(m_lo+degree*(v-1)-16*(parent+mb+degree)) > 33*(m_hi+3*v+8)
        assert 2*v-parent-ceil((joint+xi)*scale_j) > xi*scale_j

    m_lo, m_hi = Q(n-1, d)-1, Q(n, d)
    f, ratio, shrink = 1-Q(1, 2*bands), top_ratio, Q('.32')
    p_band, v_lo, v_hi, x_band = (z*m_hi/bands**2, h*m_lo/bands**2,
                                  h*m_hi/bands**2, ratio*h*m_hi/bands**2)
    # Each i^2 term is smallest at i=1 when its coefficient is positive.
    # For successive bands the difference is at least f*p_band before rounding.
    assert min(f*p_band, f*p_band-v_hi, f*p_band-x_band,
               (1-f)*p_band, 2*v_lo-p_band) > 4
    assert x_band > eb+2 and v_lo-x_band > 7 and m_lo-z*m_hi > 4
    # This affine expression reaches its minimum at one of the two endpoints.
    top_margin = (Q(1, 2)-top_epsilon)*(m_lo+(v_lo-p_band)*bands**2)
    top_margin -= (1+top_epsilon)*x_band*bands**2
    assert min((Q(1, 2)-top_epsilon)*m_lo, top_margin) > 2

    split = isqrt(d)*eb
    e_max = int(x_band*bands**2)-eb
    far = k*SLOPE/(3*shrink)+(1+SLOPE*ratio*h)/(3*k*base)
    assert e_max > split+1
    assert g*eb+SLOPE*e_max+1 < h*m_lo
    assert (g-1)*eb > 6 and SLOPE > shrink
    for lowest, cap in ((1, near), (split+1, far)):
        assert (2*g-1)*eb+(2*SLOPE-1)*lowest-ceil((cap+xi)*scale) > xi*scale
    # The finite height-to-cutoff enclosure also takes its extrema at endpoints.
    # Bound ceil(width) from above and floor(child) from below.
    def point_bound(e):
        height = (1+2*h)*m_hi+32*(mb+d)+d*(g*eb+SLOPE*e+1)
        return k*height/(3*d*(eb+shrink*e-1))

    # Use a common upper bound for the monotone rational part on each range.
    for lo_e, hi_e, cutoff, cap in ((1, split, u, near), (split+1, e_max, Q(1), far)):
        rational = (1+(g*eb+SLOPE*hi_e+1)/m_lo)/(3*k*base*cutoff)
        assert max(point_bound(lo_e), point_bound(hi_e))+rational < cap+xi

    depths = []
    for i in (1, 2, bands//8, bands//2, bands-1, bands):
        excess = int(x_band*i*i)-eb
        depth = 1  # include the top request
        while excess:
            next_excess = int(shrink*excess)
            assert 0 <= next_excess < excess
            assert ceil(g*eb+SLOPE*excess) >= eb+next_excess+6
            excess = next_excess
            depth += 1
        depths.append(depth)
    if expected_depths is not None:
        assert tuple(depths) == expected_depths, depths
    print(label, 'rounded degrees', len(stages), 'all-band endpoint guards; sampled depths', depths)
    return max(depths)


def verify_round_thirteen():
    low, high = map(Q, ('2.017895735481803', '2.017895735481804'))
    previous = Q('2.0179')
    r13_exterior(previous)
    r13_isolate(low, high)

    k, base, end, scalar, xi = map(Q, ('1.20230915624015604', '.828890696501763202',
                                      '.594716249206336031', '.70710678118654752441', '1e-19'))
    assert 2*scalar**2 > 1
    bands, grid, tau = 2**58, 10**24, 2*scalar
    joint = high-base-2*xi
    stages, minima = [], {}
    u = Q(1)
    for _ in range(64):
        # Maximize the quadratic in the reciprocal degree and split the joint loss.
        reciprocal = 3*base*joint/(2*(1+1/u))
        degree = 1/reciprocal
        rational = reciprocal/(3*base*u)
        point = joint-rational
        width = 3*(point-reciprocal/(3*base))/degree
        area_ceiling = 2*width-(joint+3*xi)/base
        v = Q((area_ceiling*grid)//1, grid)
        assert v <= area_ceiling < v+Q(1, grid)
        gaps = {
            'ceiling separation': v-u, 'width': width-1,
            'G.18 area': (2*width-v)*base-rational,
            'mean after both allowances': (2*width-v)*base-joint-2*xi,
            'G.38 local period': (15*width*base/degree-18*reciprocal**3)/32,
            'G.32 local endpoint': width*base/degree,
            'G.57 local height': Q(15, 4)-reciprocal**3,
            'point density': Q(36, 25)*degree-point-xi,
            'joint density': Q(25, 12)*degree-joint-xi,
        }
        assert min(gaps.values()) > 0 and gaps['mean after both allowances'] >= xi
        for label, value in gaps.items():
            minima[label] = min(value, minima.get(label, value))
        stages.append((u, v, degree, width))
        u = v
    assert u == Q(2181111311575699503276163, grid)
    z = 3*k*end**2/2
    h = (Q(1, 2)+Q(1, 100*bands))*z
    g = (base+(1+2*h+1/u)/(3*k*base)+3*xi)/(2*base-k/3)
    rows, near = r13_old_rows(*map(R13Range.point, (base, k, h, g, u, tau, xi)))
    assert near.lo == near.hi == (2*g-1)*base-3*xi
    step = end/bands
    regular_mass = 3*tau*step
    weighted_regular = regular_mass*(3*step**2/2)*(bands-1)*bands*(2*bands-1)/6
    end_mass = (1-weighted_regular)/(3*end**2/2)
    assert min(regular_mass, end_mass) > 0
    draw = base+xi+((bands-1)*regular_mass+end_mass)/3
    screen = draw+tau*step
    rows.update({'private shapes': draw, 'private screens': screen, 'auxiliary raw': base+2*xi+joint})
    rows = {label: R13Range.point(value).hi for label, value in rows.items()}
    assert max(value for label, value in rows.items() if label != 'auxiliary raw') == screen
    assert high-rows['private screens'] > Q('2.4e-16')
    assert high-rows['old near raw'] > Q('4.8e-16')
    assert rows['auxiliary raw'] == high == Q(504473933870451, 250000000000000)
    assert previous-high == Q(1066129549, 250000000000000)
    r13_rounding(k, base, h, z, bands, u, g, xi, near.lo, joint, stages)
    tuple_log = 2**70  # n = 2**tuple_log, without constructing n.
    assert z/bands**2 > Q(1, 2**120) and min(end_mass, regular_mass)/k > Q(1, 2**60)
    assert z*max(end_mass, regular_mass)/k <= 1
    assert tuple_log-120-60 > 6 and tuple_log//2-121 > (12*bands).bit_length()
    assert tuple_log//4-63 > 24*bands
    for label, value in minima.items():
        print('r13 least tier margin', label, Q((value*10**25)//1, 10**25))
    for label, value in rows.items():
        print('r13 upper row', label, value, 'headroom', high-value)
    print('r13 maximum', high)


def verify_round_fourteen():
    k, b, end, xi = map(Q, ('1.18', '.774', '.569', '.0001'))
    c, near_cutoff, ideal_cutoff, bridge_k = map(Q, ('1.998', '2.58', '1.50', '1.05'))
    entry_width, cleanup_width, scalar = map(Q, ('2.90', '1.55', '.70711'))
    bands, grid = 1024, 10**6
    ratio, shrink, price = Q(16, 25), Q(8, 25), 2*scalar
    assert 2*scalar**2 > 1
    joint = c-b-2*xi
    lower_cutoff = Q(1)
    stages, tier_minima = [], {}
    for _ in range(12):
        # The derivative of the quadratic in 1/k_j vanishes here.
        inv_degree = 3*b*joint*lower_cutoff/(2*(1+lower_cutoff))
        coef = inv_degree/(3*b)
        width = 3*joint*inv_degree/2
        point, rational = width/(3*inv_degree)+coef, coef/lower_cutoff
        assert point+rational == joint
        limit = 2*width-(joint+3*xi)/b
        parent = Q((limit*grid)//1, grid)
        assert parent <= limit < parent+Q(1, grid)
        gaps = {
            'increasing ceiling': parent-lower_cutoff,
            'width above B': width-1,
            'G.18 area': (2*width-parent)*b-rational,
            'absolute mean after allowances': (2*width-parent)*b-joint-2*xi,
            'G.32': width*b*inv_degree,
            'G.38': (15*width*b*inv_degree-18*inv_degree**3)/32,
            'G.57': Q(15, 4)-inv_degree**3,
            'point floor': Q(36, 25)/inv_degree-point-xi,
            'joint floor': Q(25, 12)/inv_degree-joint-xi,
        }
        assert min(gaps.values()) > 0 and gaps['absolute mean after allowances'] >= xi
        for name, gap in gaps.items():
            tier_minima[name] = min(gap, tier_minima.get(name, gap))
        stages.append((lower_cutoff, 1/inv_degree, width, point, rational, (parent,)))
        print('r14 lower tier', len(stages), 'input ceiling', parent, 'raw', b+point+rational+2*xi)
        lower_cutoff = parent
    assert lower_cutoff == Q('1.604370')
    assert 1 < ideal_cutoff < lower_cutoff < near_cutoff < entry_width

    z = 3*k*end**2/2
    height = z*(Q(1, 2)+Q(1, 100*bands))
    f, x = 1-Q(1, 2*bands), ratio*height
    assert min(f*z-height, height-x, (1-f)*z, 2*height-z)/bands**2 > 0
    assert 15*(1+height-z)-33*x > 0
    old_rational = 1/(3*k*b*near_cutoff)
    # Solve the old absolute mean equality with a 3 xi allowance.
    old_width = (b+3*xi+(1+2*height)/(3*k*b)+old_rational)/(2*b-k/3)
    bounded_rows, old_joint = r13_old_rows(
        *map(R13Range.point, (b, k, height, old_width, near_cutoff, price, xi))
    )
    old_joint = old_joint.hi
    assert (2*old_width-1)*b-old_joint == 3*xi
    rows = {name: R13Range.point(row).hi for name, row in bounded_rows.items()}
    step = end/bands
    standard_mass = 3*price*step
    interior_volume = 3*step**2*Q((bands-1)*bands*(2*bands-1), 6)/2
    last_mass = (1-standard_mass*interior_volume)/(3*end**2/2)
    assert min(standard_mass, last_mass) > 0
    shape_cost = b+xi+((bands-1)*standard_mass+last_mass)/3
    rows.update({'private shapes': shape_cost, 'private screens': shape_cost+price*step,
                 'lower raw': b+joint+2*xi})

    rational = 1/(3*bridge_k*b*lower_cutoff)
    assert b > rational and Q(15, 4) > bridge_k**-3
    for name, width, cutoff, roots in (
        ('entry', entry_width, ideal_cutoff, (near_cutoff, ideal_cutoff)),
        ('cleanup', cleanup_width, Q(1), (ideal_cutoff,)),
    ):
        point = (bridge_k*width/3+1/(3*bridge_k*b))/cutoff
        bridge_joint = point+rational
        area = (2*width-sum(roots))*b
        gaps = {
            'denominators above all constrained primes': width-max(roots),
            'G.18 area': area-rational,
            'absolute mean after allowances': area-bridge_joint-2*xi,
            'G.32': width*b/bridge_k,
            'G.38': (15*width*b/bridge_k-18*bridge_k**-3)/32,
            'point floor': Q(36, 25)*bridge_k-point-xi,
            'joint floor': Q(25, 12)*bridge_k-bridge_joint-xi,
        }
        assert min(gaps.values()) > 0
        for label, gap in gaps.items():
            print('r14', name, label, gap)
        rows[name+' raw'] = b+bridge_joint+2*xi
        stages.append((cutoff, bridge_k, width, point, rational, roots))

    assert rows['entry raw'] == Q(12908018477579, 6519357495000)
    assert rows['cleanup raw'] == Q(77547928081999, 39116144970000)
    assert rows['old near raw'] == Q(2696087096693473, 1349862604800000)
    assert rows['private screens'] == Q(4882103386140448783, 2444313703219200000)
    assert rows['roughness sweep'] == Q(49923, 25000)
    assert rows['products and roots'] == Q(2709, 1700)
    assert max(rows, key=rows.get) == 'lower raw' and rows['lower raw'] == c
    assert Q(504473933870451, 250000000000000)-c == Q(4973933870451, 250000000000000)
    for label, gap in tier_minima.items():
        lower = Q((gap*10**12)//1, 10**12)
        assert 0 < lower <= gap
        print('r14 lower bound on minimum tier', label, lower)
    for name, value in rows.items():
        print('r14 upper row', name, value, 'headroom', c-value)

    # Replay the rounded logarithms. Bound log2(floor(N**(1/d))) from both sides.
    n = 2**800+37
    mb = n.bit_length()
    d = r06_degree(n, k)
    scale = d*mb/k
    eb = ceil(b*scale)
    for child, local_k, width, point, rational, roots in stages:
        local_d = r06_degree(n, local_k)
        lo, hi = Q(n-1, local_d)-1, Q(n, local_d)
        sigma = 4*isqrt(local_d)*eb
        w = ceil(width*eb)
        root_bits = [ceil(root*eb) for root in roots]
        parent_bits, child_bits = max(root_bits), ceil(child*eb)
        area_debit = sum(root_bits)
        local_scale = local_d*mb/local_k
        assert eb+1 < w and 2*w > parent_bits and max(w+2, parent_bits+1) < lo
        assert sigma > 2*w+3*ceil(ideal_cutoff*eb)+100*mb
        raw_height = hi+sigma+32*(mb+local_d)
        assert raw_height < Q(15, 4)*local_d**2*mb and 2*(raw_height+local_d*w) < n-1
        endpoint = lo+local_d*(w-1)-16*(area_debit+mb+local_d)
        period = hi+3*w+area_debit+8
        assert endpoint > period+2*w and 15*endpoint > 33*period
        point_upper = local_k*(raw_height+local_d*w)/(3*local_d*child_bits)
        assert point_upper < point+xi/2
        assert rational*(1+(w+1)/lo) < rational+xi/2
        assert 2*w-area_debit-ceil((point+rational+xi)*local_scale) > xi*local_scale

    lo, hi = Q(n-1, d)-1, Q(n, d)
    previous = 0
    for i in range(1, bands+1):
        band = Q(i*i, bands*bands)
        top = int(z*band*hi)
        v_lo, v_hi = ceil(height*band*lo), ceil(height*band*hi)
        child = int(x*band*hi)
        assert max(previous, v_hi, child) < ceil(f*top) < top < 2*v_lo
        assert eb < child < v_lo-6 and top < lo-2
        assert 15*(lo+v_lo-top) > 33*child
        previous = top
    split, max_excess = isqrt(d)*eb, int(x*hi)-eb
    assert 1 < split < max_excess and old_width*eb+SLOPE*max_excess+1 < height*lo
    far_point = k*SLOPE/(3*shrink)
    far_rat = (1+SLOPE*x)/(3*k*b)

    def point_bound(excess):
        raw_height = (1+2*height)*hi+32*(mb+d)+d*(old_width*eb+SLOPE*excess+1)
        return k*raw_height/(3*d*(eb+shrink*excess-1))

    for left, right, rat, cap in (
        (1, split, old_rational, old_joint),
        (split+1, max_excess, 1/(3*k*b), far_point+far_rat),
    ):
        # The point bound is a ratio of affine functions. The rational bound is increasing.
        rational_upper = rat*(1+(old_width*eb+SLOPE*right+1)/lo)
        assert max(point_bound(left), point_bound(right))+rational_upper < cap+xi
        assert (2*old_width-1)*eb+(2*SLOPE-1)*left-ceil((cap+xi)*scale) > xi*scale
    depths = []
    for i in (1, 2, bands//8, bands//2, bands-1, bands):
        excess = int(x*hi*Q(i*i, bands*bands))-eb
        depth = 1
        while excess:
            child = int(shrink*excess)
            assert 0 <= child < excess and ceil(old_width*eb+SLOPE*excess) >= eb+child+6
            excess, depth = child, depth+1
        depths.append(depth)
    assert depths == [314, 315, 322, 325, 326, 326]
    assert z/bands**2 > Q(1, 2**22) and min(standard_mass, last_mass)/k > Q(1, 2**11)
    assert z*max(standard_mass, last_mass)/k <= 1
    tuple_log = 2**20
    assert tuple_log-22-11 > 6 and tuple_log//2-23 > (12*bands).bit_length()
    assert tuple_log//4-14 > 24*bands
    print('r14 rounded scales', len(stages), 'old top boxes', bands, 'depths', depths)
    print('r14 maximum', c)


def r15_contact(c):
    c = R13Range.point(c)
    b = 4*c.sqrt()/(3*(c+(c*c-8*c.sqrt()/3).sqrt()))
    j = c-b
    d = (2*(c+b)).sqrt()
    t = (2*b*j-2*d/3).sqrt()
    sqrt2 = R13Range.point(2).sqrt()
    slope = (2*sqrt2-4/(3*t*t*t))/3
    hb = -1-slope*(c-2*b-1/(3*d))/t
    hc = 1-slope*(b-1/(3*d))/t
    db = (1/(3*c.sqrt())-b)/(c-2*b)
    assert min(b.lo, j.lo, (c-2*b).lo, (d-1).lo) > 0
    assert slope.hi < 0 and hb.hi < -Q('.1') and hc.lo > 1 and db.hi < 0
    return j-2/(9*t*t)-2*sqrt2*t/3, b, j, t


def r15_local_boxes(base, stages, eb, n, mb, safety):
    for child, k, width, point, rational, roots in stages:
        d = r06_degree(n, k)
        assert (d-2)**3*mb < k**3*n <= d**3*mb and d % 2
        mlo, mhi = Q(n-1, d)-1, Q(n, d)
        w = ceil(width*eb)
        debit = sum(ceil(root*eb) for root in roots)
        sigma = 4*isqrt(d)*eb
        scale = d*mb/k
        assert w > eb+6 and 2*w > debit and max(w+2, debit+2) < mlo
        assert 2*w+3*ceil(Q('1.5')*eb)+100*mb < sigma < mlo
        height = mhi+sigma+32*(mb+d)
        assert height < Q(15, 4)*d*d*mb and 2*(height+d*w) < n-1
        endpoint = mlo+d*(w-1)-16*(debit+mb+d)
        period = mhi+3*w+debit+8
        assert endpoint > period+2*w and 15*endpoint > 33*period
        assert k*(height+d*w)/(3*d*ceil(child*eb)) < point+safety/2
        assert rational*(1+(w+1)/mlo) < rational+safety/2
        assert 2*w-debit-ceil((point+rational+safety)*scale) > safety*scale
        assert base > rational


def verify_round_fifteen():
    low, cap = map(Q, ('1.996390458118005', '1.996390458118006'))
    left, right = r15_contact(low)[0], r15_contact(cap)[0]
    assert left.hi < 0 < right.lo
    budget = R13Range(low, cap)
    _, b, j, t = r15_contact(budget)
    v = budget/b
    k = (2*(1+1/v)/budget).sqrt()
    h, g = 3*k*t*t/4, (1+j/b)/2
    sqrt2 = R13Range.point(2).sqrt()
    rows, _ = r13_old_rows(b, k, h, g, v, sqrt2, Q(0))
    assert max(R13Range.point(x).hi for label, x in rows.items()
               if label not in ('old near raw', 'roughness sweep')) < low
    assert (j-sqrt2*t).lo > 0 and (15*(1-h)-33*Q('.64')*h).lo > 0
    lo_u, hi_u = Q('1.60'), Q('1.61')
    assert (j/b).lo > hi_u and (9*b*j/2-1/b).lo > 0
    next_u = (lo_u-1)*(j/b-lo_u)/(1+lo_u)+lo_u
    assert lo_u < next_u.lo <= next_u.hi < hi_u
    outputs = R13Range(Q(1), hi_u)
    k_aux = 2*(1+1/outputs)/(3*b*j)
    width = 3*j/(2*k_aux)
    aux_rat = 1/(3*k_aux*b*outputs)
    assert min((width-1).lo, 15*(2+1/hi_u)-33, Q(15,4)-k_aux.lo**-3,
               (b-aux_rat).lo, (Q(36,25)*k_aux-(j-aux_rat)).lo,
               (Q(25,12)*k_aux-j).lo) > 0
    bk, ideal, entry, cleanup = map(Q, ('1.05', '1.50', '2.90', '1.55'))
    assert 1 < ideal < lo_u < hi_u < v.lo <= v.hi < entry and ideal < cleanup
    bridge_rat = 1/(3*bk*b*lo_u)
    assert (b-bridge_rat).lo > 0 and Q(15,4) > bk**-3
    for width, child, debit in ((entry, ideal, v+ideal), (cleanup, Q(1), ideal)):
        point = (bk*width/3+1/(3*bk*b))/child
        loss = point+bridge_rat
        assert min((j-loss).lo, ((2*width-debit)*b-loss).lo-Q('.006'),
                   (15*width*b*bk**2-18).lo, (36*bk/25-point).lo,
                   (25*bk/12-loss).lo) > 0
    for value in (left, right):
        scale = 10**23
        print('r15 contact endpoint residual enclosure',
              Q((value.lo*scale)//1, scale), Q(ceil(value.hi*scale), scale))

    k, b, t, v, scalar, xi = map(Q, ('1.177128874171770157207357',
                                   '.764880344994701403204607', '.563243457247951826910185',
                                   '2.610068975078495006529345', '.707106781186547524401', '1e-21'))
    assert 2*scalar**2 > 1
    m, grid, tau = 2**65, 10**26, 2*scalar
    j = cap-b-2*xi
    u, stages, minima = Q(1), [], {}

    def add_box(name, child, degree, width, point, rational, roots, extra):
        area = (2*width-sum(roots))*b
        gaps = {'width': width-1, 'area minus rational': area-rational,
                'mean after allowances': area-point-rational-2*xi,
                'G.32': width*b/degree,
                'G.38': (15*width*b/degree-18/degree**3)/32,
                'G.57': Q(15, 4)-degree**-3,
                'point floor': Q(36,25)*degree-point-xi,
                'joint floor': Q(25,12)*degree-point-rational-xi}
        gaps.update(extra)
        assert min(gaps.values()) > 0 and b > rational
        for label, value in gaps.items():
            key = (name, label)
            minima[key] = min(value, minima.get(key, value))
        stages.append((child, degree, width, point, rational, roots))
        return b+point+rational+2*xi

    for tier in range(147):
        inverse = 3*b*j*u/(2*(1+u))
        rational = inverse/(3*b*u)
        point = j-rational
        width = 3*inverse*(point-inverse/(3*b))
        ceiling = 2*width-(j+3*xi)/b
        parent = Q((ceiling*grid)//1, grid)
        assert parent <= ceiling < parent+Q(1,grid)
        raw = add_box('lower', u, 1/inverse, width, point, rational, (parent,),
                      {'next ceiling increment': parent-u})
        assert raw == cap and ((2*width-parent)*b-j-2*xi) >= xi
        if tier == 0:
            assert parent == Q('1.00000000000000011851372236')
        u = parent
    assert u == Q(160056108634853328865326203,grid) and ideal < lo_u < u < hi_u < v < entry
    bridge_rat = 1/(3*bk*b*u)
    bridge_rows = {}
    for name, width, child, roots in (('entry', entry, ideal, (v, ideal)),
                                      ('cleanup', cleanup, Q(1), (ideal,))):
        point = (bk*width/3+1/(3*bk*b))/child
        bridge_rows[name+' raw'] = add_box(name, child, bk, width, point, bridge_rat, roots,
                                           {'width above constrained prime': width-max(roots)})

    z = 3*k*t*t/2
    h = z*(Q(1,2)+Q(1,100*m))
    g = (b+(1+2*h+1/v)/(3*k*b)+3*xi)/(2*b-k/3)
    rows, near_loss = r13_old_rows(*map(R13Range.point, (b, k, h, g, v, tau, xi)))
    assert near_loss.lo == near_loss.hi == (2*g-1)*b-3*xi
    f, x = 1-Q(1,2*m), Q('.64')*h
    assert min(f*z-h, h-x, (1-f)*z, 2*h-z)/m**2 > Q('2.23e-61')
    assert min(15, 15*(1+h-z)-33*x) > 0
    step = t/m
    mass = 3*tau*step
    volume = 3*step**2*Q((m-1)*m*(2*m-1),6)/2
    last = (1-mass*volume)/(3*t*t/2)
    draw = b+xi+((m-1)*mass+last)/3
    rows.update(bridge_rows, **{'lower raw': raw, 'initial shape draws': draw,
                               'private screens': draw+tau*step})
    rows = {label: R13Range.point(value).hi for label, value in rows.items()}
    assert rows['entry raw'] < Q('1.977557') and rows['cleanup raw'] < Q('1.981739')
    assert minima['entry', 'mean after allowances'] > Q('.0799')
    assert minima['cleanup', 'mean after allowances'] > Q('.0069')
    for label in ('private screens', 'old near raw', 'roughness sweep'):
        assert Q('4e-17') < cap-rows[label] < Q('1e-16')
    assert max(rows, key=rows.get) == 'lower raw' and cap == Q(998195229059003,500000000000000)
    assert Q('1.998')-cap == Q(804770940997,500000000000000)

    n = 2**800+37
    mb = n.bit_length()
    d = r06_degree(n, k)
    assert (d-2)**3*mb < k**3*n <= d**3*mb and d % 2
    r15_local_boxes(b, stages, ceil(b*d*mb/k), n, mb, xi)
    print('r15 rounded local boxes', len(stages))
    r13_rounding(k, b, h, z, m, v, g, xi, near_loss.hi, j, (),
                 expected_depths=(247, 248, 322, 325, 326, 326), label='r15 old')
    tuple_log = 2**75
    assert 1 < k < 2 and 0 < z < 1 and z/m**2 > Q(1, 2**133)
    assert min(mass,last)/k > Q(1,2**67) and z*max(mass,last)/k <= 1
    assert tuple_log-133-67 > 6 and tuple_log//2-134 > (12*m).bit_length()
    assert tuple_log//4-70 > 24*m
    for (box, label), value in minima.items():
        floor = Q((value*10**26)//1, 10**26)
        assert 0 < floor <= value
        print('r15 margin lower bound', box, label, floor)
    for label, value in rows.items():
        print('r15 cost upper bound', label, value, 'headroom', cap-value)
    print('r15 maximum', cap)


def r16_exclusion():
    cost, base, ceiling = Q('1.955'), Q('.824'), Q('5.85')
    assert cost/3 < base < cost/2 and 9*base**2*(cost-base)**2 < 4*cost
    size = 9*base*(cost-base)**2
    assert size/2 < ceiling
    end = 1/(Q(11, 5)+1/ceiling)
    assert end < ceiling and (1+1/ceiling)*end < 1
    upper = Q(0)
    for i in range(1024):
        z = R13Range(i*end/1024, (i+1)*end/1024)
        product = (size*z)*(size*z)*(1-z/ceiling)*(1-(1+1/ceiling)*z)
        upper = max(upper, (product-size*z*z).hi)
    assert upper < Q('5.842') < ceiling
    joint = cost-base
    radical = R13Range.point(2*cost*(1+1/ceiling)).sqrt()
    height = (2*base*joint-2*radical/3).sqrt()
    sqrt2 = R13Range.point(2).sqrt()
    private = 2/(9*height*height)+2*sqrt2*height/3
    slope = 2*sqrt2/3-4/(9*height*height*height)
    residual = joint-private
    derivative = -1-slope*(cost-2*base)/height
    assert slope.hi < 0 and residual.hi < -Q(1, 2000) and derivative.hi < -Q(7, 10)
    print('r16 cutoff upper bound', upper)
    print('r16 tangent upper bounds', *(ceil(x.hi*10**9)*Q(1, 10**9)
                                       for x in (slope, residual, derivative)))


def verify_round_sixteen():
    k, b, end, xi, scalar, v, cap = map(Q, ('1.105', '.82', '.651', '.0001',
                                           '.70711', '5.10', '1.96'))
    assert 2*scalar**2 > 1
    bands, grid, tau = 4096, 10**8, 2*scalar
    joint = cap-b-2*xi
    rows, stages = {}, []
    mean_min = Q(1)

    def box(name, child, degree, width, roots, point, rational):
        nonlocal mean_min
        area = (2*width-sum(roots))*b
        mean = area-point-rational-2*xi
        period = (15*width*b/degree-18/degree**3)/32
        assert min(mean, period, width*b/degree, Q(15, 4)-degree**-3,
                   Q(36, 25)*degree-point-xi, Q(25, 12)*degree-point-rational-xi,
                   area-rational, b-rational, width-1, 8*child*b-2*point,
                   3*child-width) > 0
        stages.append((child, degree, width, point, rational, roots))
        if name != 'ordinary raw':
            mean_min = min(mean_min, mean)
            print('r16 box', name, 'mean', mean, 'G.38', period,
                  'G.32', width*b/degree, 'rational variance', area-rational,
                  'unit mask', b-rational, 'point floor', Q(36, 25)*degree-point-xi,
                  'joint floor', Q(25, 12)*degree-point-rational-xi,
                  'G.57', Q(15, 4)-degree**-3)
        cost = b+point+rational+2*xi
        assert rows.setdefault(name, cost) == cost
        return mean, period

    u, ordinary_mean, ordinary_period = Q(1), Q(1), Q(1)
    for i in range(30):
        reciprocal = 3*b*joint/(2*(1+1/u))
        rational = reciprocal/(3*b*u)
        point = joint-rational
        width = 3*reciprocal*(point-reciprocal/(3*b))
        unfloored = 2*width-(joint+3*xi)/b
        parent = Q((grid*unfloored)//1, grid)
        assert u < parent <= unfloored < parent+Q(1, grid)
        mean, period = box('ordinary raw', u, 1/reciprocal, width, (parent,), point, rational)
        ordinary_mean, ordinary_period = min(ordinary_mean, mean), min(ordinary_period, period)
        u = parent
    assert u == Q('1.42230357') and ordinary_mean >= xi
    print('r16 ordinary final cutoff', u, 'minimum mean', ordinary_mean,
          'minimum G.38', ordinary_period)
    banks = (('1.65', '1.36', '1.15', '2.200', '1.375'),
             ('2.40', '1.45', '1.04', '2.620', '1.457'),
             ('3.65', '1.66', '.95', '3.656', '1.666'),
             ('4.65', '1.84', '.90', '4.661', '1.850'),
             ('5.10', '1.91', '.88', '5.113', '1.924'))
    for index, parameters in enumerate(banks, start=1):
        parent, ideal, degree, entry, cleanup = map(Q, parameters)
        assert 1 < ideal < u < parent < entry and ideal < cleanup
        rat = 1/(3*degree*b)
        box(f'bank {index} entry', ideal, degree, entry, (parent, ideal),
            (degree*entry/3+rat)/ideal, rat/u)
        box(f'bank {index} cleanup', Q(1), degree, cleanup, (ideal,),
            degree*cleanup/3+rat, rat/u)
        u = parent
    assert u == v and mean_min == Q(25836947, 3825607500)

    z = 3*k*end**2/2
    h = z*(Q(1, 2)+Q(1, 100*bands))
    g = (b+(1+2*h+1/v)/(3*k*b)+3*xi)/(2*b-k/3)
    old, near = r13_old_rows(*map(R13Range.point, (b, k, h, g, v, tau, xi)))
    assert near.lo == near.hi == (2*g-1)*b-3*xi
    sweep = old.pop('roughness sweep')
    assert sweep.lo == sweep.hi == Q(2091, 500)
    rows.update(old)
    rows['small-divisor split batch'] = Q(0)
    step = end/bands
    regular_mass = 3*tau*step
    squared_sum = sum((step*i)**2 for i in range(1, bands))
    last_mass = (Q(2, 3)-regular_mass*squared_sum)/end**2
    assert last_mass > 0
    tail = (bands-1)*regular_mass+last_mass
    rows['shape draws'] = b+xi+tail/3
    screens = []
    for i in range(1, bands+1):
        screens.append(b+xi+tail/3+tau*step*i)
        tail -= regular_mass if i < bands else last_mass
    assert tail == 0 and min(screens) == max(screens)
    rows['private screens'] = screens[0]
    f, x = 1-Q(1, 2*bands), Q('.64')*h
    assert min(f*z-h, h-x, (1-f)*z, 2*h-z, f*z)/bands**2 > 0
    assert min(15, 15*(1+h-z)-33*x) > 0 and z < 1
    rows = {name: R13Range.point(value).hi for name, value in rows.items()}
    assert len(rows) == 28 and max(rows.values()) == rows['ordinary raw'] == Q(49, 25)
    assert sum(value == cap for value in rows.values()) == 1
    assert rows['old near raw'] == Q(17247050074751213, 8806167552000000)
    assert rows['private screens'] == Q(12531765194935696054433, 6399180826214400000000)
    assert max(value for name, value in rows.items() if name.startswith('bank')) == Q(136991921, 70110000)
    assert rows['products and roots'] == Q(287, 170)
    assert Q(998195229059003, 500000000000000)-cap == Q(18195229059003, 500000000000000)
    for name, value in rows.items():
        print('r16 cost upper bound', name, value)

    n = 2**800+37
    mb = n.bit_length()
    d = r06_degree(n, k)
    r15_local_boxes(b, stages, ceil(b*d*mb/k), n, mb, xi)
    r13_rounding(k, b, h, z, bands, v, g, xi, near.hi, joint, (),
                 expected_depths=(312, 313, 323, 325, 326, 326), label='r16 old')
    y_bits = 1+ceil(v*ceil(b*d*mb/k))
    radicand = y_bits*y_bits.bit_length()
    ky = 1+isqrt(radicand-1)
    trials = ceil(Q(101, 100)*ky)
    assert (ky-1)**2 < radicand <= ky**2 and y_bits < n and trials > Q(201, 200)*ky
    assert ky+trials < xi*d*mb/k
    assert 1 < k < 2 and 0 < z < 1 and z/bands**2 > Q(1, 2**26)
    assert min(regular_mass, last_mass)/k > Q(1, 2**14)
    assert z*max(regular_mass, last_mass)/k <= 1
    assert 2**20-26-14 > 6 and 2**19-27 > (12*bands).bit_length()
    assert 2**18-17 > 24*bands
    r16_exclusion()
    print('r16 H.5/H.14 exponents', ky, trials, 'maximum', cap)


R17_START = (
    ('1.52', '1.194', '1.350', '2.140', '1.364'),
    ('2', '1.103', '1.418', '2.434', '1.422'),
    ('2.8', '.991', '1.566', '3.159', '1.570'),
    ('3.7', '.917', '1.737', '4.089', '1.741'),
    ('4.5', '.886', '1.861', '4.804', '1.865'),
    ('5', '.869', '1.936', '5.262', '1.940'),
)


def r17_contact(cap, refine=False):
    # The old search alone at rational cutoff one cannot meet this budget.
    old_height_limit = cap*cap/2-4*cap.sqrt()/3
    assert old_height_limit.hi > 0 and 2/(9*old_height_limit.hi) > cap.hi
    b = 4*cap.sqrt()/(3*(cap+(cap*cap-8*cap.sqrt()/3).sqrt()))
    j = cap-b
    size = 9*b*j*j
    span = R13Range(Q(5), Q('5.84'))

    def cutoff(u):
        z = u/(1+Q(11, 5)*u)
        t = size*z*z
        return t*(Q(66, 25)*t-1)

    assert cutoff(span.lo).lo > span.lo and cutoff(span.hi).hi < span.hi
    for index in range(84):
        left = span.lo+Q(index, 100)
        right = left+Q(1, 100)
        u = R13Range(left, right)
        z = 1/(Q(11, 5)+1/u)
        t = size*z*z
        slope = 2*t*(Q(132, 25)*t-1)/(u*(1+Q(11, 5)*u))
        assert 0 < slope.lo <= slope.hi < Q(1, 2)
        h = Q(6, 5)*t
        g = t*(Q(66, 25)*t-1)
        k = 1/(3*b*j*z)
        rat = j*z/u
        assert min((h-1).lo, (u-h).lo, (h*b-j).lo, ((g-h)*b-j).lo,
                   (b-rat).lo, (g*b*k*k-Q(6, 5)).lo, (Q(15, 4)*k*k*k-1).lo,
                   (36*k/25-j+rat).lo, (25*k/12-j).lo,
                   (3*h-g).lo, (3-h).lo, (8*b-2*(j-rat)).lo) > 0
    v = span
    scale = 2**96
    for _ in range(72 if refine else 48):
        v = R13Range(Q(floor(scale*cutoff(v.lo).lo), scale),
                       Q(ceil(scale*cutoff(v.hi).hi), scale))
    inverse = 1/v
    assert (2-3*(1+2*inverse)/(Q(11, 5)+inverse)-2/size).lo > Q('.09')
    assert size.hi/2 < v.lo and (3*b-cap).lo > 0 and (cap-2*b).lo > 0
    t = (2*b*j-Q(2, 3)*(2*cap*(1+1/v)).sqrt()).sqrt()
    sqrt2 = R13Range.point(2).sqrt()
    slope = 2*sqrt2/3-4/(9*t*t*t)
    assert slope.hi < 0 and (-1-slope*(cap-2*b)/t).hi < Q('-.7')
    if not refine:
        k = (2*(1+1/v)/cap).sqrt()
        height = 3*k*t*t/4
        g = (1+j/b)/2
        rows, _ = r13_old_rows(b, k, height, g, v, sqrt2, Q(0))
        assert max(R13Range.point(x).hi for name, x in rows.items()
                   if name not in ('old near raw', 'roughness sweep')) < cap.lo
        assert (j-sqrt2*t).lo > 0 and (15*(1-height)-33*Q('.64')*height).lo > 0
        assert (j/b).lo > Q('1.36') and (9*b*j/2-1/b).lo > 0
        for i in range(36):
            u = R13Range(1+Q(i, 100), 1+Q(i+1, 100))
            k = 2*(1+1/u)/(3*b*j)
            g = 3*j/(2*k)
            point = j/2+1/(3*k*b)
            assert min((g-1).lo, (Q(15, 4)*k*k*k-1).lo, (1+1/u-Q(6, 5)).lo,
                       (36*k/25-point).lo, (25*k/12-j).lo, (b-j+point).lo) > 0
        u = Q('1.36')
        for values in R17_START:
            v, k, h, entry, cleanup = map(Q, values)
            assert 1 < h < u < v < entry and h < cleanup
            rat = 1/(3*k*b*u)
            assert (b-rat).lo > 0 and Q(15, 4)*k**3 > 1
            for g, y, debit in ((entry, h, v+h), (cleanup, Q(1), h)):
                point = (k*g/3+rat*u)/y
                loss = point+rat
                assert min((j-loss).lo, ((2*g-debit)*b-loss).lo,
                           (g*b*k*k-Q(6, 5)).lo, (8*b*y-2*point).lo,
                           3*y-g, (36*k/25-point).lo, (25*k/12-loss).lo) > 0
            u = v
    return j-2/(9*t*t)-2*sqrt2*t/3


def r17_rational_witness(tight):
    if tight:
        cap, b, old_k, end, v = map(Q, ('1.955393695276216', '.823894452002228644954502',
            '1.094562737612830159885295', '.661516828066160552720621',
            '5.83611366502494976316034'))
        scalar, xi = map(Q, ('.707106781186547524401', '1e-23'))
        bands, tiers, bank_count, grid = 2**65, 215, 37, 10**30
    else:
        cap, b, old_k, end, v = map(Q, ('1.9554', '.823885', '1.09458', '.661500', '5.835'))
        scalar, xi = map(Q, ('.70710679', '1e-9'))
        bands, tiers, bank_count, grid = 2**20, 100, 11, 10**14
    n = 2**800+37
    mb = n.bit_length()
    eb = ceil(b*r06_degree(n, old_k)*mb/old_k)
    j = cap-b-2*xi
    rows = {}
    stages = []
    mean_margins, period_margins = [], []

    def box(k, width, output, debits, rational):
        point = (k*width/3+1/(3*k*b))/output
        area = (2*width-sum(debits))*b
        joint = point+rational
        period = (15*width*b/k-18/k**3)/32
        mean = area-joint-2*xi
        assert min(width-output, width-1, b-rational, area-rational, mean, period,
                   Q(15, 4)-1/k**3, Q(36, 25)*k-point-xi,
                   Q(25, 12)*k-joint-xi, 3*output-width, 8*output*b-2*point) > 0
        stages.append((output, k, width, point, rational, debits))
        return b+joint+2*xi, mean, period

    u = Q(1)
    for _ in range(tiers):
        inverse_k = 3*b*j*u/(2*(1+u))
        width = 3*j*inverse_k/2
        raw_parent = 2*width-(j+3*xi)/b
        parent = Q(floor(raw_parent*grid), grid)
        assert u < parent <= raw_parent < parent+1/Q(grid)
        raw, mean, _ = box(1/inverse_k, width, Q(1), (parent,), inverse_k/(3*b*u))
        assert raw == cap and mean >= xi
        u = parent
    rows['ordinary raw'] = cap
    assert u == Q('1.361633844721269273628687634027' if tight else '1.37317872587874')
    for i in range(bank_count):
        if tight and i < len(R17_START):
            parent, k, h, entry, cleanup = map(Q, R17_START[i])
        else:
            eta = Q('1e-22' if tight else '1e-6')
            omega = xi if tight else Q('1e-7')
            k = (Q(11, 5)+1/u)/(3*b*j)+eta
            if not tight and i < 2:
                k = Q(('1.182', '1.055')[i])
            rat = 1/(3*k*b)
            cleanup = 3*(j-rat*(1+1/u))/k-omega
            h = (cleanup if tight else min(u, cleanup, 2*cleanup-(j+3*xi)/b))-eta
            entry = 3*((j-rat/u)*h-rat)/k-omega
            raw_parent = (entry if tight else min(entry, 2*entry-h-(j+3*xi)/b))-eta
            mesh = grid if tight else 10**6
            parent = min(v, Q(floor(mesh*raw_parent), mesh))
            if i == bank_count-1:
                assert parent == v and Q(floor(mesh*raw_parent), mesh) >= v
        assert 1 < h < u < parent < entry and h < cleanup and (parent == v) == (i == bank_count-1)
        rational = 1/(3*k*b*u)
        for role, width, output, debits in (('entry', entry, h, (parent, h)),
                                              ('cleanup', cleanup, Q(1), (h,))):
            charge, mean, period = box(k, width, output, debits, rational)
            rows[f'bank {i+1} {role}'] = charge
            mean_margins.append(mean)
            period_margins.append(period)
        u = parent
    assert min(mean_margins) > xi and min(period_margins) > xi
    if not tight:
        assert min(mean_margins) == Q(172857, 200000000000)
    assert tiers+bank_count == (252 if tight else 111)
    prefix_power = 297 if tight else 130
    assert 2**(prefix_power-tiers-2*bank_count) >= tiers+bank_count+1

    z = 3*old_k*end*end/2
    height = (Q(1, 2)+Q(1, 100*bands))*z
    rat = 1/(3*old_k*b)
    fit = (b+rat*(1+2*height+1/v)+3*xi)/(2*b-old_k/3)
    assert 2*scalar**2 > 1
    old, near = r13_old_rows(*map(R13Range.point, (b, old_k, height, fit, v, 2*scalar, xi)))
    del old['roughness sweep']
    rows.update(old)
    rows['small divisor split batch'] = Q(0)
    assert (2*fit-1)*b-near.hi == 3*xi
    step = end/bands
    regular = 6*scalar*step
    squared_sum = step**2*(bands-1)*bands*(2*bands-1)/6
    last = (Q(2, 3)-regular*squared_sum)/end**2
    assert min(regular, last) > 0
    rows['shape draws'] = b+xi+((bands-1)*regular+last)/3
    rows['private screens'] = b+xi+last/3+2*scalar*end
    assert rows['private screens']-rows['shape draws'] == 2*scalar*step
    f = 1-Q(1, 2*bands)
    assert min(f*z-height, height-Q('.64')*height, (1-f)*z, 2*height-z, 1-z,
               15*(1+height-z)-33*Q('.64')*height) > 0
    assert len(rows) == (92 if tight else 40)
    bounds = {name: R13Range.point(row).hi for name, row in rows.items()}
    assert max(bounds.values()) == cap
    assert [name for name, bound in bounds.items() if bound == cap] == ['ordinary raw']

    r15_local_boxes(b, stages, eb, n, mb, xi)
    r13_rounding(old_k, b, height, z, bands, v, fit, xi, near.hi, j, (),
                 expected_depths=(247, 248, 323, 325, 326, 326) if tight
                 else (302, 303, 323, 325, 326, 326), label="r17 old")
    y_bits = 1+ceil(v*eb)
    radicand = y_bits*y_bits.bit_length()
    ky = 1+isqrt(radicand-1)
    assert (ky-1)**2 < radicand <= ky**2 and y_bits < n
    assert ky+ceil(Q(101, 100)*ky) < xi*r06_degree(n, old_k)*mb/old_k
    s = 2**74 if tight else 2**28
    min_z_bits = 132 if tight else 42
    min_mass_bits = 67 if tight else 22
    assert z/bands**2 > Q(1, 2**min_z_bits)
    assert min(regular, last)/old_k > Q(1, 2**min_mass_bits)
    assert z*max(regular, last)/old_k <= 1
    assert s-min_z_bits-min_mass_bits > 6
    assert s//2-min_z_bits-1 > (12*bands).bit_length()
    assert s//4-(min_z_bits+min_mass_bits+1)//2-2 > 24*bands
    print('r17 witness', cap, 'rows', len(rows),
          'least bridge mean and period in xi units',
          floor(min(mean_margins)/xi), floor(min(period_margins)/xi))
    for name, value in bounds.items():
        print('r17 cost', name, value)
    return cap


def verify_round_seventeen():
    low, high = map(Q, ('1.955393695276215', '1.955393695276216'))
    r17_contact(R13Range(low, high))
    for endpoint, a, z in ((low, -31485, -31484), (high, 2562, 2563)):
        residual = r17_contact(R13Range.point(endpoint), refine=True)*10**19
        assert a < residual.lo <= residual.hi < z
        print('r17 signed residual in 1e-19 units', a, z)
    assert r17_rational_witness(False) == Q(9777, 5000)
    assert r17_rational_witness(True) == high == Q(244424211909527, 125000000000000)
    assert Q(49, 25)-high == Q(575788090473, 125000000000000)
    cap, base, v = map(Q, ('1.95539', '.823901486', '5.8362'))
    joint = cap-base
    size = 9*base*joint**2
    end = 1/(Q(11, 5)+1/v)
    assert cap/3 < base < cap/2 and 9*(base*joint)**2 < 4*cap
    assert size/2 < v and 2-3*(1+2/v)*end-2/size > Q('.09')
    assert size*end**2*(Q(66, 25)*size*end**2-1) < Q('5.83601') < v
    height = (2*base*joint-Q(2, 3)*R13Range.point(2*cap*(1+1/v)).sqrt()).sqrt()
    sqrt2 = R13Range.point(2).sqrt()
    slope = 2*sqrt2/3-4/(9*height*height*height)
    assert slope.hi < 0 and (-1-slope*(cap-2*base)/height).hi < Q('-.7')
    assert (joint-2/(9*height*height)-2*sqrt2*height/3).hi < -Q('1e-5')
    assert 2*(Q(3, 5)-1)+2*Q(1, 50)+Q(1, 2) == -Q(13, 50)
    assert 1-Q(13, 50) < Q(5, 6)


def r18_old_costs(base, degree, terminal, slack, elliptic, bands, cutoff, top_ratio,
                  local_roots=False):
    assert 2*elliptic**2 > 1
    z = 3*degree*terminal**2/2
    height = z*(Q(1, 2)+Q(1, 100*bands))
    child = top_ratio*height
    rational = 1/(3*degree*base)
    width = (base+rational*(1+2*height+Q(1, cutoff))+3*slack)/(2*base-degree/3)
    near_point = degree*width/3+(1+2*height)*rational
    far_point = degree*SLOPE/(3*Q('.32'))
    top_point = degree/(3*top_ratio)
    near_joint = near_point+rational/cutoff
    far_joint = far_point+(1+SLOPE*child)*rational
    top_joint = top_point+rational
    area = (2*width-1)*base
    epsilon = Q(1, 512) if local_roots else Q(1, 32)
    root_charge = (2+Q('.32') if local_roots else 3)*child
    assert area-near_joint == 3*slack
    assert min(near_point-max(far_point, top_point), near_joint-max(far_joint, top_joint),
               area-(1+SLOPE*child)*rational, base-rational/cutoff, width-1,
               Q('.32')*(width+(1+2*height)/(degree**2*base))-SLOPE,
               SLOPE-Q('.32'), 2*SLOPE-1, height-SLOPE*child, 2*height-root_charge,
               Q(1, 2)-height, Q(15, 4)-(1+2*height)/degree**3,
               (Q(1, 2)-epsilon)*(1-height)-(1+epsilon)*child,
               15-33*child, 2*height/degree**3+width*base/degree,
               15*((1+2*height)/degree**3+width*base/degree)-33/degree**3,
               Q(36, 25)*degree-near_point-slack,
               Q(25, 12)*degree-near_joint-slack) > 0

    step = terminal/bands
    mass = 3*(2*elliptic)*step
    sum_interior_squares = step**2*((bands-1)*bands*(2*bands-1)//6)
    last = (Q(2, 3)-mass*sum_interior_squares)/terminal**2
    assert min(mass, last) > 0
    assert Q(3, 2)*(mass*sum_interior_squares+last*terminal**2) == 1
    shape = base+slack+((bands-1)*mass+last)/3
    private = base+slack+last/3+2*elliptic*terminal
    assert private-shape == 2*elliptic*step
    assert mass/3 == 2*elliptic*step
    pad = base+2*slack
    rows = {
        'old near raw': pad+near_joint, 'old far raw': pad+far_joint,
        'old top raw': pad+top_joint, 'old near recognition': pad+near_point,
        'old far recognition': pad+far_point+Q('2.01')*upper_sqrt(2*Q('.32')*child/(3*degree)),
        'old top recognition': pad+top_point+2*elliptic*upper_sqrt(2*child/(3*degree)),
        'shape draws': shape, 'private screens': private, 'admissions': base+slack,
        'small prime table': base, 'small-divisor split batch': Q(0),
        'bank setup and short probes': Q(0), 'retained signs': base, 'expanded signs': 2*base,
        'assembly': 2*base, 'dependence': 2*base, 'products and roots': Q(35, 17)*base,
    }
    return rows, height, z, width, near_joint, mass, last


def r18_cutoffs(cap, base, slack, cutoff, denominator, depth, first):
    joint = cap-base-2*slack
    degree = 4/(3*base*joint)
    rational = 1/(3*degree*base)
    slope, intercept = 3*(joint-rational)/degree, -3*rational/degree
    assert slope > 1
    assert min(slope+intercept-slack,
               2*(slope+intercept)-(joint+3*slack)/base) > 1+Q(1, denominator)
    levels, child = [], Q(1)
    for _ in range(depth):
        width = slope*child+intercept
        target = min(width-slack, 2*width-(joint+3*slack)/base)
        floored = Q(floor(target*denominator), denominator)
        parent = min(floored, cutoff)
        assert 0 <= target-floored < Q(1, denominator)
        assert child < parent < width and parent < 2*child
        levels.append((width, child, parent, parent))
        child = parent
    assert levels[0][2] == first and levels[-1][2] == cutoff
    return degree, levels+[(slope*cutoff+intercept, cutoff, cutoff, 2*cutoff)]


def r18_local_boxes(cap, base, xi, k, boxes, eb, n, cutoff):
    mb = n.bit_length()
    d = r06_degree(n, k)
    lo_m, hi_m = Q(n-1, d)-1, Q(n, d)
    assert (d-2)**3*mb < k**3*n <= d**3*mb and d % 2
    gaussian = 4*isqrt(d)*eb
    height = hi_m+gaussian+32*(mb+d)
    scale = Q(d*mb)/k
    assert height < Q(15, 4)*d*d*mb
    minimum = {}
    rows = {}
    for i, (width, child, parent, debit) in enumerate(boxes):
        point = (k*width/3+1/(3*k*base))/child
        rational = 1/(3*k*base)
        joint = point+rational
        assert joint == cap-base-2*xi
        margins = {
            'mean after both allowances': (2*width-debit)*base-joint-2*xi,
            'rational variance': (2*width-debit)*base-rational,
            'G.32': width*base/k,
            'G.38': (15*(1+width*base*k**2)-33)/(32*k**3),
            'height': Q(15, 4)-1/k**3,
            'point floor': Q(36, 25)*k-point-xi,
            'joint floor': Q(25, 12)*k-joint-xi,
            'unit mask': base-rational,
            'radius deletion': 8*child*base-2*point,
            'width ratio': 2*child-width,
        }
        assert min(margins.values()) > 0
        for name, gap in margins.items():
            minimum[name] = min(gap, minimum.get(name, gap))
        w = ceil(width*eb)
        w_child, w_parent = ceil(child*eb), ceil(parent*eb)
        charged = w_parent if debit == parent else w_parent+w_child
        assert w > max(w_child, w_parent)+6 and max(w, ceil(cutoff*eb))+3 < lo_m
        assert 3*ceil(cutoff*eb)+2*w+100*mb < gaussian < lo_m
        assert 2*(height+d*w) < n-1
        endpoint = lo_m+d*(w-1)-16*(charged+mb+d)
        period = hi_m+3*w+charged+8
        assert endpoint > period and 15*endpoint > 33*period+32*d
        finite_point = k*(height+d*w)/(3*d*w_child)
        finite_rational = rational*(1+(w+1)/lo_m)
        assert finite_point < point+xi and finite_point+finite_rational < joint+xi
        assert 2*w-charged-ceil((joint+xi)*scale) > xi*scale
        rows['entry raw' if debit != parent else f'ideal {i+1} raw'] = base+2*xi+joint
    assert minimum['mean after both allowances'] > xi
    print('r18 minimum margins', {name: str(gap) for name, gap in minimum.items()})
    return rows


def verify_round_eighteen():
    witnesses = (
        ('1.9465', '.84250', '.976', '.737', '1e-8', '.70710679', '.64',
         2**18, 1024, 10**8, 22, '1.00003222', 26, (305, 306, 323, 325, 326, 326),
         '104622696967287712577247563/53749856821271592960000000',
         '793495304861405339/407665049600000000', '1111711909527/125000000000000'),
        ('1.946435', '.84262530', '.9982', '.73802', '1e-11', '.707106782', '.66',
         2**25, 2**20, 10**12, 40, '1.000000078526', 33, (296, 297, 323, 325, 326, 326),
         '671424376907132099611629442851808519943/344951924556377285355110400000000000000',
         '2583270988822330716659186461/1327185332391116800000000000',
         '1119836909527/125000000000000'),
    )
    n = 2**800+37
    previous = Q(244424211909527, 125000000000000)
    for (cap, base, k, terminal, xi, elliptic, ratio, bands, cutoff, grid, depth,
         first, tuple_power, old_depths, private, near, gain) in witnesses:
        cap, base, k, terminal, xi, elliptic, ratio, cutoff, first = map(Q, (
            cap, base, k, terminal, xi, elliptic, ratio, cutoff, first))
        rows, h, z, width, near_joint, mass, last = r18_old_costs(
            base, k, terminal, xi, elliptic, bands, cutoff, ratio)
        assert rows['private screens'] == Q(private) and rows['old near raw'] == Q(near)
        assert cap > rows['private screens'] > max(
            value for name, value in rows.items() if name != 'private screens')
        da, boxes = r18_cutoffs(cap, base, xi, cutoff, grid, depth, first)
        scale = Q(r06_degree(n, k)*n.bit_length())/k
        eb = ceil(base*scale)
        aux_rows = r18_local_boxes(cap, base, xi, da, boxes, eb, n, cutoff)
        assert len(aux_rows) == depth+1 and set(aux_rows.values()) == {cap}
        assert previous-cap == Q(gain)
        r13_rounding(k, base, h, z, bands, cutoff, width, xi, near_joint, Q(0), (),
                     expected_depths=old_depths, label='r18 old', top_ratio=ratio)

        s = 2**tuple_power
        z_bits = 2*bands.bit_length()+1
        mass_bits = bands.bit_length()
        assert z/bands**2 > Q(1, 2**z_bits)
        assert min(mass, last)/k > Q(1, 2**mass_bits) and z*max(mass, last)/k <= 1
        assert s-z_bits-mass_bits > 6
        assert s//2-z_bits-1 > (12*bands).bit_length()
        assert s//4-(z_bits+mass_bits+1)//2-2 > 24*bands
        y_bits = 1+ceil(cutoff*eb)
        radicand = y_bits*y_bits.bit_length()
        ec = 1+isqrt(radicand-1)
        assert y_bits < n and ec+ceil(Q(101, 100)*ec) < xi*scale
        for name, value in rows.items():
            print('r18', cap, name, value)
        print('r18', cap, 'binding raw boxes', len(aux_rows))

    excluded = Q(38928553, 20000000)
    budget = R13Range.point(excluded)
    max_t2 = budget*budget/2-4*budget.sqrt()/3
    assert max_t2.lo > 0 and 2/(9*max_t2.hi) > excluded
    base = (budget-(budget*budget-8*budget.sqrt()/3).sqrt())/2
    assert 0 < base.lo <= base.hi < excluded/2
    t0 = (2*base*(budget-base)-2*(2*budget).sqrt()/3).sqrt()
    twice_root_two = 2*R13Range.point(2).sqrt()
    private = 2/(9*t0*t0)+twice_root_two*t0/3
    slope = -4/(9*t0*t0*t0)+twice_root_two/3
    assert (budget-base-private).hi < -Q('2e-8') and slope.hi < 0
    assert (-1-slope*(budget-2*base)/t0).hi < -Q('.94')
    assert cap == Q(389287, 200000) and cap-excluded == Q(147, 20000000)
    print('r18 excluded', excluded, 'witness', cap, 'gap', cap-excluded)


def r19_contact(c):
    root2 = R13Range.point(2).sqrt()
    rootc = c.sqrt()
    b = (c-(c*c-8*rootc/3).sqrt())/2
    t = ((4-2*root2)*rootc/3).sqrt()
    return b, t, c-b-2/(9*t*t)-2*root2*t/3


def r19_limit(low, high):
    assert r19_contact(R13Range.point(low))[2].hi < 0
    assert r19_contact(R13Range.point(high))[2].lo > 0
    c = R13Range(low, high)
    b, t, _ = r19_contact(c)
    a = R13Range.point(2).sqrt()
    k = (2/c).sqrt()
    j = c-b
    assert 0 < b.lo < b.hi < low/2
    slope = 2*a/3-4/(9*t*t*t)
    assert slope.hi < 0 and (-1-slope*(c-2*b)/t).hi < -Q('.94')
    flat_limit = c*c/2-4*c.sqrt()/3
    assert flat_limit.lo > 0 and 2/(9*flat_limit.hi) > high
    h = a-1
    r, q = Q('.32'), Q('.7')
    x = q*h
    rat = 1/(3*k*b)
    width = (b+(1+2*h)*rat)/(2*b-k/3)
    far = k*SLOPE/(3*r)
    top = k/(3*q)
    nonbinding = (
        far+(1+SLOPE*x)*rat, far+Q('2.01')*(2*r*x/(3*k)).sqrt(),
        top+rat, top+t*R13Range.point(q).sqrt(), b, Q(18, 17)*b,
    )
    assert max(bound.hi for bound in nonbinding) < j.lo
    assert ((2-(2+r)*q)*h).lo > Q('.15')
    assert ((255*(1-h)-513*x)/512).lo > Q('.0012')
    guards = (
        15-33*x, Q(1, 2)-h, Q(15, 4)-(1+2*h)/(k*k*k),
        width-1, h-SLOPE*x, 2*h/(k*k*k)+width*b/k,
        15*(1+2*h+width*b*k*k)-33,
        (2*width-1)*b-(1+SLOPE*x)*rat,
        r*(width+(1+2*h)/(k*k*b))-SLOPE,
        Q(36, 25)*k-j, Q(25, 12)*k-j, j-a*t,
    )
    assert min(gap.lo for gap in guards) > 0
    aux_k = 4/(3*b*j)
    aux_start, aux_slope = 3*j/(2*aux_k), 9*j/(4*aux_k)
    aux_guards = (
        aux_start-1, aux_slope-1, 2-aux_slope, 2*c/j-1,
        15*(1+aux_start*b*aux_k*aux_k)-33, Q(15, 4)-1/(aux_k*aux_k*aux_k),
        b-j/4, 8*b-3*j/2, Q(36, 25)*aux_k-3*j/4, Q(25, 12)*aux_k-j,
    )
    assert min(gap.lo for gap in aux_guards) > 0
    print('r19 isolated contact', low, high)


def r19_witness(tight):
    if tight:
        cap, b, k, t, xi, elliptic, q = map(Q, (
            '1.946427657089793', '.842642213371009990601261',
            '1.013668298044794996773370', '.738131251976306480604599',
            '1e-22', '.707106781186547524401', '.70',
        ))
        v, grid, depth = 2**65, 10**25, 112
        first = Q('1.0000000000000005479965838')
    else:
        cap, b, k, t, xi, elliptic, q = map(Q, (
            '1.94643271', '.84263054603', '.99834919867', '.73802843194',
            '1e-12', '.7071067812', '.659973337',
        ))
        v, grid, depth = 2**34, 10**16, 59
        first = Q('1.0000000173403749')
    n = 2**800+37
    mb, d = n.bit_length(), r06_degree(n, k)
    scale = Q(d*mb)/k
    eb = ceil(b*scale)
    rows, h, z, width, near, mass, last = r18_old_costs(
        b, k, t, xi, elliptic, v, v, q, local_roots=tight)
    if tight:
        ordering = ('private screens', 'old near raw', 'old near recognition',
                    'shape draws', 'old top recognition')
        assert all(rows[x] > rows[y] for x, y in zip(ordering, ordering[1:]))
        assert max(rows.values()) == rows[ordering[0]]
    else:
        assert max(rows.values()) == rows['old top recognition']
    assert cap-max(rows.values()) > (Q('1.8e-16') if tight else Q('5e-9'))
    degree, boxes = r18_cutoffs(cap, b, xi, v, grid, depth, first)
    aux = r18_local_boxes(cap, b, xi, degree, boxes, eb, n, v)
    assert len(aux) == depth+1 and set(aux.values()) == {cap}
    epsilon = Q(1, 512) if tight else Q(1, 32)
    old_depth = r13_rounding(k, b, h, z, v, v, width, xi, near, Q(0), (),
                             expected_depths=None, label='r19 old',
                             top_ratio=q, top_epsilon=epsilon)

    # Monotonicity places the maximal rounded root moduli on the last path.
    log_m_lower = (n-1)//d-1
    log_m_upper = Q(n, d)
    first = floor(q*h*log_m_upper)
    second = eb+floor(Q('.32')*(first-eb))
    cushion = 20*(old_depth+2+depth+10)**6*d*mb
    root_cost = 2*first+second if tight else 3*first
    log_sigma_lower = 2*floor(h*log_m_lower)
    assert log_sigma_lower-root_cost > cushion
    assert log_sigma_lower-2*ceil(h*log_m_upper)+10*(mb-1) >= 9*(mb-1)
    if tight:
        first_lower = floor(q*h*log_m_lower)
        assert 2*ceil(h*log_m_upper)+10*mb < 3*first_lower
    s = 2**(v.bit_length()+7)
    z_bits, mass_bits = 2*v.bit_length()+1, v.bit_length()
    assert z/v**2 > Q(1, 2**z_bits)
    assert min(mass, last)/k > Q(1, 2**mass_bits) and z*max(mass,last)/k <= 1
    assert s-z_bits-mass_bits > 6 and s//2-z_bits-1 > (12*v).bit_length()
    assert s//4-(z_bits+mass_bits+1)//2-2 > 24*v
    bits = 1+ceil(v*eb)
    radicand = bits*bits.bit_length()
    ec = 1+isqrt(radicand-1)
    assert bits < n and ec+ceil(Q(101, 100)*ec) < xi*scale
    for name, row in rows.items():
        print('r19', cap, name, row)
    print('r19', cap, 'binding raw boxes', len(aux))
    return cap


def verify_round_nineteen():
    low, high = map(Q, ('1.946427657089792', '1.946427657089793'))
    r19_limit(low, high)
    assert r19_witness(False) == Q(194643271, 10**8)
    assert r19_witness(True) == high
    assert Q(389287, 200000)-high == Q(7342910207, 10**15)


def verify_round_twenty():
    cap = Q(1946427657089792817269, 10**21)
    previous = Q(1946427657089793, 10**15)
    b, old_k, terminal, elliptic = map(Q, (
        '.842642213371009990601261', '1.013668298044794996773370',
        '.738131251976306480604599', '.707106781186547524401',
    ))
    xi, ratio = Q(1, 10**22), Q(7, 10)
    cutoff, mesh = 2**65, 10**25
    rows, height, z, old_width, near, mass, last = r18_old_costs(
        b, old_k, terminal, xi, elliptic, cutoff, cutoff, ratio, local_roots=True)
    private = rows['private screens']
    assert private == max(rows.values())
    assert Q(267, 10**24) < cap-private < Q(268, 10**24)
    assert previous-cap == Q(182731, 10**21)

    # Compute the cutoff recurrence on integer mesh indices. Keep both
    # prescribed-prime deductions in the entry's area and rounded periods.
    joint = cap-b-2*xi
    degree = 4/(3*b*joint)
    rational = 1/(3*degree*b)
    assert 4*rational == joint

    def width(y):
        return 3*((joint-rational)*y-rational)/degree

    assert 1 < width(2)-width(1) < 2
    assert min(width(1)-xi, 2*width(1)-(joint+3*xi)/b) > 1+Q(1, mesh)
    m = mesh
    boxes = []
    while m < cutoff*mesh:
        y = Q(m, mesh)
        g = width(y)
        width_ceiling = floor(mesh*(g-xi))
        area_ceiling = floor(mesh*(2*g-(joint+3*xi)/b))
        next_m = min(cutoff*mesh, width_ceiling, area_ceiling)
        assert next_m > m and len(boxes) < 119
        parent = Q(next_m, mesh)
        boxes.append((g, y, parent, parent))
        m = next_m
    assert len(boxes) == 119
    assert boxes[0][2] == Q(2000000000000000000086053, 2*10**24)
    assert boxes[-1][2] == cutoff and boxes[-2][2] < cutoff
    boxes.append((width(cutoff), Q(cutoff), Q(cutoff), Q(2*cutoff)))
    area_surpluses = []
    for i, (g, y, parent, debit) in enumerate(boxes, 1):
        assert parent < min(2*y, g) and 0 < y <= parent
        area_surpluses.append((2*g-debit)*b-joint-2*xi)
        print('r20 box', i, y, parent, g)
    assert Q('1.00007')*xi < min(area_surpluses) < Q('1.00008')*xi

    n = 2**800+37
    mb, d = n.bit_length(), r06_degree(n, old_k)
    scale = Q(d*mb)/old_k
    eb = ceil(b*scale)
    aux = r18_local_boxes(cap, b, xi, degree, boxes, eb, n, cutoff)
    assert len(aux) == 120 and set(aux.values()) == {cap}
    old_depth = r13_rounding(
        old_k, b, height, z, cutoff, cutoff, old_width, xi, near, Q(0), (),
        expected_depths=None, label='r20 old', top_ratio=ratio, top_epsilon=Q(1, 512))
    moment = (old_depth+2+len(boxes)-1+10)**3
    log_m_lower, log_m_upper = (n-1)//d-1, Q(n, d)
    first = floor(ratio*height*log_m_upper)
    second = eb+floor(Q(8, 25)*(first-eb))
    assert 2*floor(height*log_m_lower)-2*first-second > 20*moment**2*d*mb
    assert 2*ceil(height*log_m_upper)+10*mb+4 < 3*floor(ratio*height*log_m_lower)
    assert Q(255, 512)*(1-height)-Q(513, 512)*ratio*height > Q('.0012')
    assert 2*height-(2+Q(8, 25))*ratio*height > Q('.15')

    # The least positive band endpoint is at i=1, and all interior masses
    # coincide. These integer inequalities cover the entire private grid.
    z_bits, mass_bits = 2*cutoff.bit_length()+1, cutoff.bit_length()
    s = 2**(mass_bits+7)
    assert z/cutoff**2 > Q(1, 2**z_bits)
    assert min(mass, last)/old_k > Q(1, 2**mass_bits)
    assert z*max(mass, last)/old_k <= 1
    assert s-z_bits-mass_bits > 6
    assert s//2-z_bits-1 > (12*cutoff).bit_length()
    assert s//4-(z_bits+mass_bits+1)//2-2 > 24*cutoff
    y_bits = 1+ceil(cutoff*eb)
    ec = 1+isqrt(y_bits*y_bits.bit_length()-1)
    assert y_bits < n and ec+ceil(Q(101, 100)*ec) < xi*scale

    inflation, price = Q(1, 200), Q(109, 100)
    conditional_rows = (max(b, previous-b), b+inflation+price,
                        2*b+inflation, Q(35, 17)*(b+inflation))
    assert max(conditional_rows) == Q(1937642213371009990601261, 10**24) < Q(97, 50)
    assert max(previous-b+b, 2*b, Q(35, 17)*b) == previous
    assert 1-Q(443, 500)**2 == Q(53751, 250000)
    contact_low, contact_high = map(Q, ('1.946427657089792817254',
                                        '1.946427657089792817255'))
    assert contact_high < cap
    r19_limit(contact_low, contact_high)
    for name, value in rows.items():
        print('r20 old', name, value)
    print('r20 private headroom', cap-private)
    print('r20 public-sampler conditional rows', *(str(row) for row in conditional_rows))
    print('r20 fixed', cap, 'gain', previous-cap, 'binding boxes', len(aux))


def verify_round_twenty_one():
    cap, base, old_degree, top, xi, scalar, ratio = map(
        Q, ('1.946', '.844', '1.014', '.7375', '1e-8', '.70710679', '.70'))
    n, grid, bands, prefix, cutoff = 2**800+37, 10**10, 2**18, 249615, 2**20
    old_cap = Q(1946427657089792817269, 10**21)
    assert old_cap-cap == Q(427657089792817269, 10**21)
    assert 2*scalar**2 > 1

    # Reuse the previous checker's unchanged old-field formulas only.
    # Rebuild the private rows from the occupied prefix, without the old mass.
    rows, height, z, width, near, _, _ = r18_old_costs(
        base, old_degree, top, xi, scalar, bands, cutoff, ratio, local_roots=True)
    step = top/bands
    harvest_step = 2*scalar*step
    mass = 3*harvest_step
    squares = sum(i*i for i in range(1, prefix+1))
    theta = (1-Q(3, 2)*mass*step**2*squares)/(Q(3, 2)*top**2)
    assert theta == Q(6118291673720666654465712701, 18812436363452035891200000000)
    assert 0 < mass < theta and Q(3, 2)*mass*step**2*squares+Q(3, 2)*theta*top**2 == 1
    mu = z*theta/(2*old_degree)
    assert 0 < mu == Q(6118291673720666654465712701, 46116860184273879040000000000) < Q(1, 2)

    lo, hi = 0, 2**30
    while hi-lo > 1:
        mid = (lo+hi)//2
        if Q(mid, 2**30)**3 <= mu:
            lo = mid
        else:
            hi = mid
    assert hi == 547633515 and Q(lo, 2**30)**3 < mu < Q(hi, 2**30)**3
    timeout = Q('1.947')*Q(hi, 2**30)
    # The r20 rate at the outward cube-root bound still leaves fixed slack.
    assert timeout-old_cap*Q(hi, 2**30) > Q('0.00029')
    pre_residual = base+xi+theta/3
    rows['shape draws'] = pre_residual+prefix*harvest_step
    rows['private screens'] = rows['shape draws']+harvest_step
    rows['residual factorization'] = pre_residual+timeout
    assert rows['private screens'] == Q(549007039192826653547431029553, 282186545451780538368000000000)
    assert rows['residual factorization'] == Q(109794513248801028838257189437, 56437309090356107673600000000)
    assert rows['residual factorization'] < rows['private screens'] < cap
    assert rows['private screens'] == max(rows.values())
    assert rows['old near raw'] == Q(26176445425456373909, 13456834560000000000)

    # The gate acts on both exact quotients before spending either slice.
    for left, right, allowed in ((-77, 91, True), (-77, 119, False),
                                 (-187, 91, False), (-78, 91, False)):
        quotients = [divmod(abs(value), divisor) for value, divisor in ((left, 7), (right, 7))]
        queued = [q for q, _ in quotients] if all(r == 0 and 1 <= q <= 13 for q, r in quotients) else []
        assert len(queued) == 2*allowed

    degree, boxes = r18_cutoffs(cap, base, xi, cutoff, grid, 33, Q(5002329483, 5000000000))
    assert boxes[-3][2] < cutoff == boxes[-2][2]
    assert all(g < 2*y for g, y, _, _ in boxes)
    joint = cap-base-2*xi
    least_area = min((2*g-debit)*base-joint-2*xi for g, _, _, debit in boxes)
    assert least_area == Q(125032220801552784317481, 12500000000000000000000000000000)
    assert least_area > xi
    d, mb = r06_degree(n, old_degree), n.bit_length()
    scale = Q(d*mb)/old_degree
    eb = ceil(base*scale)
    auxiliary = r18_local_boxes(cap, base, xi, degree, boxes, eb, n, cutoff)
    assert len(auxiliary) == 34 and set(auxiliary.values()) == {cap}
    depth = r13_rounding(old_degree, base, height, z, bands, cutoff, width, xi, near, Q(0), (),
                         expected_depths=None, label='r21 old', top_ratio=ratio, top_epsilon=Q(1, 512))
    assert depth == 327
    moment = (depth+2+33+10)**3
    m_lo, m_hi = Q(n-1, d)-1, Q(n, d)
    y1 = floor(ratio*height*m_hi)
    y2 = eb+floor(Q(8, 25)*(y1-eb))
    assert 2*floor(height*m_lo)-2*y1-y2 > 20*moment**2*d*mb
    assert 2*ceil(height*m_hi)+10*mb+4 < 3*floor(ratio*height*m_lo)
    assert 2*height-(2+Q(8, 25))*ratio*height > Q('.15')
    assert Q(255, 512)*(1-height)-Q(513, 512)*ratio*height > Q('.0012')
    y_bits = 1+ceil(cutoff*eb)
    ec = 1+isqrt(y_bits*y_bits.bit_length()-1)
    assert y_bits < n and ec+ceil(Q(101, 100)*ec) < xi*scale

    # At n=2**s, d is between 2**(s/4) and 2**(s/2) by the
    # odd-degree rule. Lower-bound every e and every b(t) in exponent units.
    s = 2**26
    assert s % 4 == 0 and Q(1, 2) < old_degree < 2 and s//4 > (s+1).bit_length()+4
    z_bits, alpha_bits = 38, 18
    assert Q(1, 2**z_bits) < z/bands**2 < z < 1
    assert Q(1, 2**alpha_bits) < mass/old_degree <= theta/old_degree
    assert max(mass*z/old_degree, theta*z/old_degree) < 1
    assert s-z_bits-alpha_bits > 6
    assert s//2-z_bits-1 > (12*bands).bit_length()
    assert s//4-alpha_bits-2 > 24*bands
    assert Q(6, 24*bands+1)+Q(3, 12*bands+1) < Q(1, 2*bands)
    f = 1-Q(1, 2*bands)
    assert 2-2*(1-f)*bands > 0
    assert f*z > z*(Q(prefix, bands))**2

    # Exact necessity at the stated discount. The identity underlying
    # the optimization holds for x=lambda/nu and a=sqrt(alpha).
    assert (1-Q('.8857'))**2 == Q(1306449, 10**8)
    for a, x in ((Q(0), Q(1, 3)), (Q(3, 7), Q(2, 3)), (Q('.1143'), Q('.8857'))):
        assert (1-a)**2-x*(1-a*a/(1-x)) == (x-1+a)**2/(1-x)

    for name, row in rows.items():
        print('r21', name, row, 'headroom', cap-row)
    for number, (g, y, parent, debit) in enumerate(boxes, 1):
        print('r21 box', number, y, parent, g, debit)
    print('r21 theta', theta, 'mu', mu, 'timeout', timeout)
    print('r21 least area surplus', least_area, 'binding boxes', len(auxiliary))
    print('r21 fixed', cap, 'gain', old_cap-cap)


def verify_round_twenty_two():
    cap, base, degree, top, xi, scalar = map(
        Q, ('1.94571', '.84432', '1.01386', '.73804', '1e-8', '.70710679'))
    bands, prefix, cutoff, grid = 2**18, 249425, 2**20, 10**10
    ratio, n = Q(7, 10), 2**800+37
    z = 3*degree*top**2/2
    rows, height, _, width, near, _, _ = r18_old_costs(
        base, degree, top, xi, scalar, bands, cutoff, ratio, local_roots=True)

    delta = top/bands
    step_charge = 2*scalar*delta
    lower_mass = 3*step_charge
    lower_moment = lower_mass*delta**2*prefix*(prefix+1)*(2*prefix+1)/6
    tail = (Q(2, 3)-lower_moment)/top**2
    assert 0 < lower_mass < tail and 3*(lower_moment+tail*top**2)/2 == 1
    mu = z*tail/(2*degree)
    assert mu == Q(298817972802390517279215653552158363,
                   2251799813685248000000000000000000000) < Q(1, 2)
    mesh = 2**30
    lo, hi = 0, mesh
    while hi-lo > 1:
        mid = (lo+hi)//2
        if Q(mid, mesh)**3 <= mu:
            lo = mid
        else:
            hi = mid
    assert hi == 547678277 and Q(lo, mesh)**3 < mu < Q(hi, mesh)**3
    time_slice = Q('1.947')*Q(hi, mesh)
    r20 = Q(1946427657089792817269, 10**21)
    assert time_slice-r20*Q(hi, mesh) > Q('.00029')
    admitted_prefix = base+xi+tail/3
    rows['shape draws'] = admitted_prefix+prefix*step_charge
    rows['private screens'] = max(
        admitted_prefix+(prefix-h+1)*lower_mass/3+h*step_charge
        for h in (1, prefix))
    rows['residual factorization'] = admitted_prefix+time_slice
    assert rows['private screens'] == Q(134242220817937100979800593583790331171,
                                        68994124176862568849080320000000000000)
    assert max(rows.values()) == rows['private screens'] < cap
    assert cap-rows['private screens'] > Q('.0000048')

    aux_degree, boxes = r18_cutoffs(
        cap, base, xi, cutoff, grid, 37, Q(5000021247, 5000000000))
    assert all(parent < cutoff for _, _, parent, _ in boxes[:-2])
    assert boxes[-2][2] == cutoff
    loss = cap-base-2*xi
    minimum_area = min((2*g-debit)*base-loss-2*xi for g, _, _, debit in boxes)
    assert minimum_area == Q(4886764792399020864612993,
                             488281250000000000000000000000000) > xi
    mb, d = n.bit_length(), r06_degree(n, degree)
    scale = Q(d*mb)/degree
    eb = ceil(base*scale)
    auxiliary = r18_local_boxes(cap, base, xi, aux_degree, boxes, eb, n, cutoff)
    assert len(auxiliary) == 38 and set(auxiliary.values()) == {cap}
    depth = r13_rounding(degree, base, height, z, bands, cutoff, width, xi, near,
                         Q(0), (), expected_depths=None, label='r22 old',
                         top_ratio=ratio, top_epsilon=Q(1, 512))
    assert depth == 327
    moment = (depth+2+37+10)**3
    log_m_lo, log_m_hi = Q(n-1, d)-1, Q(n, d)
    first = floor(ratio*height*log_m_hi)
    second = eb+floor(Q(8, 25)*(first-eb))
    assert 2*floor(height*log_m_lo)-2*first-second > 20*moment**2*d*mb
    assert 2*ceil(height*log_m_hi)+10*mb+4 < 3*floor(ratio*height*log_m_lo)
    assert height*(2-(2+Q(8, 25))*ratio) > Q('.15')
    assert Q(255, 512)*(1-height)-Q(513, 512)*ratio*height > Q('.0012')
    y_bits = 1+ceil(cutoff*eb)
    ecm = 1+isqrt(y_bits*y_bits.bit_length()-1)
    assert y_bits < n and ecm+ceil(Q(101, 100)*ecm) < xi*scale

    # At n=2**symbolic_power, bound the least endpoint and mass.
    symbolic_power = 2**26
    assert Q(1, 2) < degree < 2 and symbolic_power//4 > (symbolic_power+1).bit_length()+4
    z_bits, mass_bits = 38, 18
    assert Q(1, 2**z_bits) < z/bands**2 < z < 1
    assert Q(1, 2**mass_bits) < lower_mass/degree <= tail/degree
    assert z*tail/degree < 1 and symbolic_power-z_bits-mass_bits > 6
    assert symbolic_power//2-z_bits-1 > (12*bands).bit_length()
    assert symbolic_power//4-mass_bits-2 > 24*bands
    assert Q(6, 24*bands+1)+Q(3, 12*bands+1) < Q(1, 2*bands)
    fraction = 1-Q(1, 2*bands)
    assert 2-2*(1-fraction)*bands > 0 and fraction > Q(prefix, bands)**2

    extra_degree, box_width, rational, algebraic, fields = map(
        Q, ('1.4135', '.955265', '.92797', '.82767', '.10030'))
    registry = max(base, rational, algebraic+fields)
    rational_loss = 1/(3*extra_degree*rational)
    algebraic_loss = (1/extra_degree+extra_degree*box_width)/(3*algebraic)
    field_visits = 2*box_width-rational_loss+fields
    supply = field_visits-algebraic_loss-registry
    assert supply == Q(21110390371003, 2171285632827300000) > 0
    assert algebraic_loss < 36*extra_degree/25
    assert rational_loss+algebraic_loss-fields < 25*extra_degree/12
    assert box_width*extra_degree**2 > Q(6, 5) and 1/extra_degree**3 < Q(15, 4)
    model = max(2*box_width, field_visits, 2*registry, 35*registry/17)
    assert model == Q(191053, 100000)
    defect, scan, conditional_cap = map(Q, ('.80', '1.910535', '1.91054'))
    conditional = {
        'fields and probes': fields,
        'capped scans and resampling': scan,
        'private runs': defect+max(base, cap-base),
        'augmented solve': registry+max(registry, defect),
        'products and roots': Q(35, 17)*max(registry, defect, fields),
    }
    assert conditional['private runs'] == Q(190139, 100000)
    assert conditional['augmented solve'] == Q(92797, 50000)
    assert conditional['products and roots'] == Q(649579, 340000)
    assert max(conditional.values()) == scan < conditional_cap < Q('1.923')
    assert Q(973, 500)-cap == Q(29, 100000)

    # Count lists by span directly in the two-dimensional even plane.
    # A fixed odd target has |W| viable partners and two valid selectors.
    one_dimensional = 3*(2**3-1)
    two_dimensional = 4**3-1-one_dimensional
    assert 4*4**3*4**2 == 4096
    assert 8*(1+2*one_dimensional+4*two_dimensional) == 1688
    weights = (1, 2, 3, 2)
    public_lists = 4**18
    narrow_span = 2**18-1
    full_span = public_lists-1-3*narrow_span
    probabilities = [(1, Q(weights[0], 8)), (full_span, Q(1))]
    probabilities.extend((narrow_span, Q(weights[0]+w, 8)) for w in weights[1:])
    misses = sum(Q(count, public_lists)*(1-p) for count, p in probabilities)
    too_few = sum(Q(count, public_lists)*((1-p)**8+8*p*(1-p)**7)
                  for count, p in probabilities)
    assert 0 < misses <= Q(3, 19) and 0 < too_few <= 8*misses/7 < Q(2, 3)
    assert 3**3+2*7**3 == 713 and 7-3*2 == 1 and 1+2*2**3 == 17
    for root, sign in ((357, 1), (718, 726)):
        assert (root**3+2) % 727 == 0 and 3*root**2 % 727 != 0
        assert pow(1-2*root, 363, 727) == sign

    for name, charge in rows.items():
        print('r22', name, charge, 'headroom', cap-charge)
    for i, (g, y, parent, debit) in enumerate(boxes, 1):
        print('r22 box', i, y, parent, g, debit)
    print('r22 theta', tail, 'mu', mu, 'time slice', time_slice)
    print('r22 minimum area', minimum_area, 'binding', len(auxiliary), 'cap', cap)
    print('r22 model', model, 'supply', supply)
    print('r22 conditional', {name: str(rate) for name, rate in conditional.items()})


def verify_round_twenty_three():
    degree, base, top = Q('1.01386'), Q('.84432'), Q('.73804')
    width, rational, algebraic, fields = Q('.955265'), Q('.92797'), Q('.82767'), Q('.10030')
    fixed_cap, conditional_cap = Q('1.94571'), Q('1.91054')
    smallest_band, pool_bound, defect = Q('.23'), Q('.47'), Q('.80')
    slab = 3*degree*top**2*(Q(1, 2)+Q(1, 100*2**18))
    rational_loss = 1/(3*degree*rational)
    slope = 2-degree/(3*base)
    algebraic_intercept = (1+slab)/(3*degree*base)
    count = max(2*smallest_band, slope*width-rational_loss-algebraic_intercept)
    assert count == Q(10019380030060444178014093, 21691405399854940160000000)
    assert slope > 0 and Q('.46') < count < Q('.462')
    assert pool_bound-count > Q('.008')

    epsilon = Q(1, 200)
    box_height = 1+slab+degree**2*smallest_band
    progression = (Q(1, 2)-epsilon)*box_height-(1+epsilon)
    assert progression == Q(2797633281698187494421, 163840000000000000000000)
    assert progression > Q('.017')
    assert slab > 0 and 3-2*width > 0 and base*2**20-2*width > 0
    assert pool_bound < defect and defect < Q('.81') < base
    assert Q(5, 8)**8*32 < 1

    registry = max(rational, algebraic+fields, base)
    scan_slack = Q(1, 200000)
    scan = 2*width+scan_slack
    costs = {
        'field setup': fields,
        'scan and resampling': max(scan, registry),
        'private collection': defect+max(base, fixed_cap-base),
        'solve': 2*max(registry, defect),
        'products and roots': Q(35, 17)*max(registry, defect, fields),
    }
    assert scan == Q(382107, 200000)
    assert costs['private collection'] == Q(190139, 100000)
    assert costs['solve'] == Q(92797, 50000)
    assert costs['products and roots'] == Q(649579, 340000)
    assert 2*defect == Q(8, 5) < costs['private collection']
    assert max(costs.values()) == scan and conditional_cap-scan == scan_slack
    assert conditional_cap < Q('1.923') < fixed_cap

    # Check pointwise domination directly, including indices at prefix boundaries.
    prefix_checks = 0
    for length in range(1, 65):
        lengths = {length, *(2**j for j in range(length.bit_length()))}
        distribution = [sum(Q(1, end*len(lengths)) for end in lengths if end >= index)
                        for index in range(1, length+1)]
        assert sum(distribution) == 1
        for old_length, last_mass in enumerate(distribution, 1):
            assert last_mass >= Q(1, 2*old_length*len(lengths))
            prefix_checks += 1
    assert prefix_checks == 2080

    # The test fixture has three independent coordinate vectors. Rank counts
    # how many of the three occur. Expand 2**rank by subsets and use exclusion.
    weighted_labels = (5, 1, 1)
    mean_image_size = Q(0)
    for size in range(4):
        for labels in combinations(weighted_labels, size):
            mean_image_size += sum((-1)**j * Q(8-sum(missing), 8)**8
                                   for j in range(size+1)
                                   for missing in combinations(labels, j))
    syndrome = mean_image_size/2**8
    assert syndrome == Q(91433331, 4294967296)
    assert syndrome < 2*Q(5, 8)**8

    print('r23 old field log-M Gaussian width', slab)
    print('r23 rational loss', rational_loss, 'algebraic loss at upper endpoint',
          algebraic_intercept+degree*width/(3*base))
    print('r23 expected count', count, 'Markov saving', pool_bound-count)
    print('r23 minimum progression saving', progression)
    print('r23 prefix checks', prefix_checks, 'fixture consistency', syndrome)
    for name, cost in costs.items():
        print('r23', name, cost, 'conditional headroom', conditional_cap-cost)


def verify_round_twenty_four():
    degree, base, top = Q(50693, 50000), Q(5277, 6250), Q(18451, 25000)
    cutoff, slack = 2**20, Q(1, 10**8)
    tail, parent_cap, defect = Q(81, 100), Q(799, 1000), Q(4, 5)
    height = 3*degree*top**2*(Q(1, 2)+Q(1, 100*2**18))
    # Solve the last-box own-mean equation by first solving for its area.
    area = (base+(1+height+Q(1, cutoff))/(3*degree*base)+3*slack)/(1-degree/(6*base))
    width = area/(2*base)
    endpoint = 1+height+degree**2*area/2
    all_records = area-endpoint/(3*degree*base)
    squares_or_bad = all_records-tail
    weak = area-endpoint/(3*degree*tail)
    progression = Q(99, 200)*endpoint-Q(201, 200)
    margins = {
        'progression in log-M units': progression,
        'square or bad bound': Q(7, 200)-squares_or_bad,
        'tail count cap': Q(399, 500)-weak,
        'Markov saving': parent_cap-weak,
        'profile saving': base-weak,
        'profile-to-top saving before subexponential factors': (base-weak)/2,
        'determinant below three primes': 3*tail-area,
        'denominator above the base': area/2-base,
        'tail below the base': base-tail,
        'Gaussian width in log-M units': height,
    }
    assert weak == Q(203852155872048603950715947, 255564246281932800000000000)
    assert 0 < squares_or_bad < Q('.035') < weak < Q('.798') < parent_cap < defect
    assert all(gap > 0 for gap in margins.values())
    assert progression > Q('.39') and margins['profile saving'] > Q('.046')
    assert margins['Markov saving'] > Q('.001')
    assert area-base-(endpoint+Q(1, cutoff))/(3*degree*base) == 3*slack
    assert tuple(e for e in range(1, 6) if (8*e)//25 == 0) == (1, 2, 3)
    assert width > 1

    sample = Q(161, 400)
    standing = Q(194571, 100000)
    bundle = max(base, standing-base)
    diagnostic = sample+bundle
    assert 2*sample-defect == tail-2*sample == Q(1, 200)
    assert bundle == Q(110139, 100000) and diagnostic == Q(150389, 100000)
    registry = max(base, Q(92797, 100000), Q(82767+10030, 100000))
    scan = 2*Q(955265, 1000000)+Q(1, 200000)
    conditional_cost = max(scan, defect+bundle, 2*registry, 35*registry/17)
    assert Q(95527, 50000)-conditional_cost == Q(1, 200000)

    # Count bad forms directly in the (A,B,C,D) coordinates. Solve the
    # two prescribed values for C,D and use the cubic resultant formula.
    observed = []
    for prime in (5, 11, 13, 17, 19):
        bad = 0
        for a in range(prime):
            for b in range(prime):
                first = -a-2*b
                second = 713-27*a-63*b
                d = (second-147*first*pow(4, -1, prime))*pow(49, -1, prime) % prime
                c = (first-8*d)*pow(4, -1, prime) % prime
                assert (a+2*b+4*c+8*d) % prime == 0
                assert (27*a+63*b+147*c+343*d-713) % prime == 0
                discriminant = -4*(b*b-3*a*c)**3+(2*b**3-9*a*b*c+27*a*a*d)**2
                bad += a == 0 or discriminant % prime == 0
        observed.append(Q(bad, prime**2))
    assert observed == [Q(12, 25), Q(30, 121), Q(36, 169), Q(48, 289), Q(54, 361)]

    primes = [p for p in range(2, 70) if all(p % j for j in range(2, isqrt(p)+1))]
    records = {}
    parents = {}
    for y in primes:
        for x in range(1, y):
            norm = x**3+2*y**3
            if gcd(7*x-3*y, 713) != 1 or gcd(norm, 713) != 1:
                continue
            rest = norm
            labels = {}
            for p in primes:
                if p > 43:
                    break
                valuation = 0
                while rest % p == 0:
                    rest //= p
                    valuation += 1
                if p > 3 and valuation:
                    assert y % p and (pow(x*pow(y, -1, p), 3, p)+2) % p == 0
                    labels[p, x*pow(y, -1, p) % p] = valuation
            if 43 < rest <= 344 and all(rest % j for j in range(2, isqrt(rest)+1)):
                records[x, y] = labels
                parents[x, y] = rest, x*pow(y, -1, rest) % rest
    assert len(records) == 38 and sum(max(v.values(), default=0) > 1 for v in records.values()) == 8
    assert {s for values in records.values() for p, s in values if p == 43} == {9, 11, 23}
    label_weights = Counter()
    marked_weights = Counter()
    nonempty = 0
    triples = 0
    for points in combinations_with_replacement(sorted(records), 3):
        triples += 1
        surviving = set()
        for point in points:
            surviving.symmetric_difference_update(label for label, power in records[point].items() if power % 2)
        mark = min(point for point, count in Counter(points).items() if count % 2)
        selected = {label for label in surviving if records[mark].get(label) == 1}
        if selected:
            nonempty += 1
            for label in selected:
                label_weights[label] += Q(1, len(selected))
                marked_weights[mark, label] += Q(1, len(selected))
    assert triples == 9880 and Q(nonempty, triples) == Q(5419, 9880)
    collision = sum((weight/triples)**2 for weight in label_weights.values())
    diagonal = sum((weight/triples)**2 for weight in marked_weights.values())
    assert collision == Q(5675149, 117137280)
    assert diagonal == Q(1507639, 117137280)
    assert collision-diagonal == Q(138917, 3904576)
    parent_cells = Counter()
    parent_mass = Counter()
    for (point, _), weight in marked_weights.items():
        parent = parents[point]
        parent_cells[parent] += 1
        parent_mass[parent] += weight/triples
    parent_collision = sum(weight**2 for weight in parent_mass.values())
    assert max(parent_cells.values()) == 4
    assert parent_collision == Q(1788231, 97614400)
    assert parent_collision/4 <= diagonal <= parent_collision

    print('r24 area', area, 'endpoint', endpoint, 'all records', all_records,
          'squares or bad', squares_or_bad, 'weak', weak)
    print('r24 margins', {name: str(gap) for name, gap in margins.items()})
    print('r24 bundle', bundle, 'diagnostic', diagnostic, 'standing', standing,
          'conditional cost', conditional_cost, 'cubic fibres', observed)
    print('r26 cubic parent collision', parent_collision, 'diagonal', diagonal)


def verify_round_twenty_five():
    base, degree, terminal, top = Q(5277, 6250), Q(50693, 50000), Q(21, 25), Q(18451, 25000)
    slack = Q(1, 10**8)
    height = 1 + 3*degree*top**2*(Q(1, 2)+Q(1, 100*2**18))
    # From area - base = loss(B) + residual rational loss + three quota slacks.
    residual = 1/(3*degree*base*2**20)
    area = (base+height/(3*degree*base)+residual+3*slack)/(1-degree/(6*base))
    endpoint = height+degree**2*area/2
    density = {cutoff: endpoint/(3*degree*cutoff) for cutoff in (base, terminal)}
    moments = {
        'parent and tail, order five': 4*base+5*(area-base-terminal-density[base]),
        'disjoint weak values, order 400': 2*base+400*(area-base-density[terminal]),
        'tail load, order 3000': 2*base+3000*(area-terminal-density[base]-Q(1, 200)),
    }
    for value, strict_upper in zip(moments.values(), (Q(-82, 100), Q(-57, 100), Q(-34, 100))):
        assert value < strict_upper < 0
    progression = Q(99, 200)*endpoint-Q(201, 200)
    margins = {
        'progression over claimed .38': progression-Q(38, 100),
        'progression over .39': progression-Q(39, 100),
        'width over parent': area/2-base,
        'two-prime lattice population': area-base-terminal,
        'square debit over weak-point loss': density[base]+terminal-density[terminal],
        'individual call': area-base-density[base]-residual-slack,
        'all admitted shapes': area-base-density[base]-residual-2*slack,
    }
    assert all(value > 0 for value in margins.values())
    assert margins['individual call'] == 2*slack and margins['all admitted shapes'] == slack
    assert Q(163, 200)-Q(1, 200) == Q(81, 100)

    fixed, target = Q(194571, 100000), Q(95527, 50000)
    slot, width, rational, algebraic = Q(10030, 100000), Q(955265, 10**6), Q(92797, 100000), Q(82767, 100000)
    defect, pilot = Q(4, 5), Q(81, 100)
    one_row = max(base, fixed-base)
    scan = 2*width+Q(1, 200000)
    dimension = max(rational, algebraic+slot, defect, slot)
    charges = {
        'separate base tables': base+slot,
        'aggregate capped scans and sorting': slot+(scan-slot),
        'private attempts': one_row+defect,
        'sparse solve': 2*dimension,
        'weighted products and roots': dimension*(2+Q(1, 17)),
    }
    assert one_row == Q(110139, 100000) > base+slot
    assert pilot+one_row == Q(191139, 100000)
    assert tuple(charges.values())[1:] == (Q(382107, 200000), Q(190139, 100000), Q(92797, 50000), Q(649579, 340000))
    assert target-max(charges.values()) == Q(1, 200000)

    # Apply the r23 high-field count to all independently initialized old fields.
    old_count = max(2*Q(23, 100), 2*width-1/(3*degree*rational)
                    -(height+degree**2*width)/(3*degree*base))
    aggregate_markov = Q(29, 50)-slot-old_count
    assert aggregate_markov > Q(17, 1000) and Q(29, 50) < defect
    assert pilot-defect == Q(1, 100)

    # Check count of nearest-to-base calls by direct descent of each child.
    boundary_checks = 0
    for initial in range(1, 193):
        path = [initial]
        while path[-1]:
            path.append(8*path[-1]//25)
        assert path[-2] in (1, 2, 3)
        ceilings = [32 << e for e in path]
        for i in range(len(path)-1):
            probes = {edge+offset for edge in ceilings[i:] for offset in (-1, 0, 1)}
            for prime in sorted(p for p in probes if p <= ceilings[i]):
                parent = i
                while parent+1 < len(path) and prime <= ceilings[parent+1]:
                    parent += 1
                assert (parent == len(path)-2) == (32 < prime <= ceilings[-2])
                boundary_checks += 1

    print('r25 moments', {name: str(value) for name, value in moments.items()})
    print('r25 margins', {name: str(value) for name, value in margins.items()})
    print('r25 costs', {name: str(value) for name, value in charges.items()})
    print('r25 boundary checks', boundary_checks, 'aggregate Markov saving', aggregate_markov,
          'pilot', pilot+one_row, 'standing', fixed, 'conditional', target)


def verify_r26_finite():
    left = ('marked', 'clear', 'fail', 'factor')
    right = ('clear', 'fail', 'fail', 'factor')
    outcomes = Counter()
    recovered = 0
    for first_left, first_right, second_left, second_right in product(left, right, left, right):
        first = first_right if first_left in ('marked', 'clear') else first_left
        second = second_right if second_left in ('marked', 'clear') else second_left
        if first == 'clear':
            result = first_left
        elif first == 'fail' and second == 'clear':
            result = second_left
            recovered += first_left == 'marked' and second_left == 'clear'
        elif first == 'fail':
            result = second
        else:
            result = first
        outcomes[result] += 1
    assert outcomes == {'marked': 24, 'clear': 24, 'fail': 64, 'factor': 144}
    assert recovered == 2

    def binary_span(records):
        span = {0}
        for record in records:
            span |= {record ^ value for value in span}
        return span

    public = [1]*15 + [2]
    rare_miss = Q(public.count(1), len(public))**4
    assert rare_miss == Q(50625, 65536) and 2 in binary_span(public)
    private = (3, 4, 8, 12)
    w = binary_span((1, 1))
    a = binary_span((1, 2))
    hits = 0
    for records in product(private, repeat=4):
        if sum(record in a for record in records) >= 2:
            hits += 1
            assert any(records[i] ^ records[j] in w
                       for i, j in combinations(range(4), 2))
    p = Q(1, 4)
    assert Q(hits, 4**4) == sum(comb(4, j)*p**j*(1-p)**(4-j) for j in range(2, 5)) == Q(67, 256)
    print('r26 finite retries', dict(outcomes), 'recoveries', recovered,
          'public rare miss', rare_miss, 'private concentration', Q(hits, 4**4))


def verify_round_twenty_six():
    standing, target = Q(194571, 100000), Q(95527, 50000)
    base, degree, top = Q(5277, 6250), Q(50693, 50000), Q(18451, 25000)
    width, rational_cutoff, extra_cutoff = Q(191053, 200000), Q(92797, 100000), Q(82767, 100000)
    slots, split, pool_cap = Q(1003, 10000), Q(27, 50), Q(189, 200)
    slack = Q(1, 10**8)
    auxiliary_degree = Q(4, 3)/(base*(standing-base-2*slack))
    height = 1+3*degree*top**2*(Q(1, 2)+Q(1, 100*2**18))
    old_count = 2*width - 1/(3*degree*rational_cutoff) - (height+degree**2*width)/(3*degree*base)
    assert old_count > Q(46, 100)
    expected = {
        'old': slots+old_count,
    }
    margins = {'old projection': Q(29, 50)-expected['old']}
    assert margins['old projection'] > Q(17, 1000)

    for name, k, cutoff in (('auxiliary', auxiliary_degree, base),
                             ('extra', Q(2827, 2000), extra_cutoff)):
        density = 1/(3*k*rational_cutoff)
        small = slots+2*split-density
        large = slots+(2-k/(3*cutoff))*width-density-1/(3*k*cutoff)
        margins[f'{name} count slope'] = 2-k/(3*cutoff)
        margins[f'{name} large minus small'] = large-small
        margins[f'{name} progression'] = Q(99, 200)*(1+k**2*split)-Q(201, 200)
        assert margins[f'{name} progression'] > Q(1, 50)
        expected[name] = max(small, large)

    assert expected['auxiliary'] == Q(241860163399338754009823113531, 256148463562087486476600000000)
    assert expected['extra'] == Q(251863629885640073, 271410704103412500)
    margins['public overflow'] = pool_cap-max(expected.values())
    assert margins['public overflow'] > Q(39, 50000)
    margins['small G with spacing'] = 3-slots-width

    # The fixed-order moment starts from area - base = smoothness loss
    # plus the incremental rational debit and the three local slacks.
    parent_growth = 3*slack+1/(3*degree*base*2**20)
    parent_cap, order = Q(1, 10**6), 4_000_000
    parent_union = 2*base-order*(parent_cap-parent_growth)
    assert parent_growth == Q(4122865284697, 10272267302400000000)
    assert parent_union < Q(-7, 10)
    margins['parent moment including slot union'] = -parent_union-slots
    margins['support parent test'] = Q(141, 200)+slots-Q(161, 200)
    needed_diagonal = Q(163, 200)
    assert needed_diagonal-parent_cap == Q(814999, 10**6)

    arity = 2**64
    assert 2*arity-1 < 2**65
    defect, mass_debit = Q(4, 5), Q(9, 1000)
    private_attempt = max(base, standing-base)
    slot_scan, extra_scan = Q(362047, 200000), Q(382107, 200000)
    scan = max(slots+slot_scan, extra_scan)
    assert 2*width+slots-1/(3*Q(2827, 2000)*rational_cutoff) < scan
    costs = {
        'capped scans': scan,
        'all private attempts': defect+mass_debit+private_attempt,
        'sparse solve': 2*pool_cap,
        'products and roots': (1+Q(65, 64))*pool_cap,
    }
    assert tuple(costs.values()) == (Q(382107, 200000), Q(191039, 100000), Q(189, 100), Q(24381, 12800))
    margins['headroom'] = target-max(costs.values())
    margins['base tables and slot access per attempt'] = private_attempt-(base+slots)
    margins['private records below public cap'] = pool_cap-(defect+mass_debit)
    assert margins['headroom'] == Q(1, 200000)
    assert all(value > 0 for value in margins.values())
    verify_r26_finite()
    print('r26 expected counts', {name: str(bound) for name, bound in expected.items()})
    print('r26 margins', {name: str(gap) for name, gap in margins.items()})
    print('r26 parent union before slot union', parent_union)
    print('r26 costs', {name: str(cost) for name, cost in costs.items()},
          'standing', standing, 'conditional', target)


def verify_r27_weighted_admissions():
    modulus, limit, divisor = 21, 20000, 2
    bands, ceilings, quotas = ((11, 13, 17, 19, 23, 29, 31), (37, 41, 47, 53)), (64, 128), (2, 1)
    root_counts = Counter(pow(root, 2, modulus) for root in range(modulus)
                          if gcd(root, modulus) == 1)
    fibre = root_counts[1]
    weights = {
        p: Q(1, p * 2**(((ceiling // p).bit_length()-1)//divisor))
        for band, ceiling in zip(bands, ceilings) for p in band
    }
    unrestricted = sum(Q(1, p) for p in bands[0])
    for unit in range(modulus):
        if gcd(unit, modulus) == 1:
            assert fibre * sum(Q(1, p) for p in bands[0]
                               if p * unit % modulus in root_counts) <= 2 * unrestricted
    totals = [sum(weights[p] for p in band) for band in bands]
    inflation = 1
    while limit * inflation**divisor < prod(z**k for z, k in zip(ceilings, quotas)):
        inflation *= 2
    bound = 8 * limit**2 * inflation**2 * unrestricted / totals[0]
    bound *= prod(total**(2*k) / factorial(k)**2 for total, k in zip(totals, quotas))
    shapes = []
    for factors in product(*(combinations(band, k) for band, k in zip(bands, quotas))):
        primes = sum(factors, ())
        if prod(primes) <= limit:
            shapes.append((prod(primes), primes))

    admitted = []
    for (u, left), (v, right) in product(shapes, repeat=2):
        if gcd(u, v) == 1:
            ratio = u * pow(v, -1, modulus)
            count = 2*(root_counts[ratio % modulus] + root_counts[-ratio % modulus])
            if count:
                admitted.append((left + right, count))
    assert admitted
    for f in (lambda p: Q(1), lambda p: Q(p % 7, 7), lambda p: Q(p >= 37)):
        means = [sum(weights[p] * f(p) for p in band) / t for band, t in zip(bands, totals)]
        observed = sum(count * prod(f(p) for p in primes) for primes, count in admitted)
        assert observed <= bound * means[0]**3 * means[1]**2
    for band, k, total in zip(bands, quotas, totals):
        for p in band:
            occurrences = sum(count * primes.count(p) for primes, count in admitted)
            assert occurrences <= bound * 2*k*weights[p]/total
    print('r27 independent signed admission mass', sum(count for _, count in admitted))


def verify_r27_child_caps():
    # The absent-child outcome ends in a raw factor with probability 1/5.
    # A verified list may fail on any child 1 before its final child 2.
    candidates = ((Q(1, 5), (1, 1, 2)), (Q(2, 5), (2, 1)))
    verified = sum(mass for mass, _ in candidates)
    for raw_cap, candidate_cap in ((2, 3), (5, 1)):
        for label in (1, 2):
            expected = [[Q(0)]*(candidate_cap+1) for _ in range(raw_cap+1)]
            for r in range(1, raw_cap+1):
                for j in range(1, candidate_cap+1):
                    reached = Q(1, 5)*expected[r-1][j]  # Plain rejection.
                    for mass, children in candidates:
                        prefix = Q(1)
                        for child in children:
                            reached += mass*prefix*(child == label)
                            if child == 1:
                                reached += mass*prefix*Q(1, 2)*expected[r-1][j-1]
                                prefix /= 2
                    expected[r][j] = reached
            multiplicity = sum(mass*children.count(label) for mass, children in candidates)
            assert 0 < expected[raw_cap][candidate_cap] <= multiplicity*min(raw_cap, candidate_cap/verified)


def verify_round_twenty_seven():
    standing, conditional = Q(194571, 100000), Q(95527, 50000)
    degree, base, top = Q(50693, 50000), Q(5277, 6250), Q(18451, 25000)
    slots, defect, rarity, pool = Q(1003, 10000), Q(4, 5), Q(9, 1000), Q(189, 200)
    narrow, point_cap, pilot = Q(422159, 500000), Q(3, 10**6), Q(81, 100)
    xi, order = Q(1, 10**8), 4_000_000
    height = (Q(3, 4)*degree*top**2)*(1+Q(1, 50*2**18))
    area = 2*base*(base+(1+2*height+Q(1, 2**20))/(3*degree*base)+3*xi)/(2*base-degree/3)
    log_norm = 1+2*height+degree**2*area/2
    smooth = log_norm/(3*degree*base)
    narrow_smooth = smooth*base/narrow
    parent_growth = 3*xi+Q(1, 2**20)/(3*degree*base)
    assert area-smooth == base+parent_growth
    assert area > 2*base > base+narrow
    exponents = {
        'two slopes': 4*base+5*(parent_growth-narrow),
        'weak points': 2*base+order*(smooth-narrow_smooth+parent_growth),
        'one narrow label': 2*base+order*(base-narrow+parent_growth-point_cap),
    }
    cutoffs = dict(zip(exponents, (Q(-84, 100), Q(-7), Q(-7, 10))))
    margins = {name: cutoffs[name]-value for name, value in exponents.items()}
    margins['catalogue after slot union'] = -Q(3, 5)-slots-max(exponents.values())
    margins['squared tail'] = smooth+narrow-narrow_smooth
    margins['normalized progression saving above .39'] = Q(99, 200)*log_norm-Q(279, 200)
    old_count = 2*Q(191053, 200000) - 1/(3*degree*Q(92797, 100000)) - (
        1+2*height+degree**2*Q(191053, 200000))/(3*degree*base)
    local_dimension = defect+rarity-slots
    margins['old record projection cap'] = Q(29, 50)-slots-old_count
    margins['local dimension dominates old count cap'] = local_dimension-Q(29, 50)
    margins['escape smaller than captured mass'] = pilot-local_dimension-rarity
    assert (slots-rarity, local_dimension, local_dimension-pilot) == (
        Q(913, 10000), Q(7087, 10000), Q(-1013, 10000))
    assert pilot+point_cap == Q(810003, 10**6)
    assert -Q(163, 200)+2*xi == Q(-40749999, 50000000)

    slot_scan = conditional-slots-Q(1, 200000)
    scan = slot_scan+slots
    assert slot_scan == Q(362047, 200000)
    private_attempt = standing-base
    charges = (scan, defect+rarity+private_attempt, 2*pool, Q(129, 64)*pool)
    assert charges == (Q(382107, 200000), Q(191039, 100000), Q(189, 100), Q(24381, 12800))
    for name, charge in zip(('scan', 'all attempts', 'solve', 'roots'), charges):
        margins[name] = conditional-charge
    assert margins['scan'] == Q(1, 200000)
    margins['directory pass'] = private_attempt-base-slots
    margins['private records below public cap'] = pool-defect-rarity
    assert all(margin > 0 for margin in margins.values()), margins
    verify_r27_weighted_admissions()
    verify_r27_child_caps()
    print('r27 independent catalogue exponents', {name: str(value) for name, value in exponents.items()})
    print('r27 independent strict margins', {name: str(value) for name, value in margins.items()})
    print('r27 independent charges', *(str(charge) for charge in charges))


def verify_round_twenty_eight():
    degree, base, terminal = Q(50693, 50000), Q(5277, 6250), Q(18451, 25000)
    birth_ratio, decay, slope = Q(7, 10), Q(8, 25), Q(51, 100)
    xi, slot_union, bad_run = Q(1, 10**8), Q(1003, 10000), Q(1, 10)
    standing, conditional = Q(194571, 100000), Q(95527, 50000)
    bands = 2**18
    height_factor = Q(1, 2)+Q(1, 100*bands)
    height = Q(3, 2)*degree*terminal**2*height_factor
    smallest_top = height/bands**2
    smallest_first_child = birth_ratio*smallest_top
    first_child = birth_ratio*height
    second_child = decay*first_child
    first_width = slope*first_child
    geometry = ((height, first_child), (first_width, second_child))
    margins = {}
    rational = 1/(3*degree*base)
    far_algebraic = degree*slope/(3*decay)
    raw_allowance = standing-base
    margins['top raw cap headroom'] = raw_allowance-(degree/(3*birth_ratio)+rational+xi)
    margins['first internal raw cap headroom'] = raw_allowance-(far_algebraic+(1+first_width)*rational+xi)
    margins['top own rational area'] = 2*smallest_top-smallest_top/height_factor
    margins['top incoming rational area'] = 2*smallest_top-smallest_first_child
    margins['top incoming G.17'] = (255*(1-height)-513*first_child)/512
    margins['top residue modulus'] = 2*height-2*first_child
    margins['first internal residue modulus'] = 2*height-first_child-2*second_child
    margins['window deletion'] = base-far_algebraic
    margins['smallest fixed internal area through box twenty'] = (
        (2*slope-1)*decay**18*smallest_first_child)

    losses = []
    for index, (width, child) in enumerate(geometry):
        # The progression error sums t^(-.51) up to t = M^((child/8+o(1))*d).
        # Divide the two resulting logarithms by d*log(M).
        cofactor_debit = child/8
        margins[f'box {index} child denominator separation'] = width-child
        margins[f'box {index} summed progression error in d log(M) units'] = Q(49, 100)*(width-cofactor_debit)
        losses.append(degree*(width-cofactor_debit)/(3*decay*child))
    top_saving, local_saving = (loss-raw_allowance for loss in losses)
    internal_saving = local_saving/2-xi
    assert (top_saving, local_saving, internal_saving) == (
        Q(18501317, 67200000), Q(17270899, 38400000), Q(2158862279, 9600000000))
    for name, saving in (('top', top_saving), ('first internal', internal_saving)):
        margins[f'{name} breadth after Markov and slot union'] = saving-bad_run-slot_union

    pilot_cover = Q(81, 100)+Q(3, 10**6)
    top_square = Q(83, 100)
    margins['top-origin square sum exception'] = base-2*xi-top_square
    margins['top-origin square sum versus requested exponent'] = top_square-Q(163, 200)
    assert (top_square-pilot_cover)/2 == Q(19997, 2000000)

    # Each active transfer takes a square root and pays xi. An identity
    # copies the mass and does not require a larger allowance.
    def exponent_after_transfers(cover, transfers):
        return (base-cover+2*xi)/2**transfers-2*xi

    pilot_saving = exponent_after_transfers(pilot_cover, 20)
    assert pilot_saving == Q(26691, 2097152000000)
    assert exponent_after_transfers(pilot_cover, 21) < 0
    margins['pilot Markov'] = pilot_saving/2

    defect, rarity = Q(4, 5), Q(9, 1000)
    local_cover = defect+rarity-slot_union
    assert local_cover == Q(7087, 10000) and slot_union-rarity == Q(913, 10000)
    rank_cover = local_cover+Q(3, 10**6)
    rank_saving = exponent_after_transfers(rank_cover, 3)
    assert rank_cover == Q(708703, 10**6) and rank_saving == Q(6780843, 400000000)
    average_threshold = Q(3, 250)
    omissions = 500_000
    omission_saving = 2*omissions*xi
    assert 4*omissions == 2_000_000 and omission_saving == Q(1, 100)
    margins['average target Markov'] = rank_saving-average_threshold
    margins['average target loss versus qualifying mass'] = average_threshold-rarity
    margins['simultaneous omission loss versus qualifying mass'] = omission_saving-rarity
    margins['breadth loss versus qualifying mass'] = bad_run-rarity

    slot_scan, extra_scan, public_cap = Q(362047, 200000), Q(382107, 200000), Q(189, 200)
    arity = 2**64
    assert 2*arity-1 < 2**65
    charges = (max(slot_union+slot_scan, extra_scan),
               defect+rarity+max(base, raw_allowance), 2*public_cap,
               (1+Q(65, 64))*public_cap)
    assert charges == (Q(382107, 200000), Q(191039, 100000), Q(189, 100), Q(24381, 12800))
    assert conditional-max(charges) == Q(1, 200000)
    margins['directory pass'] = raw_allowance-base-slot_union
    margins['private records below public count cap'] = public_cap-defect-rarity
    for label, charge in zip(('scan', 'attempts', 'solve', 'reconstruction'), charges):
        margins[label] = conditional-charge
    assert all(margin > 0 for margin in margins.values()), margins

    print('r28 exact breadth losses', *map(str, losses))
    print('r28 exact breadth savings', top_saving, local_saving, internal_saving)
    print('r28 exact transport savings', pilot_saving, rank_saving)
    print('r28 exact margins', {label: str(margin) for label, margin in margins.items()})
    print('r28 exact charges', *charges, 'standing', standing, 'conditional', conditional)


def verify_round_twenty_nine():
    # Derive the last band's mass from its missing second moment.
    kappa, base, terminal = Q('1.01386'), Q('.84432'), Q('.73804')
    bands, prefix = 1 << 18, 249425
    step = terminal / bands
    per_band = 6 * Q('.70710679') * step
    prefix_moment = sum(i*i for i in range(1, prefix+1)) * per_band * step**2
    endpoint_mass = (Q(1) - Q(3, 2)*prefix_moment) / (Q(3, 2)*terminal**2)
    assert endpoint_mass == Q(298817972802390517279215653552158363,
                              919921655691500917987737600000000000)
    shape_share = Q(3, 2) * terminal**2 * endpoint_mass
    largest_exponent = Q(3, 2) * kappa * terminal**2
    # 2*k_m/d tends to shape_share/largest_exponent.
    assert kappa*shape_share/largest_exponent == endpoint_mass

    shrink, slope, first = Q(8, 25), Q(51, 100), Q(7, 10)
    height = largest_exponent*(Q(1, 2)+Q(1, 100*bands))
    parent = shrink*first*height
    width = slope*parent
    child = shrink*parent
    power_margins = {
        'combined area': 2*width-parent,
        'principal relative error': Q(15, 32)*(1+width)-Q(33, 32)*parent,
        'coefficient residues': 2*height-parent,
        'G.35/G.38 leading saving per d': Q(15, 32)*width,
        'diagonal': 2*width-parent,
        'window deletion': base-kappa*width/(3*child),
    }
    for label, bound in (
        ('combined area', Q('.0018')),
        ('principal relative error', Q('.39')),
        ('coefficient residues', Q('.73')),
        ('G.35/G.38 leading saving per d', Q('.02')),
    ):
        assert power_margins[label] > bound
    assert power_margins['window deletion'] == Q(489131, 1600000)

    xi, rarity = Q(1, 10**8), Q(9, 1000)
    assert endpoint_mass > Q(8, 25) > rarity
    assert 2*500_000*xi-rarity == Q(1, 1000)
    assert 4*500_000 == 2_000_000
    for name, cover, expected in (
        ('pilot', Q('.810003'), Q(1715843, 400000000)),
        ('full support', Q('.800003'), Q(2215843, 400000000)),
        ('local graph', Q('.708703'), Q(6780843, 400000000)),
    ):
        saving = base-cover
        for _ in range(3):
            saving = saving/2-xi
        assert saving == expected > 0, name
        power_margins[name] = saving

    # With the unimodular normal form (1,0), (2,315), enumerate
    # the raw phase model for a cubic with fixed F0 and perturbation 2G*C.
    # Both root primes divide the raw determinant. The prime 3 remains
    # in the divided determinant, and the prime 7 was never divided out.
    from collections import Counter
    from math import gcd

    det, divisor = 315, 15
    period = det // divisor
    phases = []
    for evaluation in range(det):
        raw_first = 1+2*evaluation
        raw_second = 2**3+2*(2+det)*(2**2*evaluation)
        if raw_first % divisor == raw_second % divisor == 0:
            first_value, second_value = raw_first//divisor, raw_second//divisor
            assert (second_value-2**3*first_value) % period == 0
            phases.append((gcd(first_value, period), gcd(second_value, period)))
    assert Counter(phases) == {(1, 1): 12, (3, 3): 6, (7, 7): 2, (21, 21): 1}

    count_cap = Q(189, 200)
    scan = max(Q('.10030')+Q('1.810235'), Q('1.910535'))
    attempts = (Q(4, 5)+rarity)+max(Q('1.10139'), base+Q('.10030'))
    charges = scan, attempts, 2*count_cap, (1+Q(65, 64))*count_cap
    ceiling = Q(95527, 50000)
    assert charges == (Q(382107, 200000), Q(191039, 100000),
                       Q(189, 100), Q(24381, 12800))
    assert ceiling-max(charges) == Q(1, 200000)
    print('r29 exact area, concentration and cover margins',
          {key: str(value) for key, value in power_margins.items()})
    print('r29 exact shape saving', endpoint_mass, 'raw rare-row exponent', rarity)
    print('r29 exact charges', *charges, 'standing', Q('1.94571'), 'conditional', ceiling)


def verify_round_thirty():
    base, degree, top, xi, scalar = map(
        Q, ('.75', '1.023', '.655', '1e-8', '.70710679'))
    bands, cutoff, ratio = 2**18, 2**20, Q(16, 25)
    rows, height, z, width, near, mass, last = r18_old_costs(
        base, degree, top, xi, scalar, bands, cutoff, ratio)
    near_with_allowances = near + 2*xi
    assert near_with_allowances == Q(6720023077418534761, 5827741286400000000)
    assert rows['private screens'] == Q(
        16009738621599213940791457, 8490923569918771200000000)
    # Full-grid tail cost: interior terms have mass/3 = price*step.
    assert mass/3 == 2*scalar*top/bands
    assert rows['private screens'] - base == xi + last/3 + 2*scalar*top
    assert max(rows[name] for name in rows if name.startswith('old ')) == base+near_with_allowances
    assert max(rows[name]-base for name in ('shape draws', 'private screens', 'admissions')) < near_with_allowances

    f = 1-Q(1, 2*bands)
    # All band powers scale with i squared. The sibling gap factor
    # 2i-1-i^2/(2*bands) is increasing on 1 <= i <= bands.
    geometry = {
        'cubic modulus': (2-3*ratio)*height,
        'top rational G.17': (15*(1+height-z)-33*ratio*height)/32,
        'least band area': (2*height-z)/bands**2,
        'least root width gap': (1-ratio)*height/bands**2,
        'least sibling gap': f*z/bands**2,
        'least parent above width': (f*z-height)/bands**2,
        'least trimmed band width': (1-f)*z/bands**2,
        'largest parent below M': 1-z,
        'internal area after allowances': xi,
    }
    assert all(gap > 0 for gap in geometry.values())
    r13_rounding(degree, base, height, z, bands, cutoff, width, xi, near,
                 Q(0), (), expected_depths=None, label='r30 old', top_ratio=ratio)

    # The finite tuple check uses an input size without materializing it.
    power = 2**26
    assert Q(1, 2) < degree < 2 and power//4 > (power+1).bit_length()+4
    assert Q(1, 2**39) < z/bands**2 < z < 1
    assert Q(1, 2**19) < mass/degree < last/degree
    assert z*last/degree < 1 and power-39-19 > 6
    assert power//2-40 > (12*bands).bit_length()
    assert power//4-21 > 24*bands
    assert Q(6, 24*bands+1)+Q(3, 12*bands+1) < 1-f

    aux, aux_price = Q('.84432'), Q('1.10139')
    aux_loss = aux_price-2*xi
    aux_degree = 4/(3*aux*aux_loss)
    assert aux+aux_price == Q(194571, 100000)
    n = 2**800+37
    old_scale = Q(r06_degree(n, degree)*n.bit_length())/degree
    aux_scale = Q(r06_degree(n, aux_degree)*n.bit_length())/aux_degree
    old_bits, aux_bits = ceil(base*old_scale), ceil(aux*aux_scale)
    assert old_bits < aux_bits and cutoff*old_bits < cutoff*aux_bits
    assert aux-base == Q('.09432') and cutoff*(aux-base) > 0
    assert cutoff*aux_bits+2 < (n-1)//r06_degree(n, degree)-1

    old_fields, extra_fields = Q('.003'), Q('.10030')
    old_dimensions = old_fields+base
    assert base+extra_fields == Q('.85030')
    rank, rare_rank, rare_inverse = Q('.76'), Q('.756'), Q('.009')
    assert rank-old_dimensions == Q('.007')
    assert rare_rank-old_dimensions == Q('.003')
    assert old_fields-rare_inverse == Q('-.006')
    rational, extra_base, aux_width, sample = map(Q, ('.92797', '.82767', '.958', '.94'))
    directory = max(rational, aux+old_fields, extra_fields+extra_base)
    assert directory == rational < sample and aux_price < near_with_allowances
    model_excess = (2*aux_width-1/(3*aux_degree*rational)
                    -(1/aux_degree+aux_degree*aux_width)/(3*aux)-aux)
    assert model_excess == Q(901771665316791085324223531, 256148463562087486476600000000)
    assert model_excess > Q('.0035')
    extra_degree, extra_width = Q('1.4135'), Q('.955265')
    extra_scan = max(2*extra_width, 2*extra_width-1/(3*extra_degree*rational)+extra_fields)
    assert extra_scan < Q('1.910535')
    scan = max(Q('1.910535'), old_fields+2*aux_width+Q('.00001'))
    full = rank+max(near_with_allowances, aux_price, directory)
    rare = rare_rank+rare_inverse+max(near_with_allowances, aux_price, directory)
    solve, roots = 2*sample, (1+Q(65, 64))*sample
    assert (scan, full, rare, solve, roots) == (
        Q(191901, 100000), Q(11149106455082534761, 5827741286400000000),
        Q(11178245161514534761, 5827741286400000000), Q(47, 25), Q(6063, 3200))
    assert Q(48, 25)-max(scan, full, rare, solve, roots) == Q(99, 100000)

    original_base = Q('.84432')
    cover_saving = (original_base-Q('.810003')+2*xi)/2**20-2*xi
    assert cover_saving == Q(26691, 2097152000000) > xi
    # Third-box early names are diffuse even at the larger pilot cover.
    for cover in map(Q, ('.810003', '.708703')):
        assert original_base-cover > (original_base-cover+2*xi)/8-2*xi > 0
    assert 3*xi < Q('.81') and 2*xi > 0

    # Independent finite check: first child can visit and then be discarded
    # by failure of the second child. Use equally likely child outcomes.
    laws = (('none', 'late', 'early'), ('none', 'late', 'fail', 'factor'))
    for order, wanted in ((laws, Q(1, 4)), (laws[::-1], Q(1, 3))):
        attempts = list(product(*order))
        first_mass = Q(0)
        for i, law in enumerate(order):
            first_mass += (prod(Q(later.count('none'), len(later)) for later in order[:i])
                           *Q(law.count('late'), len(law))
                           *prod(Q(sum(x not in ('fail', 'factor') for x in later), len(later))
                                 for later in order[i+1:]))
        retry = Q(sum('fail' in tape for tape in attempts), len(attempts))
        assert first_mass == wanted and retry == Q(1, 4)
        hits = 0
        for tape in product(attempts, repeat=2):
            for children in tape:
                if 'fail' in children:
                    continue
                if 'factor' not in children:
                    hits += next((mark for mark in children if mark != 'none'), None) == 'late'
                break
        assert Q(hits, len(attempts)**2) == first_mass*(1+retry)

    # Recompute the submitted fixture as a product measure on absorbing
    # ordered trials. Once a trial absorbs, subsequent tape is unused.
    submitted = (('fail', 'factor', 'none', 'late', 'early'),
                 ('none', 'early', 'late', 'outside'))
    for order, wanted in ((submitted, Q(31, 100)), (submitted[::-1], Q(31, 125))):
        outcomes = Counter()
        for children in product(*order):
            trial = next((x for x in children if x in ('fail', 'factor')), None)
            if trial is None:
                trial = next((x for x in children if x != 'none'), 'none')
            outcomes[trial] += 1
        total = sum(outcomes.values())
        assert Q(outcomes['late'], total)*sum(
            Q(outcomes['fail'], total)**i for i in range(3)) == wanted
    assert 4*comb(32, 3) == 19840

    # The kernel is lost only once. Exhaust all triples of generators
    # on four bits and take the images under erasure of the two old bits.
    def span(generators):
        result = {0}
        for value in generators:
            result |= {v ^ value for v in result}
        return result

    tight = 0
    for public, first, second in product(range(16), repeat=3):
        w = span((public,))
        v = span((public, first, second))
        projected_w = {value >> 2 for value in w}
        projected_v = {value >> 2 for value in v}
        old_w = sum(value < 4 for value in w)
        old_v = sum(value < 4 for value in v)
        assert len(v)*len(projected_w)*old_w == len(w)*len(projected_v)*old_v
        tight += len(v) == 4*len(w) and projected_v == projected_w
    assert tight

    print('r30 old grid power margins', {name: str(gap) for name, gap in geometry.items()})
    print('r30 old per-attempt prices', {name: str(value-base) for name, value in rows.items()
                                       if name.startswith('old ') or name == 'private screens'})
    print('r30 original pilot cover saving', cover_saving, 'old dimensions', old_dimensions,
          'auxiliary count-model excess', model_excess)
    print('r30 exact scan, full, rare, solve, roots', scan, full, rare, solve, roots)


def verify_round_thirty_one():
    b_old, b_aux, k_old = Q(3, 4), Q(10554, 12500), Q(1023, 1000)
    slots, extra_slots = Q(3, 1000), Q(1003, 10000)
    aux_price = Q(110139, 100000)
    xi = Q(1, 10**8)
    k_aux = 4 / (3*b_aux*(aux_price-2*xi))
    v, bands = 2**20, 2**18
    base_gap = b_aux-b_old
    assert base_gap == Q(1179, 12500)
    for n in (2**48-1, 2**48, 2**192+1, 2**800+37):
        exponents = []
        for b, k in ((b_old, k_old), (b_aux, k_aux)):
            d = r06_degree(n, k)
            mb = n.bit_length()
            assert d % 2 == 1 and (d-2)**3*mb < k**3*n <= d**3*mb
            height = b*d*mb/k
            exponent = ceil(height)
            assert exponent-1 < height <= exponent
            exponents.append(exponent)
        old, aux = exponents
        assert old < aux < v*old < v*aux

    def first_moment(k, b, width, split, fields):
        rational_loss = 1/(3*k*Q(92797, 100000))
        early = fields+2*split-rational_loss
        slope = 2-k/(3*b)
        late = fields+width*slope-rational_loss-1/(3*k*b)
        # G.8 is normalized by m_P/T. Dividing the smooth endpoint
        # by a can only reduce its error, with modulus unchanged.
        error = Q(99, 200)*(1+k*k*split)-Q(201, 200)
        assert slope > 0 and late > early
        return late, early, error

    width, extra_width = Q(479, 500), Q(191053, 200000)
    extra_k, extra_base = Q(2827, 2000), Q(82767, 100000)
    split, middle_split, window = Q(27, 50), Q(251, 500), Q(379, 500)
    ca, _, ea = first_moment(k_aux, b_aux, width, split, slots)
    cf, _, ef = first_moment(extra_k, extra_base, extra_width, split, extra_slots)
    cz, small, ez = first_moment(k_aux, window, width, middle_split, slots)
    exception = ca-window
    assert ea > Q(1, 50) and ef > Q(1, 50) and ez > Q(1, 1250)
    assert cz > max(small, exception)
    assert ca == Q(217941487810744760126676935531, 256148463562087486476600000000)
    assert cf == Q(251863629885640073, 271410704103412500)
    assert cz == Q(174248138849332801789338990083, 229960838757890746102500000000)
    sample, private = Q(47, 50), Q(19, 25)
    caps = Q(43, 50), Q(233, 250)
    mass_floor = Q(933, 1000)
    gaps = {
        'auxiliary Markov': caps[0]-ca,
        'extra Markov': caps[1]-cf,
        'index probability': mass_floor-max(caps[0]+slots, caps[1]),
        'index hits': sample-mass_floor,
        'middle Markov': Q(7579, 10000)-cz,
        'window labels versus counted rows': window-Q(7579, 10000),
    }
    assert all(gap > 0 for gap in gaps.values())
    assert gaps['auxiliary Markov'] > Q(9, 1000)
    assert gaps['extra Markov'] > Q(4, 1000)
    assert gaps['middle Markov'] > Q(17, 100000)

    paid = b_old+slots
    for debit, dimension, threshold in ((0, paid, Q(767, 1000)),
                                        (slots, b_old, Q(191, 250))):
        effective = private-debit
        assert effective-dimension == Q(7, 1000)
        assert 2*effective-dimension == threshold
        assert dimension > private/2
    assert min(private-slots, 2*(private-slots)-Q(763, 1000))-b_old == Q(1, 1000)
    assert private-Q(4, 5) == -Q(1, 25)
    assert max(-Q(4, 5), 2*(Q(189, 250)-Q(4, 5))) == -Q(11, 125)

    t = Q(131, 200)
    h = (Q(1, 2)+Q(1, 100*bands))*3*k_old*t*t/2
    rational_loss = (1+2*h+Q(1, v))/(3*k_old*b_old)
    g = (b_old+rational_loss+3*xi)/(2*b_old-k_old/3)
    near_price = k_old*g/3+rational_loss+2*xi
    directory = max(slots+b_aux, extra_slots+extra_base, Q(92797, 100000))
    assert near_price > max(aux_price, directory)
    costs = (max(slots+2*width+Q(1, 100000), Q(382107, 200000)),
             private+near_price, 2*sample, sample+Q(65, 64)*sample)
    assert costs == (Q(191901, 100000), Q(11149106455082534761, 5827741286400000000),
                     Q(47, 25), Q(6063, 3200))
    assert Q(48, 25)-max(costs) == Q(99, 100000)
    assert aux_price+b_aux == Q(194571, 100000)
    print('r31 base gap, upper entry gap', base_gap, v*base_gap)
    print('r31 G.8 normalized error savings', ea, ef, ez)
    print('r31 first-moment exponents', ca, cf, cz, 'middle alternatives', small, exception)
    print('r31 fixed margins', {name: str(gap) for name, gap in gaps.items()})
    print('r31 exact charges', *costs)
    verify_round_thirty_one_fixtures()


def verify_round_thirty_one_fixtures():
    def gf2_rank(columns):
        pivots = {}
        for col in columns:
            while col:
                lead = col.bit_length()
                if lead not in pivots:
                    pivots[lead] = col
                    break
                col ^= pivots[lead]
        return len(pivots)

    # Identify the quotient by a linear map. Bits 0--2 are paid,
    # and public rows equate each of bits 4 and 5 to bit 3.
    rows = (17, 12, 8, 1, 34)
    keys = tuple((row >> 3).bit_count() % 2 for row in rows)
    weights = (1, 2, 1, 1, 2)
    means = []
    for eligible in (range(5), range(4)):
        first = second = 0
        for word in product(range(5), repeat=5):
            retained = [keys[i] for i in word if i in eligible]
            repeats = len(retained)-len(set(retained))
            weight = prod(weights[i] for i in word)
            first += weight*repeats
            second += weight*repeats**2
        mean = Q(first, 7**5)
        assert 0 <= Q(second, 7**5)-mean**2 <= 5
        means.append(mean)
    assert means == [Q(8314, 2401), Q(34430, 16807)]

    # The within-slot pair needs a public witness using another slot.
    public = (4 | 8 | 16, 8 | 32)
    private_pair = 1 | 16 | 32
    assert gf2_rank(public+(private_pair ^ (1 | 4),)) == gf2_rank(public)
    assert gf2_rank(public[:1]+(private_pair ^ (1 | 4),)) > gf2_rank(public[:1])

    def window_gain(columns):
        return gf2_rank(x & 15 for x in columns)-gf2_rank(x & 12 for x in columns)

    counts = Counter()
    for public_cols in combinations(range(4, 16), 3):
        for private_cols in combinations((1, 5, 10, 17, 23), 2):
            joined = public_cols+private_cols
            gain = window_gain(joined)-window_gain(public_cols)
            full = gf2_rank(joined)-gf2_rank(public_cols)
            assert 0 <= gain <= full
            counts['cases'] += 1
            counts['positive'] += gain > 0
            counts['strict'] += gain < full
    assert tuple(counts[name] for name in ('cases', 'positive', 'strict')) == (2200, 1694, 1167)

    # Partitions classify all subspaces generated by the five-vertex
    # edge differences. Rank is the sum of block sizes minus one.
    partitions = 0
    for blocks in product(range(5), repeat=5):
        if any(label > max(blocks[:i], default=-1)+1 for i, label in enumerate(blocks)):
            continue
        rank = 5-len(set(blocks))
        assert sum(blocks[i] == blocks[j] for i, j in product(range(5), repeat=2)) <= 5+rank*(rank+1)
        partitions += 1
    edges = list(product(range(5), repeat=2))
    forest = 0
    for sequence in product(edges, repeat=3):
        components = list(range(5))
        for i, j in sequence:
            if components[i] == components[j]:
                break
            source, target = components[i], components[j]
            components = [target if label == source else label for label in components]
        else:
            forest += 1
    assert partitions == 52 and forest == 5280 and len(edges)**3 == 15625

    seen = set()
    atoms = 0
    for a, b, c, d in ((1, 0, 0, -2), (1, 0, 6, 1), (7, 1, 0, 1)):
        disc = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
        for y in (3, 5, 7, 11, 13, 17, 19):
            for x in range(1, y):
                norm = abs(sum(coeff*x**(3-i)*y**i for i, coeff in enumerate((a, b, c, d))))
                if norm == 0:
                    continue
                atoms += 1
                # Enumerate divisors and keep only primes.
                primes = [p for p in range(7, norm+1) if norm % p == 0
                          and all(p % q for q in range(2, isqrt(p)+1))]
                for p in primes:
                    if p == y:
                        assert a % p == 0
                        seen.add('denominator')
                    elif a*disc % p == 0:
                        seen.add('field exception')
                    else:
                        root = next(z for z in range(p) if (y*z-x) % p == 0)
                        assert (a*root**3+b*root**2+c*root+d) % p == 0
                        assert (3*a*root**2+2*b*root+c) % p != 0
                        val = 1
                        while norm % p**(val+1) == 0:
                            val += 1
                        seen.add('odd' if val % 2 else 'even')
    assert atoms == 204 and seen == {'denominator', 'field exception', 'odd', 'even'}
    print('r31 finite replays', means, dict(counts), partitions, forest, atoms)


def verify_round_thirty_two():
    base, aux_setup = Q(10554, 12500), Q(110139, 100000)
    old, slack, cutoff = Q(3, 4), Q(1, 10**8), 2**20
    k = 4 / (3 * base * (aux_setup - 2 * slack))
    r, r_extra = Q(187, 200), Q(92797, 100000)
    slope = 2 - k / (3 * base)
    rational_loss = 1 / (3 * k * r)
    extra_rational_loss = 1 / (3 * k * r_extra)
    width = Q(1, 10000) + (base + rational_loss + 1 / (3 * k * base)) / slope
    assert width == Q(88295723954710426751784307963, 92521043156999579650000000000)

    late = slope * width - rational_loss - 1 / (3 * k * base)
    restricted_tail = late - (extra_rational_loss - rational_loss)
    early = 2 * Q(27, 50) - rational_loss
    square, shared = late - r_extra, 2 * late - r_extra
    assert late == Q(291372567157618409107, 345038718334223475000)
    assert restricted_tail == Q(1261230320177831160293246079769909,
                                1496867583940948749097631250000000)
    assert max(early, square, shared) < restricted_tail

    k_extra, b_extra, delta, width_extra = (
        Q(2827, 2000), Q(82767, 100000), Q(1003, 10000), Q(191053, 200000))
    extra_slope = 2 - k_extra / (3 * b_extra)
    extra_loss = 1 / (3 * k_extra * r_extra)
    extra_late = delta + extra_slope * width_extra - extra_loss - 1 / (3 * k_extra * b_extra)
    assert extra_late == Q(251863629885640073, 271410704103412500)
    assert delta + Q(27, 25) - extra_loss < extra_late
    progression_error = min(Q(99, 200) * (1 + Q(27, 50) * degree**2) - Q(201, 200)
                            for degree in (k, k_extra))

    old_rows, _, _, _, near, _, _ = r18_old_costs(
        old, Q(1023, 1000), Q(131, 200), slack, Q(70710679, 10**8),
        2**18, cutoff, Q(16, 25))
    price = max(old_rows.values()) - old
    assert price == near + 2 * slack == Q(6720023077418534761, 5827741286400000000)
    assert price > max(aux_setup, base, b_extra + delta, r, r_extra)

    sample, private, rare, inverse_mass = Q(47, 50), Q(757, 1000), Q(94, 125), Q(1, 200)
    assert private == rare + inverse_mass
    assert 2 * private - old == Q(191, 250)
    assert old > private / 2
    aux_scan = 2 * width + Q(1, 100000)
    extra_scan = 2 * width_extra + Q(1, 200000)
    charges = (max(aux_scan, extra_scan), private + price,
               2 * sample, (1 + Q(65, 64)) * sample)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert base + aux_setup == Q(194571, 100000)

    margins = {
        'aux base over old': base - old,
        'aux model slope': slope,
        'extra model slope': extra_slope,
        'ordinary endpoint above base': late - base,
        'aux scan allowance to 1.909': Q(1909, 1000) - aux_scan,
        'extra visit guard': extra_loss - delta,
        'extra scan allowance': extra_scan - 2 * width_extra,
        'private collection to binding cap': extra_scan - charges[1],
        'old rare batch misses variant B cap': Q(765, 1000) + price - extra_scan,
        'target headroom': Q(1923, 1000) - max(charges),
        'auxiliary pool Markov surplus': Q(86, 100) - late - Q(15, 1000),
        'extra pool Markov surplus': Q(932, 1000) - extra_late - Q(4, 1000),
        'index sampling': sample - Q(933, 1000),
        'progression error surplus': progression_error - Q(1, 50),
        'small G omission': 3 - 2 * width,
        'determinant spacing absorbs the endpoint': Q(27, 25) - r,
        'pair exponent below .761': Q(761, 1000) - shared,
        'cover Markov surplus': Q(8428, 10000) - restricted_tail - Q(1, 5000),
        'cover polynomial slack': Q(843, 1000) - Q(8428, 10000),
        'ambient window exceeds cover': base - Q(843, 1000),
        'full repeat mass allowance': private - old,
        'rare lift dimension allowance': rare - old,
        'old dimension exceeds standard deviation': old - private / 2,
    }
    assert all(gap > 0 for gap in margins.values()), margins
    print('r32 exact scan, private, solve, roots', *charges)
    print('r32 auxiliary width, scan', width, aux_scan)
    print('r32 early, restricted tail, square, shared', early, restricted_tail, square, shared)
    print('r32 strict margins', {name: str(gap) for name, gap in margins.items()})
    verify_round_thirty_two_fixtures()


def verify_round_thirty_two_fixtures():
    # On a complete integer fibre (even without primality), solve for the
    # first offset and recover the second value from the determinant.
    points = [(x, y) for y in (3, 5, 7, 11, 13) for x in range(1, y)]
    scale = 41
    nonunit = 0
    for (x, y), (u, v) in combinations(points, 2):
        signed_det = y * u - v * x
        denominator = ceil(Q(3 * scale, y))
        fibres = {}
        for public_prime in range(31, scale + 1):
            for offset in range(1, public_prime):
                first = public_prime * x - offset * y
                second = public_prime * u - offset * v
                assert y * second - v * first == public_prime * signed_det
                fibres.setdefault(first, set()).add(second)
        for values in fibres.values():
            least, largest = min(values), max(values)
            modulus = abs(signed_det)
            assert all((value - least) % modulus == 0 for value in values)
            assert largest - least < denominator * modulus
            divisor = gcd(least, modulus)
            near_zero = {value for value in values if 0 < abs(value) < divisor * denominator}
            assert all(value % divisor == 0 for value in near_zero)
            assert len(near_zero) <= 2 * (denominator - 1)
            nonunit += len(values) > 1 and divisor > 1
    assert nonunit > 0

    # Bits 0--2 are T, bits 3--5 are A, bit 6 is paid. Public
    # combinations at zero T have no A component in this example.
    public = {1 | 8, 2 | 16, 4 | 32, 64}
    span = {0}
    for vector in public:
        span |= {word ^ vector for word in span}
    assert all((word & 56) == 0 for word in span if word & 7 == 0)
    lifts = 0
    for left, right in combinations(range(0, 128, 8), 2):
        if left ^ right in span:
            assert left & 56 == right & 56
            lifts += 1
    assert lifts == 8
    print('r32 finite checks, nonunit fibres and projected collisions', nonunit, lifts)


def verify_round_thirty_three():
    old, degree, terminal = Q(3, 4), Q(1023, 1000), Q(131, 200)
    base, auxiliary_price, slack = Q(10554, 12500), Q(110139, 100000), Q(1, 10**8)
    bands, cutoff = 2**18, 2**20
    top_prime = 3 * degree * terminal**2 / 2
    top_width = top_prime / 2 + top_prime / (100 * bands)
    child_cutoff = Q(16, 25) * top_width
    old_rows, _, _, _, near, _, _ = r18_old_costs(
        old, degree, terminal, slack, Q(70710679, 10**8), bands, cutoff, Q(16, 25))
    attempt = max(old_rows.values()) - old
    terminal_width = (old + (1 + 2 * top_width + Q(1, cutoff)) / (3 * degree * old)
                      + 3 * slack) / (2 - degree / (3 * old))
    terminal_endpoint = 1 + 2 * top_width + degree**2 * terminal_width
    terminal_norm = terminal_endpoint / (3 * degree * old)
    square_upper = 2 * terminal_width - 4
    marked_upper = 2 * terminal_width - terminal_norm - 1 / (12 * degree)
    assert marked_upper == Q(78787252363613, 117849600000000)
    top_norm = degree * top_width / (3 * child_cutoff)
    assert top_norm == Q(341, 640)
    top_area = 2 * top_width - top_prime
    assert top_area == Q(52667109, 1048576000000000)
    assert 2 * terminal_width - old - near == 3 * slack

    joint = auxiliary_price - 2 * slack
    aux_degree = 4 / (3 * base * joint)
    rational = 1 / (3 * aux_degree * base)
    direct_norm = cutoff * (joint - rational)
    entry_width = 3 * base * (direct_norm - rational) / aux_degree
    endpoint = 1 + aux_degree**2 * entry_width
    mean_lower = 2 * entry_width - old * cutoff - base - rational - direct_norm
    rarity = direct_norm - (old * cutoff + auxiliary_price)
    assert direct_norm == Q(338347001856, 390625)
    assert mean_lower == Q(1099797230574681045256411509847, 781250000000000000000000)
    assert rarity == Q(996690292017, 12500000)

    ordinary_rational = Q(187, 200)
    ordinary_width = Q(1, 10000) + (base + rational + 1 / (3 * aux_degree * ordinary_rational)) / (
        2 - aux_degree / (3 * base))
    extra_width = Q(191053, 200000)
    extra_field_visits = 2 * extra_width + Q(1003, 10000) - 1 / (
        3 * Q(2827, 2000) * Q(92797, 100000))
    scan = max(2 * ordinary_width + Q(1, 100000), 2 * extra_width + Q(1, 200000))
    sample, private, cover = Q(47, 50), Q(757, 1000), Q(843, 1000)
    charges = (scan, private + max(attempt, ordinary_rational, auxiliary_price),
               2 * sample, (1 + Q(65, 64)) * sample)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert base + auxiliary_price == Q(194571, 100000)

    margins = {
        'terminal square debit': marked_upper - square_upper,
        'marked parents to .669': Q(669, 1000) - marked_upper,
        'weighted marked-parent loss': old - Q(669, 1000),
        'terminal progression surplus beyond .30': Q(99, 200) * terminal_endpoint - Q(261, 200),
        'determinant below new prime': 4 - 2 * terminal_width,
        'top two-slope area beyond 5e-8': top_area - Q(5, 10**8),
        'top divided rational endpoint': 1 + top_width - top_prime,
        'top cubic width': 2 * top_width - 3 * child_cutoff,
        'top window square deletion': old - top_norm,
        'auxiliary width over entry modulus': entry_width - old * cutoff,
        'auxiliary two-slope variance': 2 * entry_width - old * cutoff - base - rational,
        'auxiliary unit mask': base - rational,
        'auxiliary mean beyond 1407740': mean_lower - 1407740,
        'auxiliary endpoint in log-M units': endpoint - 1,
        'auxiliary progression in log-M units': (15 * endpoint - 33) / 32,
        'auxiliary deleted radii': 2 * 1100000 * base - 2 * direct_norm - 1,
        'auxiliary mass debit beyond 79735': rarity - 79735,
        'window over public cover': base - cover,
        'window over support threshold': base - private,
        'auxiliary exhaustion below attempt cap': attempt - auxiliary_price,
        'extra field visits below rational scan': 2 * extra_width - extra_field_visits,
        'private collection below scan': scan - charges[1],
        'conditional headroom': Q(1923, 1000) - scan,
    }
    assert all(margin > 0 for margin in margins.values()), margins
    print('r33 exact marked upper, top area, top norm', marked_upper, top_area, top_norm)
    print('r33 exact direct norm, mean lower, rarity', direct_norm, mean_lower, rarity)
    print('r33 exact charges and standing coefficient', *charges, base + auxiliary_price)
    print('r33 strict margins', {name: str(gap) for name, gap in margins.items()})


def verify_round_thirty_four():
    old_base, old_degree, top = Q(3, 4), Q(1023, 1000), Q(131, 200)
    slack, bands, cutoff = Q(1, 10**8), 2**18, 2**20
    old_rows, _, _, _, near_price, _, _ = r18_old_costs(
        old_base, old_degree, top, slack, Q(70710679, 10**8), bands, cutoff, Q(16, 25))
    old_attempt = near_price + 2*slack
    shape_debit = old_rows['shape draws'] - old_base
    assert old_attempt == Q(6720023077418534761, 5827741286400000000)
    assert max(old_rows[name] - old_base for name in old_rows if name.startswith('old ')) == old_attempt
    assert old_attempt > old_rows['private screens'] - old_base > shape_debit

    base, entry_cap = Q(10554, 12500), Q(110139, 100000)
    joint = entry_cap - 2*slack
    degree = 4/(3*base*joint)
    rational_loss = 1/(3*degree*base)
    entry_width = 3*base*((joint - rational_loss)*cutoff - rational_loss)/degree
    endpoint = 1 + degree**2*entry_width
    # B.26 has density coefficient log(X)/(3 log(Y)), scaled by d/Lambda.
    thin_density = endpoint/(3*degree*base*(cutoff//4))
    square_saving = base*cutoff/4
    assert endpoint == 3*cutoff
    assert thin_density == Q(165208497, 50000000) and square_saving > thin_density
    raw_saving = thin_density - entry_cap - old_attempt
    assert raw_saving == Q(1223441704754636011, 1165548257280000000)
    assert raw_saving > Q(1049, 1000)

    private, public = Q(757, 1000), Q(47, 50)
    old_demand = old_base*cutoff
    batch_trials = private + entry_cap
    prime_saving = min(square_saving, 2*entry_width - old_demand) - 2*batch_trials
    assert prime_saving == Q(2213297053, 10000)
    assert private - old_base == Q(7, 1000)
    assert 2*private - old_base == Q(191, 250)

    auxiliary_rational, extra_rational = Q(187, 200), Q(92797, 100000)
    extra_width, extra_count, extra_base, extra_degree = (
        Q(191053, 200000), Q(1003, 10000), Q(82767, 100000), Q(2827, 2000))
    auxiliary_width = ((base + rational_loss + 1/(3*degree*auxiliary_rational)) /
                       (2 - degree/(3*base)) + Q(1, 10000))
    auxiliary_scan = 2*auxiliary_width + Q(1, 100000)
    extra_scan = 2*extra_width + Q(1, 200000)
    extra_visits = 2*extra_width + extra_count - 1/(3*extra_degree*extra_rational)
    directory = max(base, extra_count + extra_base, auxiliary_rational, extra_rational)
    charges = (max(auxiliary_scan, extra_scan), private + max(old_attempt, entry_cap, directory),
               2*public, Q(129, 64)*public)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert base + entry_cap == Q(194571, 100000)
    margins = {
        'shape debit to old attempt': old_attempt - shape_debit,
        'G.8 error in log M units': Q(99, 200)*endpoint - Q(201, 200),
        'square/exception to thin norm bound': square_saving - thin_density,
        'thin-slot Markov': raw_saving - Q(9, 10),
        'thin deletion through batch': Q(9, 10) - private,
        'denominator above all window primes': entry_width - base*cutoff,
        'strip width above demand': entry_width - old_demand,
        'determinant term to reciprocal-prime term': 2*entry_width - old_demand - square_saving,
        'batch prime overlap': prime_saving,
        'small-mass repeat deletion': 2 - 2*private,
        'repeat threshold above standard deviation': old_base - private/2,
        'rare threshold above old dimensions': Q(94, 125) - old_base,
        'index draws above min mass exponent': public - Q(933, 1000),
        'extra visits below rational scan': 2*extra_width - extra_visits,
        'auxiliary scan below claimed bound': Q(1909, 1000) - auxiliary_scan,
        'entry below old attempt': old_attempt - entry_cap,
        'directory below old attempt': old_attempt - directory,
        'private collection below scan': extra_scan - charges[1],
        'augmented solve below scan': extra_scan - charges[2],
        'lift below scan': extra_scan - charges[3],
        'conditional headroom': Q(1923, 1000) - extra_scan,
    }
    assert all(margin > 0 for margin in margins.values()), margins
    print('r34 exact thin density, raw saving, prime overlap saving', thin_density, raw_saving, prime_saving)
    print('r34 exact top-level charges and standing coefficient', *charges, base + entry_cap)
    print('r34 fixed margins', {name: str(margin) for name, margin in margins.items()})


def verify_round_thirty_five():
    old_base, degree, top = Q(3, 4), Q(1023, 1000), Q(131, 200)
    slack, bands, cutoff = Q(1, 10**8), 2**18, 2**20
    ratio, shrink, slope = Q(16, 25), Q(8, 25), Q(51, 100)
    old_rows, height, top_area, g, near, interior_mass, last_mass = r18_old_costs(
        old_base, degree, top, slack, Q(70710679, 10**8), bands, cutoff, ratio)
    step = top / bands
    assert Q(3, 2) * (interior_mass * step**2 * sum(i*i for i in range(1, bands))
                      + last_mass * top**2) == 1
    assert last_mass == Q(44407983489887752244864953, 70757696415989760000000000)
    old_attempt = near + 2*slack
    assert old_attempt == Q(6720023077418534761, 5827741286400000000)
    assert old_attempt == max(old_rows[name] - old_base for name in old_rows
                              if name.startswith('old '))
    x = ratio*height
    u = shrink*x
    w = slope*u
    theta = 1 + 2*height + degree**2 * g * old_base
    width = old_base*g
    norm_loss = theta/(3*degree*old_base)
    marked = max(2*width - norm_loss - 1/(12*degree), 2*width - 4)
    assert marked == Q(78787252363613, 117849600000000)
    breadth_top = degree*(height-x/8)/(3*shrink*x)
    breadth_first = degree*(slope*x-u/8)/(3*shrink*u)
    assert (breadth_top, breadth_first) == (Q(7843, 5120), Q(16027, 10240))
    square_margin = old_base - degree*w/(3*shrink*u)
    assert square_margin == Q(6609, 32000)
    local_collision = 2*width - old_base - old_attempt
    assert local_collision == slack and 10**8 * local_collision == 1

    aux_base, aux_cap = Q(10554, 12500), Q(110139, 100000)
    public, private = Q(47, 50), Q(757, 1000)
    aux_degree = 4/(3*aux_base*(aux_cap-2*slack))
    aux_rational = Q(187, 200)
    aux_width = ((aux_base + 1/(3*aux_degree*aux_rational) + 1/(3*aux_degree*aux_base))
                 / (2 - aux_degree/(3*aux_base)) + Q(1, 10000))
    extra_width, extra_degree, extra_rational = Q(191053, 200000), Q(2827, 2000), Q(92797, 100000)
    extra_visits = 2*extra_width + Q(1003, 10000) - 1/(3*extra_degree*extra_rational)
    scan = max(2*aux_width + Q(1, 100000), 2*extra_width + Q(1, 200000))
    charges = (scan, private + max(old_attempt, aux_rational, aux_cap),
               2*public, (1+Q(65, 64))*public)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert aux_base + aux_cap == Q(194571, 100000)
    margins = {
        'combined lattice area above quoted': 2*w-u-Q(13, 10000),
        'combined principal row above quoted': (15*(1+w)-33*u)/32-Q(415, 1000),
        'combined root modulus above quoted': 2*height-u-Q(59, 100),
        'incidence rational errors': min(2*w-shrink*u, 1-u),
        'square and field exceptions': square_margin,
        'top square modulus': 2*height-2*x,
        'first-internal square modulus': 2*height-x-2*u,
        'top rational area': 2*height-top_area,
        'breadth to attempt': min(breadth_top, breadth_first)-old_attempt,
        'marked rounding cushion': Q(669, 1000)-marked,
        'marked root integral': old_base-Q(669, 1000),
        'marked norm G.8': Q(99, 200)*theta-Q(201, 200),
        'determinant uniqueness': 4-2*width,
        'launch rank width': width-old_base,
        'growing threshold to collision': 2*last_mass-Q(1, 5)-1,
        'thin deletion across batch': Q(9, 10)-private,
        'repeat raw mass margin': 1-Q(7, 1000),
        'rare mass margin': 1-Q(5, 1000),
        'extended shape screens to attempt': old_attempt-old_rows['private screens']+old_base,
        'aux entry to attempt': old_attempt-aux_cap,
        'extra visit headroom': 2*extra_width-extra_visits,
        'aux scan to extra scan': scan-2*aux_width-Q(1, 100000),
        'scan to other charges': scan-max(charges[1:]),
    }
    assert all(value > 0 for value in margins.values()), margins

    # Compute signed cancellations with actual reduced fractions. A point
    # prime above the determinant bound has only one primitive representative.
    width, modulus, offset, parent = 18, 5003, 2017, 7
    label_points = {}
    parent_atoms = {}
    for den in range(2, width):
        if den == parent or any(den % i == 0 for i in range(2, den)):
            continue
        for num in range(1, den):
            atom = abs(modulus*num-offset*den)
            assert atom < width**4
            large_prime = atom
            for i in range(2, width**2+1):
                while large_prime % i == 0:
                    large_prime //= i
            if large_prime == 1:
                continue
            assert large_prime not in label_points
            label_points[large_prime] = (num, den)
            if num % parent == 2*den % parent:
                parent_atoms[atom] = large_prime
    assert len(label_points) == 22 and len(parent_atoms) == 4
    per_atom = Q(1, 6) + Q(1, 36)  # first trial, or retry after rejection
    entry_free, two_entries = Q(0), Q(0)
    for a, b in product(parent_atoms, repeat=2):
        signed = Q(a, b)
        if signed == 1:
            entry_free += per_atom**2
        else:
            assert signed.numerator % parent_atoms[a] == signed.denominator % parent_atoms[b] == 0
            two_entries += per_atom**2
    assert (entry_free, two_entries, two_entries*Q(2, 3)**2) == (Q(49, 324), Q(49, 108), Q(49, 243))
    print('r35 exact charges', *charges, 'standing', aux_base + aux_cap)
    print('r35 marked exponent, largest-tag mass, grown birth loss', marked, last_mass, 2*last_mass-Q(1, 5))
    print('r35 fixed margins', {name: str(value) for name, value in margins.items()})
    print('r35 exact signed fixture', len(label_points), entry_free, two_entries, two_entries*Q(2, 3)**2)


def verify_round_thirty_six():
    base = Q(10554, 12500)
    allowance = Q(1, 10**8)
    aux_raw = Q(110139, 100000)
    joint = aux_raw - 2*allowance
    degree = 4/(3*base*joint)
    rational = 1/(3*degree*base)
    width_ratio = 3*(joint-2*rational)/degree
    parent_ratio = allowance*(min(width_ratio-allowance,
                                  2*width_ratio-(joint+3*allowance)/base)//allowance)
    width, parent = base*width_ratio, base*parent_ratio
    assert parent_ratio == Q(25000106, 25000000)
    endpoint = 1+degree**2*width
    assert endpoint == 3
    algebraic = endpoint/(3*degree*parent)
    lower = Q(1687, 2000)
    algebraic_thin = endpoint/(3*degree*lower)
    records = 2*width-rational-algebraic
    thin = max(2*width-rational-algebraic_thin, records-lower)
    incidences = max(records, 2*records-lower)
    same_parent_pairs = 2*records-base-lower
    cover = (Q(843, 1000)+Q(42261, 50000))/2
    marked = Q(4221, 5000)
    saving = 2*width-parent-aux_raw
    assert cover == Q(84411, 100000)
    assert base-marked == Q(3, 25000)
    assert saving == Q(7015712052891561, 390625000000000000000000)
    omitted = 200_000_000
    private, public, old = Q(757, 1000), Q(47, 50), Q(3, 4)
    rare_mass, rare_rank = Q(1, 200), Q(94, 125)
    assert omitted*allowance == 2 and omitted*allowance-2*private == Q(243, 500)
    assert private-old == Q(7, 1000) and 2*private-old == Q(191, 250)
    assert rare_rank + rare_mass == private

    old_rows, _, _, _, near, _, _ = r18_old_costs(
        old, Q(1023, 1000), Q(131, 200), allowance, Q(70710679, 10**8),
        2**18, 2**20, Q(16, 25))
    old_attempt = near+2*allowance
    assert old_attempt == max(old_rows[name]-old for name in old_rows if name.startswith('old '))
    ordinary_cutoff = Q(187, 200)
    auxiliary_width = ((base + 1/(3*degree*ordinary_cutoff) + rational)
                       / (2-degree/(3*base))) + Q(1, 10000)
    extra_width, extra_degree = Q(191053, 200000), Q(2827, 2000)
    extra_cutoff, extra_fields = Q(92797, 100000), Q(1003, 10000)
    directory = max(base, ordinary_cutoff, extra_cutoff, extra_fields+Q(82767, 100000))
    extra_scan = 2*extra_width+Q(1, 200000)
    auxiliary_scan = 2*auxiliary_width+Q(1, 100000)
    charges = (max(extra_scan, auxiliary_scan, public),
               private+max(old_attempt, directory, aux_raw), 2*public, (1+Q(65, 64))*public)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert base+aux_raw == Q(194571, 100000)
    margins = {
        'full strip progressions': width-parent,
        'spacing absorbs endpoint': 2*width-parent-base,
        'one-point and conditional G.8 in log M units': Q(99, 200)*endpoint-Q(201, 200),
        'thin Markov': Q(2109, 2500)-thin,
        'second moment Markov': Q(42261, 50000)-incidences,
        'paired Markov': Q(1, 1000)-same_parent_pairs,
        'marked count rounding': marked-max(cover, Q(2109, 2500), Q(1, 1000)),
        'marked profile': base-marked,
        'per-address rounding': saving-allowance,
        'repeat deletion': omitted*allowance-2*private,
        'rare mass deletion': omitted*allowance-rare_mass,
        'rare support count': Q(843, 1000)-rare_rank,
        'rare rank headroom': rare_rank-old,
        'repeat concentration above standard deviation': old-private/2,
        'extra visits fit scan': 1/(3*extra_degree*extra_cutoff)-extra_fields,
        'ordinary auxiliary to extra scan': extra_scan-auxiliary_scan,
        'index work below scan': extra_scan-public,
        'private and backend to scan': extra_scan-max(charges[1:]),
        'conditional claim below target': Q(1923, 1000)-extra_scan,
    }
    assert all(margin > 0 for margin in margins.values()), margins
    print('r36 exact charges', *charges, 'standing', base+aux_raw)
    print('r36 thin, second moment, same-parent pair exponents', thin, incidences, same_parent_pairs)
    print('r36 fixed margins', {name: str(margin) for name, margin in margins.items()})
    verify_round_thirty_six_finite()


def verify_round_thirty_six_finite():
    def factor(value):
        result = Counter()
        divisor = 2
        while divisor**2 <= value:
            while value % divisor == 0:
                result[divisor] += 1
                value //= divisor
            divisor += 1
        if value > 1:
            result[value] += 1
        return result

    field_prime, offset, width = 8191, 4769, 2048
    modulus = offset**3+offset*field_prime**2+field_prime**3
    records = []
    for den in range(width//2+1, 3*width//4+1):
        if factor(den) != {den: 1}:
            continue
        for num in range(1, den):
            numerator = offset*den-field_prime*num
            if not field_prime*width//16 <= numerator <= field_prime*width//8:
                continue
            norm = num**3+num*den**2+den**3
            if gcd(numerator*norm*field_prime, modulus) != 1 or max(factor(numerator)) > 251:
                continue
            factors = factor(norm)
            above_base = [p for p in factors.elements() if p > 251]
            if len(above_base) != 1 or above_base[0] > 997:
                continue
            parent = above_base[0]
            labels = {p: (p, num*pow(den, -1, p) % p) for p in factors}
            window = {labels[p]: factors[p] for p in factors if 40 < p <= 251}
            records.append((num, den, labels[parent], window))
    incidences = Counter(label for _, _, _, window in records for label in window)
    assert (len(records), len(incidences), sum(n*n for n in incidences.values())) == (7, 11, 14)
    covers = 0
    for size in range(len(incidences)+1):
        for cover in combinations(incidences, size):
            hits = sum(incidences[label] for label in cover)
            assert hits**2 <= size*14
            covers += 1
    assert covers == 2048

    points = ((126, 353), (105, 317))
    for num, den in points:
        norm = abs(-num**3+19*num*den**2-7*den**3)
        factors = factor(norm)
        numerator = 534*den-1021*num
        modulus = abs(-534**3+19*534*1021**2-7*1021**3)
        assert factor(den) == {den: 1} and 256 < den <= 384 and gcd(num, den) == 1
        assert 1024*512//16 <= numerator <= 1024*512//8 and max(factor(numerator)) <= 113
        assert gcd(numerator*norm*1021, modulus) == 1
        assert gcd(4*19**3-27*7**2, 7*137) == 1
        assert factors[7] == 1 and num*pow(den, -1, 7) % 7 == 0
        assert [p for p in factors.elements() if p > 113] == [137]
        assert num*pow(den, -1, 137) % 137 == 12
    (x, y), (a, den) = points
    assert x*den-a*y == 2877 == 3*7*137

    # Three quotient classes. The class with two outcomes has one low outcome.
    law = (('A', False), ('A', True), ('B', True), ('C', False))
    loss = affected = 0
    for draws in product(law, repeat=4):
        totals = Counter(label for label, _ in draws)
        highs = Counter(label for label, high in draws if high)
        for label, total in totals.items():
            low = total-highs[label]
            deleted_repeats = max(total-1, 0)-max(low-1, 0)
            affected_pairs = comb(total, 2)-comb(low, 2)
            assert 0 <= deleted_repeats <= affected_pairs
            loss += deleted_repeats
            affected += affected_pairs
    assert (Q(loss, 4**4), Q(affected, 4**4)) == (Q(17, 16), Q(3, 2))
    print('r36 finite catalogue and repeat deletion', len(records), len(incidences), covers,
          x*den-a*y, Q(loss, 4**4), Q(affected, 4**4))


def verify_round_thirty_seven():
    base, rational_cutoff = Q(10554, 12500), Q(187, 200)
    private_count, public_count = Q(757, 1000), Q(47, 50)
    aux_price, allowance = Q(110139, 100000), Q(1, 10**8)
    aux_degree = 4 / (3 * base * (aux_price - 2 * allowance))
    extra = (Q(2827, 2000), Q(82767, 100000), Q(191053, 200000),
             Q(92797, 100000), Q(1003, 10000))
    extra_degree, extra_base, extra_width, extra_cutoff, extra_count = extra

    def record_bounds(degree, algebraic, width, cutoff, field_count=Q(0)):
        rational = 1 / (3 * degree * cutoff)
        return (field_count + Q(27, 25) - rational,
                field_count + 2 * width - rational - (1 / degree + degree * width) / (3 * algebraic))

    slope = 2 - aux_degree / (3 * base)
    width = (base + 1 / (3 * aux_degree * rational_cutoff)
             + 1 / (3 * aux_degree * base)) / slope + Q(1, 10000)
    small, large = record_bounds(aux_degree, base, width, rational_cutoff)
    extra_records = max(record_bounds(*extra))
    short_cutoff_records = record_bounds(aux_degree, base, width, extra_cutoff)[1]
    mark = max(small, short_cutoff_records, large - extra_cutoff, 2 * large - extra_cutoff)
    label_weight, list_limit = Q(1, 5000), Q(84449, 100000)
    assert large - base == slope / 10000 == Q(9895298733368939, 69007743666844695000)
    assert list_limit - label_weight == Q(84429, 100000)

    old_base = Q(3, 4)
    old_rows, _, _, _, near, _, _ = r18_old_costs(
        old_base, Q(1023, 1000), Q(131, 200), allowance, Q(70710679, 10**8),
        2**18, 2**20, Q(16, 25))
    old_price = near + 2 * allowance
    assert old_price == Q(6720023077418534761, 5827741286400000000)
    assert all(price - old_base <= old_price for name, price in old_rows.items()
               if name.startswith('old ') or name in ('shape draws', 'private screens', 'admissions'))
    directory = max(base, rational_cutoff, extra_cutoff, extra_base + extra_count)
    extra_scan = 2 * extra_width + Q(1, 200000)
    aux_scan = 2 * width + Q(1, 100000)
    charges = (max(extra_scan, aux_scan, public_count),
               private_count + max(old_price, aux_price, directory),
               2 * public_count, public_count + Q(65, 64) * public_count)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert base + aux_price == Q(194571, 100000)
    margins = {
        'large count over small': large - small,
        'weight count Markov': list_limit - large,
        'overweight label deletion': base - (list_limit - label_weight),
        'marginal deletion': base - Q(4, 5),
        'public cover deletion': base - Q(843, 1000),
        'full support rank obstruction': base - private_count,
        'old dimension versus batch': private_count - old_base,
        'rare rank versus old dimension': Q(94, 125) - old_base,
        'marking allowance after Markov error': Q(8428, 10000) - mark - Q(1, 5000),
        'marking support allowance': Q(843, 1000) - Q(8428, 10000),
        'auxiliary span after Markov error': Q(86, 100) - large - Q(1, 250),
        'extra span after Markov error': Q(932, 1000) - extra_records - Q(1, 250),
        'index lower bound versus list size': Q(933, 1000) - Q(932, 1000),
        'public sampling versus index lower bound': public_count - Q(933, 1000),
        'small rational omission': 3 - max(2 * width, 2 * extra_width + extra_count),
        'extra field visits versus loss': 1 / (3 * extra_degree * extra_cutoff) - extra_count,
        'extra scan versus auxiliary scan': extra_scan - aux_scan,
        'extra scan versus backend': extra_scan - max(charges[1:]),
    }
    for degree, algebraic in ((aux_degree, base), (extra_degree, extra_base)):
        assert 2 - degree / (3 * algebraic) > 0
        assert Q(99, 200) * (1 + Q(27, 50) * degree**2) - Q(201, 200) > Q(1, 50)
    assert all(margin > 0 for margin in margins.values()), margins
    print('r37 exact charges', *charges, 'standing', base + aux_price)
    print('r37 record exponents', small, large, extra_records, 'marking maximum', mark)
    print('r37 fixed margins', {name: str(margin) for name, margin in margins.items()})
    verify_round_thirty_seven_finite()


def verify_round_thirty_seven_finite():
    # Coordinates: two window bits, three singleton tags, one old bit.
    # The retained zero and extra records have unequal masses, as do the tagged indices.
    probabilities = tuple(Q(weight, 21) for weight in (1, 2, 3, 4, 5, 6))
    for incidence in product(range(4), repeat=3):
        tagged = tuple(bits | (4 << tag) for tag, bits in enumerate(incidence))
        public = (*tagged, 0, 64, 128)
        for ideal in (1, 2):
            mask = ideal | sum(4 << tag for tag, row in enumerate(tagged) if row & ideal)
            assert all((mask & row).bit_count() % 2 == 0 for row in (*public, 32))
            assert tuple((mask & delta).bit_count() % 2 for delta in (33, 34)) == (
                int(ideal == 1), int(ideal == 2))
            ideal_mass = sum(p for row, p in zip(public, probabilities) if row & ideal)
            coordinate_sum = sum(p * (row & mask).bit_count() for row, p in zip(public, probabilities))
            assert coordinate_sum == 2 * ideal_mass

    # Public span is {0, 16}. The old bit 4 stays in the full quotient.
    row_values, count = tuple(16 | value for value in range(8)), 3
    ranks = Counter()
    selector_total = 0
    for batch in product(row_values, repeat=count):
        subset_sums = [0]
        for row in batch:
            subset_sums += [value ^ row for value in subset_sums]
        null_indices = [mask for mask, value in enumerate(subset_sums) if value in (0, 16)]
        rank = len({value & 7 for value in subset_sums}).bit_length() - 1
        consistent = sum(any((selector & mask).bit_count() % 2 for mask in null_indices)
                         for selector in range(1 << count))
        assert consistent == (1 << count) - (1 << rank)
        ranks[rank] += 1
        selector_total += consistent
    assert ranks == {0: 1, 1: 49, 2: 294, 3: 168}
    mean = Q(selector_total, 8**4)
    assert mean == Q(1477, 4096)

    for row_mass, factor_mass in ((Q(3, 8), Q(1, 8)), (Q(0), Q(1, 2)),
                                  (Q(3, 5), Q(0)), (Q(0), Q(0))):
        miss = 1 - row_mass - factor_mass
        cap = 4
        # Compress completed row records out of this outcome-type traversal.
        actual = mean
        for _ in range(count):
            continuation = actual
            actual = Q(0)
            for _ in range(cap):
                actual = factor_mass + row_mass * continuation + miss * actual
        if miss == 1:
            assert actual == 0
            continue
        ideal = 1 - (row_mass / (1 - miss))**count * (1 - mean)
        assert 0 <= ideal - actual <= count * miss**cap
    print('r37 independent finite fixtures', 4**3, 8**3, dict(sorted(ranks.items())), mean)


def verify_round_thirty_eight():
    slack = Q(1, 10**8)
    old_base, old_degree, old_terminal = Q(3, 4), Q(1023, 1000), Q(131, 200)
    cutoff = 2**20
    old_rows, height, _, _, old_joint, _, _ = r18_old_costs(
        old_base, old_degree, old_terminal, slack, Q(70710679, 10**8),
        2**18, cutoff, Q(16, 25))
    old_attempt = old_joint + 2*slack
    assert max(old_rows[name]-old_base for name in old_rows
               if name.startswith('old ') or name in ('shape draws', 'private screens', 'admissions')) == old_attempt
    assert height == Q(690318383751909, 2097152000000000)
    assert Q(33, 50)-2*height == Q(1741776248091, 1048576000000000)

    aux_base, aux_price = Q(10554, 12500), Q(110139, 100000)
    aux_degree, boxes = r18_cutoffs(
        aux_base+aux_price, aux_base, slack, cutoff, 10**8, 37, Q(25000106, 25000000))
    rational_cutoff, extra_cutoff = Q(187, 200), Q(92797, 100000)
    aux_width = ((aux_base + 1/(3*aux_degree*rational_cutoff) + 1/(3*aux_degree*aux_base))
                 / (2-aux_degree/(3*aux_base))) + Q(1, 10000)
    extra_width, extra_fields = Q(191053, 200000), Q(1003, 10000)
    aux_scan, extra_scan = 2*aux_width+Q(1, 100000), 2*extra_width+Q(1, 200000)
    directory = max(aux_base, rational_cutoff, extra_cutoff, extra_fields+Q(82767, 100000))
    private, public = Q(757, 1000), Q(47, 50)
    charges = (max(aux_scan, extra_scan, public),
               private+max(old_attempt, directory, aux_price),
               2*public, (1+Q(65, 64))*public)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert aux_base+aux_price == Q(194571, 100000)
    margins = {
        'old point versus least prime in (98)': Q(33, 50)-2*height,
        'old point versus offset scale': 1-2*height,
        'old internal width versus top': (1-Q(51, 100)*Q(16, 25))*height,
        'roughness versus ordinary scan square and fields':
            aux_base*cutoff-2*max(aux_width, extra_width)-extra_fields,
        'roughness versus raw shape block count': aux_base*cutoff-private-old_attempt,
        'roughness versus small-ray catalogue': aux_base*cutoff-20,
        'small-ray cutoff versus all raw trials': 10-max(charges),
        'worst auxiliary strip width versus its parent':
            min(aux_base*(width-parent) for width, _, parent, _ in boxes),
        'nonprincipal shape saving in log N': Q(1, 2)-3*Q(1, 48),
        'catalogue union over other draws': Q(843, 1000)-private,
        'weighted bad index union': 2-private,
        'extra scan headroom': extra_scan-max(aux_scan, public, *charges[1:]),
        'conditional coefficient versus standing coefficient': aux_base+aux_price-max(charges),
    }
    width, _, parent, _ = boxes[0]
    margins['omitted tape saving beyond the declared allowance'] = aux_base*(2*width-parent)-aux_price-slack
    assert all(margin > 0 for margin in margins.values()), margins
    assert margins['nonprincipal shape saving in log N'] == Q(7, 16)
    assert margins['weighted bad index union'] == Q(1243, 1000)
    print('r38 exact charges', *charges, 'standing', aux_base+aux_price)
    print('r38 fixed margins', {name: str(margin) for name, margin in margins.items()})
    verify_round_thirty_eight_finite()


def verify_round_thirty_eight_finite():
    # Count every root/point incidence, including the two signs and repeated prime factors.
    root_cases = 0
    for modulus in (15, 45, 63, 75, 105, 225):
        bound = 1+isqrt(2*modulus-1)
        signed = tuple(value for value in range(-bound, bound+1) if value)
        unit_roots = tuple(z for z in range(1, modulus) if gcd(z, modulus) == 1)
        by_divisor = Counter(
            gcd(w, modulus) for z, u, w in product(unit_roots, signed, signed)
            if gcd(w, modulus) > 1 and (u-z*z*w) % modulus == 0)
        for divisor in range(2, bound+1):
            if modulus % divisor:
                continue
            reduced = modulus//divisor
            coordinates = tuple(a for a in range(-(bound//divisor), bound//divisor+1)
                                if a and gcd(a, reduced) == 1)
            squares = Counter(z*z % reduced for z in range(1, reduced) if gcd(z, reduced) == 1)
            unit_lifts = Counter(z % reduced for z in unit_roots)
            assert len(unit_lifts) == sum(gcd(z, reduced) == 1 for z in range(reduced))
            assert len(set(unit_lifts.values())) == 1
            lift_count = next(iter(unit_lifts.values()))
            reduced_incidence = sum(squares[u*pow(w, -1, reduced) % reduced]
                                    for u, w in product(coordinates, repeat=2))
            assert lift_count*reduced_incidence == by_divisor[divisor] <= divisor*reduced_incidence
            root_cases += 1

    # Check dyadic determinant spacing on reduced fractions and recover all raw multiples.
    ray_cases = 0
    for width, parent, prime in product((31, 58, 97), (3, 7, 11), (5, 13)):
        modulus = parent*prime
        for slope in range(modulus):
            raw = [(x, y) for y in range(1, width+1) if gcd(y, modulus) == 1
                   for x in range(slope*y % modulus, y, modulus) if x]
            rays = {Q(x, y) for x, y in raw}
            assert sum(width//ray.denominator for ray in rays) >= len(raw)
            assert sum(sum(gcd(multiplier, modulus) == 1
                           for multiplier in range(1, width//ray.denominator+1))
                       for ray in rays) == len(raw)
            for lower in (1, 2, 4, 8, 16, 32, 64):
                group = sorted(ray for ray in rays if lower < ray.denominator <= 2*lower)
                assert all(b-a >= Q(modulus, 4*lower**2) for a, b in zip(group, group[1:]))
            ray_cases += 1

    # Enumerate the capped stage tree directly before comparing to the ideal coupling.
    stages, cap = 3, 3
    for row, factor in ((Q(1, 7), Q(3, 7)), (Q(0), Q(1, 4)), (Q(5, 8), Q(0))):
        miss = 1-row-factor
        reachable = {(0, 0): Q(1)}
        factor_mass = Q(0)
        for stage in range(stages):
            for trial in range(cap):
                before = reachable.get((stage, trial), Q(0))
                factor_mass += before*factor
                reachable[(stage+1, 0)] = reachable.get((stage+1, 0), Q(0)) + before*row
                reachable[(stage, trial+1)] = before*miss
        p, a = row/(row+factor), 1-miss**cap
        assert factor_mass == a*(1-p)*sum((a*p)**i for i in range(stages))
        assert reachable[(stages, 0)] == (a*p)**stages
        assert 0 <= 1-p**stages-factor_mass <= stages*miss**cap
    print('r38 independent finite root-divisor and ray cases', root_cases, ray_cases)

    # Recompute the researcher's fixture by enumerating subsets and selectors.
    public_span = {0, 1, 10, 11}
    values, weights = (0, 17, 2, 4, 6, 34, 20), (1, 1, 2, 2, 3, 2, 1)
    full_mass = retained_mass = selector_mass = union_charge = Q(0)
    for batch in product(range(len(values)), repeat=stages):
        rows = tuple(values[index] for index in batch)
        weight = Q(prod(weights[index] for index in batch), sum(weights)**stages)
        active, charged = set(), 0
        for i, row in enumerate(rows):
            covered = {bit for bit in (1, 2, 4)
                       if bit == 1 or any(other & bit for j, other in enumerate(rows) if i != j)}
            escapes = any(row & bit and bit not in covered for bit in (1, 2, 4))
            if not escapes and row != 2:
                active.add(i)
            charged += not escapes and row == 2
        dependencies = [subset for size in range(1, stages+1)
                        for subset in combinations(range(stages), size)
                        if reduce(xor, (rows[i] for i in subset), 0) in public_span]
        retained = [subset for subset in dependencies if active.issuperset(subset)]
        if not charged:
            assert dependencies == retained
        full_mass += weight*bool(dependencies)
        retained_mass += weight*bool(retained)
        selector_mass += weight*Q(sum(any(sum(selector[i] for i in subset) % 2
                                         for subset in dependencies)
                                     for selector in product((0, 1), repeat=stages)), 2**stages)
        union_charge += weight*charged
    assert retained_mass/2 <= selector_mass <= retained_mass+union_charge
    assert (full_mass, retained_mass, selector_mass) == (Q(21, 32), Q(473, 864), Q(4849, 13824))
    print('r38 batch fixture reproduced', full_mass, retained_mass, selector_mass)


def verify_round_thirty_nine():
    xi, slope, shrink = Q(1, 10**8), Q(51, 100), Q(8, 25)
    base_o, degree_o, terminal = Q(3, 4), Q(1023, 1000), Q(131, 200)
    grid, cutoff, ratio = 2**18, 2**20, Q(16, 25)
    old_rows, height, top_ceiling, g, _, _, _ = r18_old_costs(
        base_o, degree_o, terminal, xi, Q(70710679, 10**8), grid, cutoff, ratio)
    attempt = max(old_rows[name]-base_o for name in old_rows if
                  name.startswith('old ') or name in ('shape draws', 'private screens', 'admissions'))
    assert attempt == Q(6720023077418534761, 5827741286400000000)
    b, aux_price, public, private = map(Q, ('.84432', '1.10139', '.94', '.757'))
    degree, boxes = r18_cutoffs(b+aux_price, b, xi, cutoff, 10**8, 37, Q(25000106, 25000000))
    r, extra_r, extra_b, extra_count = map(Q, ('.935', '.92797', '.82767', '.10030'))
    aux_width = (b+1/(3*degree*r)+1/(3*degree*b))/(2-degree/(3*b))+Q(1, 10000)
    extra_width = Q(191053, 200000)
    directory = max(b, r, extra_r, extra_b+extra_count)
    aux_scan, extra_scan = 2*aux_width+Q(1, 100000), 2*extra_width+Q(1, 200000)
    charges = (max(aux_scan, extra_scan, public), private+max(attempt, directory, aux_price),
               2*public, (1+Q(65, 64))*public)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert b+aux_price == Q(194571, 100000)

    area = 2-1/slope
    depth, roughness = 250_000, b*cutoff
    least_top_width, least_top_ceiling = height/grid**2, top_ceiling/grid**2
    margins = (
        Q(1, 256)-Q(29, 2*4096), Q(1, 32)-Q(7, 512),
        2*least_top_width-least_top_ceiling, 1-top_ceiling, (1-slope*ratio)*least_top_width,
        2*height-3*ratio*height, (2-ratio)*least_top_width,
        2*slope-1, 2*g-1, 2-attempt, Q(1, 2)-shrink, area,
        (2*slope-1)*ratio*least_top_width*shrink**(depth-2),
        roughness-(3*depth+4), 1-2*height,
        roughness-2*max(aux_width, extra_width)-extra_count,
        min(b*(width-parent) for width, _, parent, _ in boxes),
        10-max(charges), Q(843, 1000)-private, 2-private,
        extra_scan-max(aux_scan, public, *charges[1:]), b+aux_price-max(charges),
    )
    assert all(margin > 0 for margin in margins)
    assert area == Q(2, 51) and 102*area == 4
    # Compare coefficients of t and the constant term in log-scale exponents.
    a_exponent, u_exponent = (3, 4), (102, 204)
    exception_exponent = tuple(a-area*u for a, u in zip(a_exponent, u_exponent))
    large_prime_exponent = tuple(a-3*u for a, u in zip(a_exponent, u_exponent))
    assert exception_exponent == (-1, -4)
    assert large_prime_exponent == (-303, -608)
    assert 2-private == Q(1243, 1000)
    assert extra_scan-charges[1] == Q(2480467388889239, 5827741286400000000)
    print('r39 independent exact charges', *charges, 'standing', b+aux_price)
    print('r39 shallow roughness margin', roughness-(3*depth+4))
    verify_r39_finite()


def verify_r39_finite():
    strips = nonprimitive = empty = 0
    for prime, width in product((3, 5, 11, 17, 31), (8, 16, 32, 64)):
        scale, offset, leading = 32, 21, 29
        low, high = ceil(Q(scale*width, 16)), scale*width//8
        denoms = tuple(y for y in range(width//2+1, 3*width//4+1) if y % prime)
        for slope in range(prime):
            points = [(x, y) for y in denoms for x in range(1, y)
                      if (x-slope*y) % prime == 0 and low <= offset*y-leading*x <= high]
            divisor = leading*prime
            floor_count = sum(((offset-leading*slope)*y-low)//divisor -
                              ((offset-leading*slope)*y-high-1)//divisor for y in denoms)
            assert len(points) == floor_count
            strips += 1
            empty += not points
            nonprimitive += sum(gcd(x, y) > 1 for x, y in points)

    # The lower mark absorbs. Only an earlier upper mark can persist.
    states = {(0, 0, False): Q(1)}
    lower = upper = actual = Q(0)
    categories = (('row', 'denominator', 'numeric', 'padding'),
                  ('fail', 'denominator', 'row', 'numeric'))
    for stage, used in product(range(2), range(2)):
        for hi_seen in (False, True):
            weight = states.get((stage, used, hi_seen), Q(0))
            lower += weight/4
            upper += weight/2 if not hi_seen else 0
            for category in categories[stage]:
                if category == 'numeric' or (stage == 1 and category == 'denominator'):
                    actual += weight/4
                    continue
                if category == 'row':
                    after = (stage+1, 0, hi_seen)
                else:
                    after = (stage, used+1, hi_seen or category == 'denominator')
                states[after] = states.get(after, Q(0)) + weight/4
    assert (lower, actual, upper) == (Q(63, 128), Q(39, 64), Q(105, 128))

    # Compute dependence by subset sums and test hits by conditional products.
    values, weights = (2, 3, 6, 10), (1, 2, 3, 4)
    dependence = independent_hit = clipped = Q(0)
    for indices in product(range(len(values)), repeat=3):
        rows = tuple(values[i] for i in indices)
        weight = Q(prod(weights[i] for i in indices), sum(weights)**3)
        sums = [reduce(xor, subset) for size in (1, 2, 3) for subset in combinations(rows, size)]
        dependence += weight*any(x in (0, 1) for x in sums)
        span, masses = {0, 1}, []
        for row in rows:
            masses.append(Q(sum(w for x, w in zip(values, weights) if x in span), sum(weights)))
            span |= {row ^ x for x in span}
        independent_hit += weight*(1-prod(1-m for m in masses))
        clipped += weight*min(1, sum(masses))
    assert (dependence, independent_hit, clipped) == (Q(98, 125), Q(3551, 5000), Q(439, 500))
    assert dependence <= 2*independent_hit and independent_hit <= 2*dependence
    print('r39 independent strip counts', strips, nonprimitive, empty)
    print('r39 independent hazards', lower, actual, upper)
    print('r39 independent pilot race', dependence, independent_hit, clipped)


def verify_round_forty():
    xi = Q(1, 10**8)
    v, bands = 2**20, 2**18
    base, old_degree, terminal = map(Q, ('.84432', '1.023', '.655'))
    elliptic = Q('.70710679')
    joint = Q('1.10139') - 2*xi
    aux_degree, boxes = r18_cutoffs(base+joint+2*xi, base, xi, v, 10**8,
                                     37, 1+424*xi)
    rational = 1/(3*base*aux_degree)
    window_end = 1+Q(1, 10**6)
    entry_width = boxes[-1][0]
    endpoint = 1+aux_degree**2*base*entry_width
    assert endpoint == 3*v
    n = 2**800+37
    base_bits = ceil(base*r06_degree(n, aux_degree)*n.bit_length()/aux_degree)
    local_rows = r18_local_boxes(base+joint+2*xi, base, xi, aux_degree,
                                boxes, base_bits, n, v)
    assert len(local_rows) == 38 and set(local_rows.values()) == {base+joint+2*xi}
    assert (2*entry_width-v-window_end)*base-joint > 0
    assert Q(99, 200)*endpoint-Q(201, 200) == Q(311426871, 200)
    assert boxes[0][2]-window_end == Q(81, 25000000)
    assert Q(1, 4)-Q(2, v) > 0
    assert base-3*rational == Q(3655503, 200000000)
    assert base-Q('.8442') == Q(3, 25000)

    old_rows, _, _, _, _, _, eta = r18_old_costs(
        Q(3, 4), old_degree, terminal, xi, elliptic, bands, v, Q('.64'))
    private_price = max(old_rows[name]-Q(3, 4) for name in old_rows
                        if name.startswith('old ') or name in
                        ('shape draws', 'private screens', 'admissions'))
    assert eta == Q(44407983489887752244864953, 70757696415989760000000000)
    old_saving = 32*eta-16
    assert old_saving > 2 and 10**8*xi == 1

    # Tight bound from the per-start inequalities, before their coarsening to 7/8.
    bad, good = Q(1, 8), Q(7, 8)*Q(7, 8)
    qualifying_absorption = good/(good+bad)
    assert qualifying_absorption == Q(49, 57) > Q(1, 2)
    assert 1-Q(1, 2)*Q(1, 2)*qualifying_absorption < Q(7, 8)
    assert 2*Q(7, 8)**8 < 1
    assert Q('.32')**2 < Q(1, 8)
    area_saving = 2-1/Q('.51')
    assert 102*area_saving-3 == 1
    new_threshold = 3*102*Q(2, 3)
    assert new_threshold == 204 < 250 < 306

    directory, public, private = map(Q, ('.935', '.94', '.757'))
    aux_scan_width = (base+1/(3*aux_degree*directory)+rational)/(2-aux_degree/(3*base))+Q('.0001')
    charges = (max(2*aux_scan_width+Q('.00001'), 2*Q('.955265')+Q('.000005'), public),
               private+max(private_price, joint+2*xi, directory),
               2*public, (2+Q(1, 64))*public)
    assert charges == (Q(382107, 200000), Q(11131623231223334761, 5827741286400000000),
                       Q(47, 25), Q(6063, 3200))
    assert max(charges[1:]) < charges[0] < base+joint+2*xi == Q(194571, 100000)
    assert 1-private == Q(243, 1000) and 1-Q('.005') == Q(199, 200)
    verify_r40_unit_sieve()
    print('r40 independent exact charges', *charges, 'standing', base+joint+2*xi)
    print('r40 exact old tilt saving and qualifying absorption', old_saving, qualifying_absorption)


def verify_r40_unit_sieve():
    from itertools import combinations
    from math import comb, gcd, prod

    limit = 3200
    cases = strict = 0
    for modulus in (21, 26, 35):
        units = [a for a in range(modulus) if gcd(a, modulus) == 1]
        values = [1]
        for prime in (2, 3, 5, 7, 11, 13, 17):
            values = [value*prime**j for value in values for j in range(limit.bit_length())
                      if value*prime**j <= limit]
        values = [value for value in values if gcd(value, modulus) == 1]
        interval = [p for p in (3, 5, 7, 11, 13, 17) if gcd(p, modulus) == 1]
        for order in (2, 4):
            terms = [(prod(subset), (-1)**j) for j in range(order+1)
                     for subset in combinations(interval, j)]
            for residue in units:
                expanded = sum(sign for divisor, sign in terms for value in values
                               if divisor*value <= limit and divisor*value % modulus == residue)
                hits = [sum(value % p == 0 for p in interval) for value in values
                        if value % modulus == residue]
                direct = sum(sum((-1)**j*comb(hit, j) for j in range(order+1)) for hit in hits)
                avoided = hits.count(0)
                assert avoided <= direct == expanded <= avoided+sum(comb(hit, order) for hit in hits)
                strict += direct > avoided
                cases += 1
            principal = sum(sign*sum(divisor*value <= limit for value in values)
                            for divisor, sign in terms)
            assert principal == sum(sum(sign for divisor, sign in terms if value % divisor == 0)
                                    for value in values)
    assert strict > 0
    print('r40 independent sieve unit classes and strict majorizations', cases, strict)


def verify_round_forty_one():
    cap, base, degree, terminal, xi, elliptic = map(
        Q, ('1.94570', '.84434021', '1.01385783', '.73806225', '1e-10', '.7071067812'))
    bands, occupied, cutoff, grid = 2**28, 255358431, 2**30, 10**14
    ratio, n = Q(7, 10), 2**800+37
    rows, height, endpoint, width, near, _, _ = r18_old_costs(
        base, degree, terminal, xi, elliptic, bands, cutoff, ratio, local_roots=True)

    step_price = 2*elliptic*terminal/bands
    lower_mass = 3*step_price
    square_sum = occupied*(occupied+1)*(2*occupied+1)//6
    lower_moment = lower_mass*(terminal/bands)**2*square_sum
    tail = (Q(2, 3)-lower_moment)/terminal**2
    assert 0 < lower_mass < tail and 3*(lower_moment+tail*terminal**2)/2 == 1
    mu = 3*tail*terminal**2/4
    assert 0 < mu < Q(1, 2)
    lo, hi, denominator = 0, 2**30, 2**30
    while hi-lo > 1:
        mid = (hi+lo)//2
        if Q(mid, denominator)**3 <= mu:
            lo = mid
        else:
            hi = mid
    upper = Q(hi, denominator)
    assert hi == 547948635 and Q(lo, denominator)**3 < mu < upper**3
    previous, timer = Q('1.94571'), Q('1.945711')
    assert timer-previous == Q('1e-6')
    assert (timer-previous)*upper > Q('5e-7')

    admitted = base+xi+tail/3
    rows['shape draws'] = admitted+occupied*lower_mass/3
    rows['private screens'] = admitted+(occupied+1)*step_price
    for stage in (1, occupied):
        assert rows['private screens'] == admitted+(occupied-stage+1)*lower_mass/3+stage*step_price
    rows['residual factorization'] = admitted+timer*upper
    assert rows['private screens'] == max(rows.values()) < cap-Q('2e-8')

    aux_degree, boxes = r18_cutoffs(cap, base, xi, cutoff, grid, 53, Q('1.00000008785959'))
    assert all(parent < cutoff for _, _, parent, _ in boxes[:-2])
    assert boxes[-2][2] == cutoff and boxes[-1][-1] == 2*cutoff
    joint = cap-base-2*xi
    area = min((2*g-debit)*base-joint-2*xi for g, _, _, debit in boxes)
    assert area > xi
    mb, d = n.bit_length(), r06_degree(n, degree)
    scale = Q(d*mb)/degree
    eb = ceil(base*scale)
    auxiliary = r18_local_boxes(cap, base, xi, aux_degree, boxes, eb, n, cutoff)
    assert len(auxiliary) == 54 and set(auxiliary.values()) == {cap}

    depth = r13_rounding(degree, base, height, endpoint, bands, cutoff, width, xi, near,
                         Q(0), (), expected_depths=None, label='r41 old',
                         top_ratio=ratio, top_epsilon=Q(1, 512))
    moment = (depth+2+53+10)**3
    log_lo, log_hi = Q(n-1, d)-1, Q(n, d)
    first = floor(ratio*height*log_hi)
    shrink = Q(8, 25)
    second = eb+floor(shrink*(first-eb))
    assert 2*floor(height*log_lo)-2*first-second > 20*moment**2*d*mb
    assert 2*ceil(height*log_hi)+10*mb+4 < 3*floor(ratio*height*log_lo)
    assert height*(2-(2+shrink)*ratio) > Q('.15')
    assert Q(255, 512)*(1-height)-Q(513, 512)*ratio*height > Q('.0012')
    y_bits = 1+ceil(cutoff*eb)
    ecm = 1+isqrt(y_bits*y_bits.bit_length()-1)
    assert y_bits < n and ecm+ceil(Q(101, 100)*ecm) < xi*scale

    # Check every occupied band symbolically using the least endpoint and mass.
    fraction = 1-Q(1, 2*bands)
    assert min(fraction, 2-2*(1-fraction)*bands, fraction-Q(occupied, bands)**2) > 0
    assert min(fraction*endpoint-height, height-ratio*height,
               (1-fraction)*endpoint, 2*height-endpoint, 1-endpoint) > 0
    power, z_bits, mass_bits = 2**36, 59, 29
    assert Q(1, 2**z_bits) < endpoint/bands**2 < endpoint < 1
    assert Q(1, 2**mass_bits) < lower_mass/degree <= tail/degree
    assert endpoint*tail/degree < 1 and power-z_bits-mass_bits > 6
    assert power//2-z_bits-1 > (12*bands).bit_length()
    assert power//4-mass_bits-2 > 24*bands
    assert Q(6, 24*bands+1)+Q(3, 12*bands+1) < 1-fraction

    # Recompute (77) with the existing independent r40 audit first.
    fast = 2*Q('.955265')+Q('.000005')
    debit = cap-fast
    assert fast == Q(382107, 200000) and debit == Q(7033, 200000)
    assert previous-cap == Q(1, 100000)
    good = Q(7, 8)**2
    qualifying = good/(good+Q(1, 8))
    assert qualifying == Q(49, 57)
    # L_s >= 1, and the displayed lower bound uses e > 2.
    assert qualifying*(Q(1, 2)-Q(1, 16)-Q(1, 2**512)) > Q(1, 4)

    # Unequal costs on success and failure. Compute directly over three tapes.
    from itertools import product
    for hits in range(4):
        tapes = []
        for trial, gate, recovery in product(range(3), range(5), range(3)):
            success, work = trial < hits, 4+2*trial
            if not success:
                work += 1
                if gate == 0:
                    success, work = recovery == 2, work+7+recovery**2
            tapes.append((success, work))
        p = Q(sum(ok for ok, _ in tapes), len(tapes))
        mean = Q(sum(work for _, work in tapes), len(tapes))
        assert p == Q(hits, 3)+(1-Q(hits, 3))/15
        paid, all_failed = 0, 0
        for triple in product(tapes, repeat=3):
            for success, work in triple:
                paid += work
                if success:
                    break
            else:
                all_failed += 1
        count = len(tapes)**3
        assert Q(all_failed, count) == (1-p)**3
        assert Q(paid, count-all_failed) == mean/p

    for label, charge in rows.items():
        print('r41', label, charge, 'headroom', cap-charge)
    print('r41 area surplus', area, 'mu', mu, 'dyadic upper', upper)
    print('r41 recovery cap', cap, 'fast cap', fast, 'debit', debit)


def verify_round_forty_two():
    cap, base, degree, terminal, xi, scalar, ratio = map(
        Q, ('1.94325', '.85032', '1.002', '.7377', '1e-8', '.707107', '.715'))
    mesh, cutoff, denominator = 2**18, 2**20, 10**12
    n = 2**800+37
    rows, height, top_endpoint, width, near, _, _ = r18_old_costs(
        base, degree, terminal, xi, scalar, mesh, cutoff, ratio, local_roots=True)
    del rows['private screens']
    step = terminal/mesh
    unit = 2*scalar*step
    supports = (range(1, 207704), range(215543, 259337))
    assert supports[1].start == 215543 and supports[1].stop <= mesh
    assert Q(0) < 2*scalar**2-1
    previous, timer = Q('1.94571'), Q('1.94572')
    assert timer-previous == Q(1, 100000)

    remainders, roots = [], []
    for support, numerator in zip(supports, (455611777, 569044062)):
        # Use the allocated mass of the lower primes to solve for the remainder.
        lower_allocation = 9*unit*step**2*sum(i*i for i in support)
        remainder = (1-lower_allocation)/(9*terminal**2)
        mu = 9*terminal**2*remainder/2
        assert 0 < mu < Q(1, 2) and remainder > 0
        assert min(6*unit/degree, 6*remainder/degree) > Q(1, 2**17)
        assert 0 < lower_allocation < 1
        low, high = 0, 2**30
        while high-low > 1:
            middle = (low+high)//2
            if Q(middle, 2**30)**3 <= mu:
                low = middle
            else:
                high = middle
        assert high == numerator and Q(low, 2**30)**3 < mu < Q(high, 2**30)**3
        roots.append(Q(high, 2**30))
        remainders.append(remainder)
        print('r42 allocation', lower_allocation, 'mu', mu, 'ceiling', roots[-1])

    total = sum(remainders)+unit*sum(map(len, supports))
    omega_gap = 3*total/degree-1/top_endpoint
    assert omega_gap > 2
    rows['small-divisor split batch'] = Q(201, 100)*terminal
    assert rows['small-divisor split batch'] == Q(1482777, 10**6)
    rows['shape draws'] = base+xi+total
    pending = total
    for j, (support, remainder, root) in enumerate(zip(supports, remainders, roots), 1):
        # Pay for each test while its own divisor group is still pending.
        first = base+xi+pending+support.start*unit
        last = base+xi+pending-(len(support)-1)*unit+(support.stop-1)*unit
        assert first == last
        rows[f'coordinate {j} harvest'] = first
        pending -= unit*len(support)
        rows[f'coordinate {j} residual'] = base+xi+pending+timer*root
        assert timer*root-previous*root > Q(4, 10**6)
        pending -= remainder
    assert pending == 0
    assert rows['coordinate 2 harvest'] == max(rows.values()) < cap-Q(1, 20000)
    assert rows['old near raw'] < rows['coordinate 1 harvest']

    aux_degree, boxes = r18_cutoffs(cap, base, xi, cutoff, denominator, 36,
                                    Q(1000017396543, denominator))
    assert all(parent < cutoff for _, _, parent, _ in boxes[:-2])
    assert boxes[-2][2] == cutoff and boxes[-1][-1] == 2*cutoff
    joint = cap-base-2*xi
    assert min((2*g-debit)*base-joint-2*xi for g, _, _, debit in boxes) > xi
    mb, d = n.bit_length(), r06_degree(n, degree)
    eb = ceil(base*d*mb/degree)
    auxiliary = r18_local_boxes(cap, base, xi, aux_degree, boxes, eb, n, cutoff)
    assert len(auxiliary) == 37 and set(auxiliary.values()) == {cap}
    depth = r13_rounding(degree, base, height, top_endpoint, mesh, cutoff, width, xi,
                         near, Q(0), (), expected_depths=None, label='r42 old',
                         top_ratio=ratio, top_epsilon=Q(1, 512))
    moment = (depth+2+36+10)**3
    log_lo, log_hi = Q(n-1, d)-1, Q(n, d)
    first = floor(ratio*height*log_hi)
    shrink = Q(8, 25)
    second = eb+floor(shrink*(first-eb))
    assert 2*floor(height*log_lo)-2*first-second > 20*moment**2*d*mb
    assert 2*ceil(height*log_hi)+10*mb+4 < 3*floor(ratio*height*log_lo)
    assert height*(2-(2+shrink)*ratio) > Q('.13')
    assert Q(255, 512)*(1-height)-Q(513, 512)*ratio*height > Q('.001')
    assert ceil(top_endpoint*log_lo) > ceil(cutoff*eb)

    fraction = 1-Q(1, 2*mesh)
    assert min(fraction, 2-2*(1-fraction)*mesh,
               fraction-Q(supports[-1].stop-1, mesh)**2) > 0
    assert min(fraction*top_endpoint-height, height-ratio*height,
               (1-fraction)*top_endpoint, 2*height-top_endpoint, 1-top_endpoint) > 0
    assert Q(1, 2**40) < top_endpoint/mesh**2 < top_endpoint < 1
    # H.18 offset bound using eventual lower bounds for ell, t, and E.
    assert Q(2+4+3, 24*mesh) < 1-fraction
    # Keep the old public-top marking loss in the character estimate.
    retained_before_private_deletion = Q(3, 4)-Q(1, 16)
    assert (1-retained_before_private_deletion)/retained_before_private_deletion == Q(5, 11)
    assert Q(5, 11) < Q(1, 2)
    assert Q('1.94570')-cap == Q(49, 20000)
    for label, charge in rows.items():
        print('r42', label, charge, 'headroom', cap-charge)
    print('r42 K/d - upper omega/d', omega_gap, 'coefficient', max(auxiliary.values()))


def r43_check_decoder():
    """Check the reduced basis against a direct scan, including odd prime powers."""
    def decode(n, r, x_limit, y_limit, scaled=True):
        # Use a common numerator for the squared norm in the rectangle.
        x_weight, y_weight = (y_limit**2, x_limit**2) if scaled else (1, 1)

        def inner(a, b):
            return a[0]*b[0]*x_weight + a[1]*b[1]*y_weight

        short, other = (n, 0), (r, 1)
        while True:
            norm = inner(short, short)
            multiple = round(Q(inner(short, other), norm))
            reduced = tuple(y-multiple*x for x, y in zip(short, other))
            if inner(reduced, reduced) >= norm:
                break
            short, other = reduced, short
        u, v = short
        if v < 0:
            u, v = -u, -v
        assert (u-r*v) % n == 0
        if 1 <= u <= x_limit and 1 <= v <= y_limit and gcd(u, v) == gcd(u*v, n) == 1:
            return u, v

    for n, x_limit, y_limit in ((89*97, 4, 128), (13**2*31, 8, 32), (13**2*31, 32, 8)):
        assert 16*x_limit*y_limit <= n
        eligible = {}
        for u in range(1, x_limit+1):
            for v in range(1, y_limit+1):
                if gcd(u, v) == gcd(u*v, n) == 1:
                    ratio = u*pow(v, -1, n) % n
                    assert ratio not in eligible
                    eligible[ratio] = u, v
        fibres = {}
        for h in range(1, n):
            if gcd(h, n) == 1:
                r = h*h % n
                fibres[r] = fibres.get(r, 0)+1
        assert set(fibres.values()) == {4}
        for r in fibres:
            assert decode(n, r, x_limit, y_limit) == eligible.get(r)
        hits = eligible.keys() & fibres.keys()
        assert hits
        if n == 89*97:
            assert (len(fibres), len(hits), sum(eligible[r][1]**2 > n for r in hits)) == (2112, 85, 28)
            assert sum(decode(n, r, x_limit, y_limit, scaled=False) != eligible[r] for r in hits) == 26
        print('r43 decoder', n, (x_limit, y_limit), 'unit squares, recovered, roots',
              len(fibres), len(hits), sum(fibres[r] for r in hits))


def verify_rectangular_witness(cap, levels, expected_first, round_label):
    b, k, T, xi, scalar, q = map(
        Q, ('.85058', '1.00508', '.73778', '1e-8', '.707107', '.71437'))
    m, v, grid = 2**18, 2**20, 10**12
    previous, timer = Q(7773, 4000), Q('1.94326')
    assert previous > cap and timer-previous == Q(1, 100000)
    shares = (Q(435337, 10**6), Q(564663, 10**6))
    supports = (range(1, 198237), range(205103, 259159))
    assert len(supports[1]) == 54056 and sum(shares) == 1
    step, e = T/m, 2*scalar*T/m
    rows, height, z, width, near, _, _ = r18_old_costs(
        b, k, T, xi, scalar, m, v, q, local_roots=True)
    del rows['private screens']
    mus, tails, roots = [], [], []
    scale = 2**30
    for share, support in zip(shares, supports):
        # Difference of prefix sums of squares, exact on both inclusive endpoints.
        def squares(last):
            return last*(last+1)*(2*last+1)//6

        lower = Q(9, 2)*e*step**2*(squares(support.stop-1)-squares(support.start-1))
        mu = share-lower
        assert 0 < mu < share
        tail = 2*mu/(9*T**2)
        assert lower+Q(9, 2)*tail*T**2 == share
        lo, hi = 0, scale
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**3*mu.denominator < scale**3*mu.numerator:
                lo = mid
            else:
                hi = mid
        root = Q(hi, scale)
        assert Q(lo, scale)**3 < mu < root**3
        mus.append(mu)
        tails.append(tail)
        roots.append(root)
        print(round_label, 'share, lower allocation, mu, tail rebate, ceiling', share, lower, mu, tail, root)
    assert roots == [Q(435971433, scale), Q(569953169, scale)]

    P = sum(tails)+e*sum(map(len, supports))
    omega_gap = 3*P/k-1/z
    assert omega_gap > 2
    rows['shape draws'] = b+xi+P
    rows['small-divisor split batch'] = Q(201, 100)*T
    assert rows['small-divisor split batch'] == Q(7414689, 5000000)
    pending = P
    for side, (support, tail, root) in enumerate(zip(supports, tails, roots), 1):
        harvest = pending+support.start*e
        assert pending-(len(support)-1)*e+(support.stop-1)*e == harvest
        rows[f'coordinate {side} harvest'] = b+xi+harvest
        pending -= len(support)*e
        rows[f'coordinate {side} residual'] = b+xi+pending+timer*root
        assert (timer-previous)*root > Q(4, 10**6)
        pending -= tail
    assert pending == 0
    runner_up = rows['coordinate 2 residual']
    assert runner_up == max(rows.values()) < cap
    assert runner_up == Q(893139415465061059536399992763884381,
                          459636810853649745130291200000000000)

    # The smallest endpoint and count limit control all occupied groups.
    assert z/m**2 > Q(1, 2**40) and 3*min(e, *tails)/k > Q(1, 2**18)
    f = 1-Q(1, 2*m)
    # For adjacent indices, f*i^2-(i-1)^2 is positive throughout [1,m].
    assert 2-2*(1-f)*m > 0
    assert min(f*z-height, f*z-q*height, (1-f)*z, 2*height-z, 1-z) > 0
    h = 2**30
    assert 1 < k < 2 and 3*(h//4)+(h+1).bit_length() < h < 3*(h//2-1)-3
    assert h//4-19 > 24*m and h//2-41 > (24*m).bit_length()
    assert Q(9, 24*m) < 1-f
    assert 2*scalar**2 > 1 and Q(5, 16)/Q(11, 16) == Q(5, 11) < Q(1, 2)
    # Shares have common denominator 10**6. All nonintegral complementary
    # floor pairs have the same one-bit loss. Include the integral case.
    for n in (41, 10**6+1, 2**800+37):
        sizes = [floor(s*(n-1))-2 for s in shares]
        assert n-6 <= sum(sizes) <= n-5
        for s, L, mu in zip(shares, sizes, mus):
            assert 0 <= floor(mu*L/s) <= mu*(n-1)

    n = 2**800+37
    aux_k, boxes = r18_cutoffs(cap, b, xi, v, grid, levels, expected_first)
    assert len(boxes) == levels+1 and all(parent < v for _, _, parent, _ in boxes[:-2])
    assert boxes[-2][2] == v and boxes[-1][3] == 2*v
    assert all(debit == parent for _, _, parent, debit in boxes[:-1])
    joint = cap-b-2*xi
    aux_area = min((2*g-debit)*b-joint-2*xi for g, _, _, debit in boxes)
    assert aux_area > xi
    mb, d = n.bit_length(), r06_degree(n, k)
    eb = ceil(b*d*mb/k)
    auxiliary = r18_local_boxes(cap, b, xi, aux_k, boxes, eb, n, v)
    assert len(auxiliary) == levels+1 and set(auxiliary.values()) == {cap}
    depth = r13_rounding(k, b, height, z, m, v, width, xi, near, Q(0), (),
                         expected_depths=None, label=round_label+' old', top_ratio=q, top_epsilon=Q(1, 512))
    moment = (depth+2+levels+10)**3
    m_lo, m_hi = Q(n-1, d)-1, Q(n, d)
    first = floor(q*height*m_hi)
    second = eb+floor(Q(8, 25)*(first-eb))
    assert 2*floor(height*m_lo)-2*first-second > 20*moment**2*d*mb
    assert 2*ceil(height*m_hi)+10*mb+4 < 3*floor(q*height*m_lo)
    assert ceil(z*m_lo) > ceil(v*eb)
    root_gap = height*(2-(2+Q(8, 25))*q)
    top_gap = Q(255, 512)*(1-height)-Q(513, 512)*q*height
    assert root_gap > Q(13, 100) and top_gap > Q(3, 10**6)
    for label, charge in (rows | auxiliary).items():
        print(round_label, label, charge, 'headroom', cap-charge)
    print(round_label, 'auxiliary degree, first parent, penultimate parent, area minimum, moment, old top G.17, old root and omega gaps',
          aux_k, boxes[0][2], boxes[-3][2], aux_area, moment, top_gap, root_gap, omega_gap)
    return cap-runner_up


def verify_round_forty_three():
    cap = Q(38863, 20000)
    assert Q(7773, 4000)-cap == Q(1, 10000)
    gap = verify_rectangular_witness(cap, 36, Q(200005312249, 200000000000), 'r43')
    assert gap > Q(8, 10**6)
    r43_check_decoder()


def r44_capacity_upper(room, size_rate, timer):
    """Bound the two maxima by interval evaluation in the rebate variable."""
    price = Q(9, 4)
    timer_cube = timer**3
    rebate_factor = 1/(size_rate*timer_cube)

    def isolate_crossing(increasing):
        lower, upper = Q(0), Q(2)
        assert increasing(lower) < 0 < increasing(upper)
        for _ in range(48):
            mid = (lower+upper)/2
            if increasing(mid) < 0:
                lower = mid
            else:
                upper = mid
        return lower, upper

    def first_derivative_sign(x):
        # G' multiplied by -1/x**2, extended to zero.
        r = rebate_factor*x*x
        return price*r*(5+7*r+3*r*r)-3/timer_cube

    left, right = isolate_crossing(first_derivative_sign)
    end = left+rebate_factor*left**3
    assert price*end**2 < size_rate
    # Both integration endpoints grow, and the interval length grows.
    # The integral at left is a lower bound for the integral at the root.
    first_gain = right**3/timer_cube-price*(end**3-left**3)/3
    _, last = isolate_crossing(lambda y: y+rebate_factor*y**3-room)
    # The uncapped quadratic gives an upper bound for the entire last prefix.
    return first_gain+(price/3+1/timer_cube)*last**3


def verify_r44_floor(c):
    def sqrt_floor(x):
        scale = 2**64
        numerator = isqrt(x.numerator*scale**2//x.denominator)
        lo, hi = Q(numerator, scale), Q(numerator+1, scale)
        assert lo**2 <= x < hi**2
        return lo

    cutoff_one = Q(9, 2)*c*(c*c/2-4*sqrt_floor(c)/3)
    assert cutoff_one < 1
    pending = deque([(Q(0), c)])
    discarded, bounds = 0, []
    while pending:
        lo, hi = pending.popleft()
        midpoint = (lo+hi)/2
        # Write the product as c**2/4-(b-c/2)**2.
        distance = max(lo-c/2, c/2-hi, Q(0))
        product_bound = c*c/4-distance**2
        if 9*product_bound**2 <= 4*c:
            discarded += 1
            continue
        rate_bound = 9*product_bound-3*sqrt_floor(2*c)
        assert rate_bound > 0
        capacity = r44_capacity_upper(c-lo, rate_bound, c)
        if capacity < 1:
            bounds.append(capacity)
        else:
            assert hi-lo > c/2**40
            pending.extend(((lo, midpoint), (midpoint, hi)))
    ceiling = ceil(10**12*max(bounds))
    assert (discarded, len(bounds)) == (12, 16)
    assert ceiling <= 999999975187
    print('r44 cutoff-one capacity ceiling, area leaves, capacity leaves, capacity ceiling (1e-12 units)',
          ceil(cutoff_one*10**12), discarded, len(bounds), ceiling)


def verify_r44_discrete_capacity():
    ticks, room, rate, timer = 160, Q('1.09'), Q('2.45'), Q('1.94315')
    step = room/ticks
    prefix = [Q(0)]
    for i in range(ticks):
        prefix.append(prefix[-1]+step*min(rate, Q(9, 4)*(i*step)**2))

    # For each end tick of the first timer, maximize its extra contribution.
    # Keep the maximum over all ends up through the last timer's start tick.
    best_gain = Q(0)
    single, double = Q(0), Q(0)
    for end in range(ticks+1):
        gain = max(min(rate*(end-start)*step, (start*step/timer)**3)
                   -prefix[end]+prefix[start] for start in range(end+1))
        best_gain = max(best_gain, gain)
        tail = prefix[end]+min(rate*(ticks-end)*step, (end*step/timer)**3)
        single = max(single, tail)
        double = max(double, tail+best_gain)
    assert double == Q(8073561816903, 8192000000000)
    assert single < double < r44_capacity_upper(room, rate, timer)
    print('r44 discrete optimum, one timer and two timers', single, double)


def verify_round_forty_four():
    cap, floor_bound = Q(19431417, 10**7), Q(3886273, 2000000)
    assert cap-floor_bound == Q(13, 2500000) and Q(38863, 20000)-cap == Q(83, 10**7)
    gap = verify_rectangular_witness(cap, 38, Q(100000160939, 10**11), 'r44')
    assert gap > Q(8, 10**8)
    print('r44 upper cap, runner-up margin, excluded coefficient', cap, gap, floor_bound)
    verify_r44_floor(floor_bound)
    verify_r44_discrete_capacity()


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
    verify_round_ten()
    verify_round_eleven()
    verify_round_twelve()
    verify_round_thirteen()
    verify_round_fourteen()
    verify_round_fifteen()
    verify_round_sixteen()
    verify_round_seventeen()
    verify_round_eighteen()
    verify_round_nineteen()
    verify_round_twenty()
    verify_round_twenty_one()
    verify_round_twenty_two()
    verify_round_twenty_three()
    verify_round_twenty_four()
    verify_round_twenty_five()
    verify_round_twenty_six()
    verify_round_twenty_seven()
    verify_round_twenty_eight()
    verify_round_twenty_nine()
    verify_round_thirty()
    verify_round_thirty_one()
    verify_round_thirty_two()
    verify_round_thirty_three()
    verify_round_thirty_four()
    verify_round_thirty_five()
    verify_round_thirty_six()
    verify_round_thirty_seven()
    verify_round_thirty_eight()
    verify_round_thirty_nine()
    verify_round_forty()
    verify_round_forty_one()
    verify_round_forty_two()
    verify_round_forty_three()
    verify_round_forty_four()
