"""Independent rational reconstruction of the r30 ledger and both proposals."""

from fractions import Fraction as F
from math import ceil, floor, isqrt

BO, BA, KO, T = map(F, (".75", ".84432", "1.023", ".655"))
EPS, HALF, SLOPE, SHRINK, Q0 = map(F, ("1e-8", ".70710679", ".51", ".32", ".64"))
BANDS, V = 2**18, 2**20
AUX_CAP = F("1.10139")
LOSS = AUX_CAP - 2 * EPS
KA = 4 / (3 * BA * LOSS)
KF, EF, BF, RF, DELTA = map(F, ("1.4135", ".955265", ".82767", ".92797", ".10030"))
EXTRA_CAP = F("1.910535")
N_BITS = 2**800 + 37
MB = N_BITS.bit_length()


def margins(label, values):
    for key, value in values.items():
        assert value > 0, (label, key, value)
    print(label, "minimum positive margins", *(f"{k}={v}" for k, v in values.items()))


def upper_sqrt(q):
    scale = 2**90
    lo = isqrt(floor(q * scale**2))
    assert lo**2 <= q * scale**2 < (lo + 1) ** 2
    return F(lo + 1, scale)


def field(k, b):
    target = k**3 * N_BITS / MB
    lo, hi = 0, 1 << ((ceil(target).bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 >= target:
            hi = mid
        else:
            lo = mid
    d = max(3, hi + int(hi % 2 == 0))
    assert (d - 2) ** 3 < target <= d**3
    unit = d * MB / k
    return d, unit, ceil(b * unit)


def old_bank():
    m, tau = BANDS, 2 * HALF
    delta = T / m
    z = 3 * KO * T**2 / 2
    height = z * (F(1, 2) + F(1, 100 * m))
    x = height * Q0
    rat = 1 / (3 * KO * BO)
    g = (BO + (1 + 2 * height + F(1, V)) * rat + 3 * EPS) / (2 * BO - KO / 3)
    point = (
        KO * g / 3 + rat * (1 + 2 * height),
        KO * SLOPE / (3 * SHRINK),
        KO / (3 * Q0),
    )
    joint = tuple(a + r for a, r in zip(point, (rat / V, rat * (1 + SLOPE * x), rat)))
    recog = (
        0,
        F("2.01") * upper_sqrt(2 * SHRINK * x / (3 * KO)),
        tau * upper_sqrt(2 * x / (3 * KO)),
    )
    area = (2 * g - 1) * BO
    trim = 1 - F(1, 2 * m)
    margins(
        "old",
        {
            "near point ordering": point[0] - max(point[1:]),
            "near joint ordering": joint[0] - max(joint[1:]),
            "width": g - 1,
            "width denominator": 2 * BO - KO / 3,
            "cubic conditioning": 2 * height - 3 * x,
            "top height": F(1, 2) - height,
            "G.17 conservative": (15 * (1 - height) - 33 * x) / 32,
            "G.17 endpoint": (15 * (1 + height - z) - 33 * x) / 32,
            "G.12": (15 - 33 * x) / 32,
            "G.57": F(15, 4) - (1 + 2 * height) / KO**3,
            "G.32": 2 * height / KO**3 + g * BO / KO,
            "G.38": (15 * (1 + 2 * height + g * BO * KO**2) - 33) / (32 * KO**3),
            "variance": area - rat * (1 + SLOPE * x),
            "mean": area - max(joint) - 2 * EPS,
            "point floor": 36 * KO / 25 - max(point) - EPS,
            "joint floor": 25 * KO / 12 - max(joint) - EPS,
            "width slope": SLOPE - SHRINK,
            "area slope": 2 * SLOPE - 1,
            "terminal mask": BO - rat / V,
            "max width": height - SLOPE * x,
            "near derivative": SHRINK * (g + (1 + 2 * height) / (KO**2 * BO)) - SLOPE,
            "least band area": (2 * height - z) / m**2,
            "least parent above width/child": (trim * z - max(height, x)) / m**2,
            "least width above child": (height - x) / m**2,
            "least trim": (1 - trim) * z / m**2,
            "top parent": 1 - z,
            "least sibling gap": trim * z / m**2,
            "sibling gap increasing": 2 - (2 * m + 1) * (1 - trim),
            "screen success": 2 * HALF**2 - 1,
        },
    )
    assert area - joint[0] == 3 * EPS
    interior = 3 * tau * delta
    squares = m * (m - 1) * (2 * m - 1) // 6
    last = (F(2, 3) - interior * delta**2 * squares) / T**2
    assert (interior * delta**2 * squares + last * T**2) * 3 / 2 == 1
    assert 0 < min(interior, last) and last * T**2 * 3 / 2 <= 1
    # All interior screens have identical total price by exact telescoping.
    draw = EPS + ((m - 1) * interior + last) / 3
    screen = draw + tau * delta
    assert screen == EPS + last / 3 + tau * T
    charges = {"admission": EPS, "draws": draw, "screens": screen}
    for name, j, a, rec in zip(("near", "far", "top"), joint, point, recog):
        charges["raw " + name] = 2 * EPS + j
        charges["recognition " + name] = 2 * EPS + a + rec
    price = max(charges.values())
    assert price == charges["raw near"] == F(6720023077418534761, 5827741286400000000)
    print("old prices (recognition rounded outwards)", charges)
    # Symbolic tuple witness, n=2**s. No expansion of n is needed.
    s = 2**26
    assert F(1, 2) <= KO < 2 and s % 4 == 0 and s >= 64
    assert s // 4 > (s + 1).bit_length() + 4
    assert F(1, 2**39) < z / m**2 < z < 1
    assert F(1, 2**19) < min(interior, last) / KO and z * last / KO < 1
    assert s - 39 - 19 > 6 and s // 2 - 40 > (12 * m).bit_length()
    assert s // 4 - 22 > 24 * m and F(6, 24 * m + 1) + F(3, 12 * m + 1) < 1 - trim

    d, unit, eb = field(KO, BO)
    ml, lower = F(N_BITS, d), (N_BITS - 1) // d - 1
    split = isqrt(d) * eb

    def step(excess):
        w = ceil(g * eb + SLOPE * excess)
        nxt = floor(SHRINK * excess)
        assert nxt + eb + 6 <= w <= ceil(height * ml) and nxt < excess
        a = (
            KO
            * (ml + 2 * ceil(height * ml) + d * w + d + 32 * MB)
            / (3 * d * (eb + nxt))
        )
        r = rat * (1 + F(w + 1, lower))
        near = excess <= split
        lim = joint[0 if near else 1]
        assert a + r / (V if near else 1) < lim + EPS
        assert 2 * w - eb - excess - ceil((lim + EPS) * unit) > EPS * unit
        return nxt

    for edge in (1, 2, split - 1, split, split + 1):
        step(edge)
    # Uniform rounding errors for all bands bounded using the first gap and
    # the endpoints of the affine G.17 expression in i^2.
    first_z = z * ml / m**2
    first_x = x * ml / m**2
    low_w, high_w = height * lower / m**2, height * ml / m**2
    assert (
        min(
            trim * first_z,
            trim * first_z - high_w,
            trim * first_z - first_x,
            (1 - trim) * first_z,
            2 * low_w - first_z,
        )
        > 3
    )
    assert lower > m**2 * first_z and first_x > eb + 2 and low_w - first_x > 7
    assert (
        min(15 * lower, 15 * lower + m**2 * (15 * (low_w - first_z) - 33 * first_x)) > 0
    )
    depths = []
    for band in (1, 2, m // 8, m // 2, m - 1, m):
        excess = floor(first_x * band**2) - eb
        depth = 1
        while excess > 0:
            depth += 1
            excess = step(excess)
        depths.append(depth)
    moment = (max(depths) + 37 + 12) ** 3
    assert 2 * floor(height * lower) - 3 * ceil(x * ml) > 20 * moment**2 * d * MB
    print("old rounded path depths", depths)
    return price, eb, moment


def auxiliary_bank(old_bits, moment):
    d, unit, eb = field(KA, BA)
    lo_m, hi_m = F(N_BITS - 1, d) - 1, F(N_BITS, d)
    assert BA - BO == F(1179, 12500) and 0 < old_bits < eb
    assert old_bits * V < eb * V < (N_BITS - 1) // field(KO, BO)[0] - 3
    gaussian = 4 * isqrt(d) * eb
    assert gaussian - 3 * V * eb > 20 * moment**2 * d * MB
    sigma_height = hi_m + gaussian + 32 * (MB + d)
    assert sigma_height < F(15, 4) * d**2 * MB
    rat = 1 / (3 * KA * BA)
    assert rat == LOSS / 4
    limits = {}
    child = F(1)
    unit_grid = 10**10
    assert 3 * (LOSS - rat) / KA > 1
    for i in range(1, 39):
        width = 3 * ((LOSS - rat) * child - rat) / KA
        limit = min(width - EPS, 2 * width - (LOSS + 3 * EPS) / BA)
        entry = i == 38
        if entry:
            assert child == V
            parent = child
        else:
            parent = min(V, F(floor(limit * unit_grid), unit_grid))
            assert child < parent < 2 * child and parent < width
            if i == 1:
                assert parent == F(5000021247, 5000000000) and limit > 1 + F(
                    1, unit_grid
                )
        debit = parent + (child if entry else 0)
        point = (KA * width / 3 + rat) / child
        assert point + rat == LOSS
        area = (2 * width - debit) * BA
        guards = {
            "width above parent/child": width - max(parent, child),
            "width below double child": 2 * child - width,
            "mean": area - LOSS - 2 * EPS,
            "variance": area - rat,
            "mask": BA - rat,
            "radius": 8 * child * BA - 2 * point,
            "point floor": 36 * KA / 25 - point - EPS,
            "joint floor": 25 * KA / 12 - LOSS - EPS,
            "height": F(15, 4) - 1 / KA**3,
            "endpoint": width * BA / KA,
            "period": (15 * (1 + width * BA * KA**2) - 33) / (32 * KA**3),
        }
        for key, val in guards.items():
            limits[key] = min(limits.get(key, val), val)
        w, yp, yc = (ceil(t * eb) for t in (width, parent, child))
        used = yp + (yc if entry else 0)
        assert w > max(yp, yc) + 6 and max(w, V * eb) + 3 < lo_m
        assert 3 * V * eb + 2 * w + 100 * MB < gaussian < lo_m
        assert 2 * (sigma_height + d * w) < N_BITS - 1
        bottom = lo_m + d * (w - 1) - 16 * (used + MB + d)
        period = hi_m + 3 * w + used + 8
        assert bottom > period and 15 * bottom > 33 * period + 32 * d
        a = KA * (sigma_height + d * w) / (3 * d * yc)
        assert a < point + EPS and a + rat * (1 + (w + 1) / lo_m) < LOSS + EPS
        assert 2 * w - used - ceil((LOSS + EPS) * unit) > EPS * unit
        print(
            f"aux {i}: child={child} parent={parent} debit={debit} price={2 * EPS + point + rat}"
        )
        child = parent
    margins("auxiliary", limits)
    assert limits["mean"] > EPS
    return 2 * EPS + LOSS


def ordinary(k, e, r, b, fields):
    rational = 1 / (3 * k * r)
    alg = (1 / k + k * e) / (3 * b)
    assert alg < 36 * k / 25 and rational + alg - fields < 25 * k / 12
    assert e * k**2 > F(6, 5) and 1 / k**3 < F(15, 4)
    assert F(99, 200) * (1 + F(".54") * k**2) - F(201, 200) > F(".02")
    assert 2 - k / (3 * b) > 0 and 2 * e < 3 and F(".54") < e
    large = fields + 2 * e - rational - alg
    assert large > fields + F("1.08") - rational
    return large, 2 * e - rational + fields


def variant(name, slot, e, r, sample, old, aux):
    old_dim, rank = slot + BO, slot + BO + F(".007")
    directory = max(old_dim, slot + BA, BF + DELTA, r, RF)
    assert old_dim < rank < directory < sample
    assert old_dim < F(".756")  # optional original rare-rank rule
    extra_count, visits = ordinary(KF, EF, RF, BF, DELTA)
    extra_registry = max(RF, DELTA + BF)
    assert extra_count - extra_registry == F(21110390371003, 2171285632827300000) > 0
    assert visits < 2 * EF < EXTRA_CAP
    aux_count, _ = ordinary(KA, e, r, BA, slot)
    surplus = aux_count - slot - BA
    assert surplus > 0
    if name == "r30":
        assert (
            surplus
            == F(901771665316791085324223531, 256148463562087486476600000000)
            > F(".0035")
        )
    else:
        assert surplus == F("1e-4") * (2 - KA / (3 * BA))
    # These checks are optional for (71). They allow the all-list sampling
    # argument of (73) at the same loose Markov thresholds.
    assert F(".86") - aux_count > F(".009") and F(".932") - extra_count > F(".004")
    assert max(F(".86") + slot, F(".932")) < F(".933") < sample
    private_unit = max(old, aux, directory)
    scan = max(EXTRA_CAP, slot + 2 * e + F(".00001"))
    costs = (scan, rank + private_unit, 2 * sample, F(129, 64) * sample)
    rare = F(".756") + F(".009") + private_unit
    assert costs[1] < scan and rare < F("1.92")
    print(
        f"{name} e={e} cutoff={r} slot={slot} rank={rank} sample={sample} registry={directory}"
    )
    print(
        f"  aux surplus={surplus} extra surplus (own registry)={extra_count - extra_registry}"
    )
    print("  scan, private, solve, reconstruction =", *(str(c) for c in costs))
    print("  decimal display =", *(f"{float(c):.12f}" for c in costs))
    print(f"  max={max(costs)} rare collection (original h',D1)={rare}")
    return max(costs)


def main():
    old, bits, moment = old_bank()
    aux = auxiliary_bank(bits, moment)
    assert aux == F("1.10139") < old
    r30 = variant("r30", F(".003"), F(".958"), RF, F(".94"), old, aux)
    assert F(48, 25) - r30 == F(99, 100000)
    for name, r, sample in (
        ("A", RF, F(".94")),
        ("B935", F(".935"), F(".94")),
        ("B940", F(".94"), F(".945")),
    ):
        slope = 2 - KA / (3 * BA)
        intercept = 1 / (3 * KA * r) + 1 / (3 * KA * BA) + BA
        e = intercept / slope + F(".0001")
        bound = variant(name, F(0), e, r, sample, old, aux)
        if name == "A":
            assert F("1.91129974") < bound < F("1.91129975")
        else:
            assert bound == EXTRA_CAP
            # A different interpretation raises the extra-family cutoff too.
            # Its own r22 count-minus-registry diagnostic would then fail.
            changed_count, _ = ordinary(KF, EF, r, BF, DELTA)
            assert changed_count - max(r, BF + DELTA) < 0
            print("  extra model if its cutoff were changed too:", changed_count - r)
    radix = 2**64
    assert (2 * radix - 1) ** 64 < radix**65
    print("All guard and charge assertions passed.")


if __name__ == "__main__":
    main()
