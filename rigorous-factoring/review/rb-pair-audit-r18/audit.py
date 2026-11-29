"""Exact r18 arithmetic from the two parameter lists in section 23."""

from collections import Counter
from fractions import Fraction as Q
from math import ceil, floor, isqrt

GRID = 2**144
N_BITS = 2**800 + 37
MB = N_BITS.bit_length()


def radical(x):
    z = isqrt(floor(x * GRID**2))
    return Q(z, GRID), Q(z + 1, GRID)


def degree(k):
    lo, hi = 0, 1 << ((N_BITS.bit_length() + 2) // 3 + 1)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 * MB < k**3 * N_BITS:
            lo = mid
        else:
            hi = mid
    return max(3, hi + (hi % 2 == 0))


def witness(close):
    if close:
        C, b, ko, T, xi, ell, q0 = map(
            Q,
            ["1.946435", ".84262530", ".9982", ".73802", "1e-11", ".707106782", ".66"],
        )
        m, v, grid, depth = 2**25, 2**20, 10**12, 40
    else:
        C, b, ko, T, xi, ell, q0 = map(
            Q, ["1.9465", ".8425", ".976", ".737", "1e-8", ".70710679", ".64"]
        )
        m, v, grid, depth = 2**18, 1024, 10**8, 22
    print(f"WITNESS {depth} ideal levels; {m} private stages")
    J = C - b - 2 * xi
    ka = 4 / (3 * b * J)
    ra = 1 / (3 * b * ka)
    assert 4 * ra == J
    d, da = degree(ko), degree(ka)
    eb = ceil(b * d * MB / ko)
    L0, L1 = Q((N_BITS - 1) // da - 1), Q(N_BITS, da)
    sigma_bits = 4 * isqrt(da) * eb
    tau = 2 * ell
    assert 2 * ell**2 > 1
    margins = {}
    rows = {}

    def margin(name, value, label):
        assert value > 0, (name, label, value)
        if name not in margins or value < margins[name][0]:
            margins[name] = value, label

    # Iterate on the integer mesh, computing each debit from its actual role.
    tick = grid
    slope, intercept = 3 * (J - ra) / ka, 3 * ra / ka
    assert slope > 1
    for i in range(depth + 1):
        y = Q(tick, grid)
        g = slope * y - intercept
        if y == v:
            assert i == depth
            h, debit, label = y, 2 * y, "entry"
        else:
            assert i < depth
            next_tick = min(
                grid * v,
                floor(grid * (g - xi)),
                floor(grid * (2 * g - (J + 3 * xi) / b)),
            )
            assert next_tick > tick
            h = Q(next_tick, grid)
            if i == 0:
                print("first output", h, "width slope", slope)
                assert min(g - xi, 2 * g - (J + 3 * xi) / b) > 1 + Q(1, grid)
            tick, debit, label = next_tick, h, f"ideal {i + 1}"
        a = (ka * g / 3 + ra) / y
        j = a + ra
        rows[label] = b + 2 * xi + j
        assert rows[label] == C
        area = (2 * g - debit) * b
        gap = area - j - 2 * xi
        assert gap > xi
        endpoint = g * b / ka
        period = (15 * endpoint - 18 / ka**3) / 32
        for name, val in {
            "area less joint and both allowances": gap,
            "rational variance": area - ra,
            "G.38": period,
            "G.32": endpoint,
            "width": g - h,
            "ratio width": 2 - g / y,
            "ratio parent": 2 - h / y,
            "point floor": 36 * ka / 25 - a - xi,
            "joint floor": 25 * ka / 12 - j - xi,
            "radius": 8 * b * y - 2 * a,
            "G.57": Q(15, 4) - 1 / ka**3,
            "unit mask": b - ra,
        }.items():
            margin(name, val, label)
        print(
            "BOX",
            label,
            "out",
            y,
            "in",
            h,
            "width",
            g,
            "area margin",
            gap,
            "G.38",
            period,
            "cost",
            rows[label],
        )
        # Lower and upper logarithms for *any* N with this bit length.
        w, child, parent = (ceil(z * eb) for z in (g, y, h))
        debits = parent + (child if label == "entry" else 0)
        raw = L1 + sigma_bits + da * w + da + 40 * MB
        assert w > parent + 6 and w + 3 < L0 and 2 * raw < N_BITS - 1
        assert sigma_bits - 2 * w - 3 * ceil(v * eb) > 100 * MB
        assert L1 + sigma_bits + da + 40 * MB < Q(15, 4) * da**2 * MB
        assert 2 * w - debits > (j + 2 * xi) * da * MB / ka
        assert ka * raw / (3 * da * child) + ra * (1 + (w + 1) / L0) < j + xi
        assert 15 * (L0 + da * (w - 1)) > 33 * (L1 + 3 * w + debits) + 32 * da
    # Normalize the private stage masses before pricing draws or screens.
    step = T / m
    mass = 3 * tau * step
    sum_squares = (m - 1) * m * (2 * m - 1) // 6
    last = (Q(2, 3) - mass * step**2 * sum_squares) / T**2
    assert last > 0
    shape = b + xi + ((m - 1) * mass + last) / 3
    rows["shape draws"] = shape
    rows["private screens"] = b + xi + last / 3 + tau * T
    assert rows["private screens"] - shape == tau * step
    z = 3 * ko * T**2 / 2
    H = z * (Q(1, 2) + Q(1, 100 * m))
    x = H * q0
    f = 1 - Q(1, 2 * m)
    assert max(H, x) < f * z < z < 1 and 2 * H > z
    # Sibling difference in units z/m^2 is increasing and starts at f.
    assert 2 - Q(2 * m - 1, 2 * m) > 0
    ro = 1 / (3 * ko * b)
    go = (b + 3 * xi + ro * (1 + 2 * H + Q(1, v))) / (2 * b - ko / 3)
    s, r = Q(".51"), Q(".32")
    an = ko * go / 3 + (1 + 2 * H) * ro
    af, at = ko * s / (3 * r), ko / (3 * q0)
    near, far, top = an + ro / v, af + ro * (1 + s * x), at + ro
    assert near > max(far, top) and an > max(af, at)
    assert (2 * go - 1) * b - near == 3 * xi
    for name, val in {
        "old G.12": (15 - 33 * x) / 32,
        "old G.17": (15 * (1 - H) - 33 * x) / 32,
        "old own area": (2 * H - z) / m**2,
        "old three roots": 2 * H - 3 * x,
        "old raw": Q(1, 2) - H,
        "old G.57": Q(15, 4) - (1 + 2 * H) / ko**3,
        "old G.32": go * b / ko + 2 * H / ko**3,
        "old G.38": (15 * (1 + 2 * H + go * b * ko**2) - 33) / (32 * ko**3),
        "old variance": (2 * go - 1) * b - ro * (1 + s * x),
        "old slope": r * (go + (1 + 2 * H) / (ko**2 * b)) - s,
        "old width": go - 1,
        "old mask": b - ro / v,
        "old width ceiling": H - s * x,
        "old point floor": 36 * ko / 25 - an - xi,
        "old joint floor": 25 * ko / 12 - near - xi,
    }.items():
        margin(name, val, "original")
    common = b + 2 * xi
    for label, value in [
        ("near raw", near),
        ("far raw", far),
        ("top raw", top),
        ("near recognition", an),
        ("far recognition", af + Q("2.01") * radical(2 * r * x / (3 * ko))[1]),
        ("top recognition", at + tau * radical(2 * x / (3 * ko))[1]),
    ]:
        rows[label] = common + value
    rows.update(
        {
            "base and setup": b,
            "short probe setup": Q(0),
            "small factor batch": Q(0),
            "retained signs": b,
            "expanded signs": 2 * b,
            "admissions": b + xi,
            "assembly": 2 * b,
            "sparse dependence": 2 * b,
            "expanded products and roots": 35 * b / 17,
        }
    )
    ordered = sorted(rows, key=rows.get, reverse=True)
    after = [label for label in ordered if rows[label] != C]
    assert after[:3] == ["private screens", "shape draws", "near raw"]
    assert sum(val == C for val in rows.values()) == depth + 1
    for label in ordered:
        print(f"ROW {label}: {rows[label]}   {float(rows[label]):.14f}")
    print("shape minus near", shape - rows["near raw"])
    print("gain", Q("1.955393695276216") - C)
    for name, (val, where) in margins.items():
        print(f"MIN {name}: {val}   {float(val):.14g} at {where}")
    # Boundary and complete-path tests in the original field.
    Mlo, Mhi = Q((N_BITS - 1) // d - 1), Q(N_BITS, d)
    limit = isqrt(d) * eb

    def advance(E):
        child = eb + floor(r * E)
        w = ceil(go * eb + s * E)
        assert child + 6 < w <= ceil(H * Mhi) and child < eb + E
        rational = ro * (1 + (w + 1) / Mlo)
        loss = far
        if E <= limit:
            rational /= v
            loss = near
        assert (
            ko * (Mhi + 2 * ceil(H * Mhi) + d * w + d + 40 * MB) / (3 * d * child)
            + rational
            < loss + xi
        )
        assert 2 * w - eb - E > (loss + 2 * xi) * d * MB / ko
        return child - eb

    for E in [1, 2, limit - 1, limit, limit + 1]:
        advance(E)
    depths = []
    for idx in [1, 2, m // 8, m // 2, m - 1, m]:
        E = floor(x * Mhi * idx**2 / m**2) - eb
        j = 1
        while E > 0:
            j += 1
            E = advance(E)
        depths.append(j)
    print("old path depths", *depths)
    # At n=2^u bound the private slot count and band width without expanding n.
    u = 2 ** (33 if close else 26)
    zbits = 2 * m.bit_length() + 2
    abits = m.bit_length() + 2
    assert z / m**2 > Q(1, 2**zbits) and min(last, mass) / ko > Q(1, 2**abits)
    assert u // 4 > (u + 1).bit_length() + 3 and Q(1, 2) < ko < 2
    assert u - zbits - abits > 6 and u // 2 - zbits - 1 > (12 * m).bit_length()
    assert u // 4 - abits - 3 > 24 * m
    print("private guards: log2(n)", u, "all bands", m)


def exclusion():
    c = Q(38928553, 20000000)
    scl, sch = radical(c)
    dl = radical(c * c - 8 * sch / 3)[0]
    dh = radical(c * c - 8 * scl / 3)[1]
    bl, bh = (c - dh) / 2, (c - dl) / 2
    yl, yh = radical(2 * c)
    tl = radical(2 * bl * (c - bh) - 2 * yh / 3)[0]
    th = radical(2 * bh * (c - bl) - 2 * yl / 3)[1]
    rl, rh = radical(Q(2))
    intercept_upper = c - bl - Q(2, 9) / th**2 - 2 * rl * tl / 3
    p_low, p_high = -Q(4, 9) / tl**3 + 2 * rl / 3, -Q(4, 9) / th**3 + 2 * rh / 3
    assert p_high < 0 and c > 2 * bh
    slope_upper = -1 - p_low * (c - 2 * bl) / tl
    old_only = c * c / 2 - 4 * scl / 3
    assert old_only > 0 and Q(2, 9) / old_only > c
    assert intercept_upper < Q("-2e-8") and slope_upper < Q("-.94")
    for label, value in [
        ("intercept upper", intercept_upper),
        ("slope upper", slope_upper),
        ("unchanged cutoff private lower", Q(2, 9) / old_only),
    ]:
        print(label, ceil(value * 10**15), "/ 10^15 (ceiling)", f"{float(value):.15g}")
    print("bracket width", Q(389287, 200000) - c)


def cubic():
    # Enumerate rational numerators once. Factor out the known small primes.
    def strip(x, primes):
        for p in primes:
            while x and x % p == 0:
                x //= p
        return x

    base = (2, 3, 5)
    children = (7, 11, 13)
    parents = (17, 19, 23, 29, 31)
    tally = Counter()
    denoms = [b for b in range(2, 240) if all(b % i for i in range(2, isqrt(b) + 1))]
    for c in range(-96, 97):
        grouped = Counter()
        root_first = Counter()
        points = []
        for b in denoms:
            for w in range(23 * b % 37 or 37, 23 * b, 37):
                a = (23 * b - w) // 37
                value = abs(a**3 - a * b * b + b**3 + c * w * b * b)
                core = strip(w, base)
                if core in parents + children:
                    assert value % core
                    tally["entry exclusions"] += 1
                    if strip(value, base + children + parents) == 1:
                        for q in children + parents:
                            if value % q == 0:
                                slope = a * pow(b, -1, q) % q
                                t = (23 - 37 * slope) * pow(core, -1, 37 * q)
                                assert (w // core - t * b) % (37 * q) == 0
                                tally[
                                    "child above entry"
                                    if q > core
                                    else "child below entry"
                                ] += 1
                if core != 1 or not value:
                    continue
                points.append((a, b, value))
                p = strip(value, base + children)
                if p not in parents:
                    continue
                qs = [q for q in children if value % q == 0]
                tally["multiple"] += len(qs) > 1
                for q in qs:
                    tally["incidences"] += 1
                    grouped[q, a * pow(b, -1, q) % q] += Q(p, p + 2)
        for q in children:
            for s in range(q):
                if (s**3 - s + 1 + c * (23 - 37 * s)) % q:
                    continue
                for a, b, value in points:
                    if (a - b * s) % q or b == q:
                        continue
                    for p in parents:
                        if (
                            b != p
                            and value % (p * q) == 0
                            and strip(value // (p * q), base + children) == 1
                        ):
                            root_first[q, s] += Q(p, p + 2)
        assert grouped == root_first
    assert tuple(tally[k] for k in ("incidences", "multiple", "entry exclusions")) == (
        28,
        3,
        80288,
    )
    assert min(tally["child above entry"], tally["child below entry"]) > 0
    print("193 cubics:", dict(tally))


if __name__ == "__main__":
    witness(False)
    witness(True)
    exclusion()
    cubic()
