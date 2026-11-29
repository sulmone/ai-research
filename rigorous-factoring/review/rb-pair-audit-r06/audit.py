"""Independent rational certificate for the two grids and the limiting ledger."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import ceil, floor, isqrt

HI, LO = F("2.2483550201"), F("2.2483550200")
R, S, Q = F(6, 25), F(51, 100), F(3, 5)
PRICE = F(201, 100)


def show(label, x):
    x = F(x)
    with localcontext() as ctx:
        ctx.prec = 35
        print(
            f"{label:34s} {Decimal(x.numerator) / Decimal(x.denominator):.24g}   [{x}]"
        )


def root_bounds(x):
    scale = 10**35
    i = isqrt(floor(x * scale**2))
    low, high = F(i, scale), F(i + 1, scale)
    assert low**2 <= x < high**2
    return low, high


def phi(t):
    return F(2, 9) / t**2 + 4 * t / 3


def mass_grid(k, t, m):
    step = t / m
    z = 3 * k * step**2 / 2  # band h uses z*h^2
    small = 6 * step  # scaled mass k*alpha at h<m
    squares = (m - 1) * m * (2 * m - 1) // 6
    last = (k - z * small * squares) / (m * m * z)
    assert last > 0
    return z, small, last


def public_bounds(ks, bs, gs, hs, slack):
    # Conservative endpoints for both the isolating box and point witnesses.
    kl, ku = ks
    bl, bu = bs
    gl, gu = gs
    hl, hu = hs
    xmax = Q * hu
    rat = 1 / (3 * kl * bl)
    near_a = ku * gu / 3 + (1 + 2 * hu) * rat
    near_joint = near_a + rat
    top_a, far_a = ku / (3 * Q), ku * S / (3 * R)
    far_joint, top_joint = far_a + rat * (1 + S * xmax), top_a + rat
    # Lower endpoint needed where the near loss is subtracted from a comparison.
    near_low = kl * gl / 3 + (1 + 2 * hl) / (3 * ku * bu)
    near_joint_low = near_low + 1 / (3 * ku * bu)
    margins = {
        "point floor after quota": F(36, 25) * kl - near_a - slack,
        "joint floor after quota": F(25, 12) * kl - near_joint - slack,
        "near minus other point losses": near_low - max(far_a, top_a),
        "near minus other joint losses": near_joint_low - max(far_joint, top_joint),
        "G.12 beyond 1/4": (15 - 33 * xmax) / 32 - F(1, 4),
        "G.17 beyond 1/10": (15 * (1 - hu) - 33 * xmax) / 32 - F(1, 10),
        "G.38 base saving": (15 * (1 + 2 * hl + gl * bl * kl**2) - 33) / (32 * ku**3),
        "G.32 base saving": 2 * hl / ku**3 + gl * bl / ku,
        "internal rational variance": (2 * gl - 1) * bl - rat * (1 + S * xmax),
        "three-prime conditioning": 2 * hl - 3 * xmax,
        "max internal width": hl - S * xmax,
        "G.57 height": F(15, 4) - (1 + 2 * hu) / kl**3,
        "raw value": F(1, 2) - hu,
        "internal width over child": gl - 1,
    }
    assert min(margins.values()) > 0
    cost0 = bu + 2 * slack
    rows = {
        "near raw": cost0 + near_joint,
        "near recognition": cost0 + near_a,
        "far raw": cost0 + far_joint,
        "top raw": cost0 + top_joint,
        "far recognition upper": cost0
        + far_a
        + PRICE * root_bounds(2 * R * xmax / (3 * kl))[1],
        "top recognition upper": cost0
        + top_a
        + PRICE * root_bounds(2 * xmax / (3 * kl))[1],
        "setup and base": bu,
        "short probe setup": F(0),
        "retained signs": bu,
        "dense sorting and assembly": 2 * bu,
        "left dependence": 5 * bu / 2,
        "products and root upper": F(259, 100) * bu,
        "tree admissions": bu + slack,
    }
    assert 3**100 < 2**159
    return rows, margins, near_joint


def odd_degree(n, k):
    target = ceil(k**3 * n / n.bit_length())
    hi = 1 << ((target.bit_length() + 2) // 3)
    while True:
        mid = (2 * hi + target // hi**2) // 3
        if mid >= hi:
            break
        hi = mid
    d = hi + (hi**3 < target)
    d += 1 - d % 2
    assert (d - 2) ** 3 < target <= d**3
    return d


def tuple_fits(n, d, z, alpha, m):
    e = floor(z * n / d)
    budget = floor(z * alpha * ((n - 1) // 2 - 2))
    t = -(-budget // e)
    ell = t.bit_length()
    slots = t + ceil(F(t, ell))
    excess = slots * e - budget
    span = 2 * (excess + slots) // slots
    assert excess <= slots * span // 2 <= excess + slots and 2 * ell * (span + 1) >= e
    return span + 1 <= e // (2 * m)


def finite_grid(m, k, t, b, g, slack, theta, joint, exponents):
    z1, small, last = mass_grid(k, t, m)
    v1 = (F(1, 2) + F(1, 100 * m)) * z1
    f = 1 - F(1, 2 * m)
    sample = (1, 2, m // 8, m // 2, m - 1, m)

    def check_size(power):
        n = 2**power + 37
        d = odd_degree(n, k)
        base = ceil(b * d * n.bit_length() / k)
        ml, mu = (n - 1) // d, F(n, d)

        # log2 floor(N^(1/d)) lies between these endpoints for every n-bit N.
        def endpoints(h):
            z, v = z1 * h * h, v1 * h * h
            return floor(z * mu), floor(Q * v * mu), ceil(v * ml), ceil(v * mu)

        for h in range(1, m + 1) if m == 1024 else sample:
            e, child, vl, vu = endpoints(h)
            assert (
                max(endpoints(h - 1)[0], child, vu)
                < ceil(f * e)
                < e
                < min(2 * vl, ml - 1)
            )
            assert child + 6 <= vl and child > base
        assert (
            min(
                (1 - f) * z1 * mu,
                f * z1 * mu,
                (f * z1 - v1) * mu,
                (f * z1 - Q * v1) * mu,
            )
            > 2
        )
        assert 2 * v1 * ml - z1 * mu > 2 and v1 * ml - Q * v1 * mu > 6
        highlo, highhi = endpoints(m)[2:]
        counts = []
        split = isqrt(d) * base

        def advance(e, local_x):
            w = ceil(g * base + S * e)
            next_e = floor(R * e)
            assert w >= base + next_e + 6 and w <= highlo
            assert (2 * w - base - e) > ceil(
                (joint + slack) * d * n.bit_length() / k
            ) + theta * d * n.bit_length()
            val = ml + 2 * highlo + d * w
            assert 15 * val > 33 * (mu + 3 * w) and val > mu + 5 * w
            overhead = 24 * n.bit_length() + d + 32
            algebraic = (
                k * (mu + 2 * highhi + d * w + overhead) / (3 * d * (base + next_e))
            )
            rational = (1 + F(w, ml)) / (3 * k * b)
            quota = (
                joint
                if e <= split
                else k * S / (3 * R) + (1 + S * local_x) / (3 * k * b)
            )
            assert algebraic + rational < quota + slack
            return next_e

        for h in sample:
            e = endpoints(h)[1] - base
            local_x = Q * v1 * h * h
            initial = e

            assert initial > split
            for e0 in (1, 2, 3, 4, 5, split, split + 1):
                assert (advance(e0, local_x) == 0) == (e0 <= 4)
            depth = 0
            while e:
                e = advance(e, local_x)
                depth += 1
            counts.append(depth)
        a = (max(counts) + 11) ** 3
        scale = d * n.bit_length()
        assert theta * scale > 6 * a * n.bit_length()
        assert 2 * highlo - 3 * endpoints(m)[1] > 20 * a * a * scale
        assert 2 * (15 * d * scale // 4 + d * highhi) <= n - 1
        assert not tuple_fits(n, d, z1, small / k, m)
        print(
            f"finite m={m}, n=2^{power}+37: depths {counts}, total {sum(counts)}, tuple 1 fails width"
        )

    for power in exponents:
        check_size(power)
    if m == 1024:
        n = 2**32768 + 37
        d = odd_degree(n, k)
        assert all(
            tuple_fits(n, d, z1 * h * h, (last if h == m else small) / k, m)
            for h in range(1, m + 1)
        )
        print("n=2^32768+37: all 1024 tuple guards passed")
    else:
        power = 2**45
        assert (
            1 < k < 2
            and z1 > F(1, 2**80)
            and min(small, last) / k > F(1, 2**40)
            and z1 * m * m < 1
            and power // 4 > (power + 1).bit_length()
        )
        assert power // 4 - 43 >= 24 * m and power // 2 - 81 >= (12 * m).bit_length()
        print("n=2^(2^45): symbolic E >= 12m and bit(t_h) >= 24m for every h")


def fixed(m, k, t, g, slack, theta, b, expected, exponents):
    z, small, last = mass_grid(k, t, m)
    hmax = (F(1, 2) + F(1, 100 * m)) * z * m * m
    if b is None:
        b = HI - (phi(t) + t / m - t / (3 * m * m) + slack * (1 + t))
    rows, margins, joint = public_bounds((k, k), (b, b), (g, g), (hmax, hmax), slack)
    money = (2 * g - 1) * b - joint - slack
    assert k * theta < money < k / 50
    margins["mean after quota"] = money
    margins["mean above theta"] = money - k * theta
    f = 1 - F(1, 2 * m)
    v = hmax / (m * m)
    margins["minimum top geometry"] = min(
        f * z,
        (1 - f) * z,
        f * z - v,
        f * z - Q * v,
        v - Q * v,
        2 * v - z,
        2 * v - Q * v,
        1 - z * m * m,
    )
    assert min(margins.values()) > 0
    assert margins["mean above theta"] > (F(3, 10**11) if m == 2**35 else F(3, 10**4))

    def private(h):
        return b + slack + (last + (m - h) * small) / 3 + (2 + slack) * t * h / m

    rows["shape draws"] = b + slack + (last + (m - 1) * small) / 3
    for h in (1, m - 2, m - 1, m):
        rows[f"private {h}"] = private(h)
    step = slack * t / m
    assert private(m) - private(m - 1) == private(2) - private(1) == step > 0
    assert private(1) - rows["shape draws"] == (2 + slack) * t / m
    assert max(rows.values()) == expected
    print(f"\nGRID {m}. Decimal values are for reading. Brackets give exact fractions.")
    for name, x in sorted(rows.items(), key=lambda item: -item[1]):
        show(name, x)
    for name, x in margins.items():
        show(name, x)
    show("adjacent private screen gap", step)
    show("last screen minus near raw", private(m) - rows["near raw"])
    show("last screen minus shape draw", private(m) - rows["shape draws"])
    show("shape draw minus near raw", rows["shape draws"] - rows["near raw"])
    # Amount by which rank j (counting from final screen at j=0) beats the near raw charge.
    if private(m) > rows["near raw"]:
        count = min(m, ceil((private(m) - rows["near raw"]) / step))
        print("private screens strictly above near raw", count)
    finite_grid(m, k, t, b, g, slack, theta, joint, exponents)


def infimum():
    tl, tu = F(".58050"), F(".58053")
    kl, ku = F("1.33381"), F("1.33384")
    ta = F(".58051186217")

    def deriv(t, c):
        dp = F(4, 3) - F(4, 9) / t**3
        return 2 * dp * (c - 2 * phi(t)) - 2 * t

    assert tu**3 < F(1, 3) and (HI / 2) ** 3 < F(8, 3)
    print("\nLIMIT")
    for c in (LO, HI):
        assert deriv(tl, c) > 0 > deriv(tu, c)
        assert kl**2 * c < 4 < ku**2 * c
        v = 2 * phi(ta) * (c - phi(ta)) - ta**2
        low, high = root_bounds(c)
        left, right = v - 4 * high / 3, v + deriv(ta, c) ** 2 / 4 - 4 * low / 3
        show(f"D0({float(c):.10f}) lower", left)
        show(f"D0({float(c):.10f}) upper", right)
        assert right < 0 if c == LO else left > 0
    # On this interval phi is decreasing.
    ul, uu = phi(tu), phi(tl)
    bl, bu = LO - uu, HI - ul
    hl, hu = 3 * kl * tl**2 / 4, 3 * ku * tu**2 / 4
    gl = 3 * (ul - (2 + 2 * hu) / (3 * kl * bl)) / ku
    gu = 3 * (uu - (2 + 2 * hl) / (3 * ku * bu)) / kl
    assert 2 * bl - ku / 3 > 0 and 2 * ul - ku / 3 > 0
    rows, guards, _ = public_bounds((kl, ku), (bl, bu), (gl, gu), (hl, hu), F(0))
    del rows["near raw"]
    show("limit least strict public gap", LO - max(rows.values()))
    show("limit least tested guard", min(guards.values()))
    assert max(rows.values()) < LO and 2 * hu < 1


if __name__ == "__main__":
    fixed(
        2**35,
        F("1.333821002214"),
        F(".580511862170"),
        F("1.37950382481"),
        F(1, 10**14),
        F(1, 10**11),
        None,
        HI,
        (649, 777),
    )
    fixed(
        1024,
        F("1.334"),
        F(".581"),
        F("1.380"),
        F(1, 10**7),
        F(1, 10**4),
        F(".815"),
        F(1877803133208461, 834977280000000),
        (352, 447),
    )
    show("gain from r05", F("2.25318319") - HI)
    infimum()
