"""Independent rational certificate for the r05 witnesses and the limiting floor."""

from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import isqrt


def display(q):
    q = Q(q)
    with localcontext() as ctx:
        ctx.prec = 26
        return str(Decimal(q.numerator) / Decimal(q.denominator))


def report(name, q):
    print(f"{name}: {display(q)}   [{q}]")


def ceil_root(q):
    unit = 1 << 90
    f = isqrt(q.numerator * unit**2 // q.denominator)
    return Q(f + (f * f * q.denominator != q.numerator * unit**2), unit)


s, r, ratio = Q(51, 100), Q(6, 25), Q(31, 50)
target = Q("2.25318319")
old = Q("2.2825")
lower = Q("2.25318318")


def phi(t):
    return 2 / (9 * t * t) + 4 * t / 3


def public_checks(kl, kh, bl, bh, gl, gh, hl, hh, slack):
    """Monotone endpoint majorants. Singleton intervals give the finite prices."""
    xlo, xhi = ratio * hl, ratio * hh
    rl, ru = 1 / (3 * kh * bh), 1 / (3 * kl * bl)
    nearlo = kl * gl / 3 + (1 + 2 * hl) * rl
    near = kh * gh / 3 + (1 + 2 * hh) * ru
    far = kh * s / (3 * r)
    top = kh / (3 * ratio)
    j = near + ru
    jfar, jtop = far + (1 + s * xhi) * ru, top + ru
    assert 0 < xlo <= xhi and gl > 1 and 2 * bl > kh / 3
    assert max(top, far) < nearlo and max(jfar, jtop) < nearlo + rl
    guards = {
        "G.12 power": (15 - 33 * xhi) / 32,
        "G.17 power": (15 * (1 - hh) - 33 * xhi) / 32,
        "G.57 height": Q(15, 4) - (1 + 2 * hh) / kl**3,
        "raw-value cap": Q(1, 2) - hh,
        "three roots": 2 * hl - 3 * xhi,
        "max internal width": hl - s * xhi,
        "internal rational variance": (2 * gl - 1) * bl - (1 + s * xhi) * ru,
        "point floor": Q(36, 25) * kl - near - slack,
        "joint floor": Q(25, 12) * kl - j - slack,
        "G.38 period L": (15 * (1 + 2 * hl + gl * bl * kl**2) - 33) / (32 * kh**3),
        "G.32 endpoint L": 2 * hl / kh**3 + gl * bl / kh,
    }
    assert min(guards.values()) > 0
    mean_margin = (2 * gl - 1) * bl - j - slack - kh / 50
    costs = {
        "near raw": bh + 2 * slack + j,
        "far raw": bh + 2 * slack + jfar,
        "top raw": bh + 2 * slack + jtop,
        "near recognition": bh + 2 * slack + near,
        "far recognition (upper)": bh
        + 2 * slack
        + far
        + Q(201, 100) * ceil_root(2 * r * xhi / (3 * kl)),
        "top recognition (upper)": bh
        + 2 * slack
        + top
        + Q(201, 100) * ceil_root(2 * xhi / (3 * kl)),
        "admitted trees": bh + slack,
        "trial division and setup": bh,
        "dense assembly": 2 * bh,
        "linear dependence": 5 * bh / 2,
        "expanded products and verified root (upper)": Q(517, 200) * bh,
    }
    assert 3**200 < 2**317
    return costs, guards, mean_margin


def finite(k, t, g, m, eps, b, short):
    # Integrate the equal-price discrete tail. W_h = (3/2)(h t/m)^2.
    # 1 = sum (W_h-W_prev) 3(I-2w_h); sum h(2h-1) by power sums.
    step = t / m
    one_sum = m * (m + 1) // 2
    two_sum = m * (m + 1) * (2 * m + 1) // 6
    end_w = 3 * t**2 / 2
    i0 = (Q(1, 3) + 3 * step**3 * (2 * two_sum - one_sum)) / end_w
    terminal_mass = 3 * (i0 - 2 * t)
    assert terminal_mass > 0
    # Independent finite mass check using all constant increments at once.
    spent = 9 * step**3 * (two_sum - m * m)
    assert spent + terminal_mass * end_w == 1
    maxz = k * end_w
    qwidth = Q(1, 2) + Q(1, 100 * m)
    high = qwidth * maxz
    f = 1 - Q(1, 2 * m)
    z1 = maxz / m**2
    rows, guards, margin = public_checks(k, k, b, b, g, g, high, high, eps)
    assert guards["G.17 power"] > Q(1, 10) and guards["G.12 power"] > Q(1, 4)
    assert margin > (Q(6, 10**9) if short else Q(9, 10**5))
    guards.update(
        {
            "smallest sibling gap": f * z1,
            "smallest band length": (1 - f) * z1,
            "smallest parent over top denominator": (f - qwidth) * z1,
            "smallest top width over child": qwidth * (1 - ratio) * z1,
            "smallest individual top area": (2 * qwidth - 1) * z1,
            "smallest incoming top area": qwidth * (2 - ratio) * z1,
            "parent below Q": 1 - maxz,
            "mean after slack": margin,
        }
    )
    assert min(guards.values()) > 0

    def screen(h):
        tail = terminal_mass + (m - h) * 6 * step
        return b + eps + tail / 3 + (2 + eps) * h * step

    rows["shape draws"] = b + eps + (terminal_mass + (m - 1) * 6 * step) / 3
    rows["probe construction"] = Q(0) if short else Q(104, 51) * k
    rows["retained signs"] = b if short else b + 4 * k / 3
    winner = screen(m)
    assert winner - screen(m - 1) == screen(2) - screen(1) == eps * step > 0
    assert screen(1) - rows["shape draws"] == (2 + eps) * step
    print("\n" + "=" * 8, "short probes" if short else "r04 probes", "=" * 8)
    report("b", b)
    report("largest top width", high)
    report("last private mass", terminal_mass)
    for name, value in guards.items():
        report(name, value)
    for name, value in sorted(rows.items(), key=lambda kv: -kv[1]):
        report(name, value)
    for h in [1, m - 2, m - 1, m]:
        report(f"screen {h}", screen(h))
    report("consecutive screen gap", eps * step)
    if short:
        assert winner == target
        ordered = sorted(rows, key=rows.get, reverse=True)
        assert ordered[:2] == ["shape draws", "near raw"]
        report("private maximum minus shape draws", winner - rows["shape draws"])
        report("shape draws minus near raw", rows["shape draws"] - rows["near raw"])
    else:
        assert (
            rows["near raw"] == Q(61763103447793637, 27213465600000000) < Q(4563, 2000)
        )
        assert (
            rows["near raw"]
            > screen(m)
            > max(v for n, v in rows.items() if n != "near raw")
        )
        report("near raw minus last screen", rows["near raw"] - screen(m))
    return guards


def slope_t(c, t):
    return 2 * (Q(4, 3) - 4 / (9 * t**3)) * (c - 2 * phi(t)) - 2 * t


def slope_k(c, k):
    return c + k / 25 - 4 / k**2


def zeros(f, lo, hi):
    assert f(lo) < 0 < f(hi)
    for _ in range(38):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def floor_check():
    # Bracket each maximizer/minimizer. Use interval products, without
    # the submitted squared-gradient certificate, to decide the signs.
    tl, th = Q(".58005"), Q(".58007")
    kl, kh = Q("1.31707"), Q("1.31710")
    assert 3 * (target / 2) ** 3 < 8 and th**3 < Q(1, 3)
    for c in [lower, target]:
        t1, t2 = zeros(lambda v, c=c: -slope_t(c, v), tl, th)
        k1, k2 = zeros(lambda v, c=c: slope_k(c, v), kl, kh)
        # phi decreases here. c-phi is positive. All factors are positive.
        pl, pu = phi(t2), phi(t1)
        assert pu < c
        ml = 2 * pl * (c - pu) - t2 * t2
        mu = 2 * pu * (c - pl) - t1 * t1
        fl = c * k1 + k1 * k1 / 50 + 4 / k2
        fu = c * k2 + k2 * k2 / 50 + 4 / k1
        dl, du = ml - fu / 3, mu - fl / 3
        assert dl <= du and (du < 0 if c == lower else dl > 0)
        precision = 10**19
        lo = Q(dl * precision // 1, precision)
        hi = Q(-(-du * precision // 1), precision)
        print("D(", display(c), ") in [", display(lo), ",", display(hi), "]")
    assert 2 * phi(th) - kh / 3 > 0
    # Independent interval certificate for the full limiting program.
    bl, bh = lower - phi(tl), target - phi(th)
    hl, hh = 3 * kl * tl**2 / 4, 3 * kh * th**2 / 4
    gl = 3 * (phi(th) - (2 + 2 * hh) / (3 * kl * bl)) / kh
    gh = 3 * (phi(tl) - (2 + 2 * hl) / (3 * kh * bh)) / kl
    rows, guards, _ = public_checks(kl, kh, bl, bh, gl, gh, hl, hh, Q(0))
    del rows["near raw"]
    rows["short retained signs"] = bh
    assert max(rows.values()) < lower and 2 * hh < 1
    assert guards["G.17 power"] > Q(1, 10) and guards["G.12 power"] > Q(1, 4)
    report("infimum box: upper bound for other public costs", max(rows.values()))
    report("infimum box: least listed guard lower bound", min(guards.values()))


def sample_paths(k, b, t, g, m, power):
    # Input BIT LENGTH n. Only integer schedules are traced; no N is factored.
    n = 2**power + 73
    mb = n.bit_length()
    hi, lo = 1, 0
    while hi**3 * mb < k**3 * n:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 * mb >= k**3 * n:
            hi = mid
        else:
            lo = mid
    d = hi + (hi % 2 == 0)
    eb = -(-b * d * mb // k)
    for h in [1, (m + 1) // 2, m]:
        w = t * h / m
        z = 3 * k * w * w / 2
        v = (Q(1, 2) + Q(1, 100 * m)) * z
        if h == 1:
            # T2 central tuple guard in the actual first private band.
            exponent = z * n // d
            alloc = z * (6 * t / (m * k)) * ((n - 1) // 2 - 2) // 1
            count = -(-alloc // exponent)
            bits = count.bit_length()
            slots = count - (-count // bits)
            span = 2 * (slots * exponent - alloc + slots) // slots
            room = exponent // (2 * m)
            assert span + 1 > room
            print(
                "first-band guard fails at this sample; count bits",
                bits,
                "required/available slots",
                display(Q(span + 1, room)),
            )
        e = ratio * v * n // d
        assert e > eb
        depth = 0
        while e > eb:
            excess = e - eb
            child = eb + r * excess // 1
            width = -(-(g * eb + s * excess) // 1)
            assert eb <= child < e and width >= child + 6 and 2 * width > e
            depth += 1
            e = child
        print("finite path", m, power, h, "steps", depth, "last excess", excess)


if __name__ == "__main__":
    t = Q(".580058414489")
    k = Q("1.317082313337")
    m = 2**28
    eps = Q(1, 10**13)
    # This is the input specification of b, independent of the tail audit.
    b = target - (phi(t) + t / m - t / (3 * m * m) + eps * (1 + t))
    finite(k, t, Q("1.3911149621"), m, eps, b, True)
    finite(Q("1.095"), Q(".556"), Q("1.4163"), 2**16, Q(1, 10**8), Q(".809"), False)
    report("improvement over r04", old - target)
    floor_check()
    sample_paths(k, b, t, Q("1.3911149621"), m, 828)
    sample_paths(Q("1.095"), Q(".809"), Q(".556"), Q("1.4163"), 2**16, 431)
