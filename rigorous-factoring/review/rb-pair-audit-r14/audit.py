"""Independent exact arithmetic for the frozen round-14 witness. No snapshot imports."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil, floor, gcd, isqrt

b, kappa, end, slack = map(F, (".774", "1.18", ".569", ".0001"))
target = F(999, 500)
v, h, k = map(F, ("2.58", "1.50", "1.05"))
s, r, q0, ell = map(F, (".51", ".32", ".64", ".70711"))
bands = 1024
n = 2**800 + 37
mb = n.bit_length()
prices = {}
margins = defaultdict(list)


def odd_degree(k0):
    first, last = 1, 1 << ((mb + 2) // 3 + 1)
    while last - first > 1:
        mid = (first + last) // 2
        if mid**3 * mb < k0**3 * n:
            first = mid
        else:
            last = mid
    d = last + (last % 2 == 0)
    assert (d - 2) ** 3 * mb < k0**3 * n <= d**3 * mb
    return d


def root_upper(x):
    unit = 1 << 112
    t = isqrt(floor(x * unit**2))
    return F(t + (t * t != x * unit**2), unit)


def record(label, gaps):
    assert min(gaps.values()) > 0, (label, gaps)
    for name, gap in gaps.items():
        margins[name].append((gap, label))


d = odd_degree(kappa)
eb = ceil(b * d * mb / kappa)


def auxiliary(label, coeff, width, rat_cut, alg_cut, debits):
    """debits are separate ceilings on the forced primes at the smallest population."""
    dj = odd_degree(coeff)
    alg = (coeff * width / 3 + 1 / (3 * coeff * b)) / alg_cut
    rat = 1 / (3 * coeff * b * rat_cut)
    price = alg + rat
    area = b * (2 * width - sum(debits))
    period = (15 * (coeff**-3 + width * b / coeff) - 33 * coeff**-3) / 32
    endpoint = width * b / coeff
    gaps = {
        "mean": area - price - 2 * slack,
        "variance": area - rat,
        "G.32": endpoint,
        "G.38": period,
        "G.57": F(15, 4) - coeff**-3,
        "point floor": 36 * coeff / 25 - alg - slack,
        "joint floor": 25 * coeff / 12 - price - slack,
    }
    record(label, gaps)
    mw, yw = ceil(width * eb), ceil(alg_cut * eb)
    dw = sum(ceil(prime * eb) for prime in debits)
    ml, mh = (n - 1) // dj - 1, F(n, dj)
    sigma = 4 * isqrt(dj) * eb
    xl = mh + sigma + dj * mw + dj + 32 * mb
    scale = dj * mb / coeff
    assert mw >= eb + 6 and 2 * mw > dw and dw < ml - 3
    assert 2 * mw + 3 * max(ceil(prime * eb) for prime in debits) + 20 * mb < sigma < ml
    assert 2 * xl < n - 1 and mh + sigma + dj + 32 * mb < F(15, 4) * dj**2 * mb
    assert coeff * xl / (3 * dj * yw) + rat * (1 + (mw + 1) / ml) < price + slack
    assert 2 * mw - dw - ceil((price + slack) * scale) > slack * scale
    assert 15 * (ml + dj * (mw - 1)) > 33 * (mh + 3 * mw + dw) + 32 * dj
    prices[label] = b + 2 * slack + price
    print(
        label,
        "point",
        alg,
        "rational",
        rat,
        "cutoffs",
        rat_cut,
        alg_cut,
        "forced",
        *debits,
        "mean margin",
        gaps["mean"],
        "period margin",
        period,
    )
    return price


def check_tiers():
    budget = target - b - 2 * slack
    out = F(1)
    for tier in range(1, 13):
        # Half of the joint loss comes from the variable part of the point height.
        coeff = 2 * (out + 1) / (3 * b * budget * out)
        width = 3 * (budget - (1 + 1 / out) / (3 * b * coeff)) / coeff
        raw_limit = 2 * width - (budget + 3 * slack) / b
        parent = F(floor(raw_limit * 10**6), 10**6)
        assert 1 <= out < parent <= raw_limit < parent + F(1, 10**6)
        assert auxiliary(f"tier {tier:02}", coeff, width, out, F(1), [parent]) == budget
        out = parent
    assert out == F("1.604370") and 1 < h < out < v
    assert b > 1 / (3 * k * b * out)
    assert F("2.90") > v and F("1.55") > h
    auxiliary("entry", k, F("2.90"), out, h, [v, h])
    auxiliary("cleanup", k, F("1.55"), out, F(1), [h])


def check_old():
    step = end / bands
    ws = [i * step for i in range(1, bands + 1)]
    zs = [3 * kappa * w * w / 2 for w in ws]
    vs = [(F(1, 2) + F(1, 100 * bands)) * z for z in zs]
    H = vs[-1]
    x = q0 * H
    mass = [6 * ell * step] * (bands - 1)
    mass.append((kappa - sum(z * a for z, a in zip(zs, mass))) / zs[-1])
    assert sum(z * a for z, a in zip(zs, mass)) == kappa and min(mass) > 0
    prices["shape draws"] = b + slack + sum(mass) / 3
    tail = F(0)
    screens = set()
    eta = 1 - F(1, 2 * bands)
    ml, mh = (n - 1) // d - 1, F(n, d)
    for i in reversed(range(bands)):
        tail += mass[i]
        screens.add(b + slack + tail / 3 + 2 * ell * ws[i])
        z, width = zs[i], vs[i]
        prev = zs[i - 1] if i else 0
        child = q0 * width
        record(
            f"band {i + 1}",
            {
                "own area": 2 * width - z,
                "adjacent band": eta * z - prev,
                "private separation": eta * z - width,
                "incoming area": 2 * width - child,
                "G.17": (15 * (1 + width - z) - 33 * child) / 32,
            },
        )
        assert max(prev, width, child) < eta * z < z < min(1, 2 * width)
        upper = floor(z * mh)
        previous = floor(prev * mh)
        top = ceil(width * mh)
        first_child = floor(child * mh)
        assert (
            max(top, first_child, previous)
            < ceil(eta * upper)
            <= upper
            < min(2 * top, ml)
        )
        assert first_child > eb and 2 * top - upper >= 6 and top - first_child >= 6
    assert len(screens) == 1 and 2 * ell**2 > 1
    prices["private screens (1024 equal)"] = screens.pop()
    R = 1 / (3 * kappa * b)
    g = (b + 3 * slack + R * (1 + 2 * H + 1 / v)) / (2 * b - kappa / 3)
    near = kappa * g / 3 + (1 + 2 * H) * R
    far = kappa * s / (3 * r)
    top = kappa / (3 * q0)
    joint = near + R / v
    assert (2 * g - 1) * b - joint == 3 * slack
    prefix = b + 2 * slack
    prices.update(
        {
            "near raw": prefix + joint,
            "far raw": prefix + far + R * (1 + s * x),
            "top raw": prefix + top + R,
            "near recognition": prefix + near,
            "far recognition upper": prefix
            + far
            + F("2.01") * root_upper(2 * r * x / (3 * kappa)),
            "top recognition upper": prefix
            + top
            + 2 * ell * root_upper(2 * x / (3 * kappa)),
            "divisor sweep": v * b,
            "admissions": b + slack,
            "column registration / probe signs": b,
            "setup / short probe generation": F(0),
            "sparse dependence / expanded scans": 2 * b,
            "products and roots": b * (1 + F(18, 17)),
        }
    )
    record(
        "old field",
        {
            "near mean": (2 * g - 1) * b - joint - 2 * slack,
            "old near ratio": r * (g + (1 + 2 * H) / (kappa**2 * b)) - s,
            "old width": g - 1,
            "old width slope": s - r,
            "old area slope": 2 * s - 1,
            "old mask": b - R / v,
            "old far variance": (2 * g - 1) * b - R * (1 + s * x),
            "old G.12": (15 - 33 * x) / 32,
            "old G.57": F(15, 4) - (1 + 2 * H) / kappa**3,
            "old height": F(1, 2) - H,
            "old root conditioning": 2 * H - 3 * x,
            "old internal width": H - s * x,
            "old G.32": 2 * H / kappa**3 + g * b / kappa,
            "old G.38": (15 * (1 + 2 * H + g * b * kappa**2) - 33) / (32 * kappa**3),
            "old joint order": joint - max(top + R, far + R * (1 + s * x)),
            "old point order": near - max(top, far),
            "old point floor": 36 * kappa / 25 - near - slack,
            "old joint floor": 25 * kappa / 12 - joint - slack,
        },
    )
    boundary = isqrt(d) * eb

    def advance(e):
        nxt = floor(r * e)
        w = ceil(s * e + g * eb)
        assert 0 <= nxt < e and w >= eb + nxt + 6
        cutoff = v if e <= boundary else 1
        cap = joint if e <= boundary else far + R * (1 + s * x)
        alg = (
            kappa * (mh + 2 * ceil(H * mh) + d * w + d + 32 * mb) / (3 * d * (eb + nxt))
        )
        assert alg + R * (1 + (w + 1) / ml) / cutoff < cap + slack
        assert (
            2 * w - eb - e - ceil((cap + slack) * d * mb / kappa)
            > slack * d * mb / kappa
        )
        return nxt

    for e in [1, boundary - 1, boundary, boundary + 1]:
        advance(e)
    depths = []
    for i in [1, 2, bands // 8, bands // 2, bands - 1, bands]:
        e, length = floor(q0 * vs[i - 1] * mh) - eb, 1
        while e > 0:
            e, length = advance(e), length + 1
        depths.append(length)
    print("rounded old path depths", depths)


def check_incidence():
    # Compare the direct lattice enumeration to exact division and CRT, on different toy data.
    M, Q, V = 220, 197, 52
    den = [29, 31, 37]

    def numsmooth(x):
        for prime in (2, 3, 5, 7, 11, 13):
            while x % prime == 0:
                x //= prime
        return x == 1

    direct, via_crt = Counter(), Counter()
    deletions = 0
    for p in (17, 23):
        ds = [
            z
            for z in range(ceil(F(M * V, 16 * p)), floor(F(M * V, 8 * p)) + 1)
            if numsmooth(z)
        ]
        for q in (5, 7, 11, 13):
            deletions += sum(z % q == 0 for z in ds)
            for bp in den:
                for z in ds:
                    if z % q == 0:
                        continue
                    origin = p * z * pow(bp, -1, Q) % Q
                    if M // 2 < origin <= 3 * M // 4:
                        a = (origin * bp - p * z) // Q
                        assert 0 < a < bp and gcd(a, bp) == 1
                        slope = (origin - p * z * pow(bp, -1, q)) * pow(Q, -1, q) % q
                        via_crt[p, q, origin, slope, a, bp] += 1
            for origin in range(M // 2 + 1, 3 * M // 4 + 1):
                for bp in den:
                    for a in range(1, bp):
                        w = origin * bp - Q * a
                        if (
                            M * V <= 16 * w <= 2 * M * V
                            and w % p == 0
                            and w % q
                            and numsmooth(w // p)
                        ):
                            direct[p, q, origin, a * pow(bp, -1, q) % q, a, bp] += 1
    assert direct == via_crt and direct and deletions
    print(
        "toy admissible incidences",
        sum(direct.values()),
        "removed cofactor entries",
        deletions,
    )


def check_identity():
    def form(a, b):
        return a**3 - a * b * b + b**3

    Q, origin = 179, 111
    N = form(origin, Q)
    assert N == 557 * 6367
    m = origin * pow(Q, -1, N) % N
    product = 1
    for (a, den), norm, w, scalar in [
        ((29, 53), 5 * 7 * 43 * 61, 4 * 173, 4),
        ((27, 83), 17**2 * 23 * 61, 4380, 4380),
    ]:
        assert form(a, den) == norm and norm % 61**2 and a * pow(den, -1, 61) % 61 == 4
        assert origin * den - Q * a == w and gcd(N, scalar * (a - den * m)) == 1
        product = -product * Q * pow(scalar, -1, N) * (a - den * m) % N
    assert all(pow(product, e, N) == pow(173, e, N) for e in range(-8, 9))
    print("cubic ideal (61,4): 17 signed powers verified")


if __name__ == "__main__":
    check_tiers()
    check_old()
    check_incidence()
    check_identity()
    for name, values in margins.items():
        x, where = min(values)
        print("min", name, where, x, f"{float(x):.12g}")
    for name, x in sorted(prices.items(), key=lambda t: -t[1]):
        print("cost", name, x, f"{float(x):.12f}", "headroom", target - x)
    assert (
        max(prices.values()) == target
        and sum(x == target for x in prices.values()) == 12
    )
    print("gain from r13", F(504473933870451, 250000000000000) - target)
