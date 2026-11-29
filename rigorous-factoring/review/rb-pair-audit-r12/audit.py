"""Independent round-12 certificate. No snapshot code is imported."""

from collections import Counter
from fractions import Fraction as F
from math import comb, gcd, isqrt


def sqrt_bounds(x):
    grid = 1 << 90
    base = isqrt(x.numerator * grid**2 // x.denominator)
    lo = F(base, grid)
    hi = lo if lo * lo == x else lo + F(1, grid)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def report(label, value):
    # Only this display uses floating point.
    print(f"{label:40} {float(value):.14g}   {value}")


def charge_certificate():
    k, b, t, ratio, r, s = map(F, ("1.2023", ".82889", ".59472", ".64", ".32", ".51"))
    scalar, trials = F(".70710678"), F(".70710679")
    price = scalar + trials
    assert 2 * scalar * trials > 1
    tiny, goal = F(1, 10**8), F("2.0179")
    jcost = goal - b - 2 * tiny
    u = F(1)
    margins = {}
    raw_rows = []
    print("tier / prior ceiling / new ceiling / degree / point width")
    for j in range(1, 31):
        k_local = 2 * (1 + 1 / u) / (3 * b * jcost)
        density = 1 / (3 * b * k_local)
        # Solve the raw equality first, then the area inequality.
        w = 3 * (jcost - density * (1 + 1 / u)) / k_local
        a = k_local * w / 3 + density
        loss = a + density / u
        new = F((10**10 * (2 * w - (loss + 3 * tiny) / b)) // 1, 10**10)
        assert loss == jcost and new > u
        checks = {
            "width above B": w - 1,
            "G.18 variance": (2 * w - new) * b - density / u,
            "mean left after two allowances": (2 * w - new) * b - loss - 2 * tiny,
            "G.38 local": (15 * (1 / k_local**3 + w * b / k_local) - 33 / k_local**3)
            / 32,
            "G.32 local": w * b / k_local,
            "G.57 local": F(15, 4) - 1 / k_local**3,
            "point-density floor": F(36, 25) * k_local - a - tiny,
            "joint-density floor": F(25, 12) * k_local - loss - tiny,
        }
        assert checks["mean left after two allowances"] >= tiny
        assert min(checks.values()) > 0
        for label, val in checks.items():
            margins[label] = min((val, j), margins.get(label, (val, j)))
        raw_rows.append(b + 2 * tiny + loss)
        print(j, u, new, k_local, w)
        u = new
    print("Minimum auxiliary margins")
    for label, (val, stage) in margins.items():
        report(f"{label} (tier {stage})", val)

    m = 65536
    top_z = 3 * k * t * t / 2
    top_v = (F(1, 2) + F(1, 100 * m)) * top_z
    x = ratio * top_v
    f = 1 - F(1, 2 * m)
    # Recover the last mass from normalization, independent of the submitted I.
    dw = t / m
    first = 3 * price * dw
    sum_square_indices = (m - 1) * m * (2 * m - 1) // 6
    last = (F(2, 3) - first * dw**2 * sum_square_indices) / t**2
    assert min(first, last) > 0
    total = F(0)
    private_min = private_max = None
    for i in range(m, 0, -1):
        w = i * dw
        z = 3 * k * w * w / 2
        v = top_v * F(i * i, m * m)
        prev_z = top_z * F((i - 1) ** 2, m * m)
        assert max(prev_z, v, ratio * v) < f * z < z < min(2 * v, 1)
        assert v > ratio * v and 15 * (1 + v - z) > 33 * ratio * v
        total += last if i == m else first
        screen = b + tiny + total / 3 + price * w
        private_min = min(screen, private_min or screen)
        private_max = max(screen, private_max or screen)
    assert private_min == private_max
    R = 1 / (3 * k * b)
    # Solve the old mean equality for its width.
    g = (b + R * (1 + 2 * top_v + 1 / u) + 3 * tiny) / (2 * b - k / 3)
    old_a = k * g / 3 + R * (1 + 2 * top_v)
    old_joint = old_a + R / u
    top_a, far_a = k / (3 * ratio), k * s / (3 * r)
    far_joint = far_a + R * (1 + s * x)
    assert (2 * g - 1) * b - old_joint == 3 * tiny
    assert max(far_joint, top_a + R) < old_joint and max(far_a, top_a) < old_a
    old_margins = {
        "least top area (log M)": (2 * top_v - top_z) / m**2,
        "G.17 (log M)": min(F(15, 32), (15 * (1 + top_v - top_z) - 33 * x) / 32),
        "G.12 (log M)": (15 - 33 * x) / 32,
        "three conditioned primes (log M)": 2 * top_v - 3 * x,
        "field coefficient height": F(15, 4) - (1 + 2 * top_v) / k**3,
        "top raw height": F(1, 2) - top_v,
        "internal width below top": top_v - s * x,
        "terminal width above B": g - 1,
        "width excess slope": s - r,
        "area excess slope": 2 * s - 1,
        "near ratio decrease": r * (g + (1 + 2 * top_v) / (k * k * b)) - s,
        "old unit mask": b - R / u,
        "far rational variance": (2 * g - 1) * b - R * (1 + s * x),
        "old point floor": F(36, 25) * k - old_a - tiny,
        "old joint floor": F(25, 12) * k - old_joint - tiny,
        "G.38 old (local L)": (15 * (1 + 2 * top_v + g * b * k * k) - 33) / (32 * k**3),
        "G.32 old (local L)": 2 * top_v / k**3 + g * b / k,
    }
    print("Old field margins")
    for label, val in old_margins.items():
        assert val > 0
        report(label, val)
    # For the radical rows the returned number is a rigorous upper bound.
    prefix = b + 2 * tiny
    rows = {
        "auxiliary raw (30 tied)": max(raw_rows),
        "private screens (65536 tied)": private_max,
        "shape draws": b + tiny + total / 3,
        "old near raw": prefix + old_joint,
        "old far raw": prefix + far_joint,
        "old top raw": prefix + top_a + R,
        "old near recognition": prefix + old_a,
        "old far recognition (upper)": prefix
        + far_a
        + F(201, 100) * sqrt_bounds(2 * r * x / (3 * k))[1],
        "old top recognition (upper)": prefix
        + top_a
        + price * sqrt_bounds(2 * x / (3 * k))[1],
        "roughness sweep": b * u,
        "admitted original trees": b + tiny,
        "root and product upper": 35 * b / 17,
        "sparse kernel / assembly allowance / expanded signs": 2 * b,
        "base sieve / retained signs / sparse sort": b,
        "field and short-probe construction": F(0),
    }
    ordered = sorted(rows, key=rows.get, reverse=True)
    assert len(set(raw_rows)) == 1 and rows[ordered[0]] == goal
    assert ordered[:3] == [
        "auxiliary raw (30 tied)",
        "private screens (65536 tied)",
        "old near raw",
    ]
    print("Descending charges (two entries use upper square roots)")
    for label in ordered:
        report(label, rows[label])
    for label in ordered[1:3]:
        report("gap to " + label, goal - rows[label])
    report("r11 minus r12", F(40878769, 19065000) - goal)


def exclude_budget():
    """Box proof using exact maxima of b(c-b)^2 and b(c-b), and monotonicity of P."""
    c = F("2.01789")
    assert (c / 2) ** 2 < 8 * c / 9
    low_sqrt2, _ = sqrt_bounds(F(2))
    stack = [(F(1, 4), c - 1, 0)]
    reasons = Counter()
    covered = F(0)
    max_depth = 0
    while stack:
        l, h, depth = stack.pop()
        j = c - l
        peak = min(h, max(l, c / 3))
        A = 9 * peak * (c - peak) ** 2 / 2
        d = (c - h) / h
        U = F(1)
        if A / 2 - d > 1:
            linear = A - d - 1
            assert linear > 0 and linear**2 > 4 * d
            U = (linear + sqrt_bounds(linear**2 - 4 * d)[1]) / 2
        peak = min(h, max(l, c / 2))
        height = 2 * peak * (c - peak) - F(2, 3) * sqrt_bounds(2 * c * (1 + 1 / U))[0]
        reason = None
        if height <= 0:
            reason = "height"
        elif j**3 < F(4, 3):
            reason = "global private minimum"
        else:
            t_upper = sqrt_bounds(height)[1]
            # Use P with sqrt(2) rounded down. Its derivative is increasing.
            if 2 * low_sqrt2 / 3 < 4 / (9 * t_upper**3):
                private_lower = 2 / (9 * t_upper**2) + 2 * low_sqrt2 * t_upper / 3
                if private_lower > j:
                    reason = "private cost below its minimizer (decreasing branch)"
        if reason:
            reasons[reason] += 1
            max_depth = max(depth, max_depth)
            covered += h - l
        else:
            assert depth < 30
            mid = (l + h) / 2
            stack.extend([(l, mid, depth + 1), (mid, h, depth + 1)])
    assert covered == c - 1 - F(1, 4)
    print(
        "Excluded",
        c,
        "closed leaves",
        sum(reasons.values()),
        "max depth",
        max_depth,
        "covered length",
        covered,
        dict(reasons),
    )


def prime(n):
    return n >= 2 and all(n % a for a in range(2, isqrt(n) + 1))


def smooth(n, bound):
    assert n > 0
    for p in range(2, bound + 1):
        if prime(p):
            while n % p == 0:
                n //= p
    return n == 1


def mask_test():
    M, V, Q, bound = 112, 40, 97, 29
    den = [d for d in range(V // 2 + 1, 3 * V // 4 + 1) if prime(d)]
    total = repeats = max_mult = 0
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        lo, hi = -(-M * V // (16 * p)), M * V // (8 * p)
        mid = (lo + hi) // 2
        for a0, a1 in ((lo, hi), (lo, mid), (mid + 1, hi)):
            nums = [n for n in range(a0, a1 + 1) if smooth(n, bound)]
            for ds in (den, den[:1], den[1:]):
                pairs = [(v, d) for v in nums for d in ds if d != p]
                counts = Counter(v * d for v, d in pairs)
                assert sum(n * n for n in counts.values()) <= max(
                    counts, default=1
                ).bit_length() * len(pairs)
                max_mult = max(max_mult, max(counts.values(), default=0))
                for rho in range(M // 2 + 1, 3 * M // 4 + 1):
                    matches = {(v, d) for v, d in pairs if (p * v - rho * d) % Q == 0}
                    points = set()
                    for d in ds:
                        if d == p:
                            continue
                        for a in range(1, d):
                            w = rho * d - Q * a
                            if (
                                a0 * p <= w <= a1 * p
                                and w % p == 0
                                and smooth(w // p, bound)
                            ):
                                assert gcd(a, d) == 1 and (a * Q - rho * d) % p == 0
                                points.add((w // p, d))
                    assert points == matches
                    total += len(matches)
                    repeats += sum(v % p == 0 for v, d in matches)
    assert repeats and max_mult >= 2
    print(
        "Masked G.18 census, counting overlapping test windows separately:",
        total,
        "matches,",
        repeats,
        "with p dividing v, maximum product multiplicity",
        max_mult,
    )


def check_form(N, d, Q, r, a, den, A, B, C, D, m, norm, w):
    def form(x, y):
        h, z, v = A * x + B * y, Q * x - r * y, C * x + D * y
        return N * h**d + h ** (d - 2) * z**2 + z**d + 2 * m * z * v ** (d - 1)

    assert abs(-r * A - Q * B) == 1
    # Test the dehomogenized form in the original variable over F_2.
    coeff = 0

    def power(x, y, e):
        return [comb(e, i) * x**i * y ** (e - i) % 2 for i in range(e + 1)]

    for i, v in enumerate(power(A, B, d)):
        coeff ^= v << i
    for i, v in enumerate(power(A, B, d - 2)):
        for j, z in enumerate(power(Q, -r, 2)):
            coeff ^= (v * z) << (i + j)
    for i, v in enumerate(power(Q, -r, d)):
        coeff ^= v << i
    assert coeff.bit_length() == d + 1
    for q in range(2, 1 << (d // 2 + 1)):
        rem = coeff
        while rem.bit_length() >= q.bit_length():
            rem ^= q << (rem.bit_length() - q.bit_length())
        assert rem
    root = r * pow(Q, -1, N) % N
    atom = (a - den * root) % N
    assert form(r, Q) == N and form(root, 1) % N == 0 and form(a, den) == norm
    derivative = (form(root + N, 1) - form(root, 1)) // N
    assert (
        gcd(form(1, 0) * derivative * atom * Q * w * norm, N) == 1 and gcd(a, den) == 1
    )
    assert r * den - Q * a == w and -Q * atom % N == w % N
    return atom


def signed_test():
    # The two forms are frozen input examples. Check the maps by fresh arithmetic.
    N = 323
    atoms = []
    for example in (
        (5, 11, 8, 3, 47, -4, 3, 16, -1, 10267550743, 3**11, 7**3),
        (3, 5, 3, 10, 19, 2, -1, 2, -1, 1, 15, 7),
    ):
        atoms.append(check_form(N, *example))
    for h in (-5, -2, -1, 1, 2, 3, 5):
        # One first-tier substitution releases two children of exponent -h.
        rhs = pow(-11 * atoms[0], h, N) * pow(-5 * atoms[1], -2 * h, N)
        assert rhs % N == pow(7, h, N)
    print(
        "Signed repeated label: two field maps, seven nonzero signed exponents checked."
    )


if __name__ == "__main__":
    charge_certificate()
    exclude_budget()
    mask_test()
    signed_test()
