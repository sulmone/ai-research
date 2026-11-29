"""Independent r09 cost and geometry certificate. Only the input table is transcribed."""

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import ceil, isqrt

s, r, ratio = Q(51, 100), Q(13, 50), Q(3, 5)
configs = [
    (512, "2.155", "1.3625", ".555", ".7071", ".7072", "1e-6"),
    (
        2**44,
        "2.1546302153",
        "1.36252231180569",
        ".554974245334589",
        ".707106781186548",
        ".707106781186548",
        "1e-16",
    ),
]


def sci(x):
    with localcontext() as ctx:
        ctx.prec = 18
        return str(Decimal(x.numerator) / Decimal(x.denominator))


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, other):
        b = box(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        b = box(other)
        ends = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = box(other)
        assert b.lo * b.hi > 0
        return self * Box(1 / b.hi, 1 / b.lo)

    def __rtruediv__(self, other):
        return box(other) / self


def box(x):
    return x if isinstance(x, Box) else Box(Q(x), Q(x))


def sqrtbox(x):
    b = box(x)
    scale = 2**144

    def lower(t):
        return Q(isqrt(t.numerator * scale**2 // t.denominator), scale)

    lo, hi = lower(b.lo), lower(b.hi)
    if hi**2 < b.hi:
        hi += Q(1, scale)
    assert lo**2 <= b.lo <= b.hi <= hi**2
    return Box(lo, hi)


def public(k, b, g, H, tau, xi):
    x = ratio * H
    rational = 1 / (3 * k * b)
    near = k * g / 3 + (1 + 2 * H) * rational
    far = k * s / (3 * r)
    top = k / (3 * ratio)
    joint = near + rational
    far_joint = far + rational * (1 + s * x)
    top_joint = top + rational
    quota = b + 2 * xi
    rows = {
        "near raw": quota + joint,
        "far raw": quota + far_joint,
        "top raw": quota + top_joint,
        "near test": quota + near,
        "far test": quota + far + Q(201, 100) * sqrtbox(2 * r * x / (3 * k)),
        "top test": quota + top + tau * sqrtbox(2 * x / (3 * k)),
        "trial division / field setup": b,
        "admissions": b + xi,
        "short probe setup": box(0),
        "atom signs / sparse registration": b,
        "expanded sign scan allowance": 2 * b,
        "matrix assembly allowance": 2 * b,
        "sparse dependence": 2 * b,
        "expanded products / integral root": Q(35, 17) * b,
    }
    guards = {
        "G.12 over 1/4": (15 - 33 * x) / 32 - Q(1, 4),
        "G.17 over 1/10": (15 * (1 - H) - 33 * x) / 32 - Q(1, 10),
        "width below global": H - s * x,
        "finite root law": 2 * H - 3 * x,
        "raw value": Q(1, 2) - H,
        "coefficient height": Q(15, 4) - (1 + 2 * H) / (k * k * k),
        "G.38 base": (15 * (1 + 2 * H + g * b * k * k) - 33) / (32 * k * k * k),
        "G.32 base": 2 * H / (k * k * k) + g * b / k,
        "internal q/M": 1 - x,
        "internal width": g - 1,
        "G.15 variance": (2 * g - 1) * b - rational * (1 + s * x),
        "point floor": Q(36, 25) * k - near - xi,
        "joint floor": Q(25, 12) * k - joint - xi,
        "near minus far point": near - far,
        "near minus top point": near - top,
        "near minus far joint": joint - far_joint,
        "near minus top joint": joint - top_joint,
        "terminal denominator": 2 * b - k / 3,
    }
    for name, margin in guards.items():
        assert box(margin).lo > 0, (name, margin)
    return rows, guards, joint


def fixed(m, *values):
    c, k, T, ell, trial, xi = map(Q, values)
    tau = ell + trial
    assert 2 * ell * trial > 1
    step = T / m
    # 1 = sum (u_i-u_{i-1}) tail_i, u_i=3w_i^2/2.
    # If the screen increment is I, tail_i=3(I-tau*w_i).
    # The first moment uses sum i*(2i-1), independent of the last mass.
    sum_first = m * (m + 1) // 2
    sum_squares = m * (m + 1) * (2 * m + 1) // 6
    sum_weighted = Q(3, 2) * step**3 * (2 * sum_squares - sum_first)
    I = (Q(1, 3) + tau * sum_weighted) / (Q(3, 2) * T * T)
    mass, last = 3 * tau * step, 3 * (I - tau * T)
    assert min(mass, last) > 0
    assert Q(3, 2) * step**2 * (mass * (sum_squares - m * m) + last * m * m) == 1
    b = c - xi - I
    z1 = Q(3, 2) * k * step**2
    zmax = z1 * m * m
    width = Q(1, 2) + Q(1, 100 * m)
    H = width * zmax
    g = (b + (2 + 2 * H) / (3 * k * b) + 3 * xi) / (2 * b - k / 3)
    rows, guards, joint = public(*map(box, (k, b, g, H, tau, xi)))
    assert ((2 * g - 1) * b - joint.lo - xi) == 2 * xi
    f = 1 - Q(1, 2 * m)
    gaps = [
        f * z1,
        (1 - f) * z1,
        (f - width) * z1,
        (2 * width - 1) * z1,
        (1 - ratio) * width * z1,
        1 - zmax,
    ]
    assert min(gaps) > 0 and 2 * s > 1 and s > r
    # f*i^2-(i-1)^2 is increasing for i=1,...,m.
    assert 2 - 2 * (1 - f) * m > 0
    tail1 = last + (m - 1) * mass
    rows["shape draws"] = box(b + xi + tail1 / 3)
    rows["private screens (all)"] = box(b + xi + last / 3 + tau * T)
    assert rows["private screens (all)"].lo == c and mass / 3 == tau * step
    assert rows["shape draws"].lo == c - tau * step
    print(f"\n{m} bands; b={sci(b)}, g={sci(g)}, H={sci(H)}")
    for name, v in sorted(rows.items(), key=lambda it: it[1].hi, reverse=True):
        print(f"{name:34s} {sci(v.hi):24s} {v.hi}  gap {sci(c - v.hi)}")
        if name != "private screens (all)":
            assert v.hi < c
    for name, margin in guards.items():
        print("guard", name, sci(margin.lo))
    print(
        "top area minimum",
        sci((2 * width - 1) * z1),
        "elliptic trial surplus",
        sci(trial - 1 / (2 * ell)),
        "mean after rate and slack",
        xi,
    )
    assert 0 < c - rows["near raw"].hi and c - rows["near raw"].hi > Q(1, 10**13)
    if m == 512:
        for i in range(1, m + 1):
            assert b + xi + (last + (m - i) * mass) / 3 + tau * i * step == c
            assert max((i - 1) ** 2, width * i * i) < f * i * i
        check_tuples(k, m, z1, mass / k, last / k)
    else:
        assert z1 > Q(1, 2**91) and min(mass, last) / k > Q(1, 2**46)
    trace(m, k, b, g, H)


def check_tuples(k, m, z1, first_alpha, last_alpha):
    n = 2**49152 + 37
    # Integer Newton iteration on floor(k^3*n/bit(n)), followed by the exact guard.
    threshold = k**3 * n / n.bit_length()
    target = int(threshold)
    root = 1 << ((target.bit_length() + 2) // 3)
    while True:
        nxt = (2 * root + target // (root * root)) // 3
        if nxt >= root:
            break
        root = nxt
    d = root if root % 2 else root + 1
    if d**3 < threshold:
        d += 2
    assert (d - 2) ** 3 < threshold <= d**3
    for i in range(1, m + 1):
        z = z1 * i * i
        E = int(z * n / d)
        alpha = last_alpha if i == m else first_alpha
        allocated = int(z * alpha * ((n - 1) // 2 - 2))
        t = (allocated + E - 1) // E
        bits = t.bit_length()
        slots = t + (t + bits - 1) // bits
        S = slots * E - allocated
        span = 2 * (S + slots) // slots
        assert S <= slots * span // 2 <= S + slots
        assert E <= 2 * bits * (span + 1) and 2 * m * (span + 1) <= E
    print("independently checked central tuples", m, "at input bit length 2^49152+37")


def trace(m, k, b, g, H):
    bits = 800 if m == 512 else 1301
    n = 2**bits + 37
    # Binary search in odd degree index d=2j+1.
    lo, hi = 0, 1 << ((bits + 5) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if (2 * mid + 1) ** 3 * n.bit_length() >= k**3 * n:
            hi = mid
        else:
            lo = mid
    d = 2 * hi + 1
    eB = ceil(b * d * n.bit_length() / k)
    ml = (n - 1) // d
    counts = []
    for i in (1, 2, m // 8, m // 2, m - 1, m):
        e = int(ratio * H * i * i * n / (m * m * d))
        assert e > eB and ceil(H * ml * i * i / (m * m)) >= e + 6
        steps = 0
        while e > eB:
            E = e - eB
            v = ceil(g * eB + s * E)
            child = eB + int(r * E)
            assert child + 6 <= v and 2 * v - e >= (2 * g - 1) * eB + (2 * s - 1) * E
            assert child < e
            steps += 1
            e = child
        counts.append(steps)
    print("independent rounded path depths:", counts, "sum", sum(counts))


def floor_check():
    lower, upper = Q("2.154630215299"), Q("2.154630215300")
    a = sqrtbox(2)
    Tbox = Box(Q(".55497"), Q(".55498"))

    def P(T):
        return 2 / (9 * T * T) + 2 * a * T / 3

    def derivative(c, T):
        return 2 * (c - 2 * P(T)) * (-4 / (9 * T * T * T) + 2 * a / 3) - 2 * T

    def M(c, T):
        u = P(T)
        return 2 * u * (c - u) - T * T

    assert (upper / 2) ** 3 < Q(4, 3)
    budgets = Box(lower, upper)
    assert (
        derivative(budgets, box(Tbox.lo)).lo > 0
        and derivative(budgets, box(Tbox.hi)).hi < 0
    )
    assert (2 * P(Tbox) - 2 / (3 * sqrtbox(budgets))).lo > 0
    # Locate the maximum separately with certified derivative signs.
    brackets = []
    for c in (lower, upper):
        left, right = Tbox.lo, Tbox.hi
        for _ in range(68):
            mid = (left + right) / 2
            test = derivative(c, box(mid))
            if test.lo > 0:
                left = mid
            else:
                assert test.hi < 0
                right = mid
        brackets.append((left, right))
        res = M(c, Box(left, right)) - 4 * sqrtbox(c) / 3
        print(
            "floor",
            c,
            "maximizer",
            sci(left),
            sci(right),
            "M - 4 sqrt(c)/3",
            sci(res.lo),
            sci(res.hi),
        )
        assert res.hi < 0 if c == lower else res.lo > 0
    # P' < 0 throughout, so raising c decreases M' and moves its zero left.
    assert (-4 / (9 * Tbox * Tbox * Tbox) + 2 * a / 3).hi < 0
    Tbox = Box(min(left for left, _ in brackets), max(right for _, right in brackets))
    k = 2 / sqrtbox(budgets)
    H = 3 * k * Tbox * Tbox / 4
    u = P(Tbox)
    b = budgets - u
    g = 3 * (u - (2 + 2 * H) / (3 * k * b)) / k
    assert (u - a * Tbox).lo > 0
    rows, _, _ = public(k, b, g, H, a, box(0))
    print(
        "box ceiling for public charges other than near raw:",
        sci(max(v.hi for name, v in rows.items() if name != "near raw")),
    )
    assert (
        max(v.hi for name, v in rows.items() if name != "near raw")
        < Q("2.112327")
        < lower
    )


if __name__ == "__main__":
    for config in configs:
        fixed(*config)
    floor_check()
