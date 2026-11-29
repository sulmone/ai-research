"""Round 15. Exact cost, margin and rounding checks from the mathematical parameters."""

from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import ceil, floor, isqrt

getcontext().prec = 45
C = F("1.996390458118006")
XI = F("1e-21")
B, K, T, V = map(
    F,
    (
        ".764880344994701403204607",
        "1.177128874171770157207357",
        ".563243457247951826910185",
        "2.610068975078495006529345",
    ),
)
M = 2**65
GRID = 10**26
TAU = 2 * F(".707106781186547524401")
S, R, Q0 = map(F, (".51", ".32", ".64"))
H_IDEAL, K_BRIDGE = F("1.50"), F("1.05")
N_BITS = 2**800 + 37
MB = N_BITS.bit_length()


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


@dataclass(frozen=True)
class Box:
    lo: F
    hi: F

    def __add__(self, other):
        other = box(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = box(other)
        values = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Box(min(values), max(values))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo * self.hi > 0
        return Box(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * box(other).reciprocal()

    def __rtruediv__(self, other):
        return self.reciprocal() * other


def box(x):
    return x if isinstance(x, Box) else Box(F(x), F(x))


def root(x):
    x = box(x)
    assert x.lo >= 0
    scale = 1 << 160

    def root_floor(t):
        return isqrt(floor(t * scale**2))

    return Box(F(root_floor(x.lo), scale), F(root_floor(x.hi) + 1, scale))


def old(b, k, h, g, v, tau, xi):
    """One expression per public cost, along with the positive transfer margins."""
    x = Q0 * h
    rr = 1 / (3 * k * b)
    near = k * g / 3 + (1 + 2 * h) * rr
    far = k * S / (3 * R)
    top = k / (3 * Q0)
    jn, jf, jt = near + rr / v, far + rr * (1 + S * x), top + rr
    prefix = b + 2 * xi
    rows = {
        "near raw": prefix + jn,
        "far raw": prefix + jf,
        "top raw": prefix + jt,
        "near recognition": prefix + near,
        "far recognition upper": prefix
        + far
        + F("2.01") * root(2 * R * x / (3 * k)).hi,
        "top recognition upper": prefix + top + tau * root(2 * x / (3 * k)).hi,
        "sweep": b * v,
        "prime table": b,
        "admissions": b + xi,
        "short probe setup": 0,
        "retained signs and labels": b,
        "assembly": 2 * b,
        "expanded sign allowance": 2 * b,
        "dependence": 2 * b,
        "products and roots": F(35, 17) * b,
    }
    k3 = k * k * k
    margins = {
        "near slope": R * (g + (1 + 2 * h) / (k * k * b)) - S,
        "width": g - 1,
        "rational mask": b - rr / v,
        "far variance": (2 * g - 1) * b - rr * (1 + S * x),
        "G.12": (15 - 33 * x) / 32,
        "G.57": F(15, 4) - (1 + 2 * h) / k3,
        "raw support": F(1, 2) - h,
        "root law": 2 * h - 3 * x,
        "internal width": h - S * x,
        "G.32": 2 * h / k3 + g * b / k,
        "G.38": (15 * (1 + 2 * h + g * b * k * k) - 33) / (32 * k3),
        "top point order": near - top,
        "far point order": near - far,
        "top joint order": jn - jt,
        "far joint order": jn - jf,
        "point floor": F(36, 25) * k - near - xi,
        "joint floor": F(25, 12) * k - jn - xi,
    }
    return rows, margins, jn


def contact(c):
    c = box(c)
    # Rationalize the smaller quadratic root for b.
    sc = root(c)
    b = (4 * sc / 3) / (c + root(c * c - 8 * sc / 3))
    j = c - b
    d = root(2 * (c + b))
    t = root(2 * b * j - 2 * d / 3)
    tau = root(2)
    p = 2 / (9 * t * t) + 2 * tau * t / 3
    slope = 2 * tau / 3 - 4 / (9 * t * t * t)
    qb, qc = 2 * (c - 2 * b) - 2 / (3 * d), 2 * b - 2 / (3 * d)
    hb, hc = -1 - slope * qb / (2 * t), 1 - slope * qc / (2 * t)
    db = (1 / (3 * sc) - b) / (c - 2 * b)
    assert hb.hi < -F(1, 10) and hc.lo > 1 and db.hi < 0 and slope.hi < 0
    return j - p, b, j, t, hb, hc, db


def contact_checks():
    tiny = F(1, 10**15)
    band = Box(C - tiny, C)
    for c, sign in [(band.lo, -1), (band.hi, 1)]:
        value = sign * contact(c)[0]
        assert value.lo > 0
        print(
            "contact endpoint",
            c,
            "sign",
            sign,
            "absolute value enclosure, numerators over 10^24",
            floor(value.lo * 10**24),
            ceil(value.hi * 10**24),
        )
    _, b, j, t, hb, hc, db = contact(band)
    x = root(2) * t
    assert F(".79") < x.lo <= x.hi < F(".80")
    print("contact derivatives", *[(float(q.lo), float(q.hi)) for q in (hb, hc, db)])
    v = band / b
    k = root(2 * (1 + 1 / v) / band)
    h, g = 3 * k * t * t / 4, (1 + j / b) / 2
    rows, gaps, _ = old(b, k, h, g, v, root(2), 0)
    assert min(box(x).lo for x in gaps.values()) > 0
    assert (
        max(box(x).hi for name, x in rows.items() if name not in ("near raw", "sweep"))
        < band.lo
    )
    assert (
        (j - root(2) * t).lo > 0
        and (15 * (1 - h) - 33 * Q0 * h).lo > 0
        and 2 * h.hi < 1
    )
    assert (j / b).lo > F("1.61")
    assert (9 * b * j / 2 - 1 / b).lo > 0
    w = F("1.60")
    f = w + (w - 1) * (j / b - w) / (1 + w)
    assert w < f.lo <= f.hi < F("1.61")
    wc = Box(F(1), F("1.61"))
    kt = 2 * (1 + 1 / wc) / (3 * b * j)
    gt = 3 * j / (2 * kt)
    rt = 1 / (3 * b * kt * wc)
    assert (
        min(
            (gt - 1).lo,
            F(15, 4) - kt.lo**-3,
            15 * (2 + 1 / wc.hi) - 33,
            (b - rt).lo,
            (F(36, 25) * kt - j + rt).lo,
            (F(25, 12) * kt - j).lo,
        )
        > 0
    )
    assert F("1.61") < v.lo < v.hi < F("2.90") and 1 < H_IDEAL < w
    for g, y, debit in [(F("2.90"), H_IDEAL, v + H_IDEAL), (F("1.55"), 1, H_IDEAL)]:
        rat = 1 / (3 * K_BRIDGE * b * w)
        pt = (K_BRIDGE * g / 3 + 1 / (3 * K_BRIDGE * b)) / y
        joint = pt + rat
        area = (2 * g - debit) * b - joint
        assert (
            min(
                (b - rat).lo,
                (j - joint).lo,
                area.lo - F(".006"),
                (15 * g * b * K_BRIDGE**2 - 18).lo,
                (F(36, 25) * K_BRIDGE - pt).lo,
                (F(25, 12) * K_BRIDGE - joint).lo,
                F(15, 4) - K_BRIDGE**-3,
                g - y,
            )
            > 0
        )
        print(
            "limiting bridge, width",
            g,
            "mean margin at u=1.60 >",
            floor(area.lo * 10**9) / 10**9,
        )


def degree(k):
    target = ceil(k**3 * N_BITS / MB)
    # Floor cube root by Newton iteration started above the root.
    a = 1 << ((target.bit_length() + 2) // 3)
    while True:
        u = (2 * a + target // (a * a)) // 3
        if u >= a:
            break
        a = u
    d = a + (a**3 < target)
    d += 1 - (d % 2)
    assert (d - 2) ** 3 * MB < k**3 * N_BITS <= d**3 * MB
    return d


D = degree(K)
EB = ceil(B * D * MB / K)


def auxiliary(k, width, rational_cut, algebraic_cut, debits, minima):
    rat = 1 / (3 * k * B * rational_cut)
    point = (k * width / 3 + 1 / (3 * k * B)) / algebraic_cut
    joint = rat + point
    area = (2 * width - sum(debits)) * B
    margins = {
        "variance": area - rat,
        "mean": area - joint - 2 * XI,
        "mask": B - rat,
        "G.32": width * B / k,
        "G.38": (15 * width * B / k - 18 / k**3) / 32,
        "G.57": F(15, 4) - k**-3,
        "point": F(36, 25) * k - point - XI,
        "joint": F(25, 12) * k - joint - XI,
        "width": width - 1,
    }
    for label, margin in margins.items():
        assert margin > 0, (label, margin)
        minima[label] = min(margin, minima.get(label, margin))
    d = degree(k)
    lo, hi = (N_BITS - 1) // d - 1, F(N_BITS, d)
    w = ceil(width * EB)
    debit = sum(ceil(x * EB) for x in debits)
    sigma = 4 * isqrt(d) * EB
    cap = hi + sigma + 32 * (MB + d)
    scale = d * MB / k
    assert cap < F(15, 4) * d * d * MB and 2 * (cap + d * w) < N_BITS - 1
    assert 2 * w + 3 * max(ceil(x * EB) for x in debits) + 64 * MB < sigma < lo
    assert w > EB + 6 and debit + 2 < lo and 2 * w > debit
    assert 2 * w - debit - ceil((joint + XI) * scale) > XI * scale
    assert (
        k * (cap + d * w) / (3 * d * ceil(algebraic_cut * EB))
        + rat * (1 + F(w + 1, lo))
        < joint + XI
    )
    endpoint = lo + d * (w - 1) - 20 * (debit + d + MB)
    period = hi + 3 * w + debit + 10
    assert endpoint > period + 2 * w and 15 * endpoint > 33 * period
    return joint


def old_rounding(z, h, g, jn):
    lo, hi = (N_BITS - 1) // D - 1, F(N_BITS, D)
    x, f = Q0 * h, 1 - F(1, 2 * M)
    # Use opposite enclosures across a sibling boundary. i^2 <= M^2.
    assert (f * z * lo / M**2) - z * (hi - lo) > 4
    margins = [
        f * z * lo - h * hi,
        f * z * lo - x * hi,
        z * lo / (2 * M),
        2 * h * lo - z * hi,
        (h * lo - x * hi),
        x * lo,
    ]
    assert min(margins) / M**2 > 8 and x * lo / M**2 > EB + 2
    assert (
        z * hi < lo - 5
        and min(15 * lo, 15 * (lo + h * lo - z * hi) - 33 * x * hi) > 100
    )
    split = isqrt(D) * EB

    def step(e):
        nxt = floor(R * e)
        w = ceil(g * EB + S * e)
        rational = (1 + F(w + 1, lo)) / (3 * K * B)
        cap = K * S / (3 * R) + (1 + S * x) / (3 * K * B)
        if e <= split:
            rational /= V
            cap = jn
        point = (
            K * (hi + 2 * ceil(h * hi) + D * w + 32 * (D + MB)) / (3 * D * (EB + nxt))
        )
        assert point + rational < cap + XI
        assert 2 * w - EB - e - ceil((cap + XI) * D * MB / K) > XI * D * MB / K
        assert w >= EB + nxt + 6 and w <= ceil(h * hi) and 0 <= nxt < e
        return nxt

    for e in (1, split - 1, split, split + 1):
        step(e)
    depths = []
    for idx in [1, 2, M // 8, M // 2, M - 1, M]:
        paths = []
        for log_m in (lo, hi):
            e = floor(x * log_m * idx**2 / M**2) - EB
            depth = 1
            while e > 0:
                e, depth = step(e), depth + 1
            paths.append(depth)
        assert paths[0] == paths[1]
        depths.append(paths[0])
    print("old depths", depths)
    assert depths == [247, 248, 322, 325, 326, 326]


def witness():
    j = C - B - 2 * XI
    w = F(1)
    mins = {}
    first_cross = None
    for i in range(1, 148):
        # Maximize in a=1/k by completing the square. Then round the area cap down.
        a = 3 * B * j / (2 * (1 + 1 / w))
        slope_term = 1 + 1 / w
        width = 3 * a * (j - a * slope_term / (3 * B))
        max_parent = 6 * j * a - 2 * slope_term * a * a / B - (j + 3 * XI) / B
        parent = F(floor(GRID * max_parent), GRID)
        assert w < parent <= max_parent < parent + F(1, GRID)
        assert ceil(w * EB) < ceil(parent * EB)
        assert auxiliary(1 / a, width, w, 1, [parent], mins) == j
        if parent > F("1.60") and first_cross is None:
            first_cross = i
        print("tier", i, "child", w, "parent", parent)
        w = parent
    print("lower minima", {name: f"{dec(value):.12E}" for name, value in mins.items()})
    assert w == F(160056108634853328865326203, GRID) and mins["mean"] >= XI
    assert first_cross == 147 and H_IDEAL < w < V
    rows = {"lower raw (147)": B + j + 2 * XI}
    for name, g, y, debits in [
        ("entry", F("2.90"), H_IDEAL, [V, H_IDEAL]),
        ("cleanup", F("1.55"), 1, [H_IDEAL]),
    ]:
        mins = {}
        assert g > max(debits)
        loss = auxiliary(K_BRIDGE, g, w, y, debits, mins)
        rows[name + " raw"] = B + 2 * XI + loss
        print(
            name,
            "margins",
            {label: f"{dec(value):.12E}" for label, value in mins.items()},
        )
    step = T / M
    mass = 3 * TAU * step
    volume = F(3, 2) * step**2 * ((M - 1) * M * (2 * M - 1) // 6)
    last = (1 - volume * mass) / (F(3, 2) * T**2)
    assert min(last, mass) > 0 and TAU**2 > 2
    rows["initial shape draws"] = B + XI + ((M - 1) * mass + last) / 3
    rows["private screens (2^65)"] = rows["initial shape draws"] + TAU * step
    assert rows["private screens (2^65)"] == B + XI + last / 3 + TAU * T
    z = 3 * K * T**2 / 2
    h = (F(1, 2) + F(1, 100 * M)) * z
    g = (B + 3 * XI + (1 + 2 * h + 1 / V) / (3 * K * B)) / (2 * B - K / 3)
    old_rows, gaps, near_loss = old(B, K, h, g, V, TAU, XI)
    rows.update(old_rows)
    gaps["G.17"] = min(F(15), 15 * (1 + h - z) - 33 * Q0 * h) / 32
    gaps["top area"] = (2 * h - z) / M**2
    gaps["near mean"] = (2 * g - 1) * B - near_loss - 2 * XI
    assert min(gaps.values()) > 0 and gaps["near mean"] == XI
    print("old margins", {label: f"{dec(value):.12E}" for label, value in gaps.items()})
    old_rounding(z, h, g, near_loss)
    exponent = 2**75
    assert z / M**2 > F(1, 2**133) and min(last, mass) / K > F(1, 2**67)
    assert z * max(last, mass) / K < 1
    assert exponent // 2 - 135 > (12 * M).bit_length() and exponent // 4 - 71 > 24 * M
    print("symbolic tuple certificates: z_1 > 2^-133, min A_i/k > 2^-67")
    for name, val in sorted(rows.items(), key=lambda row: -row[1]):
        print(
            "cost",
            name,
            val,
            f"{dec(val):.24f}",
            "gap",
            C - val,
            f"{dec(C - val):.12E}" if C != val else "0",
        )
    ranking = sorted(rows, key=rows.get, reverse=True)
    assert ranking[:5] == [
        "lower raw (147)",
        "private screens (2^65)",
        "near raw",
        "sweep",
        "initial shape draws",
    ]
    assert len(rows) == 20 and rows[ranking[0]] == C
    print("r14 minus fixed witness", F("1.998") - C)


if __name__ == "__main__":
    contact_checks()
    witness()
