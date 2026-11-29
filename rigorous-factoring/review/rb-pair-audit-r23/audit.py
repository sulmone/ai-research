"""Exact-arithmetic audit of the frozen r23 formulas. No submitted code is imported."""

from fractions import Fraction as F
from itertools import product
from math import floor, gcd, prod


def upper_root(value, degree, bits):
    """Smallest multiple of 2^-bits whose power bounds value from above."""
    scale = 1 << bits
    lo, hi = 0, scale
    while F(hi, scale) ** degree < value:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if F(mid, scale) ** degree < value:
            lo = mid
        else:
            hi = mid
    assert F(lo, scale) ** degree < value <= F(hi, scale) ** degree
    return F(hi, scale)


def show(label, value):
    print(f"{label:36} {float(value):.12f}  {value}")


cap, base, degree, last = map(F, ["1.94571", ".84432", "1.01386", ".73804"])
xi, tau = F("1e-8"), F("1.41421358")
grid, prefix, cutoff = 2**18, 249425, 2**20
delta = last / grid
height = (F(1, 2) + F(1, 100 * grid)) * 3 * degree * last**2 / 2


def fixed_costs():
    lower_mass = 3 * tau * delta
    # Sum the actual occupied grid, including the gap at its upper end.
    normalizer_used = (
        3 * delta**2 * lower_mass * sum(i * i for i in range(1, prefix + 1)) / 2
    )
    last_share = 1 - normalizer_used
    last_mass = 2 * last_share / (3 * last**2)
    assert 0 < last_share < 1
    residual_power = last_share / 2
    timer = upper_root(residual_power, 3, 30) * F("1.947")
    show("residual size exponent", residual_power)
    show("time slice", timer)
    draws = base + xi + (prefix * lower_mass + last_mass) / 3
    # The consecutive-row change is identically zero on the prefix.
    assert tau * delta - lower_mass / 3 == 0
    screens = draws + tau * delta
    assert screens == base + xi + (last_mass + lower_mass) / 3 + tau * prefix * delta
    rows = {
        "lower screens (all 249425)": screens,
        "shape draws": draws,
        "capped residual calls": base + xi + last_mass / 3 + timer,
        "full admissions": base + xi,
        "sparse labels and signs": base,
        "public solve / dense assembly": 2 * base,
        "expanded products and roots": base * (1 + F(18, 17)),
        "field and probe setup": F(0),
    }

    joint = cap - base - 2 * xi
    aux_degree = 4 / (3 * base * joint)
    rational = 1 / (3 * aux_degree * base)
    mesh = 10**10
    child = F(1)
    margins = []
    prices = []
    while True:
        width = 3 * ((joint - rational) * child - rational) / aux_degree
        if child == cutoff:
            parent, debit = cutoff, 2 * cutoff
        else:
            unrounded = min(width - xi, 2 * width - (joint + 3 * xi) / base)
            parent = min(cutoff, F(floor(mesh * unrounded), mesh))
            assert parent > child
            debit = parent
        algebraic = (aux_degree * width / 3 + rational) / child
        price = base + 2 * xi + rational + algebraic
        area = base * (2 * width - debit) - (algebraic + rational) - 2 * xi
        margins.append(area)
        prices.append(price)
        print(
            "box",
            len(prices),
            "child",
            child,
            "parent",
            parent,
            "debit",
            debit,
            "width",
            width,
            "raw",
            price,
            "area",
            area,
        )
        if child == cutoff:
            break
        child = parent
    assert len(prices) == 38 and set(prices) == {cap}
    assert min(margins) > xi
    show("least auxiliary area", min(margins))
    print("least area at box", margins.index(min(margins)) + 1)
    rows["37 ideal and one rational raw"] = max(prices)

    slope, decay, top_ratio = F(".51"), F(".32"), F(".70")
    x = top_ratio * height
    old_r = 1 / (3 * degree * base)
    g = (base + 3 * xi + old_r * (1 + 2 * height + F(1, cutoff))) / (
        2 * base - degree / 3
    )
    near = degree * g / 3 + old_r * (1 + 2 * height)
    far = degree * slope / (3 * decay)
    top = degree / (3 * top_ratio)
    for name, algebraic, rational_loss, encounter in (
        ("near", near, old_r / cutoff, 0),
        (
            "far",
            far,
            old_r * (1 + slope * x),
            F("2.01") * upper_root(2 * decay * x / (3 * degree), 2, 120),
        ),
        ("top", top, old_r, tau * upper_root(2 * x / (3 * degree), 2, 120)),
    ):
        rows["old " + name + " raw"] = base + 2 * xi + algebraic + rational_loss
        rows["old " + name + " recognition"] = base + 2 * xi + algebraic + encounter
    print("FIXED PROGRAM")
    for name, price in sorted(rows.items(), key=lambda kv: -kv[1]):
        show(name, price)
    assert all(price <= cap for price in rows.values())
    assert sorted(set(rows.values()), reverse=True)[:4] == [
        cap,
        screens,
        draws,
        rows["capped residual calls"],
    ]
    show("fixed headroom over second", cap - screens)


def new_bounds():
    r, e, eps, start = F(".92797"), F(".955265"), F(1, 200), F(".23")
    defect, small = F(".80"), F(".47")
    rational = 1 / (3 * degree * r)

    def algebraic(t):
        return (1 + 2 * height + degree**2 * t) / (3 * degree * base)

    def saving(t):
        return (F(1, 2) - eps) * (1 + 2 * height + degree**2 * t) - 1 - eps

    slope = 2 - degree / (3 * base)
    supply = max(2 * start, 2 * e - rational - algebraic(e))
    assert slope > 0 and 2 * start < supply < F(".462")
    assert F(".017") < saving(start) < saving(e)
    assert 3 > 2 * e and base * cutoff > 2 * e
    assert small - supply > F(".008") and small < defect < F(".81") < base
    print("FULL OLD-FIELD BOX")
    for key, value in (
        ("log_M sigma", 2 * height),
        ("first progression saving", saving(start)),
        ("rational loss", rational),
        ("last algebraic loss", algebraic(e)),
        ("exponent slope", slope),
        ("expected count exponent", supply),
        ("Markov saving", small - supply),
        ("collision square-root exponent", (defect - F(".81")) / 2),
    ):
        show(key, value)
    assert 32 * F(5, 8) ** 8 < 1
    public_degree = max(r, base, F(".82767") + F(".10030"))
    private = defect + max(base, cap - base)
    scan = 2 * e + F(1, 200000)
    conditional = {
        "scans and index merges": scan,
        "all selected products and roots": (1 + F(18, 17)) * public_degree,
        "private runs": private,
        "augmented sparse solve": 2 * public_degree,
        "sorting sampled indices": public_degree,
        "extra fields and probes": F(".10030"),
    }
    print("ASSUMING (38)")
    for key, value in sorted(conditional.items(), key=lambda kv: -kv[1]):
        show(key, value)
    assert max(conditional.values()) == scan
    show("headroom to claimed bound", F("1.91054") - scan)
    show("scan minus products", scan - conditional["all selected products and roots"])
    show("optional consistency solve", 2 * defect)
    assert 2 * defect < private


def factors(n):
    assert n > 0
    result = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            n //= d
            result.append(d)
        d += 1
    if n != 1:
        result.append(n)
    return result


def finite_scan():
    registry = {}
    vectors = []
    for y in range(2, 33):
        if factors(y) != [y]:
            continue
        for x in range(1, y):
            g, norm = 7 * x - 3 * y, x**3 + 2 * y**3
            if gcd(g * norm, 713) != 1:
                continue
            nf = factors(norm)
            if max(factors(abs(g)), default=1) > 17 or max(nf) > 23:
                continue
            assert 7 * (x - y * 3 * pow(7, -1, 713)) * pow(g, -1, 713) % 713 == 1
            vector = 0
            for p in nf:
                if 108 % p:
                    root = x * pow(y, -1, p) % p
                    assert (root**3 + 2) % p == 0
                    col = registry.setdefault((p, root), len(registry))
                    vector ^= 1 << col
            vectors.append(vector)
            print(
                "cubic record",
                (x, y),
                "G",
                g,
                "F",
                norm,
                "odd labels",
                sorted(label for label, i in registry.items() if vector >> i & 1),
            )
    sums = {0}
    for v in vectors:
        sums.update([s ^ v for s in sums])
    assert len(sums) == 2 ** len(vectors) == 8
    print("cubic projected rank", len(vectors))


def validate_prefixes():
    tested = 0
    for total in [*range(1, 129), 255, 256, 257, 511, 512, 513]:
        endpoints = sorted({total} | {1 << j for j in range(total.bit_length())})
        # The mass decreases in index. Prove the minimum for each old prefix.
        mass = F(0)
        normalizer = F(0)
        for j in range(total, 0, -1):
            if j in endpoints:
                mass += F(1, j * len(endpoints))
            assert 2 * len(endpoints) * j * mass >= 1
            normalizer += mass
            tested += 1
        assert normalizer == 1
    print("all prefixes tested", tested)


def finite_parity():
    # Start with all forms on the full 4-bit registry, including a shared coordinate.
    # Project to the three low coordinates. A second field lives wholly in bit 3.
    spaces = [{0, v} for v in range(16)]
    tests = 0
    for old, t0, pattern in product(range(8), spaces, range(1, 16)):
        public = (old ^ 8, 8)
        weights = [1 + 40 * (v == pattern) + 8 * (v == 0) for v in range(16)]
        mass = sum(weights)
        for form in range(16):
            if any((form & v).bit_count() % 2 for v in t0):
                continue
            private_odd = sum(
                w for v, w in enumerate(weights) if (form & v).bit_count() % 2
            )
            public_odd = sum((v & form).bit_count() % 2 for v in public)
            if 8 * private_odd > (4 * public_odd + 1) * mass:
                break
        else:
            # Here (38) holds with K=1 and eta=1/4.
            projected_t = {v & 7 for v in t0}
            space = projected_t | {v ^ old for v in projected_t}
            captured = [v & 7 for v in range(16) if v & 7 in space and weights[v]]
            assert (
                4 * sum(w for v, w in enumerate(weights) if v & 7 in space) >= 3 * mass
            )
            union = 0
            for v in captured:
                union |= v
            max_weight = max((v & 7).bit_count() for v in range(16) if weights[v])
            assert union.bit_count() <= (len(space).bit_length() - 1) * max_weight
            # Select the highest set bit, always selecting when the projection is nonzero.
            counts = [
                sum(w for v, w in enumerate(weights) if (v & 7).bit_length() == bit)
                for bit in range(1, 4)
            ]
            excess = max(0, 4 * sum(counts) - mass)
            assert excess**2 <= 16 * union.bit_count() * sum(c * c for c in counts)
            tests += 1
    assert tests > 0
    print("nonuniform full-registry coverage tests", tests)


def finite_rank():
    # Each of the 4^8 words gives a concrete matrix. Its rank counts distinct
    # nonzero coordinate vectors. Count all right sides by this rank.
    weights = [1, 5, 1, 1]
    count = 0
    for word in product(range(4), repeat=8):
        rank = len(set(word) - {0})
        count += (1 << rank) * prod(weights[j] for j in word)
    probability = F(count, (2 * sum(weights)) ** 8)
    assert probability == F(91433331, 4294967296)
    show("eight-row RHS consistency", probability)


if __name__ == "__main__":
    fixed_costs()
    new_bounds()
    finite_scan()
    validate_prefixes()
    finite_parity()
    finite_rank()
