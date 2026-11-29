"""Independent r08 certificate. All comparisons use integers or fractions."""

from collections import Counter
from fractions import Fraction as Q
from math import ceil, floor, gcd, isqrt


m, k, T = 128, Q(34, 25), Q(103, 200)
xi, target = Q(1, 100000), Q(2169, 1000)
scalar, trials = Q(3, 4), Q(17, 25)
tau = scalar + trials
assert trials - 1 / (2 * scalar) == Q(1, 75)
w = [i * T / m for i in range(m + 1)]
u = [3 * v**2 / 2 for v in w]
# If every private price equals target, the tail mass at i is
# 3*(target-b-xi-tau*w[i]). Sum the normalization by parts to solve for b.
weighted = sum((u[i] - u[i - 1]) * w[i] for i in range(1, m + 1))
b = target - xi - (Q(1, 3) + tau * weighted) / u[m]
tail = [3 * (target - b - xi - tau * wi) for wi in w] + [Q(0)]
mass = [tail[i] - tail[i + 1] for i in range(m + 1)]
assert min(mass[1:]) > 0 and sum(ai * ui for ai, ui in zip(mass, u)) == 1
assert all(ai == 3 * tau * T / m for ai in mass[1:-1])
z = [k * ui for ui in u]
v = [(Q(1, 2) + Q(1, 100 * m)) * zi for zi in z]
f, ratio, r, s = 1 - Q(1, 2 * m), Q(3, 5), Q(6, 25), Q(51, 100)
x = [ratio * vi for vi in v]
H, R = v[-1], 1 / (3 * k * b)
# Solve the mean surplus equation before subtracting the public quota.
g = (b + (2 + 2 * H) * R + 3 * xi) / (2 * b - k / 3)
algebraic = [k * g / 3 + (1 + 2 * H) * R, k * s / (3 * r), k / (3 * ratio)]
rational = [R, (1 + s * x[-1]) * R, R]
joint = [a + d for a, d in zip(algebraic, rational)]


def upper_sqrt(q):
    unit = 1 << 100
    lower = isqrt(q.numerator * unit**2 // q.denominator)
    assert Q(lower, unit)**2 <= q < Q(lower + 1, unit)**2
    return Q(lower + 1, unit) if q else Q(0)


def show(label, value):
    print(f"{label}: {value} ({float(value):.12f})")


print("PRIVATE GRID: band, normalized mass, arrival, screen, own area gap")
gaps = []
for i in range(1, m + 1):
    lower = f * z[i]
    gaps.extend([lower - max(z[i-1], v[i], x[i]), z[i] - lower, 1 - z[i],
                 2*v[i] - z[i], 2*v[i] - x[i], v[i] - x[i]])
    arrival = b + xi + sum(mass[i:]) / 3
    screen = arrival + tau * w[i]
    assert screen == target
    print(i, mass[i], arrival, screen, 2*v[i]-z[i], sep="\t")

print("WITNESS AND MARGINS")
for name, value in (("b", b), ("g", g), ("H", H), ("A[128]", mass[-1])):
    show(name, value)
guards = {
    "minimum band gap": min(gaps),
    "largest internal width clearance": H - s*x[-1],
    "three-root conditioning": 2*H-3*x[-1],
    "field coefficient": Q(15, 4) - (1 + 2*H) / k**3,
    "raw value": Q(1, 2)-H,
    "G.12 saving": (15-33*x[-1])/32,
    "G.17 saving": (15*(1-H)-33*x[-1])/32,
    "G.38 base": (15*(1+2*H+g*b*k*k)-33)/(32*k**3),
    "G.38 excess": 15*s/32,
    "G.32 base": 2*H/k**3+g*b/k,
    "G.32 excess": s,
    "width above child, base and excess minimum": min(g-1,s-r),
    "area excess": 2*s-1,
    "internal variance surplus": (2*g-1)*b-max(rational),
    "near point exceeds others": algebraic[0]-max(algebraic[1:]),
    "near joint exceeds others": joint[0]-max(joint[1:]),
    "G.3 point floor surplus": 36*k/25-max(algebraic)-xi,
    "G.3 joint floor surplus": 25*k/12-max(joint)-xi,
    "mean post-quota surplus": (2*g-1)*b-joint[0]-xi,
}
assert min(guards.values()) > 0
assert guards["mean post-quota surplus"] == 2*xi
assert guards["G.12 saving"] > Q(1,4) and guards["G.17 saving"] > Q(1,10)
for name, value in guards.items():
    show(name, value)

rows = {
    "shape draw": b+xi+sum(mass[1:])/3, "admission": b+xi,
    "trial division/setup": b, "probe construction": Q(0), "retained signs": b,
    "sparse sort": b, "expanded sign upper": 2*b, "dense assembly": 2*b,
    "dependence": 5*b/2, "products and verified root (ledger upper)": 259*b/100,
}
for regime, a, j, child in zip(("near", "far", "top"), algebraic, joint, (0,r*x[-1],x[-1])):
    rows[regime+" raw"] = b + 2*xi + j
    rows[regime+" recognition"] = b + 2*xi + a + Q(201,100)*upper_sqrt(2*child/(3*k))
assert max(rows.values()) < target and 3**100 < 2**159
print("OTHER ROWS, descending; radicals enclosed upward with denominator 2^100")
for name in sorted(rows, key=rows.get, reverse=True):
    show(name, rows[name])
show("gap to runner-up", target-max(rows.values()))
show("gain over r07", Q("2.248355020065373")-target)
assert 3**200 < 2**317
show("sharper product/root upper using 3^200 < 2^317", Q(517,200)*b)


def odd_degree(n):
    """Least admissible odd degree, with an integer Newton cube root."""
    threshold = ceil(k**3 * n / n.bit_length())
    root = 1 << ((threshold.bit_length()+2)//3)
    while True:
        step = (2*root + threshold//root**2)//3
        if step >= root:
            break
        root = step
    d = root + (root**3 < threshold)
    d += (d % 2 == 0)
    assert (d-2)**3 < threshold <= d**3
    return d


def finite_geometry():
    n = 2**640 + 37
    d = odd_degree(n)
    base = ceil(b*d*n.bit_length()/k)
    paths = []
    last = 0
    for zi, vi, child in zip(z[1:], v[1:], x[1:]):
        high = floor(zi*n/d)
        bot = ceil(f*high)
        width_low, width_high = ceil(vi*((n-1)//d)), ceil(vi*n/d)
        parent = floor(child*n/d)
        assert max(last,width_high,parent) < bot < high < 2*width_low
        assert base < parent < width_low-5
        last = high
        depth = 0
        while parent > base:
            excess = parent-base
            width = ceil(g*base+s*excess)
            child = base+floor(r*excess)
            assert child < parent and width >= child+6
            assert 2*width-parent > (joint[0]+2*xi)*d*n.bit_length()/k
            parent = child
            depth += 1
        assert parent == base
        paths.append(depth)
    sampled = [paths[i-1] for i in (1,2,16,64,127,128)]
    print("Internal updates, all 128 paths", sum(paths), "six named paths", sampled, sum(sampled))
    n = 2**12288 + 37
    d = odd_degree(n)
    available = (n-1)//2-2
    for zi, ai in zip(z[1:],mass[1:]):
        e = floor(zi*n/d)
        allocation = floor(available*zi*ai/k)
        nominal = ceil(Q(allocation, e))
        bits = nominal.bit_length()
        count = nominal + ceil(Q(nominal,bits))
        excess = count*e-allocation
        span = 2*(excess+count)//count
        assert span+1 <= e-ceil(f*e)
        assert excess <= count*span//2 <= excess+count and 2*bits*(span+1) >= e
    print("Private tuple spans and centers passed:", m)


def weighted_forms(discriminant):
    """Count reduced positive forms, including imprimitive ones, with SL2 weights."""
    total = Q(0)
    imprimitive = False
    for a in range(1, isqrt((-discriminant)//3) + 1):
        for middle in range(-a, a+1):
            c, rem = divmod(middle**2-discriminant, 4*a)
            if rem or c < a or (middle < 0 and (c == a or middle == -a)):
                continue
            units = 2
            if a == c and middle == 0:
                units = 4
            if a == c == middle:
                units = 6
            total += Q(1, units)
            imprimitive |= gcd(gcd(a, middle),c) > 1
    return total, imprimitive


def finite_order_fibres():
    # Count curve orders by character sums independently of the submitted group-law replay.
    traces = imprimitive = eligible = 0
    for p in (5,7,11,13,17,19,23,29,31,43,67,107,127):
        models = Counter()
        squares = Counter(y*y % p for y in range(p))
        for a in range(p):
            rhs = [(x**3+a*x) % p for x in range(p)]
            for b_curve in range(p):
                if (4*a**3+27*b_curve**2) % p == 0:
                    continue
                h = 1+sum(squares[(v0+b_curve) % p] for v0 in rhs)
                models[h] += 1
        assert sum(models.values()) == p*(p-1)
        for t in range(-isqrt(4*p),isqrt(4*p)+1):
            if t % p == 0:
                continue
            h = p+1-t
            weight, multiple_orders = weighted_forms(t*t-4*p)
            assert models[h] == (p-1)*weight
            imprimitive += multiple_orders
            traces += 1
            if h > p+2 and 4*(h-p)**2 < p and h % 4 == 2:
                eligible += 1
    print("Deuring trace counts:", traces, "with imprimitive forms:", imprimitive,
          "in specified window and parity:", eligible)


finite_geometry()
finite_order_fibres()
