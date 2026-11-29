"""Independent r43 certificate. All comparisons use integers or fractions."""

from collections import Counter
from fractions import Fraction as Q
from math import floor, gcd, isqrt

C, b, k, T, q, xi = map(Q, ("1.94315", ".85058", "1.00508", ".73778", ".71437", "1e-8"))
m, vmax = 1 << 18, 1 << 20
A, B0, D0 = 198236, 205102, 259158
s1 = Q(".435337")
shares = (s1, 1-s1)
step = T/m
elliptic = Q(".707107")
e = 2*elliptic*step
z = 3*k*T*T/2
H = z*(Q(1, 2) + Q(1, 100*m))
x = q*H
ceil_grid = 1 << 30
timer = Q("1.94326")
previous = Q(7773, 4000)
assert timer-previous == Q(1, 100000)
assert previous-C == Q(1, 10000)
assert 2*elliptic**2 > 1


def show(label, value):
    print(f"{label:32} {float(value):.15g}  {value}")


def square_sum(end):
    return end*(end+1)*(2*end+1)//6


def upper_cube_root(value):
    scaled = value*ceil_grid**3
    left, right = 0, ceil_grid
    while right-left > 1:
        pivot = (left+right)//2
        if pivot**3 < scaled:
            left = pivot
        else:
            right = pivot
    assert left**3 < scaled < right**3
    return Q(right, ceil_grid)


def upper_sqrt(value):
    grid = 1 << 120
    upper = (isqrt(floor(value*grid**2))+1)
    assert (upper-1)**2 <= value*grid**2 < upper**2
    return Q(upper, grid)


ranges = (range(1, A+1), range(B0+1, D0+1))
rebates = []
slices = []
for j, (share, support) in enumerate(zip(shares, ranges), 1):
    squares = square_sum(support.stop-1)-square_sum(support.start-1)
    assert squares == sum(i*i for i in support)
    lower = Q(9, 2)*e*step**2*squares
    mu = share-lower
    tail = mu*k/(3*z)
    assert lower+Q(9, 2)*T**2*tail == share
    assert 0 < mu < share and 3*min(tail, e)/k > Q(1, 2**18)
    u = upper_cube_root(mu)
    rebates.append(tail)
    slices.append(timer*u)
    for name, val in (("lower allocation", lower), ("mu", mu), ("r", tail), ("u", u)):
        show(f"side {j} {name}", val)

P = sum(rebates) + sum(map(len, ranges))*e
show("private P", P)
character_gap = 3*P/k-1/z
assert character_gap > 2
show("character gap", character_gap)
assert z/m**2 > Q(1, 2**40)
assert Q(2+4+3, 24*m) < Q(1, 2*m)
# Coarse bounds for the compressed example do not construct its input.
h = 1 << 30
assert h % 4 == 0 and h//4-19 > 24*m
assert 3*(h//4)+((h+1).bit_length()) < h
assert (3*(h//2-1) > h+1) and 1 < k**3 < 2

charges = {"draws": b+xi+P, "H.3 guard": Q("2.01")*T}
# Express each lower row in integer multiples of e before evaluating it.
remaining = sum(map(len, ranges))
tails = sum(rebates)
for j, (support, tail, slice_cost) in enumerate(zip(ranges, rebates, slices), 1):
    reached = set()
    for index in support:
        reached.add(remaining+index)
        remaining -= 1
    assert len(reached) == 1
    charges[f"side {j} lower x{len(support)}"] = b+xi+tails+reached.pop()*e
    charges[f"side {j} residual"] = b+xi+tails+remaining*e+slice_cost
    tails -= tail
assert remaining == tails == 0
charges.update({"admissions": b+xi, "short probes and setup": Q(0),
                "table, retained signs, sort": b, "assembly, expanded signs, solve": 2*b,
                "products and verified roots": b*(1+Q(18, 17))})

R = 1/(3*k*b)
shrink, slope = Q(".32"), Q(".51")
g = (b+3*xi+R*(1+2*H+Q(1, vmax)))/(2*b-k/3)
near = k*g/3+R*(1+2*H)
far = k*slope/(3*shrink)
top = k/(3*q)
prices = (
    ("near", near, R/vmax, Q(0)),
    ("far", far, R*(1+slope*x), Q("2.01")*upper_sqrt(2*shrink*x/(3*k))),
    ("top", top, R, 2*elliptic*upper_sqrt(2*x/(3*k))),
)
for name, point, rational, recognition in prices:
    charges[f"old {name} raw"] = b+2*xi+point+rational
    charges[f"old {name} recognition"] = b+2*xi+point+recognition

joint = max(pt+rat for _, pt, rat, _ in prices)
old_margins = {
    "near mean": (2*g-1)*b-joint-2*xi,
    "variance": (2*g-1)*b-max(rat for _, _, rat, _ in prices),
    "unit mask": b-R/vmax,
    "width at base": g-1,
    "denominator growth": slope-shrink,
    "area growth": 2*slope-1,
    "near point monotonicity": shrink*(g+(1+2*H)/(k*k*b))-slope,
    "G.17": (255*(1-H)-513*x)/512,
    "G.12": (15-33*x)/32,
    "G.32": 2*H/k**3+g*b/k,
    "G.38": (15*(1+2*H+g*b*k*k)-33)/(32*k**3),
    "height": Q(15, 4)-(1+2*H)/k**3,
    "raw size": Q(1, 2)-H,
    "root modulus": 2*H-(2+shrink)*x,
    "point floor": 36*k/25-max(near, far, top)-xi,
    "joint floor": 25*k/12-joint-xi,
    "first own area": (2*H-z)/m**2,
    "first incoming area": (2*H-x)/m**2,
}
assert z < 1 and x < H < z*(1-Q(1, 2*m))
assert H > slope*x
for index in range(1, m+1):
    assert (2*m-1)*index**2 > 2*m*(index-1)**2
assert old_margins["near mean"] == xi and old_margins["G.17"] > Q(3, 10**6)
for label, margin in old_margins.items():
    assert margin > 0
    show(f"old {label}", margin)

J = C-b-2*xi
ka = 4/(3*b*J)
Ra = 1/(3*ka*b)
den = 10**12
minimum = {}
child = Q(1)
ideal_levels = 0
while True:
    width = (3/ka)*((J-Ra)*child-Ra)
    entry = child == vmax
    if entry:
        parent = child
    else:
        bound = min(width-xi, 2*width-(J+3*xi)/b)
        parent = min(Q(vmax), Q(floor(bound*den), den))
        assert child < parent
        ideal_levels += 1
    debit = (parent+child) if entry else parent
    point = (ka*width/3+Ra)/child
    raw = b+2*xi+Ra+point
    assert Ra == J/4 and point == 3*J/4 and raw == C
    margin = (2*width-debit)*b-J-2*xi
    guards = {
        "area": margin, "variance": (2*width-debit)*b-Ra,
        "parent separation": width-parent, "width ratio": 2*child-width,
        "parent ratio": 2*child-parent, "unit": b-Ra, "radius": 8*b*child-2*point,
        "height": Q(15, 4)-1/ka**3,
        "G.32": b*width/ka, "G.38": (15*(1+b*width*ka**2)-33)/(32*ka**3),
        "point floor": 36*ka/25-point-xi, "joint floor": 25*ka/12-J-xi,
    }
    for name, val in guards.items():
        assert val > 0
        minimum[name] = min(minimum.get(name, val), val)
    name = "entry" if entry else str(ideal_levels)
    print("box", name, child, parent, width, debit, raw, margin)
    if entry:
        break
    child = parent
assert ideal_levels == 36 and minimum["area"] > xi
for label, margin in minimum.items():
    show("aux minimum "+label, margin)
charges[f"{ideal_levels} ideals and entry"] = raw
print("RANKED CHARGES (upward enclosures for far and top recognition)")
for label in sorted(charges, key=charges.get, reverse=True):
    show(label, charges[label])
runner = charges["side 2 residual"]
assert max(v for label, v in charges.items() if "ideals" not in label) == runner
assert C-runner > Q(8, 10**6)
show("gap to second timer", C-runner)

# Distinct oracle: direct enumeration of the rectangle versus a shortest
# scaled lattice vector for every unit residue, even unreleased nonsquares.
def decode(N, R, U, V):
    a, b0 = (V*N, 0), (V*R, U)
    while True:
        aa = sum(t*t for t in a)
        bb = sum(t*t for t in b0)
        if bb < aa:
            a, b0 = b0, a
            continue
        dot = sum(t*s for t, s in zip(a, b0))
        if 2*abs(dot) <= aa:
            break
        nearest = (2*dot+aa)//(2*aa)
        b0 = tuple(s-nearest*t for s, t in zip(b0, a))
    assert a[0] % V == a[1] % U == 0
    u, v = a[0]//V, a[1]//U
    if v < 0:
        u, v = -u, -v
    if 0 < u <= U and 0 < v <= V and gcd(u, v) == gcd(u*v, N) == 1:
        assert (u-R*v) % N == 0
        return u, v
    return None


def check_rectangle(N, U, V, root_count):
    assert 16*U*V <= N
    oracle = {}
    for v in range(1, V+1):
        for u in range(1, U+1):
            if gcd(u*v, N) == gcd(u, v) == 1:
                residue = u*pow(v, -1, N) % N
                assert residue not in oracle
                oracle[residue] = u, v
    roots = Counter(h*h % N for h in range(1, N) if gcd(h, N) == 1)
    units = [r for r in range(1, N) if gcd(r, N) == 1]
    assert all(decode(N, r, U, V) == oracle.get(r) for r in units)
    assert set(roots.values()) == {root_count}
    square_pairs = roots.keys() & oracle.keys()
    long = sum(max(oracle[r])**2 > N for r in square_pairs)
    print("decoder N U V units squares eligible ratios eligible squares roots long",
          N, U, V, len(units), len(roots), len(oracle), len(square_pairs),
          sum(roots[r] for r in square_pairs), long)
    return long


for N, side_a, side_b, roots in ((7**2*11*13, 3, 128, 8), (89*97, 4, 128, 4)):
    assert check_rectangle(N, side_a, side_b, roots) > 0
    assert check_rectangle(N, side_b, side_a, roots) > 0
    n = N.bit_length()
    sides = [2**(floor(share*(n-1))-2) for share in shares]
    check_rectangle(N, *sides, roots)

# Each residue of n-1 modulo the common share denominator occurs here.
D = s1.denominator
for t in range(D):
    floor_sum = (s1.numerator*t)//D+((D-s1.numerator)*t)//D
    assert floor_sum in (t, t-1)
print("floor residue classes checked", D)
