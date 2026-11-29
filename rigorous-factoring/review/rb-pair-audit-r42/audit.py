"""Reconstruct the r42 schedule from (28), (29), and (113)–(116)."""
from fractions import Fraction as F
from math import ceil, floor, isqrt


def radical_up(value, power, denominator):
    """Strict upper enclosure and its preceding grid point."""
    scaled = value * denominator**power
    low, high = 0, 1 << ((floor(scaled).bit_length() + power - 1) // power)
    while low + 1 < high:
        mid = (low + high) // 2
        if mid**power <= scaled:
            low = mid
        else:
            high = mid
    assert low**power <= scaled < high**power
    return F(high, denominator)


def emit(label, value):
    print(f"{label:38} {float(value):.12g}   {value}")


C, b, k, T, xi, l = map(F, ("1.94325", ".85032", "1.002", ".7377", "1e-8", ".707107"))
m, v, grid = 2**18, 2**20, 10**12
bands = (range(1, 207704), range(215543, 259337))
tau = 2*l
step = T/m
e = tau*step
z = 3*k*T**2/2
f = 1-F(1, 2*m)
terminal = []
slices = []
for j, support in enumerate(bands, 1):
    # Sum the part of one coordinate already allocated to lower factors.
    lower_fraction = 9*step**2*e*sum(i*i for i in support)
    r = (1-lower_fraction)/(9*T**2)
    mu = z*(6*r/k)/2
    assert 0 < mu < F(1, 2) and lower_fraction + 2*mu == 1
    assert min(6*e/k, 6*r/k) > F(1, 2**17)
    u = radical_up(mu, 3, 2**30)
    assert (u-F(1, 2**30))**3 < mu < u**3
    assert F("1.94572")*u - F("1.94571")*u > F("4e-6")
    emit(f"coordinate {j} mu", mu)
    emit(f"coordinate {j} terminal rebate", r)
    print("upper cube-root grid numerator", u * 2**30)
    terminal.append(r)
    slices.append(F("1.94572")*u)

P = sum(terminal) + e*sum(map(len, bands))
emit("P", P)
gap = 3*P/k - 1/z
emit("K/d minus roughness bound", gap)
assert gap > 2 and z/m**2 > F(1, 2**40)
assert F(5, 11) < F(1, 2) and 2*l*l > 1

cost = {"small-prime batch": F("2.01")*T, "draws": b+xi+P}
# Traverse the actual support in test order. Integer test and pending
# indices share a factor e; check every index before removing its rebate.
pending_lower = sum(map(len, bands))
pending_terminal = sum(terminal)
for j, (support, r, timer) in enumerate(zip(bands, terminal, slices), 1):
    stage_units = pending_lower + support.start
    for index in support:
        assert pending_lower + index == stage_units
        pending_lower -= 1
    cost[f"coordinate {j} lower ({len(support)} rows)"] = b+xi+pending_terminal+stage_units*e
    cost[f"coordinate {j} residual"] = b+xi+pending_terminal+pending_lower*e+timer
    pending_terminal -= r
assert pending_lower == pending_terminal == 0
cost.update({"admit": b+xi, "base, sparse sort, retained probes": b,
             "expanded sign, assembly, kernel": 2*b, "products and roots": 35*b/17,
             "field and short-probe setup": F(0)})

H = z*(F(1, 2)+F(1, 100*m))
q, shrink, slope = map(F, (".715", ".32", ".51"))
x = q*H
R = 1/(3*k*b)
g = (b+R*(1+2*H+F(1,v))+3*xi)/(2*b-k/3)
alg = [k*g/3+R*(1+2*H), k*slope/(3*shrink), k/(3*q)]
rat = [R/v, R*(1+slope*x), R]
rec = [0, F("2.01")*radical_up(2*shrink*x/(3*k), 2, 2**96),
       tau*radical_up(2*x/(3*k), 2, 2**96)]
for name, a, h, t in zip(("near","far","top"), alg, rat, rec):
    cost["old "+name+" raw"] = b+2*xi+a+h
    cost["old "+name+" recognition"] = b+2*xi+a+t

joint = max(a+r for a, r in zip(alg, rat))
guards = {
    "old near mean after allowances": (2*g-1)*b-joint-2*xi,
    "old rational variance": (2*g-1)*b-max(rat),
    "old rational unit mask": b-R/v,
    "old near ratio monotonicity": shrink*(g+(1+2*H)/(k*k*b))-slope,
    "old internal area slope": 2*slope-1,
    "old denominator width slopes": min(g-1,slope-shrink,H-slope*x),
    "old G.32": 2*H/k**3+g*b/k,
    "old G.38": (15*(1+2*H+g*b*k*k)-33)/(32*k**3),
    "old point and joint floors": min(36*k/25-max(alg),25*k/12-joint)-xi,
    "old internal G.12": (15-33*x)/32,
    "old top G.17": (255*(1-H)-513*x)/512,
    "old modulus (29)": 2*H-(2+shrink)*x,
    "old G.57": F(15,4)-(1+2*H)/k**3,
    "old raw guard": F(1,2)-H,
    "smallest private area": (2*H-z)/m**2,
    "smallest top ordering": min(f*z-H, H-x, (1-f)*z)/m**2,
    "private band room below Q": 1-z,
}
# In units of z/(2m^3), the lower endpoint is (2m-1)i².
# This includes both boundaries adjacent to the unused intervals.
prev = 0
for i in (*bands[0], *bands[1], m):
    assert 2*m*prev**2 < (2*m-1)*i**2
    prev = i
assert guards["old near mean after allowances"] == xi
assert all(h > 0 for h in guards.values())

J = C-b-2*xi
ka = 4/(3*b*J)
Ra = 1/(3*ka*b)
assert Ra == J/4
boxes = []
child = F(1)
while True:
    width = 3*((J-Ra)*child-Ra)/ka
    parent = F(min(v*grid, floor((width-xi)*grid),
                   floor((2*width-(J+3*xi)/b)*grid)), grid)
    entry = child == v
    debit = parent+child if entry else parent
    a = (ka*width/3+Ra)/child
    row = b+2*xi+a+Ra
    assert (entry or child < parent) and parent <= v
    assert a == 3*J/4 and row == C
    area = (2*width-debit)*b
    margins = {"aux area after allowances": area-J-2*xi,
               "aux rational variance": area-Ra, "aux width over parent": width-parent,
               "aux width below 2y": 2*child-width, "aux unit mask": b-Ra,
               "aux radius": 8*b*child-2*a,
               "aux G.57": F(15,4)-1/ka**3,
               "aux G.32": width*b/ka, "aux G.38": (15*width*b/ka-18/ka**3)/32,
               "aux point floor": 36*ka/25-a-xi, "aux joint floor": 25*ka/12-J-xi}
    for label, margin in margins.items():
        assert margin > 0, label
        guards[label] = min(guards.get(label, margin), margin)
    boxes.append((child, parent, width, debit, margins["aux area after allowances"], row))
    if entry:
        break
    child = parent
assert len(boxes) == 37 and boxes[-3][1] < v and boxes[-2][1] == v
assert boxes[0][1] == F(1000017396543, 10**12)
assert guards["aux area after allowances"] > xi
for i, box in enumerate(boxes, 1):
    print("box", i, *box)
print("least area box", min(range(len(boxes)), key=lambda i: boxes[i][4])+1)
print("GUARDS")
for label, value in guards.items():
    emit(label, value)
cost["36 ideal levels and entry"] = C
print("RANKED BIT COSTS")
ranked = sorted(cost.items(), key=lambda pair: -pair[1])
for label, value in ranked:
    emit(label, value)
assert ranked[0][1] == C and ranked[1][0].startswith("coordinate 2 lower")
assert C-ranked[1][1] > F(1, 20000)
emit("runner-up headroom", C-ranked[1][1])
emit("gain over r41", F("1.94570")-C)

# Integer rounding at a finite bit length. Work on exponents only.
n = 2**800 + 37
mb = n.bit_length()
def degree(coefficient):
    upper = int(radical_up(coefficient**3*n/mb, 3, 1))
    return upper + (upper % 2 == 0)

d = degree(k)
da = degree(ka)
eb = ceil(b*d*mb/k)
def bits(mult):
    return ceil(mult*eb)

for child, parent, width, debit, _, _ in boxes:
    w, y, p = map(bits, (width, child, parent))
    paid_bits = p+(y if child == v else 0)
    lo_m, hi_m = F(n-1, da)-1, F(n, da)
    sigma_bits = 4*isqrt(da)*eb
    endpoint = hi_m + sigma_bits + da*(w+1)+32*mb
    assert 3*p+2*w+32*mb < sigma_bits
    assert p+6 < w < lo_m-4 and 2*endpoint < n-1
    assert (2*w-paid_bits)*ka/(da*mb) > J+3*xi
    point = ka*endpoint/(3*da*y)
    rational = Ra*(1+(w+1)/lo_m)
    assert point + rational < J+xi
    assert 15*(lo_m+da*(w-1)-16*(paid_bits+da+mb)) > 33*(hi_m+3*w+paid_bits)

depths = []
for band in (1, 2, bands[0].stop-1, bands[1].start, bands[1].stop-1, m):
    scale = F(band**2, m**2)
    E = floor(z*scale*n/d)
    child = floor(x*scale*n/d)
    width = floor(H*scale*n/d)
    assert 2*width > E+2 and ceil(f*E) > max(child, width)+6
    depth = 1
    excess = child-eb
    while excess > 0:
        after = floor(shrink*excess)
        w = ceil(g*eb+slope*excess)
        near = excess <= isqrt(d)*eb
        idx = 0 if near else 1
        endpoint = F(n,d)+2*ceil(H*n/d)+d*(w+1)+32*mb
        point = k*endpoint/(3*d*(eb+after))
        rational = R*(1+(w+1)/(F(n-1,d)-1))/(v if near else 1)
        assert point+rational < alg[idx]+rat[idx]+xi
        assert 2*w-eb-excess > (alg[idx]+rat[idx]+2*xi)*d*mb/k
        assert w > eb+after+6
        excess = after
        depth += 1
    depths.append(depth)
cushion = (max(depths)+36+12)**3
first = floor(x*n/d)
second = eb+floor(shrink*(first-eb))
assert 2*floor(H*(F(n-1,d)-1))-2*first-second > 20*cushion**2*d*mb
assert 4*isqrt(da)*eb > 3*bits(v)+2*bits(boxes[-1][2])+20*cushion**2*da*mb
print("finite old path depths (1, 2, A, B0+1, D0, m)", *depths)
E = floor(z*n/(d*m*m))
L = floor((z/m**2)*(6*e/k)*((n-1)//2-2))
t = ceil(F(L,E))
num = t+ceil(F(t,t.bit_length()))
last_offset = 2*(num*E-L+num)//num
emit("first tuple span / finite band width", F(last_offset+1, E-ceil(f*E)))
# Asymptotic tuple guards in Sol's constants, independent of that example.
assert F(2+4+3, 24*m) == F(3, 8*m) < 1-f

# A finite test with a shared last band and a repeated prime factor in N.
# Count ordered positions with replacement; remove collisions afterwards.
from itertools import product
from math import gcd
p, q = 10007, 10009
N = p*p*q
assert all(t % i for t in (p,q) for i in range(2,isqrt(t)+1))
terminal_labels = (23, 29, 31, 37, 41)
before = after = 0
ratios = set()
for a, b2, t1, t2, t3 in product((3,5,7,11), (13,17,19), *([terminal_labels]*3)):
    u, w = a*t1, b2*t2*t3
    ratio = u*pow(w, -1, N) % N
    if any(pow(ratio, (prime-1)//2, prime) != 1 for prime in (p,q)):
        continue
    before += 1
    if len({t1,t2,t3}) < 3:
        continue
    after += 1
    assert gcd(u,w) == 1 and 16*max(u,w)**2 < N
    # Lift the two roots modulo p to p², then combine with both q roots.
    rt_p = pow(ratio, (p+1)//4, p)
    rt_p += p*(((ratio-rt_p**2)//p)*pow(2*rt_p,-1,p) % p)
    if ratio not in ratios:
        roots_q = [i for i in range(1,q) if i*i % q == ratio % q]
        roots = {(h+p*p*((s-h)*pow(p*p,-1,q) % q)) % N
                 for h in (rt_p,-rt_p) for s in roots_q}
        assert len(roots) == 4 and all(h*h % N == ratio for h in roots)
    ratios.add(ratio)
# Exactly two orders of the second coordinate's terminal factors survive.
assert before > after == 2*len(ratios) > 0
print("finite square tuples / survivors / primitive ratios", before, after, len(ratios))
