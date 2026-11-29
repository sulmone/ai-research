"""Independent rational cost and finite-predicate checks for the r11 witness."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor, gcd, isqrt


def show(name, value):
    print(f"{name:38} {str(value):>39}   {float(value):.12f}")


def sqrt_interval(x):
    scale = 1 << 80
    lower = isqrt(floor(x * scale**2))
    assert lower**2 <= x * scale**2 < (lower + 1)**2
    return F(lower, scale), F(lower + 1, scale)


m = 128
k, b, end, ratio = map(F, ("1.24", ".82", ".64", ".65"))
g, small_g, theta = map(F, ("1.31", "1.61", "1.6"))
s, r, slack = map(F, (".51", ".29", ".0001"))
l, trials = F(".7071"), F(".7072")
tau = l + trials
assert 2*l*trials > 1
w = [end*i/m for i in range(1, m+1)]
vol = [3*t*t/2 for t in w]
z = [k*u for u in vol]
v = [(F(1, 2) + F(1, 100*m))*p for p in z]
x = [ratio*h for h in v]
H = v[-1]
f = 1-F(1, 2*m)

# If every stage has the same incremental charge I, its tail mass is
# 3(I - tau*w). Solve the normalization by summation by parts.
delta_vol = [u-u0 for u, u0 in zip(vol, [0]+vol[:-1])]
I = (F(1, 3) + tau*sum(t*du for t, du in zip(w, delta_vol))) / vol[-1]
tails = [3*(I-tau*t) for t in w]
masses = [a-c for a, c in zip(tails, tails[1:]+[0])]
assert min(masses) > 0 and sum(a*u for a, u in zip(masses, vol)) == 1
screens = [b+slack+sum(masses[i:])/3+tau*w[i] for i in range(m)]
assert len(set(screens)) == 1
gaps = [min(f*p-prev, f*p-h, f*p-y, p-f*p, 2*h-p, 1-p, h-y, 2*h-y)
        for p, prev, h, y in zip(z, [0]+z[:-1], v, x)]

R = 1/(3*k*b)
point = {
    "old near": k*g/3 + (1+2*H)*R,
    "auxiliary": k*small_g/3 + R,
    "old far": k*s/(3*r),
    "private top": max(k*h/(3*y) for h, y in zip(v, x)),
}
rat = {"old near": R/theta, "auxiliary": R, "old far": (1+s*x[-1])*R, "private top": R}
joint = {name: point[name]+rho for name, rho in rat.items()}
quota = b+2*slack
rows = {name+" raw": quota+j for name, j in joint.items()}
rows.update({
    "old near recognition": quota+point["old near"],
    "all 128 private screens": screens[0],
    "private shape draws": b+slack+tails[0]/3,
    "admissions": b+slack,
    "trial divisors to rational cutoff": theta*b,
    "small-base table": b,
    "bank and short probes": F(0),
    "retained symbols / sparse sorting": b,
    "assembly / expanded signs (allowance)": 2*b,
    "sparse dependence": 2*b,
    "expanded products / verified roots": (1+F(18,17))*b,
})
for name, cutoff, multiplier in (("old far", r*x[-1], F("2.01")), ("private top", x[-1], tau)):
    low, high = sqrt_interval(2*cutoff/(3*k))
    rows[name+" recognition (upper)"] = quota+point[name]+multiplier*high
    assert rows[name+" recognition (upper)"] - (quota+point[name]+multiplier*low) <= multiplier/2**80

order = sorted(rows, key=rows.get, reverse=True)
for name in order:
    show(name, rows[name])
bind = rows[order[0]]
assert bind == F(40878769,19065000) and order[0] == "old near raw"
assert order[1] == "auxiliary raw"
show("gap to runner-up", bind-rows[order[1]])
show("room below 429/200", F(429,200)-bind)
show("improvement from audited r09", F(21546302153,10**10)-bind)

old_area = (2*g-1)*b
aux_area = (2*small_g-theta)*b
margins = {
    "minimum of all top gaps": min(gaps),
    "old three-root Gaussian": 2*H-3*x[-1],
    "old raw height": F(1,2)-H,
    "old coefficient height": F(15,4)-(1+2*H)/k**3,
    "old internal width below high top": H-s*x[-1],
    "query numerator deletion": b-R/theta,
    "G.12 fixed": (15-33*x[-1])/32,
    "G.17 bandwise": min((15*(1+h-p)-33*y)/32 for h,p,y in zip(v,z,x)),
    "old near G.15": old_area-R/theta,
    "old far G.15": old_area-rat["old far"],
    "auxiliary G.18": aux_area-R,
    "old absolute mean after 2 slacks": old_area-joint["old near"]-2*slack,
    "auxiliary mean after 2 slacks": aux_area-joint["auxiliary"]-2*slack,
    "old far mean conservative surplus": old_area-joint["old far"]-2*slack,
    "near height decreasing": r*(g+(1+2*H)/(k*k*b))-s,
    "width minus child at base, slope": min(g-1,s-r),
    "area excess slope": 2*s-1,
    "auxiliary denominator separation": small_g-theta,
    "point floor after quota slack": F(36,25)*k-max(point.values())-slack,
    "joint floor after quota slack": F(25,12)*k-max(joint.values())-slack,
}
for label, width, height in (("old",g,H), ("auxiliary",small_g,0)):
    period = 1/k**3
    value = (1+2*height)/k**3+width*b/k
    margins[label+" G.38 in L bits"] = (15*value-33*period)/32
    margins[label+" G.32 in L bits"] = value-period
assert min(margins.values()) > 0
print("\nAnalytic margins")
for name, margin in margins.items():
    show(name, margin)


def trace(n):
    mb = n.bit_length()
    lo, hi = 1, 1 << ((mb+2)//3+1)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**3 * mb >= k**3*n:
            hi = mid
        else:
            lo = mid
    d = hi + (1-hi%2)
    assert (d-2)**3*mb < k**3*n <= d**3*mb
    base = ceil(b*d*mb/k)
    boundary = isqrt(d)*base
    bound = ceil(small_g*base)
    assert bound >= ceil(theta*base)+6 and 4*boundary > 2*bound+10*mb
    max_depth = 0
    terminal = set()
    def step(e):
        width = ceil(g*base+s*e)
        child = floor(r*e)
        assert child < e and width >= base+child+6 and 2*width > base+e
        return child
    for trial in (1,boundary,boundary+1):
        step(trial)
    for y in x:
        e = floor(y*n/d)-base
        assert e > boundary
        depth = 1
        while e:
            child = step(e)
            if not child:
                terminal.add(e)
            e = child
            depth += 1
        max_depth = max(max_depth, depth)
    print("rounded paths", m, "bit length of n", mb, "max depth", max_depth,
          "positive terminal excesses", sorted(terminal))


def prime(t):
    return t >= 2 and all(t % a for a in range(2,isqrt(t)+1))


def smooth(t, cutoff):
    if t < 1:
        return False
    for p in range(2,cutoff+1):
        while t % p == 0:
            t //= p
    return t == 1


def toy_lattices():
    M, Q, B, BR = 257, 241, 7, 53
    total = 0
    max_energy_mult = 0
    for aux, V in ((False,64), (True,128)):
        den = [d for d in range(V//2+1,3*V//4+1) if prime(d)]
        low, high = ceil(F(M*V,16)), floor(F(M*V,8))
        for h in (11,17,37,43,53):
            unit_den = [d for d in den if d%h]
            if aux:
                assert min(unit_den) > BR
                nums = [u for u in range(ceil(F(low,h)), high//h+1) if smooth(u,B)]
            else:
                nums = [u for u in range(low,high+1) if u%h and smooth(u,BR)]
            products = Counter(u*d for u in nums for d in unit_den)
            max_energy_mult = max(max_energy_mult,max(products.values()))
            assert max(products.values()) <= (1 if aux else (high*V).bit_length())
            for r0 in (137,163,179):
                rational_slope = r0*pow(Q,-1,h)%h
                slopes = [rational_slope] if aux else [t for t in range(h) if t!=rational_slope]
                direct = Counter()
                for d in unit_den:
                    for a in range(1,d):
                        w0 = r0*d-Q*a
                        if not low <= w0 <= high:
                            continue
                        eligible = (w0%h == 0 and smooth(w0//h,B)) if aux else smooth(w0,BR)
                        if eligible:
                            direct[a*pow(d,-1,h)%h] += 1
                for t in slopes:
                    if aux:
                        via = sum((h*u-r0*d)%Q == 0 for u in nums for d in unit_den)
                    else:
                        via = sum((u-(r0-Q*t)*d)%(Q*h) == 0 for u in nums for d in unit_den)
                    assert via == direct[t]
                    total += via
    assert max_energy_mult > 1 and total > 0
    print("toy exact incidences", total, "maximum product multiplicity", max_energy_mult)


def toy_bridge():
    # Frozen cubic data; verify the norms, evaluations and double occurrence separately.
    N, p, q = 323, 13, 887
    def old(a,d):
        return -a**3-15*a*a*d+12*a*d*d+d**3
    def aux(a,d):
        return -3*a**3-13*a*a*d+10*a*d*d+d**3
    assert old(3,5) == aux(8,11) == N and prime(q)
    for form in (old, aux):
        # A cubic with odd leading coefficient and no root mod 2 is irreducible.
        assert form(1,0)%2 and all(form(t,1)%2 for t in (0,1))
    root, new = 3*pow(5,-1,N)%N, 8*pow(11,-1,N)%N
    assert old(root,1)%N == aux(new,1)%N == 0
    assert (-3*81**2-30*81+12)%q and old(81,1)%q == 0
    assert old(81,1)%(q*q) and (4-81*11)%q == 0 and old(4,11) == 5*q
    assert 8*3-11 == p and aux(1,3) == 75
    count = 0
    for a,d,mult in ((4,11,1),(10,73,2)):
        assert 3*d-5*a == p**mult
        for sign in (-3,-2,-1,1,2,3):
            old_image, new_image = a-d*root, 1-3*new
            corr = pow(-5,sign,N)*pow(-11,-mult*sign,N)
            assert gcd(old_image*new_image,N)==1
            assert corr*pow(old_image,sign,N)*pow(new_image,-mult*sign,N)%N == 1
            count += 1
    print("signed bridge checks",count)


trace(2**800+37)
toy_lattices()
toy_bridge()
