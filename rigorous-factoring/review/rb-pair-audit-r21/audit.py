"""Exact ledger for the frozen round 21 program. Standard library only."""
from fractions import Fraction as F
from math import ceil, floor, isqrt

C, b, kappa, T, l, xi = map(F, ("1.946", ".844", "1.014", ".7375", ".70710679", "1e-8"))
prefix, bands, terminal, mesh = 249615, 2**18, 2**20, 10**10
previous = F("1.946427657089792817269")
step = T/bands
tau = 2*l
J = C-b-2*xi
k = 4/(3*b*J)
R = 1/(3*k*b)
q0, slope, shrink = map(F, (".70", ".51", ".32"))
n = 2**800+37
mb = n.bit_length()


def floor_root(x, degree):
    """Largest integer with power at most the nonnegative rational x."""
    low, high = 0, 1 << ((floor(x).bit_length()+degree-1)//degree)
    while high-low > 1:
        mid = (low+high)//2
        if mid**degree <= x:
            low = mid
        else:
            high = mid
    assert low**degree <= x < (low+1)**degree
    return low


def radical_above(x, degree, bits):
    return F(1+floor_root(x*2**(bits*degree), degree), 2**bits)


def odd_degree(c):
    target = c**3*n/mb
    d = floor_root(target, 3)
    d += int(d**3 < target)
    d += 1-d%2
    assert (d-2)**3 < target <= d**3
    return d


rows = {}
guards = {}


def guard(name, value):
    assert value > 0, (name, value)
    guards[name] = min(guards.get(name, value), value)


# Exact integer sums measure all occupied prefix indices. The change in the
# arrival tail per step offsets the increase in the harvest charge.
A = 3*tau*step
squares = sum(h*h for h in range(1, prefix+1))
theta = (F(2,3)-A*step**2*squares)/T**2
assert T**2*theta+A*step**2*squares == F(2,3) and 0 < A < theta
assert 2*l*l > 1
z = 3*kappa*T**2/2
mu = (theta/kappa)*z/2
upper = radical_above(mu, 3, 30)
assert (upper-F(1,2**30))**3 < mu < upper**3 and mu < F(1,2)
slice_price = F("1.947")*upper
guard("timeout above previous upper", slice_price-previous*upper)
rows["shape draws"] = b+xi+(prefix*A+theta)/3
rows["lower harvest (all stages)"] = b+xi+(prefix*A+theta)/3+tau*step
assert A/3 == tau*step
assert rows["lower harvest (all stages)"] == b+xi+theta/3+tau*(prefix+1)*step
rows["residual (both calls, all slices)"] = b+xi+theta/3+slice_price
rows["full admissions"] = b+xi
print("theta", theta, "mu", mu, "upper cube root", upper, "slice", slice_price)

H = (F(1,2)+F(1,100*bands))*z
x = q0*H
rate = 1/(3*kappa*b)
# Solve the near absolute-mean inequality at three allowances.
width = (b+3*xi+rate*(1+2*H+F(1,terminal)))/(2*b-kappa/3)
near = kappa*width/3 + rate*(1+2*H)
far = kappa*slope/(3*shrink)
top = kappa/(3*q0)
joint_near = near+rate/terminal
joint_far = far+rate*(1+slope*x)
assert (2*width-1)*b-joint_near == 3*xi
rows.update({
    "old near raw": b+2*xi+joint_near,
    "old far raw": b+2*xi+joint_far,
    "old top raw": b+2*xi+top+rate,
    "old near recognition": b+2*xi+near,
    "old far recognition (upper)": b+2*xi+far+F("2.01")*radical_above(2*shrink*x/(3*kappa),2,100),
    "old top recognition (upper)": b+2*xi+top+tau*radical_above(2*x/(3*kappa),2,100),
    "base, retained signs and sparse sorting": b,
    "expanded signs, dense assembly and sparse solve": 2*b,
    "expanded products and verified roots": 35*b/17,
    "field and short-probe setup, split batch": F(0),
})
fraction = 1-F(1,2*bands)
for name, value in {
    "old G.17": (255*(1-H)-513*x)/512, "old internal G.12": (15-33*x)/32,
    "old root modulus": 2*H-(2+shrink)*x, "old raw": F(1,2)-H,
    "old G.57": F(15,4)-(1+2*H)/kappa**3,
    "old G.32": 2*H/kappa**3+width*b/kappa,
    "old G.38": (15*(1+2*H+width*b*kappa**2)-33)/(32*kappa**3),
    "old G.14": (2*width-1)*b-rate*(1+slope*x),
    "old mean after two allowances": (2*width-1)*b-max(joint_near,joint_far,top+rate)-2*xi,
    "old point floor": 36*kappa/25-max(near,far,top)-xi,
    "old joint floor": 25*kappa/12-max(joint_near,joint_far,top+rate)-xi,
    "old near/far monotone": shrink*(width+(1+2*H)/(kappa**2*b))-slope,
    "old internal width": width-1, "old terminal variance": b-rate/terminal,
    "old widths under maximum": H-slope*x, "top prime below M": 1-z,
    "top lower above width and child": (fraction*z-max(H,x))/bands**2,
    "top area minimum": (2*H-z)/bands**2,
    "top last sibling": fraction*z-z*F(prefix,bands)**2,
}.items():
    guard(name,value)
# All adjacent gaps f*h^2-(h-1)^2 have positive first differences.
assert 2-(1-fraction)*(2*bands+1)>0

d, da = odd_degree(kappa), odd_degree(k)
scale = F(d*mb)/kappa
eb = ceil(b*scale)
y = F(1)
levels = []
while y < terminal:
    g = 3*((J-R)*y-R)/k
    units = min(terminal*mesh, floor(mesh*(g-xi)), floor(mesh*(2*g-(J+3*xi)/b)))
    parent = F(units,mesh)
    assert y < parent <= terminal and parent < g
    levels.append((y,parent,g,parent))
    y = parent
levels.append((y,y,3*((J-R)*y-R)/k,2*y))
assert len(levels) == 34 and R == J/4
low_m, high_m = F(n-1,da)-1, F(n,da)
sigma_log = 4*isqrt(da)*eb
area_list = []
for i,(y,h,g,debit) in enumerate(levels,1):
    algebraic = (k*g/3+R)/y
    assert algebraic == 3*J/4
    local = b+2*xi+R+algebraic
    assert local == C
    area = (2*g-debit)*b-J-2*xi
    area_list.append(area)
    for name,value in {
        "aux area after allowances":area, "aux width":g-h, "aux ratios":2-g/y,
        "aux rational variance":(2*g-debit)*b-R, "aux cofactor unit density":b-R,
        "aux G.32":g*b/k, "aux G.38":(15*g*b/k-18/k**3)/32,
        "aux G.57":F(15,4)-1/k**3, "aux radius":8*b*y-2*algebraic,
        "aux joint floor":25*k/12-J-xi, "aux point floor":36*k/25-algebraic-xi,
    }.items():
        guard(name,value)
    w, child, par = ceil(g*eb), ceil(y*eb), ceil(h*eb)
    prime_bits = par+(child if i==len(levels) else 0)
    endpoint = high_m+sigma_log+da*w+da+32*mb
    assert par+6 < w < low_m-3 and 2*endpoint < n-1
    assert 2*w-prime_bits > (J+2*xi)*da*mb/k
    assert k*endpoint/(3*da*child)+R*(1+(w+1)/low_m) < J+xi
    assert 15*(low_m+da*(w-1)-16*(prime_bits+da+mb)) > 33*(high_m+3*w+prime_bits)
    print("box",i,y,h,g,debit,local)
rows["33 cleanups and rational entry (34-way tie)"] = local
smallest = min(area_list)
print("minimum area step",1+area_list.index(smallest),smallest)
assert smallest > xi
depths = []
for h in (1,2,bands//8,bands//2,prefix,bands):
    E = floor(x*F(n,d)*F(h,bands)**2)-eb
    depth = 1
    while E > 0:
        child = floor(shrink*E)
        w = ceil(width*eb+slope*E)
        assert w > eb+child+6
        is_near = E <= isqrt(d)*eb
        rat = rate*(1+F(w,1)/(F(n,d)-2))/(terminal if is_near else 1)
        alg = kappa*(F(n,d)+2*ceil(H*F(n,d))+d*w+d+32*mb)/(3*d*(eb+child))
        price = joint_near if is_near else joint_far
        assert rat+alg < price+xi and 2*w-eb-E > (price+2*xi)*scale
        depth += 1
        E = child
    depths.append(depth)
moment = (max(depths)+2+33+10)**3
first = ceil(x*F(n,d))
second = eb+floor(shrink*(first-eb))
assert 2*floor(H*(F(n-1,d)-1))-2*first-second > 20*moment**2*d*mb
assert sigma_log-3*ceil(terminal*eb) > 20*moment**2*da*mb
print("finite old depths on occupied paths",depths)
print("cost ranking (square roots rounded upward on a 100-bit dyadic mesh)")
for name,v in sorted(rows.items(),key=lambda pair:-pair[1]):
    print(f"{name}: {v} = {float(v):.12f}    gap {C-v}")
for name,val in guards.items():
    print("guard",name,val,f"{float(val):.12g}")
# At n=2^power use exponents only. Fixed lower bounds on E_h, bit(t_h)
# suffice simultaneously even for the smallest occupied mass and width.
power = 2**26
assert z/bands**2 > F(1,2**38) and min(A,theta)/kappa > F(1,2**18)
assert power//4 > 4+(power+1).bit_length() and F(1,2) < kappa < 2
assert power//2-39 > (12*bands).bit_length() and power//4-21 > 24*bands
assert F(6,24*bands)+F(3,12*bands) <= F(1,2*bands)
assert (1-F(".8857"))**2 == F(1306449,10**8)
print("symbolic tuple bounds passed", "gain", previous-C)


def gated(left, right, divisor, limit):
    """Toy two-coordinate gate, then squarefree verification for top {7,11}."""
    qr = [divmod(abs(value), divisor) for value in (left,right)]
    if any(r or not 1 <= q <= limit for q,r in qr):
        return 0,False
    return sum(q>1 for q,r in qr), all(q in (7,11) for q,r in qr)


for pair, expected in [((-21,33),(2,True)), ((21,-39),(0,False)),
                       ((39,21),(0,False)), ((0,21),(0,False)),
                       ((22,21),(0,False)), ((3,21),(1,False)),
                       ((27,21),(2,False))]:
    assert gated(*pair,3,12) == expected
print("7 signed gate cases passed")

# Test the two divisor covers with an enumeration independent of the sampled
# group structure. Include partial supports of list entries and repeated primes.
def prime_factors(v):
    out = []
    p = 2
    while p*p <= v:
        while v%p == 0:
            out.append(p)
            v //= p
        p += 1
    if v>1:
        out.append(v)
    return out


from math import prod
cut, bound, cap = 5, 19, 3072
entries = (2*7*11,3*11*13,2*3*5,5*17)
supports = [set(prime_factors(a)) for a in entries]
small_orders, large_group_orders, actual = set(),set(),set()
for value in range(1,cap+1):
    factors = prime_factors(value)
    rough = prod(p for p in factors if p>cut)
    if rough<=bound:
        for index in range(1,6):
            small_orders.add(index*value)
    if value>bound and all(p>cut for p in factors) and any(set(factors)<=s for s in supports):
        large_group_orders.update(range(value,cap+1,value))
    if any(set(factors)<=s for s in supports):
        actual.update(index*value for index in range(1,min(5,cap//value)+1))
assert actual <= small_orders | large_group_orders
assert actual-small_orders and actual-large_group_orders
print("small-index toy order cover",len(actual),"hit group orders;",len(actual-small_orders),
      "need the large-divisor cover")
