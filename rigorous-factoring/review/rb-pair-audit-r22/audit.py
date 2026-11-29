"""Reconstruct r22 from its formulas. No imports or constants from the submitted checkers."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, isqrt
from pathlib import Path
import re


def floor_power_root(x, degree):
    """Integer bisection, with a rational radicand."""
    lo = 0
    hi = 1 << ((floor(x).bit_length() + degree - 1) // degree)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**degree <= x:
            lo = mid
        else:
            hi = mid
    assert lo**degree <= x < (lo + 1)**degree
    return lo


def root_ceiling(x, degree, bits):
    scale = 2**bits
    return Q(1 + floor_power_root(x * scale**degree, degree), scale)


def ranking(title, costs, bound):
    print(title)
    for label, cost in sorted(costs.items(), key=lambda item: -item[1]):
        assert cost <= bound, label
        print(f'{label:32} {float(cost):.12f}  {cost}  headroom {bound-cost}')


C, b, k, T, slack, tau = map(Q, ('1.94571', '.84432', '1.01386', '.73804', '1e-8', '1.41421358'))
m, s, v, grid = 2**18, 249425, 2**20, 10**10
delta = T/m
last_z = 3*k*T*T/2
mass = 3*tau*delta
# Use numerator sums at all occupied indices instead of the closed moment (35).
moment = sum(i*i for i in range(1, s+1)) * delta**2 * mass
theta = (Q(2,3)-moment)/T**2
assert mass > 0 and theta > mass and tau**2 > 2
assert (moment + theta*T**2)*3/2 == 1
f = 1-Q(1,2*m)
# Difference of consecutive values of f*i^2-(i-1)^2 decreases with i.
assert 2-(1-f)*(2*m+1)>0 and f*m*m > s*s
assert last_z/m**2 > Q(1,2**38) and mass/k > Q(1,2**18)
mu = last_z*theta/(2*k)
upper = root_ceiling(mu, 3, 30)
slice_cost = Q('1.947')*upper
old_bound = Q('1.946427657089792817269')
assert (upper-Q(1,2**30))**3 < mu < upper**3
assert slice_cost-old_bound*upper > Q('.00029')
print('mass', mass, 'theta', theta, 'mu', mu, 'root upper', upper, 'slice', slice_cost)
costs = {}
admit = b+slack+theta/3
costs['draws'] = admit+s*mass/3
# All affine stage charges have zero slope. Evaluate both ends.
def lower_stage(i):
    return admit+(s-i+1)*mass/3+tau*delta*i
assert lower_stage(1) == lower_stage(s) and mass/3 == tau*delta
costs['lower harvest'] = lower_stage(s)
costs['both residual calls'] = admit+slice_cost
costs['fully admitted shapes'] = b+slack
costs.update({'base / retained signs / sort': b, 'assembly / expanded signs / solve': 2*b,
              'expanded products and roots': 35*b/17, 'bank/probes / small-divisor batch': Q(0)})

H = (Q(1,2)+Q(1,100*m))*last_z
top_ratio, decay, slope = map(Q, ('.70','.32','.51'))
x = top_ratio*H
Rold = 1/(3*k*b)
g = (b+3*slack+Rold*(1+2*H+Q(1,v)))/(2*b-k/3)
old_algebraic = (k*g/3+Rold*(1+2*H), k*slope/(3*decay), k/(3*top_ratio))
old_rational = (Rold/v, Rold*(1+slope*x), Rold)
recognition = (0, Q('2.01')*root_ceiling(2*decay*x/(3*k),2,100),
               tau*root_ceiling(2*x/(3*k),2,100))
joint = [a+r for a,r in zip(old_algebraic,old_rational)]
for name,a,j,rec in zip(('near','far','top'),old_algebraic,joint,recognition):
    costs['old '+name+' raw'] = b+2*slack+j
    costs['old '+name+' recognition'] = b+2*slack+a+rec

guards = {
    'top G.17': (255*(1-H)-513*x)/512, 'internal G.12': (15-33*x)/32,
    'root-modulus (29)':2*H-(2+decay)*x, 'old height': Q(1,2)-H,
    'old G.57':Q(15,4)-(1+2*H)/k**3, 'old G.32':2*H/k**3+g*b/k,
    'old G.38':(15*(1+2*H+g*b*k*k)-33)/(32*k**3),
    'old rational variance':(2*g-1)*b-Rold*(1+slope*x),
    'old mean net':(2*g-1)*b-max(joint)-2*slack,
    'old joint floor':25*k/12-max(joint)-slack,
    'old point floor':36*k/25-max(old_algebraic)-slack,
    'near ratio derivative sign':decay*(g+(1+2*H)/(k**2*b))-slope,
    'terminal denominator':b-Rold/v, 'old internal width':g-1,
    'old max width':H-slope*x, 'top lower bound':(f*last_z-H)/m**2,
    'individual top area':(2*H-last_z)/m**2, 'top upper bound':1-last_z,
    'internal area slope':2*slope-1, 'internal width slope':slope-decay,
}
assert guards['old mean net'] == slack

# Compute the sequence of parents in integer grid units, from both affine constraints.
loss = C-b-2*slack
ka = 4/(3*b*loss)
Ra = 1/(3*ka*b)
assert Ra == loss/4
unit = grid
boxes = []
while True:
    child = Q(unit,grid)
    width = ((loss-Ra)*child-Ra)*3/ka
    entry = unit == v*grid
    next_unit = min(v*grid, floor(grid*(width-slack)), floor(grid*(2*width-(loss+3*slack)/b)))
    parent = Q(next_unit,grid)
    debit = parent + (child if entry else 0)
    assert width > parent and (entry or next_unit > unit)
    alg = (ka*width/3+Ra)/child
    bill = b+2*slack+Ra+alg
    assert alg == 3*loss/4 and bill == C
    area = b*(2*width-debit)
    margins = {'aux mean net':area-loss-2*slack, 'aux variance':area-Ra,
               'aux width above parent':width-parent, 'aux width below double child':2*child-width,
               'aux point floor':36*ka/25-alg-slack, 'aux joint floor':25*ka/12-loss-slack,
               'aux G.32':width*b/ka,'aux G.38':(15*width*b/ka-18/ka**3)/32,
               'aux G.57':Q(15,4)-1/ka**3,'aux mask':b-Ra,'aux radius':8*b*child-2*alg}
    for name,val in margins.items():
        guards[name] = min(guards.get(name,val),val)
    boxes.append((child,parent,width,debit,bill))
    print('box',len(boxes),child,parent,width,debit,bill,'net-area',margins['aux mean net'])
    if entry:
        break
    unit = next_unit
assert len(boxes) == 38 and boxes[0][1] == Q(5000021247,5000000000)
assert guards['aux mean net'] > slack
costs['37 ideal boxes + rational entry'] = C
assert max(val for name,val in costs.items() if val < C) == lower_stage(1)
for name,val in guards.items():
    assert val > 0, name
    print('guard', name, val, float(val))
ranking('Hybrid R cost ledger (100-bit outward square roots)', costs, C)
print('fixed gain', Q(973,500)-C)

# Check a finite rounding of the boxes against conservative endpoint bounds.
n = 2**800+37
mb = n.bit_length()
def odd_degree(scale):
    target = scale**3*n/mb
    d = floor_power_root(target,3)
    d += int(d**3 < target)
    d += 1-d%2
    assert (d-2)**3 < target <= d**3
    return d
d, da = odd_degree(k), odd_degree(ka)
base_bits = ceil(b*d*mb/k)
aux_log_m = Q(n,da)
sigma_bits = 4*isqrt(da)*base_bits
for child,parent,width,debit,_ in boxes:
    w, c, p = [ceil(mult*base_bits) for mult in (width,child,parent)]
    prime_bits = p+(c if debit != parent else 0)
    endpoint = aux_log_m+sigma_bits+da*w+da+32*mb
    assert p+6 < w < aux_log_m-4 and 2*endpoint < n-1
    assert 2*w-prime_bits-ceil((loss+slack)*da*mb/ka) > slack*da*mb/ka
    assert ka*endpoint/(3*da*c)+Ra*(1+(w+1)/(aux_log_m-2)) < loss+slack
    assert 15*(aux_log_m-2+da*(w-1)-16*(prime_bits+da+mb)) > 33*(aux_log_m+3*w+prime_bits)
log_m = Q(n,d)
depths = []
for band in (1,2,m//8,m//2,s,m):
    excess = floor(x*log_m*Q(band,m)**2)-base_bits
    depth = 1
    while excess > 0:
        next_excess = floor(decay*excess)
        w = ceil(g*base_bits+slope*excess)
        near = excess <= isqrt(d)*base_bits
        rp = Rold*(1+Q(w+1)/(log_m-2))/(v if near else 1)
        ap = k*(log_m+2*ceil(H*log_m)+d*w+d+32*mb)/(3*d*(base_bits+next_excess))
        j = joint[0 if near else 1]
        assert w > base_bits+next_excess+6 and rp+ap < j+slack
        assert 2*w-base_bits-excess > (j+2*slack)*d*mb/k
        excess = next_excess
        depth += 1
    depths.append(depth)
cushion = (max(depths)+len(boxes)-1+12)**3
first = ceil(x*log_m)
second = base_bits+floor(decay*(first-base_bits))
assert 2*floor(H*(log_m-2))-2*first-second > 20*cushion**2*d*mb
assert sigma_bits-3*ceil(v*base_bits) > 20*cushion**2*da*mb
assert sigma_bits > 3*ceil(v*base_bits)+2*ceil(boxes[-1][2]*base_bits)+100*mb
assert sigma_bits < aux_log_m-2
power = 2**26  # symbolic n = 2**power
assert power//4-22 > 24*m and power//2-40 > (12*m).bit_length()
assert Q(6,24*m)+Q(3,12*m) <= Q(1,2*m)
print('rounded old depths', depths, 'finite box checks passed')

# The rank fixture uses direct augmented Gaussian elimination over F2.
def rank(vectors):
    pivots = {}
    for u in vectors:
        while u:
            p = u.bit_length()
            if p not in pivots:
                pivots[p] = u
                break
            u ^= pivots[p]
    return len(pivots)

pub = (0,3,5,6)
priv = tuple(u^4 for u in pub)
ok = total = 0
for sampled in product(pub,repeat=3):
    for targets in product(priv,repeat=2):
        pairs_work = rank(sampled+(targets[0]^targets[1],)) == rank(sampled)
        for z0,z1 in product(range(2),repeat=2):
            columns = sampled+(targets[0]+8*z0,targets[1]+8*z1)
            consistent = rank(columns+(8,)) == rank(columns)
            assert consistent == (pairs_work and z0!=z1)
            ok += consistent
            total += 1
assert (ok,total) == (1688,4096)
print('consistent selectors',ok,'of',total)
# In the projected plane, the exact span is zero, one of three lines, or the plane.
lists = 4**18
line_lists = 2**18-1
table = [(1,Q(1,8)),(lists-3*line_lists-1,Q(1))]
table.extend((line_lists,Q(1+w,8)) for w in (2,3,2))
miss = sum(Q(count,lists)*(1-cov) for count,cov in table)
few = sum(Q(count,lists)*((1-cov)**8+8*cov*(1-cov)**7) for count,cov in table)
assert 0 < miss <= Q(3,19) and 0 < few <= 8*miss/7 < Q(2,3)
print('shared span', lists,'lists; single miss',miss,'at most one covered',few)
p = 727
assert all(p%i for i in range(2,isqrt(p)+1))
roots = [r for r in range(p) if (r**3+2)%p==0 and (3*r*r)%p!=0]
signs = {r:pow((1-2*r)%p,363,p) for r in roots}
assert signs[357]==1 and signs[718]==726
N = 3**3+2*7**3
assert 7*(1-2*3*pow(7,-1,N))%N==1 and 1+2*2**3 == 17
print('cubic simple roots and Euler residues',signs)

kf,e,r,a,df = map(Q,('1.4135','.955265','.92797','.82767','.10030'))
D = max(r,b,a+df)
defect, scan, conditional = map(Q,('.80','1.910535','1.91054'))
rr = 1/(3*kf*r)
aa = (1/kf+kf*e)/(3*a)
visits = 2*e-rr+df
assert visits-aa-D > 0
print('relaxed model surplus',visits-aa-D,'max',max(2*e,visits,2*D,35*D/17))
mixed = {'each scan / resampling':scan, 'field / probe setup':df,
         'private runs':defect+max(b,C-b), 'label sort / sparse entries':D,
         'solve':D+max(D,defect), 'signed products / roots':35*D/17}
ranking('mixed program, conditional on (38)', mixed, conditional)
assert max(mixed.values())==scan and conditional-scan==Q(1,200000)

# Optional comparison after the isolated replay. Mathematical assertions above do not use it.
if Path('build/check-sol.out').exists() and Path('build/ledger.out').exists():
    researcher = Path('build/ledger.out').read_text().splitlines()
    other = Path('build/check-sol.out').read_text().splitlines()
    record = r'r22 (?:ideal \d+|rational entry) child (\S+) parent (\S+) width (\S+) raw (\S+)'
    first_report = [tuple(map(Q,match.groups())) for line in researcher if (match:=re.fullmatch(record,line))]
    second_report = [tuple(map(Q,line.split()[2:])) for line in other if line.startswith('r22 box ')]
    assert first_report == [(c,p,w,bill) for c,p,w,_,bill in boxes]
    assert second_report == [(i,c,p,w,debit) for i,(c,p,w,debit,_) in enumerate(boxes,1)]
    print('all 38 independent box records agree with both frozen r22 replays')
