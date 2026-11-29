"""Independent exact arithmetic for (28), (29), (35), (77), (109)–(112)."""
from fractions import Fraction as F
from math import floor, isqrt
from pathlib import Path
import csv


def emit(label, value):
    print(f"{label:38} {float(value):.15g}  {value}")


def square_upper(value):
    unit = 2**96
    lower = isqrt(floor(value * unit**2))
    assert lower**2 <= value * unit**2 < (lower + 1)**2
    return F(lower + 1, unit)


def cube_upper(value):
    unit = 2**30
    low, high = 0, unit
    while high - low > 1:
        middle = (high + low) // 2
        if middle**3 <= unit**3 * value:
            low = middle
        else:
            high = middle
    assert low**3 < value * unit**3 < high**3
    return F(high, unit)


def old_prices(base, degree, endpoint, bands, cutoff, slack, top_ratio, screening):
    # Each path's top width and first child scale quadratically in the grid index.
    z = 3 * degree * endpoint**2 / 2
    height = z * (F(1, 2) + F(1, 100 * bands))
    x = top_ratio * height
    rho = 1 / (3 * degree * base)
    # Solve mean - joint = 3*slack for the base width.
    width = (base + rho * (1 + 2*height + F(1, cutoff)) + 3*slack) / (2*base-degree/3)
    shrink, slope = F('.32'), F('.51')
    fields = [
        ('near', degree*width/3 + rho*(1+2*height), rho/cutoff, 0),
        ('far', degree*slope/(3*shrink), rho*(1+slope*x),
         F('2.01') * square_upper(2*shrink*x/(3*degree))),
        ('top', degree/(3*top_ratio), rho, screening*square_upper(2*x/(3*degree))),
    ]
    prices = {}
    for name, point, rational, test in fields:
        prices[name+' raw'] = point + rational + 2*slack
        prices[name+' recognition'] = point + test + 2*slack
    area = (2*width-1)*base
    guards = {
        'own mean less joint and two slacks': area - max(f[1]+f[2] for f in fields)-2*slack,
        'rational count': area-rho*(1+slope*x),
        'point floor': 36*degree/25-max(f[1] for f in fields)-slack,
        'joint floor': 25*degree/12-max(f[1]+f[2] for f in fields)-slack,
        'base mask': base-rho/cutoff, 'width above child at base': width-1,
        'top above internal widths': height-slope*x,
        'near ratio decreases': shrink*(width+(1+2*height)/(degree**2*base))-slope,
        'top G.17': (255*(1-height)-513*x)/512,
        'internal G.12': (15-33*x)/32,
        'old (29)': 2*height-(2+shrink)*x,
        'input height guard': F(1,2)-height, 'old G.57': F(15,4)-(1+2*height)/degree**3,
        'old G.32': 2*height/degree**3 + width*base/degree,
        'old G.38': (15*(1+2*height+width*base*degree**2)-33)/(32*degree**3),
        'internal area grows': 2*slope-1, 'internal width gap grows': slope-shrink,
    }
    assert guards['own mean less joint and two slacks'] == slack
    return prices, guards, z, height, x


C, prior, timer = map(F, ('1.94570', '1.94571', '1.945711'))
b, degree, T, ell, xi = map(F, ('.84434021', '1.01385783', '.73806225', '.7071067812', '1e-10'))
m, s, v, grid = 2**28, 255358431, 2**30, 10**14
tau, step = 2*ell, T/m
A = 3*tau*step
# Sum of i^2 via the telescoping third-power difference.
sum_squares = ((s+1)**3 - 1 - 3*s*(s+1)//2 - s)//3
assert 6*sum_squares == s*(s+1)*(2*s+1)
prefix_log_fraction = F(3, 2)*A*step**2*sum_squares
mu = (1-prefix_log_fraction)/2
theta = 4*mu/(3*T**2)
assert 0 < A < theta and prefix_log_fraction + F(3, 2)*theta*T**2 == 1
upper = cube_upper(mu)
assert upper*2**30 == 547948635
timer_margin = (timer-prior)*upper
assert timer_margin > F('5e-7')
for name, value in [('prefix mass per band', A), ('last mass', theta), ('size fraction', mu),
                    ('cube-root upper endpoint', upper), ('timer strict margin lower bound', timer_margin)]:
    emit(name, value)

old, guards, z, height, x = old_prices(b, degree, T, m, v, xi, F('.70'), tau)
f = 1 - F(1, 2*m)
guards.update({
    'ECM trial surplus': 2*ell**2-1, 'least endpoint': z/m**2,
    'least band trim': (1-f)*z/m**2,
    'least parent minus width': (f*z-height)/m**2,
    'least own area': (2*height-z)/m**2, 'least width minus child': (height-x)/m**2,
    'largest private endpoint below one': 1-z,
    'adjacent separation at i=1': f*z/m**2,
    'adjacent separation increases': 2-(2*s+1)*(1-f),
    'last jump separation': z*(f-F(s,m)**2),
})
assert all(value > 0 for value in guards.values())
for name, value in guards.items():
    emit(name, value)

arrivals = b+xi+theta/3
charges = {
    'initial shape draws': arrivals + s*A/3,
    'lower harvest (all stages)': arrivals + (s+1)*tau*step,
    'both residual slices': arrivals + timer*upper,
    'tree admissions': b+xi, 'sieve, labels and retained signs': b,
    'setup, short probes, small divisor': F(0), 'assembly, expanded signs and solve': 2*b,
    'expanded products and roots': 35*b/17,
}
for index in (1, s//2, s):
    assert arrivals + (s-index+1)*A/3 + tau*index*step == charges['lower harvest (all stages)']
charges.update({label: price+b for label, price in old.items()})
assert C-max(charges.values()) > F('2e-8')

# Grid integers let us check maximality of the rounded parent independently.
J = C-b-2*xi
ka = 4/(3*b*J)
R = 1/(3*ka*b)
boxes = []
aux_margins = {}
child_units = grid
while True:
    y = F(child_units, grid)
    width = 3*((J-R)*y-R)/ka
    limit = min(width-xi, 2*width-(J+3*xi)/b)
    parent_units = min(grid*v, floor(grid*limit))
    parent = F(parent_units, grid)
    assert parent <= limit and (parent == v or parent+F(1,grid) > limit)
    entry = y == v
    debit = 2*v if entry else parent
    point = (ka*width/3+R)/y
    area = b*(2*width-debit)
    assert (entry or y < parent) and R == J/4 and point == 3*J/4
    gaps = {
        'mean': area-J-2*xi, 'variance': area-R, 'denominator': width-parent,
        'width ratio': 2*y-width, 'height ratio': 2*y-parent,
        'point floor': 36*ka/25-point-xi, 'joint floor': 25*ka/12-J-xi,
        'G.32': width*b/ka, 'G.38': (15*width*b*ka**2-18)/(32*ka**3),
        'G.57': F(15,4)-1/ka**3, 'mask': b-R, 'radius': 8*b*y-2*point,
    }
    idx = len(boxes)+1
    assert all(value > 0 for value in gaps.values()) and gaps['mean'] > xi
    for name,value in gaps.items():
        aux_margins[name] = min(aux_margins.get(name, (value,idx)), (value,idx))
    bill = b+2*xi+point+R
    assert bill == C
    boxes.append((idx,'entry' if entry else 'ideal',y,parent,width,debit,bill,gaps['mean']))
    if entry:
        break
    child_units = parent_units
assert len(boxes) == 54 and boxes[0][3] == F(100000008785959, grid)
assert boxes[-3][3] < v and boxes[-2][3] == v
with Path('boxes.tsv').open('w') as f_out:
    w = csv.writer(f_out, delimiter='\t', lineterminator='\n')
    w.writerow(['index','kind','child','parent','width','area debit','charge','net mean surplus'])
    w.writerows(boxes)
for label, (value, idx) in aux_margins.items():
    emit(f'aux {label} min at {idx}', value)
charges['53 ideal searches and entry'] = C
print('\nRecovery rows in descending order')
for name, price in sorted(charges.items(), key=lambda item:-item[1]):
    emit(name,price)
    if C-price < F('1e-6') and price != C:
        emit('  headroom', C-price)

# (70) and (77) use different private parameters from recovery.
bo, ko, to, xi0, half = map(F, ('.75','1.023','.655','1e-8','.70710679'))
m0 = 2**18
fast_old, _, _, _, _ = old_prices(bo,ko,to,m0,2**20,xi0,F('.64'),2*half)
A0 = 6*half*to/m0
theta0 = (F(2,3)-A0*(to/m0)**2*(m0-1)*m0*(2*m0-1)/6)/to**2
fast_old['private screen'] = xi0 + theta0/3 + 2*half*to
j_old = max(fast_old.values())
assert fast_old['near raw'] == j_old
ba, private_aux, r = map(F, ('.84432','1.10139','.935'))
k0 = 4/(3*ba*(private_aux-2*xi0))
e = (ba+1/(3*k0*r)+1/(3*k0*ba))/(2-k0/(3*ba))+F('1e-4')
rows = {
    'scan and resampling': max(2*e+F('.00001'), 2*F('.955265')+F('.000005'), F('.94')),
    'private collection': F('.757')+max(j_old, private_aux, ba, r, F('.92797'), F('.10030')+F('.82767')),
    'augmented solve': 2*F('.94'), 'products and verification': F(129,64)*F('.94'),
}
print('\nVariant B')
emit('auxiliary scan',2*e+F('.00001'))
for key in sorted(rows,key=rows.get,reverse=True):
    emit(key,rows[key])
E = rows['scan and resampling']
assert E == max(rows.values()) == F(382107,200000)
assert rows['private collection'] == F(11131623231223334761,5827741286400000000)
assert C-E == F(7033,200000) and prior-C == F(1,100000)
emit('restart debit', C-E)
assert F(49,57)*(F(1,2)-F(1,16)-F(1,2**512)) > F(1,4)

# Finite test. Work on bit exponents, without constructing an integer of n bits.
from math import ceil

def odd_degree(n, coefficient):
    threshold = coefficient**3 * n / n.bit_length()
    lo, hi = 0, 1 << ((ceil(threshold).bit_length()+2)//3)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 >= threshold:
            hi = mid
        else:
            lo = mid
    answer = hi if hi % 2 else hi+1
    assert (answer-2)**3 < threshold <= answer**3
    return answer

n = 2**800+37
mb = n.bit_length()
d, da = (odd_degree(n, c) for c in (degree, ka))
eb = ceil(b*d*mb/degree)
sigma_a = 4*isqrt(da)*eb
log_ma = F(n,da)
for _, kind, y, parent, width, _, _, _ in boxes:
    w, yc, hp = (ceil(z0*eb) for z0 in (width, y, parent))
    debit = hp + (yc if kind == 'entry' else 0)
    endpoint = log_ma+sigma_a+da*w+da+32*mb
    assert w >= hp+6 and w+4 < log_ma-2 and 2*endpoint < n-1
    assert 2*w-debit-ceil((J+xi)*da*mb/ka) > xi*da*mb/ka
    assert ka*endpoint/(3*da*yc)+R*(1+(w+1)/(log_ma-2)) < J+xi
    assert 15*(log_ma-2+da*(w-1)-16*(debit+da+mb)) > 33*(log_ma+3*w+debit)
rho = 1/(3*degree*b)
g = (b+3*xi+rho*(1+2*height+F(1,v)))/(2*b-degree/3)
depths = []
for idx in (1,2,m//8,m//2,s,m):
    excess = floor(x*F(n,d)*F(idx,m)**2)-eb
    depth = 1
    while excess > 0:
        w = ceil(g*eb+F('.51')*excess)
        after = floor(F('.32')*excess)
        assert w > eb+after+6
        near = excess <= isqrt(d)*eb
        rational = rho*(1+(w+1)/(F(n,d)-2))/(v if near else 1)
        point = degree*(F(n,d)+2*ceil(height*F(n,d))+d*w+d+32*mb)/(3*d*(eb+after))
        budget = old[('near' if near else 'far')+' raw']-2*xi
        assert point+rational < budget+xi
        assert 2*w-eb-excess > (budget+2*xi)*d*mb/degree
        excess = after
        depth += 1
    depths.append(depth)
moment = (max(depths)+2+53+10)**3
first_bits = ceil(x*F(n,d))
second_bits = eb+floor(F('.32')*(first_bits-eb))
assert 2*floor(height*(F(n-1,d)-1))-2*first_bits-second_bits > 20*moment**2*d*mb
assert sigma_a-3*ceil(v*eb) > max(20*moment**2*da*mb,2*ceil(boxes[-1][4]*eb)+100*mb)
print('rounded active search depths at prefix samples including s,m',depths)

# The geometric example does not itself pass the tuple preflight.
E1 = floor(z*n/(m*m*d))
L1 = floor(z*A/(m*m*degree)*((n-1)//2-2))
t = ceil(F(L1,E1))
count = t + ceil(F(t,t.bit_length()))
span = 2*(count*E1-L1+count)//count
assert span+1 > E1//(2*m)
emit('first tuple span / allowed width',F(span+1,E1//(2*m)))
# Symbolic all-band example: n=2^power, d between n^(1/4) and n^(1/2).
power = 2**36
assert z/m**2 > F(1,2**59) and min(A,theta)/degree > F(1,2**29)
assert power//4 > (power+1).bit_length()+3 and power//2-60 > (12*m+1).bit_length()
assert power//4-32 > 24*m+1
assert F(6,24*m+1)+F(3,12*m+1) < 1-f
print('symbolic all-band tuple width checks at log2(n)=',power)

# Independently sum over a finite attempt tree with different costs on each outcome.
from itertools import product
for fast_count in (0,1,2):
    tapes = []
    for fast_bit, gate, rec in product(range(2),range(3),range(2)):
        win = fast_bit < fast_count
        cost = 1 + fast_bit
        if not win:
            cost += 1
            if gate == 0:
                cost += 3 + rec
                win = rec == 1
        tapes.append((win, cost))
    success = F(sum(ok for ok, _ in tapes), len(tapes))
    mean = F(sum(cost for _, cost in tapes), len(tapes))
    paid = 0
    for trials in product(tapes,repeat=4):
        for ok, cost in trials:
            paid += cost
            if ok:
                break
    assert F(paid,len(tapes)**4) == mean*(1-(1-success)**4)/success
print('exact four-attempt fixtures passed, including zero fast successes')

# Optional cross-check after the sandboxed replays. Neither table feeds the arithmetic.
if Path('build/check-sol-boxes.out').exists():
    sol = [[F(token) for token in line.split()]
           for line in Path('build/check-sol-boxes.out').read_text().splitlines()]
    assert sol == [list(row[2:6]) for row in boxes]
    import re
    pattern = re.compile(r'r41 recovery (?:ideal \d+|rational entry) child (\S+) parent (\S+) width (\S+) raw (\S+)')
    astra = [list(map(F, match.groups())) for match in
             pattern.finditer(Path('build/ledger.out').read_text())]
    assert astra == [[row[2],row[3],row[4],row[6]] for row in boxes]
    print('all 54 ordered boxes match both sandbox replays')
