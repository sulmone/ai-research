"""Independent arithmetic for the two schedules and the limiting contact of §24.

All decisions use fractions or rational interval endpoints. The final columns
are decimal renderings. No submitted checker is used by this program.
"""
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import ceil, floor, gcd, isqrt


def dec(x):
    with localcontext() as ctx:
        ctx.prec = 33
        return str(Decimal(x.numerator) / Decimal(x.denominator))


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    @classmethod
    def point(cls, x):
        return x if isinstance(x, cls) else cls(F(x), F(x))

    def __add__(self, x):
        x = self.point(x)
        return Interval(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, x):
        return self + (-self.point(x))

    def __rsub__(self, x):
        return x + (-self)

    def __mul__(self, x):
        x = self.point(x)
        ends = [a * b for a in (self.lo, self.hi) for b in (x.lo, x.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = self.point(x)
        assert x.lo * x.hi > 0
        return self * Interval(1 / x.hi, 1 / x.lo)

    def __rtruediv__(self, x):
        return self.point(x) / self

    def sqrt(self):
        grid = 10**60
        a = isqrt(floor(self.lo * grid**2))
        b = isqrt(floor(self.hi * grid**2))
        return Interval(F(a, grid), F(b + 1, grid))

    def __str__(self):
        # Outward decimal display even when the interval is very narrow.
        scale = 10**37
        return f'[{floor(self.lo * scale)}, {ceil(self.hi * scale)}] / 10^37'


def root(x):
    return Interval.point(x).sqrt()


S, R = F(51, 100), F(32, 100)
N_BITS = 2**800 + 37
MB = N_BITS.bit_length()


def degree(coeff):
    a, b = 1, 2
    while b**3 * MB < coeff**3 * N_BITS:
        b *= 2
    while a + 1 < b:
        mid = (a + b) // 2
        if mid**3 * MB < coeff**3 * N_BITS:
            a = mid
        else:
            b = mid
    return max(3, b + (b % 2 == 0))


def old_geometry(b, k, H, x, g, near, algebraic, xi, q, eps, local, v):
    ro = 1 / (3*k*b)
    margins = {
        'internal rational progression': (15-33*x)/32,
        'top rational progression': (F(1, 2)-eps)*(1-H)-(1+eps)*x,
        'coefficient root cushion': 2*H-(2+R if local else 3)*x,
        'G.57 height': F(15, 4)-(1+2*H)/(k*k*k),
        'raw value height': F(1, 2)-H,
        'top child and width': (1-q)*H,
        'largest internal width': H-S*x,
        'width above child at base': g-1,
        'rational unit mask': b-ro/v,
        'rational variance': (2*g-1)*b-ro*(1+S*x),
        'endpoint': 2*H/(k*k*k)+g*b/k,
        'separate period': (15*(1+2*H+g*b*k*k)-33)/(32*k*k*k),
        'near slope': R*(g+(1+2*H)/(k*k*b))-S,
        'point floor': 36*k/25-algebraic-xi,
        'joint floor': 25*k/12-near-xi,
    }
    for name, value in margins.items():
        interval = Interval.point(value)
        assert interval.lo > 0, name
        print('old-margin', name, dec(interval.lo))


def prices(k, b, H, q, v_inv, xi):
    ro = 1/(3*k*b)
    g = (b+3*xi+ro*(1+2*H+v_inv))/(2*b-k/3)
    top = k/(3*q)
    far = k*S/(3*R)
    near = k*g/3 + (1+2*H)*ro
    fees = {
        'top raw': top+ro,
        'far raw': far+ro*(1+S*q*H),
        'near raw': near+ro*v_inv,
        'near recognition': near,
        'far recognition': far+F('2.01')*root(2*R*q*H/(3*k)),
    }
    return g, fees


def init_contact(c):
    sqrt2 = root(2)
    b = (c-root(c*c-8*root(c)/3))/2
    t = root((4-2*sqrt2)*root(c)/3)
    j = c-b
    return b, j, t, j-2/(9*t*t)-2*sqrt2*t/3


def contact():
    lo, hi = map(F, ['1.946427657089792', '1.946427657089793'])
    for value, sign in [(lo,-1), (hi,1)]:
        residual = init_contact(Interval.point(value))[3]
        assert (sign*residual).lo > 0
        print('contact residual at', dec(value), residual)
    # Sharpen the zero enclosure without any approximate root solving.
    a, z = lo, hi
    for _ in range(49):
        mid = (a+z)/2
        residual = init_contact(Interval.point(mid))[3]
        if residual.hi < 0:
            a = mid
        else:
            assert residual.lo > 0
            z = mid
    c = Interval(a, z)
    b, j, t, _ = init_contact(c)
    k, h = root(2/c), root(2)-1
    q = F('.70')
    print('contact isolator', c)
    print('contact b,j,T,k', *(str(u) for u in (b,j,t,k)))
    deriv = 2*root(2)/3-4/(9*t*t*t)
    slope = -1-deriv*(c-2*b)/t
    flat = 2/(9*(c*c/2-4*root(c)/3))
    assert deriv.hi < 0 and slope.hi < F('-.94') and flat.lo > hi
    print('P prime, tangent slope, flat lower', deriv, slope, flat)
    # c^(3/4) cubic sign pattern in descending powers.
    D = root((4-2*root(2))/3)
    A, B = 2/(9*D*D), 2*root(2)*D/3
    coeffs = (B, A-B*B-F(2,3), -2*A*B, -A*A)
    assert coeffs[0].lo > 0 and all(x.hi < 0 for x in coeffs[1:])
    g, fees = prices(k,b,h,q,0,0)
    fees['top recognition'] = k/(3*q)+t*root(q)
    old_geometry(b,k,h,q*h,g,j,j,0,q,F(1,512),True,2**65)
    for name in ('top recognition','top raw','far raw','far recognition'):
        gap = j-fees[name]
        assert gap.lo > 0
        print('limiting headroom', name, dec(gap.lo))
    assert (c-35*b/17).lo > 0 and (j-root(2)*t).lo > 0
    aux = 4/(3*b*j)
    bottom, slope_g = 3*j/(2*aux), 9*j/(4*aux)
    guards = {
        'bottom width':bottom-1, 'slope >1':slope_g-1, 'slope <2':2-slope_g,
        'bottom area derivative':2*c/j-1, 'period':15*(1+bottom*b*aux*aux)-33,
        'G.57':F(15,4)-1/(aux*aux*aux), 'mask':b-j/4,
        'radius':8*b-3*j/2, 'point floor':36*aux/25-3*j/4,
        'joint floor':25*aux/12-j,
    }
    for name, gap in guards.items():
        assert gap.lo > 0
        print('limiting auxiliary margin', name, dec(gap.lo))


def check_old_integers(b, k, H, z, x, xi, v, eps, g, fees, eb, d, da, nu, local):
    high, low = F(N_BITS, d), F(N_BITS-1, d)-1
    first = floor(x*high)
    stop = isqrt(d)*eb
    excess_max = first-eb
    assert excess_max > stop+1
    depths = []
    for i in (1,2,v//8,v//2,v-1,v):
        E = floor(x*high*F(i*i,v*v))-eb
        assert E > 0
        depth = 1
        while E:
            w, child = ceil(g*eb+S*E), eb+floor(R*E)
            assert w > child+6 and (2*w-eb-E)*k > (fees['near raw' if E<=stop else 'far raw']+2*xi)*d*MB
            depth += 1
            E = child-eb
        depths.append(depth)
    second = eb+floor(R*excess_max)
    budget = (2*first+second) if local else 3*first
    # Deliberately round sigma down here and the moment cushion up.
    cushion = 20*(depths[-1]+nu+12)**6*d*MB
    assert 2*floor(H*low)-budget > cushion
    assert 4*isqrt(da)*eb > 3*ceil(v*eb)+20*(depths[-1]+nu+12)**6*da*MB
    if local:
        assert 2*ceil(H*high)+10*MB < 3*first
    f = 1-F(1,2*v)
    assert min(f*z*high-H*high, f*z*high-x*high, 2*H*low-z*high,
               (1-f)*z*high, (H*low-x*high), f*z*high) > 8*v*v
    assert (F(1,2)-eps)*(low+H*low-z*high)-(1+eps)*x*high > 4
    assert g*eb+S*excess_max+1 < H*low and H*high+2+F(15,4)*d*d*MB/d < F(N_BITS-1,2*d)
    for left,right,cutoff,region in ((1,stop,v,'near raw'),(stop+1,excess_max,1,'far raw')):
        rational = (1+(g*eb+S*right+2)/low)/(3*k*b*cutoff)
        for E in (left,right):
            # This fractional-linear upper bound has its extrema at the endpoints.
            point = k*((1+2*H)*high+40*(d+MB)+d*(g*eb+S*E+1))/(3*d*(eb+R*E-1))
            assert point+rational < fees[region]+xi
    print('integer old depths', *depths, 'root surplus bits after moment cushion', 2*floor(H*low)-budget-cushion)


def witness(local):
    if local:
        C,b,k,T,q,l,xi = map(F, ('1.946427657089793','.842642213371009990601261',
            '1.013668298044794996773370','.738131251976306480604599','.70',
            '.707106781186547524401','1e-22'))
        m, mesh, depth = 2**65, 10**25, 112
    else:
        C,b,k,T,q,l,xi = map(F, ('1.94643271','.84263054603','.99834919867',
            '.73802843194','.659973337','.7071067812','1e-12'))
        m, mesh, depth = 2**34, 10**16, 59
    print('\nWITNESS', dec(C), 'bands and cutoff', m)
    v = m
    d = degree(k)
    eb = ceil(b*d*MB/k)
    J = C-b-2*xi
    ka = 4/(3*b*J)
    da = degree(ka)
    R_a = 1/(3*b*ka)
    assert 4*R_a == J and 2*l*l > 1
    slope, intercept = 3*(J-R_a)/ka, -3*R_a/ka
    assert 1 < slope < 2
    gridpos = mesh
    minima = {}
    for i in range(depth+1):
        y = F(gridpos,mesh)
        width = slope*y+intercept
        if y == v:
            assert i == depth
            parent, debit, role = y, 2*y, 'entry'
        else:
            assert i < depth
            nextpos = min(mesh*v, floor(mesh*(width-xi)), floor(mesh*(2*width-(J+3*xi)/b)))
            assert gridpos < nextpos
            gridpos = nextpos
            parent = debit = F(nextpos,mesh)
            role = f'ideal-{i+1}'
        price = (ka*width/3+R_a)/y
        cost = b+2*xi+price+R_a
        assert cost == C
        area = (2*width-debit)*b
        margins = {'area after both slacks':area-price-R_a-2*xi,
                   'variance':area-R_a, 'period':(15*width*b/ka-18/ka**3)/32,
                   'endpoint':width*b/ka, 'width separation':width-parent,
                   'parent ratio':2-parent/y, 'width ratio':2-width/y,
                   'point floor':36*ka/25-price-xi, 'joint floor':25*ka/12-J-xi,
                   'radius':8*b*y-2*price, 'unit mask':b-R_a, 'G.57':F(15,4)-1/ka**3}
        for name, val in margins.items():
            assert val > 0
            if name not in minima or val < minima[name][0]:
                minima[name] = val,role
        assert margins['area after both slacks'] >= xi
        w, child, upper = (ceil(t*eb) for t in (width,y,parent))
        charged = upper + (child if role=='entry' else 0)
        mlo, mhi = F(N_BITS-1,da)-1, F(N_BITS,da)
        sigma = 4*isqrt(da)*eb
        assert 2*w-charged-ceil((J+xi)*da*MB/ka) > xi*da*MB/ka
        assert w > upper+6 and w+4 < mlo and sigma < mlo
        assert sigma > 2*w+3*ceil(v*eb)+100*MB
        height = mhi+sigma+32*(da+MB)
        assert height < F(15,4)*da*da*MB and 2*(height+da*w)<N_BITS-1
        assert ka*(height+da*w)/(3*da*child)+R_a*(1+(w+1)/mlo) < J+xi
        assert 15*(mlo+da*(w-1)-16*(charged+da+MB)) > 33*(mhi+3*w+charged)+32*da
        print('box',role,'child',y,'parent',parent,'width',width,'raw',cost)
    for name,(val,role) in minima.items():
        print('minimum', name, role, dec(val))
    tau = 2*l
    # Sum w_i^2 A_i = 2/3, with each interior mass set by equal tail charges.
    step = T/m
    interior = 3*tau*step
    last = (F(2,3)-step**2*interior*F((m-1)*m*(2*m-1),6))/T**2
    assert last > 0
    shape = b+xi+((m-1)*interior+last)/3
    screen = b+xi+last/3+tau*T
    assert screen-shape == tau*step
    assert screen == b+xi+2/(9*T*T)+tau*T*(F(2,3)+F(1,2*m)-F(1,6*m*m))
    z = 3*k*T*T/2
    H = (F(1,2)+F(1,100*m))*z
    x = q*H
    eps = F(1,512 if local else 32)
    g,fees = prices(k,b,H,q,F(1,v),xi)
    fees['top recognition'] = k/(3*q)+tau*root(2*x/(3*k))
    assert (2*g-1)*b-fees['near raw'] == 3*xi
    assert max(fees['top raw'],fees['far raw']) < fees['near raw']
    assert max(k/(3*q),k*S/(3*R)) < fees['near recognition']
    old_geometry(b,k,H,x,g,fees['near raw'],fees['near recognition'],xi,q,eps,local,v)
    print('minimum top own area', dec((2*H-z)/m**2))
    assert max(H,x)<(1-F(1,2*m))*z<z<2*H
    print('old g and auxiliary k',g,ka)
    rows = {'private screen':screen, 'initial shape draws':shape,
            'all auxiliary raw':C, 'base sieve':b, 'field and probe setup':F(0),
            'small-divisor race':F(0),'retained probe signs':b,'expanded signs':2*b,
            'registration and sparse sorting':b,'tree admissions':b+xi,
            'dense assembly':2*b,'sparse dependence':2*b,'products and roots':35*b/17}
    rows.update({name:b+2*xi+val for name,val in fees.items()})
    ranking = sorted(((key,Interval.point(val)) for key,val in rows.items()),
                     key=lambda entry:entry[1].hi, reverse=True)
    for (name,val),(_,below) in zip(ranking,ranking[1:]):
        assert val.lo >= below.hi or val == below
    for name,val in ranking:
        print('rank',name, val.lo if val.lo==val.hi else str(val),
              'value',dec(val.hi),'headroom',dec(C-val.hi))
    assert ranking[0][0]=='all auxiliary raw'
    assert ranking[1][0]==('private screen' if local else 'top recognition')
    check_old_integers(b,k,H,z,x,xi,v,eps,g,fees,eb,d,da,depth,local)
    # Check the first private band at the geometry fixture's length as well.
    z_first = z/m**2
    E_first = floor(z_first*N_BITS/d)
    L_first = floor(z_first*(interior/k)*((N_BITS-1)//2-2))
    slots = ceil(F(L_first,E_first))
    slot_bits = slots.bit_length()
    padded = slots+ceil(F(slots,slot_bits))
    excess = padded*E_first-L_first
    span = 1+floor(F(2*(excess+padded),padded))
    assert span > E_first//(2*m)
    print('first private band at geometry fixture: FAIL, slot bits',slot_bits,
          'required/available width',dec(F(span,E_first//(2*m))))
    s = 2**(73 if local else 42)
    zb, ab = 2*m.bit_length()+1,m.bit_length()
    assert z/m**2 > F(1,2**zb) and min(last,interior)/k > F(1,2**ab)
    assert z*max(last,interior)/k <= 1 and F(1,2)<k<2
    assert s//4 > (s+1).bit_length()+3 and s-zb-ab>6
    assert s//2-zb-1 > (12*m).bit_length() and s//4-ab-3 > 24*m
    print('symbolic private guards at log2(n)',s,'gain over r18',F(389287,200000)-C)


def finite_groups():
    configs = [[],[(5,2)],[(5,2),(7,3)],[(5,2),(5,2)],[(5,2),(5,4)]]
    counts = []
    for parents in configs:
        eqs = [(3,1)]+parents
        count = sum(all((x*x+a*x+b)%p == 0 for p,x in eqs)
                    for a,b in product(range(105),repeat=2))
        counts.append(count)
    assert counts == [3675,735,105,735,147]
    print('CRT counts out of 11025',*counts)
    for rows in product(range(4),repeat=4):
        public_span = {0,rows[0],rows[1],rows[0]^rows[1]}
        private_sums = [0,rows[2],rows[3],rows[2]^rows[3]]
        private_masks = sum(total in public_span for total in private_sums)
        rank_all = len({u^v for u in public_span for v in private_sums}).bit_length()-1
        rank_public = len(public_span).bit_length()-1
        assert private_masks == 2**(2-rank_all+rank_public)
    for n,omega in [(45,2),(105,3)]:
        squares = {h*h%n for h in range(n) if gcd(h,n)==1}
        for value in squares:
            fibre = [h for h in range(n) if h*h%n==value]
            for comparison in fibre:
                # Multiply both sides by a fixed public unit root.
                for u in (1,2,8):
                    splits = sum(1<gcd(u*(h-comparison),n)<n for h in fibre)
                    assert len(fibre)==2**omega and splits==len(fibre)-2
        print('all unit square fibres',n,len(squares),'proper splits per fibre',2**omega-2)
    print('binary projection counts: 256 matrices')


if __name__ == '__main__':
    for revised in (False,True):
        witness(revised)
    contact()
    finite_groups()
