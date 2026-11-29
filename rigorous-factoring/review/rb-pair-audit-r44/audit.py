"""Independent certificate for the §49 witness and its two-timer exclusion."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor, isqrt

C, c, b, kap, T, xi, timer = map(F, (
    "1.9431417", "1.9431365", ".85058", "1.00508", ".73778", "1e-8", "1.94326"))
m, v = 2**18, 2**20
L = F(9, 4)
binary = 2**72


def sqrt_bracket(q):
    i = isqrt(floor(q * binary**2))
    return F(i, binary), F(i+1, binary)


def first_integer(upper, holds):
    """Least nonnegative integer meeting a monotone predicate, with checked endpoints."""
    left = 0
    assert not holds(left) and holds(upper)
    while upper-left > 1:
        mid = (upper+left)//2
        if holds(mid):
            upper = mid
        else:
            left = mid
    return upper


def print_value(label, value):
    print(f"{label}: {value}  ({float(value):.15g})")


def private(charges):
    step = T/m
    price = F("1.414214")
    e = price*step
    supports = (range(1, 198237), range(205103, 259159))
    tails, ceilings = [], []
    for side, (share, indices) in enumerate(zip((F(".435337"), F(".564663")), supports), 1):
        mu = share - 2*L*e*step**2*sum(i*i for i in indices)
        assert 0 < mu < share
        rebate = mu/(2*L*T*T)
        u = F(first_integer(2**30, lambda h: F(h, 2**30)**3 >= mu), 2**30)
        assert (u-F(1, 2**30))**3 < mu < u**3
        for label, val in (("size", mu), ("terminal rebate", rebate), ("cube ceiling", u)):
            print_value(f"side {side} {label}", val)
        tails.append(rebate)
        ceilings.append(u)
    left = sum(map(len, supports))
    unpaid = sum(tails)
    P = left*e+unpaid
    z = 3*kap*T**2/2
    assert 3*P/kap-1/z > 2 and price**2 > 2
    print_value("position surplus over omega bound", 3*P/kap-1/z)
    charges["draw and decode"] = b+xi+P
    charges["small-divisor guard"] = F("2.01")*T
    charges["admission"] = b+xi
    assert timer-F(7773, 4000) == F(1, 100000)
    for side, (indices, tail, u) in enumerate(zip(supports, tails, ceilings), 1):
        # A lower test on group i costs i*e. Credit the current group only after the test.
        coefficients = Counter()
        for i in indices:
            coefficients[left+i] += 1
            left -= 1
        assert len(coefficients) == 1
        key, = coefficients
        charges[f"side {side} lower ({len(indices)} rows)"] = b+xi+unpaid+key*e
        charges[f"side {side} residual"] = b+xi+unpaid+left*e+timer*u
        unpaid -= tail
    assert left == unpaid == 0


def old_field(charges):
    z = 3*kap*T*T/2
    H = (F(1, 2)+F(1, 100*m))*z
    x = F(".71437")*H
    s, r = F(".51"), F(".32")
    R = 1/(3*kap*b)
    # Solve base area equality (2g-1)b = near point + R/v + 3xi.
    g = (b+3*xi+(1+2*H+F(1, v))*R)/(2*b-kap/3)
    regimes = {
        "near": (kap*g/3+(1+2*H)*R, R/v, 0),
        "far": (kap*s/(3*r), (1+s*x)*R, F("2.01")*sqrt_bracket(2*r*x/(3*kap))[1]),
        "top": (kap*H/(3*x), R, F("1.414214")*sqrt_bracket(2*x/(3*kap))[1])
    }
    joint = max(p+rational for p, rational, _ in regimes.values())
    point = max(p for p, _, _ in regimes.values())
    for name, (p, rational, recog) in regimes.items():
        charges[f"old {name} raw"] = b+2*xi+p+rational
        charges[f"old {name} recognition"] = b+2*xi+p+recog
    old = {
        "area after allowances": (2*g-1)*b-joint-2*xi,
        "width separation": g-1, "moving width slope": s-r, "moving area slope": 2*s-1,
        "variance": (2*g-1)*b-(1+s*x)*R, "unit mask": b-R/v,
        "point monotonicity": r*(g+(1+2*H)/(kap**2*b))-s,
        "fixed top dominates internal width": H-s*x,
        "G.17": (255*(1-H)-513*x)/512, "G.12": (15-33*x)/32,
        "G.32": 2*H/kap**3+b*g/kap, "G.38": (15*(1+2*H+g*b*kap**2)-33)/(32*kap**3),
        "height": F(15, 4)-(1+2*H)/kap**3, "raw size": F(1, 2)-H,
        "three roots": 2*H-(2+r)*x, "individual top area": (2*H-z)/m**2,
        "incoming top area": (2*H-x)/m**2, "point floor": 36*kap/25-point-xi,
        "joint floor": 25*kap/12-joint-xi}
    for key, val in old.items():
        assert val > 0
        print_value(f"old {key}", val)
    assert old["area after allowances"] == xi
    return H, x


def odd_degree(n, coeff):
    target = ceil(n*coeff**3/n.bit_length())
    d = first_integer(2**((target.bit_length()+2)//3), lambda i: i**3 >= target)
    return d if d%2 else d+1


def auxiliary(charges, H, x):
    J = C-b-2*xi
    k = 4/(3*b*J)
    R = 1/(3*b*k)
    y = F(1)
    minima = {}
    n = 2**800+37
    mb = n.bit_length()
    d, da = odd_degree(n, kap), odd_degree(n, k)
    eb = ceil(b*d*mb/kap)
    mlo, mhi = F(n-1, da)-1, F(n, da)
    sigma_bits = 4*isqrt(da)*eb
    head = mhi+sigma_bits+32*(da+mb)
    idx = 0
    print_value("auxiliary degree coefficient", k)
    assert head < F(15, 4)*da**2*mb
    while True:
        g = (3/k)*((J-R)*y-R)
        entry = y == v
        if entry:
            h = y
        else:
            idx += 1
            grid = 10**12
            # An integer parent must meet both upper bounds. Clip only after flooring.
            h = F(min(v*grid, floor(grid*(g-xi)), floor(grid*(2*g-(J+3*xi)/b))), grid)
            assert y < h and idx < 100
        debit = h+y if entry else h
        p = (k*g/3+R)/y
        assert p+R == J and R == J/4
        raw = b+2*xi+p+R
        assert raw == C
        margin = (2*g-debit)*b-J-2*xi
        print("box", "entry" if entry else idx, y, h, g, debit, raw, margin)
        guards = {"area": margin, "rational variance": (2*g-debit)*b-R,
                  "unit mask": b-R, "width minus parent": g-h,
                  "width ratio": 2*y-g, "parent ratio": 2*y-h,
                  "radius": 8*b*y-2*p, "height": F(15, 4)-1/k**3,
                  "G.32": b*g/k, "G.38": (15*(1+b*g*k*k)-33)/(32*k**3),
                  "point floor": 36*k/25-p-xi, "joint floor": 25*k/12-J-xi}
        for key, val in guards.items():
            assert val > 0
            minima[key] = min(minima.get(key, (val, idx)), (val, idx))
        width, parent, child = map(lambda t: ceil(t*eb), (g, h, y))
        actual = parent+child if entry else parent
        assert width-parent > 6 and max(width,v*eb)+3 < mlo
        assert 3*v*eb+2*width+100*mb < sigma_bits < mlo
        assert 2*(head+da*width) < n-1
        low = mlo+da*(width-1)-16*(actual+mb+da)
        high = mhi+3*width+actual+8
        assert low > high and 15*low > 33*high+32*da
        finite_point = k*(head+da*width)/(3*da*child)
        assert finite_point < p+xi and finite_point+R*(1+(width+1)/mlo) < J+xi
        scale = da*mb/k
        assert 2*width-actual-ceil((J+xi)*scale) > xi*scale
        if entry:
            break
        y = h
    assert idx == 38 and minima["area"][0] > xi
    for key,(value, idx_min) in minima.items():
        print_value(f"auxiliary minimum {key} (level {idx_min})", value)
    charges["38 ideal searches and rational entry"] = raw
    charges["auxiliary algebraic opportunities incl. tests"] = b+2*xi+p
    # Highest old path has the most active levels, by monotonicity of floor.
    first = floor(x*F(n, d))
    excess = first-eb
    depth = 1
    while excess:
        excess = 8*excess//25
        depth += 1
    moment = (depth+2+38+10)**3
    old_lo = F(n-1, d)-1
    second = eb+8*(first-eb)//25
    assert 2*floor(H*old_lo)-2*first-second > 20*moment**2*d*mb
    assert sigma_bits > 3*v*eb+20*moment**2*da*mb
    print("finite rounded auxiliary boxes, max old depth, moment", idx+1, depth, moment)


def capacity_cover():
    a = c
    # Factor x^3 out of (121). u=x^2/(A*a^3) obeys the SAME cubic on every base cell.
    def stationarity(u):
        return L*(5*u+7*u**2+3*u**3)-3/a**3
    top = first_integer(binary, lambda i: stationarity(F(i, binary)) >= 0)
    ul, uh = F(top-1, binary), F(top, binary)
    assert L*a**3*uh*(1+uh)**2 < 1  # x+d0*x^3 is below h at the stationary point.
    factor = 1/a**3 - L*(ul+ul**2+ul**3/3)
    assert factor > 0
    def capacity(A, room):
        xhi = sqrt_bracket(A*a**3*uh)[1]
        peak = xhi**3*factor
        def enough(i):
            y = F(i, binary)
            return y**3 >= A*a**3*(room-y)
        last = F(first_integer(2*binary, enough), binary)
        return peak+(L/3+1/a**3)*last**3

    single_cutoff = 2*L*c*(c*c/2-4*sqrt_bracket(c)[0]/3)
    print_value("cutoff one size upper", F(ceil(single_cutoff*10**12), 10**12))
    assert single_cutoff < 1
    for parts in (2, 3):
        stack = [(F(0), c, 0)]
        leaves = []
        failed = 0
        worst = F(0)
        while stack:
            lo, hi, depth = stack.pop()
            centre = min(max(c/2, lo), hi)
            product = centre*(c-centre)
            if 9*product**2 <= 4*c:
                failed += 1
            else:
                rate = 9*product-3*sqrt_bracket(2*c)[0]
                assert rate > 0
                bound = capacity(rate, c-lo)
                if bound >= 1:
                    assert depth < 32
                    edges = [lo+(hi-lo)*F(i, parts) for i in range(parts+1)]
                    stack.extend((p,q,depth+1) for p,q in zip(edges, edges[1:]))
                    continue
                if bound > worst:
                    worst, worst_interval = bound, (lo, hi)
            leaves.append((lo, hi))
        ordered = sorted(leaves)
        assert ordered[0][0] == 0 and ordered[-1][1] == c
        assert all(p[1]==q[0] for p,q in zip(ordered, ordered[1:]))
        ceiling = ceil(worst*10**12)
        print("base partition", parts, "area leaves", failed, "capacity leaves", len(leaves)-failed,
              "ceiling in 1e-12", ceiling, "worst interval", *worst_interval)
        if parts == 2:
            assert failed == 12 and len(leaves) == 28 and ceiling <= 999999975187


def discrete_test():
    # DP on exact tick endpoints. Each ordinary edge covers one tick.
    # First timer may jump to any earlier end; the last edge must be a timer.
    ticks, j, A, a = 160, F("1.09"), F("2.45"), F("1.94315")
    d = j/ticks
    ordinary, one = [F(0)], [F(0)]
    def timed(i, end):
        return min((i*d/a)**3, (end-i)*d*A)
    for end in range(1,ticks+1):
        i = end-1
        gain = d*min(A, L*(i*d)**2)
        ordinary.append(ordinary[i]+gain)
        one.append(max(one[i]+gain, max(ordinary[t]+timed(t,end) for t in range(end+1))))
    for name, prior, expected in (("one", ordinary, F(3924251724709, 4096000000000)),
                                  ("two", one, F(8073561816903, 8192000000000))):
        optimum = max(prior[t]+timed(t,ticks) for t in range(ticks+1))
        assert optimum == expected
        print_value(f"discrete optimum ({name})", optimum)


if __name__ == "__main__":
    charges = {"field setup and short probes": F(0), "table, sort and retained probes": b,
               "expanded signs, assembly and kernel": 2*b, "products and integral roots": 35*b/17}
    private(charges)
    auxiliary(charges, *old_field(charges))
    ranked = sorted(charges, key=charges.get, reverse=True)
    assert charges[ranked[0]] == C and ranked[1] == "side 2 residual"
    for key in ranked:
        print_value(key, charges[key])
    gap = C-charges[ranked[1]]
    assert gap > F(8,10**8)
    print_value("runner-up headroom", gap)
    print_value("r43 reduction", F(38863,20000)-C)
    print_value("interval width", C-c)
    capacity_cover()
    discrete_test()
