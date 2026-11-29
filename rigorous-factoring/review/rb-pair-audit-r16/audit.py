"""Independent r16 certificate. Exact rational bounds; decimals are for display only."""

from collections import Counter
from fractions import Fraction as F
from math import ceil, floor, gcd, isqrt

C, b, kappa, T, v = map(F, ("1.96", ".82", "1.105", ".651", "5.10"))
xi, ell, slope, shrink, top_ratio = map(F, (".0001", ".70711", ".51", ".32", ".64"))
m = 4096
J = C - b - 2 * xi
rows = {}
n = 2**800 + 37
mb = n.bit_length()


def radical_bounds(x):
    den = 1 << 120
    a = isqrt(floor(x * den**2))
    return F(a, den), F(a + 1, den)


def degree(k):
    """Least odd d with d cubed times mb at least k cubed times n."""
    target = ceil(k**3 * n / mb)
    lo, hi = 1, 1 << ((target.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 < target:
            lo = mid
        else:
            hi = mid
    return hi + (hi % 2 == 0)


d = degree(kappa)
eB = ceil(b * d * mb / kappa)


def auxiliary(k, g, w, y, forced):
    """w and y are rational and algebraic output cutoffs; forced lists separate primes."""
    da = degree(k)
    assert (da - 2)**3 * mb < k**3 * n <= da**3 * mb
    rational = 1 / (3 * k * b * w)
    point = (k * g / 3 + 1 / (3 * k * b)) / y
    joint = point + rational
    area = b * (2 * g - sum(forced))
    mean = area - joint - 2 * xi
    endpoint = g * b / k
    period = (15 * endpoint - 18 / k**3) / 32
    assert min(mean, area - rational, b - rational, endpoint, period,
               F(15, 4) - 1 / k**3, 36*k/25 - point - xi, 25*k/12 - joint - xi) > 0
    # Finite integer witness. Bound the M log on both sides without constructing N.
    scale = F(da * mb, k)
    log_m_hi = F(n, da)
    log_m_lo = (n - 1) // da - 1
    width, algebraic_cut = ceil(g * eB), ceil(y * eB)
    sigma = 4 * isqrt(da) * eB
    debits = sum(ceil(f * eB) for f in forced)
    assert width > eB + 6 and 2 * width - debits > (joint + 2*xi) * scale
    assert sigma > 2*width + 3*max(ceil(f*eB) for f in forced) + 100*mb
    assert log_m_hi + sigma + da + 40*mb < F(15, 4) * da**2 * mb
    value = log_m_hi + sigma + da*width + da + 40*mb
    assert 2*value < n-1
    upper_joint = k*value/(3*da*algebraic_cut) + rational*(1+(width+1)/log_m_lo)
    assert upper_joint < joint + xi/2
    assert 15*(log_m_lo+da*(width-1)) > 33*(log_m_hi+3*width+debits) + 32*da
    return joint, mean, period, endpoint


def banks():
    w = F(1)
    lower_means, lower_periods = [], []
    for i in range(1, 31):
        inv_k = 3*b*J*w/(2*(1+w))
        g = 3*J*inv_k/2
        parent = F(floor((2*g - (J+3*xi)/b) * 10**8), 10**8)
        assert w < parent and g > 1 and 2*g > parent
        joint, mean, period, _ = auxiliary(1/inv_k, g, w, F(1), [parent])
        assert joint == J and mean >= xi
        lower_means.append(mean)
        lower_periods.append(period)
        print("ordinary", i, "child", w, "parent", parent, "mean", mean, "G.38", period)
        w = parent
    print("ordinary minima", min(lower_means), min(lower_periods))
    assert w == F("1.42230357")
    rows["ordinary raw (30 equal allowances)"] = b + J + 2*xi
    specs = (
        ("1.65", "1.36", "1.15", "2.200", "1.375"),
        ("2.40", "1.45", "1.04", "2.620", "1.457"),
        ("3.65", "1.66", ".95", "3.656", "1.666"),
        ("4.65", "1.84", ".90", "4.661", "1.850"),
        ("5.10", "1.91", ".88", "5.113", "1.924"),
    )
    for i, spec in enumerate(specs, 1):
        u, h, k, entry, cleanup = map(F, spec)
        assert 1 < h < w < u < entry and h < cleanup
        assert ceil(h*eB) < ceil(w*eB) < ceil(u*eB) < ceil(entry*eB)-6
        assert ceil(h*eB) < ceil(cleanup*eB)-6
        for role, g, y, forced in (("entry", entry, h, [u, h]), ("cleanup", cleanup, F(1), [h])):
            joint, mean, period, endpoint = auxiliary(k, g, w, y, forced)
            name = f"bridge {i} {role}"
            rows[name] = b + joint + 2*xi
            print(name, "mean", mean, "G.38", period, "G.32", endpoint)
        w = u
    assert w == v


def original_field():
    step = T / m
    upper = F(1, 2) + F(1, 100*m)
    tau = 2 * ell
    assert 2 * ell**2 > 1
    nodes = [i*step for i in range(1, m+1)]
    mass = 3*tau*step
    last = (F(2, 3) - sum(w*w for w in nodes[:-1])*mass)/T**2
    assert last > 0
    prices, top_slacks = set(), []
    previous = 0
    frac = 1 - F(1, 2*m)
    ml_lo, ml_hi = (n-1)//d-1, F(n, d)
    for i, w in enumerate(nodes, 1):
        z = 3*kappa*w**2/2
        width, child = upper*z, top_ratio*upper*z
        top_slacks.append(2*width-z)
        assert max(previous, width, child) < frac*z < z < min(2*width, 1)
        assert 15*(1+width-z) > 33*child
        assert ceil(previous*ml_hi)+3 < floor(frac*z*ml_lo)
        assert ceil(width*ml_hi)+6 < floor(frac*z*ml_lo)
        assert ceil(z*ml_hi)+3 < 2*floor(width*ml_lo)
        assert eB < floor(child*ml_lo) < ceil(child*ml_hi)+6 < floor(width*ml_lo)
        prices.add(b+xi+((m-i)*mass+last)/3+tau*w)
        previous = z
    assert len(prices) == 1
    rows["private screens (4096 equal)"] = prices.pop()
    rows["shape draws"] = b + xi + ((m-1)*mass+last)/3
    print("top min own area", min(top_slacks), "last mass", last)
    # At this separate n=2^s the bounds E >= z_min sqrt(n)/2 and
    # t >= min(alpha) n^(1/4)/8 imply the finite slot inequalities.
    bits_exponent = 2**20
    assert 3*kappa*step**2/2 > F(1, 2**26)
    assert min(mass, last)/kappa > F(1, 2**14)
    assert bits_exponent//2-27 > (12*m).bit_length()
    assert bits_exponent//4-17 > 24*m
    print("all private bands satisfy slot span bounds at n=2^(2^20)")
    H = upper*previous
    x = top_ratio*H
    R = 1/(3*kappa*b)
    g = (b + R*(1+2*H+1/v) + 3*xi)/(2*b-kappa/3)
    point_near = kappa*g/3 + (1+2*H)*R
    point_far = kappa*slope/(3*shrink)
    point_top = kappa/(3*top_ratio)
    near = point_near+R/v
    far = point_far+R*(1+slope*x)
    top = point_top+R
    ahead = b + 2*xi
    for name, joint, point, recognition in (
        ("near", near, point_near, 0),
        ("far", far, point_far, F("2.01")*radical_bounds(2*shrink*x/(3*kappa))[1]),
        ("top", top, point_top, tau*radical_bounds(2*x/(3*kappa))[1]),
    ):
        rows["old "+name+" raw"] = ahead + joint
        rows["old "+name+" recognition"] = ahead + point + recognition
    guards = {
        "near residual after two allowances": (2*g-1)*b-near-2*xi,
        "width": g-1, "mask": b-R/v, "G.12": (15-33*x)/32,
        "G.17 conservative": (15*(1-H)-33*x)/32,
        "G.32": 2*H/kappa**3+g*b/kappa,
        "G.38": (15*(1+2*H+g*b*kappa**2)-33)/(32*kappa**3),
        "G.57": F(15,4)-(1+2*H)/kappa**3,
        "raw guard": F(1,2)-H, "root padding": 2*H-3*x,
        "width ceiling": H-slope*x,
        "negative near ratio derivative": shrink*(g+(1+2*H)/(kappa**2*b))-slope,
        "area minus far rational loss": (2*g-1)*b-R*(1+slope*x),
        "point floor": 36*kappa/25-max(point_top,point_far,point_near)-xi,
        "joint floor": 25*kappa/12-max(near,far,top)-xi,
    }
    assert guards["near residual after two allowances"] == xi
    assert min(guards.values()) > 0 and max(far,top) < near
    assert shrink < slope and 2*slope > 1
    for name, margin in guards.items():
        print("old", name, margin)
    transition = isqrt(d)*eB
    def advance(excess):
        width = ceil(g*eB+slope*excess)
        child = eB+floor(shrink*excess)
        assert child+6 < width <= ceil(H*ml_hi) and child < eB+excess
        actual_point = kappa*(ml_hi+2*ceil(H*ml_hi)+d*width+d+40*mb)/(3*d*child)
        actual_rat = R*(1+(1+width)/ml_lo)
        if excess <= transition:
            actual_rat /= v
            bound = near
        else:
            bound = far
        assert actual_point + actual_rat < bound + xi
        assert 2*width-eB-excess > (bound+2*xi)*d*mb/kappa
        return child-eB
    for excess in (1,2,transition-1,transition,transition+1):
        advance(excess)
    depths = []
    for i in (1,2,m//8,m//2,m-1,m):
        excess = floor(x*ml_hi*i*i/(m*m))-eB
        depth = 1
        while excess > 0:
            excess = advance(excess)
            depth += 1
        depths.append(depth)
    print("finite old path depths", depths)
    ny = 1 + ceil(v*eB)
    radicand = ny * ny.bit_length()
    ky = 1 + isqrt(radicand-1)
    batch_exp = ceil(F(101,100)*ky)
    assert (ky-1)**2 < radicand <= ky**2 and ky+batch_exp < xi*d*mb/kappa
    print("finite H.5 and H.14", ky, batch_exp)


def lower_exclusion():
    budget, a, D = map(F, ("1.955", ".824", "5.85"))
    assert 9*a*a*(budget-a)**2 < 4*budget and a < budget/2 < 3*a/2
    # Include programs whose cutoffs never grow above one.
    width2 = budget**2/2 - 4*radical_bounds(budget)[0]/3
    assert 0 < width2 < F(1,20) and 2/(9*width2) > budget
    L = 9*a*(budget-a)**2
    e = 1/(F(11,5)+1/D)
    A, B, E = L**2-L, -L**2*(1+2/D), L**2*(1+1/D)/D
    assert L/2 < D and B < 0 < E
    deriv = 2*A + 3*B*e
    assert deriv > 0
    bound = e**2*(A+e*(B+e*E))
    assert bound < F("5.831") < D
    print("exclusion derivative lower", deriv, "maximum", bound, float(bound))
    # Radical intervals preserving the direction needed for each tangent.
    rlo, rhi = radical_bounds(2*budget*(1+1/D))
    tlo = radical_bounds(2*a*(budget-a)-2*rhi/3)[0]
    thi = radical_bounds(2*a*(budget-a)-2*rlo/3)[1]
    slo, shi = radical_bounds(F(2))
    p_lower = 2/(9*thi**2)+2*slo*tlo/3
    derivative_lo = -4/(9*tlo**3)+2*slo/3
    derivative_hi = -4/(9*thi**3)+2*shi/3
    intercept_hi = budget-a-p_lower
    slope_hi = -1-derivative_lo*(budget-2*a)/tlo
    assert derivative_hi < 0 and intercept_hi < -F(1,2000) and slope_hi < -F(7,10)
    print("tangent upward bounds (units 1e-10)",
          *(ceil(z*10**10) for z in (derivative_hi,intercept_hi,slope_hi)))


def substitution():
    modulus = 557*6367
    def images(Q, r, A, B, C0, points, q, s):
        def norm(a,t):
            return a**3+A*a*a*t+B*a*t*t+C0*t**3
        assert norm(r,Q) == modulus
        disc = A*A*B*B - 4*B**3 - 4*A**3*C0 - 27*C0**2 + 18*A*B*C0
        assert gcd(Q*disc,modulus) == 1 and disc % q != 0
        assert norm(0,1)%2 and norm(1,1)%2
        residue = r*pow(Q,-1,modulus)%modulus
        assert norm(residue,1)%modulus == 0
        adjusted = 1
        for a,t,known_norm,divisor in points:
            w = r*t-Q*a
            assert norm(a,t) == known_norm and gcd(a,t)==1
            assert known_norm%q == 0 and known_norm%(q*q) != 0
            assert a*pow(t,-1,q)%q == s and norm(s,1)%q == 0
            image = (a-t*residue)%modulus
            assert gcd(w*image,modulus)==1 and (-Q*image-w)%modulus==0
            adjusted = adjusted * (-Q) * image * pow(divisor,-1,modulus) % modulus
        return adjusted
    # Strip 73 from the upper cleanup denominator and insert its lower-field identity.
    upper = images(179,111,0,-1,1,[(29,53,5*7*43*61,4),(27,83,17**2*23*61,60)],61,4)
    lower = images(59,44,9,36,-15,[(1,3,-53,1),(60,127,3*5*13*19*43*53,2**11)],53,18)
    assert upper == 173*73 % modulus and lower == 73
    for exponent in range(-20,21):
        assert pow(upper,exponent,modulus)*pow(lower,-exponent,modulus)%modulus == pow(173,exponent,modulus)
    print("two cubics and 41 signed substitutions checked")
    # At a repeated-prime modulus every ordered residue pair has the same number of lifts.
    p,t = 11,37
    a = p*p*t
    counts = Counter((i%p,i%t) for i in range(a))
    assert len(counts)==p*t and set(counts.values()) == {a//(p*t)}
    print("CRT test", a, len(counts), "fibres with", a//(p*t), "lifts each")


if __name__ == "__main__":
    banks()
    original_field()
    lower_exclusion()
    substitution()
    rows.update({
        "small-divisor batch": F(0), "short probe setup": F(0),
        "base table and setup": b, "retained labels and signs": b,
        "admissions": b+xi, "assembly": 2*b, "expanded sign allowance": 2*b,
        "sparse dependence": 2*b, "expanded products and verified roots": b*(1+F(18,17)),
    })
    ranked = sorted(rows, key=rows.get, reverse=True)
    assert len(ranked) == 28 and rows[ranked[0]] == C
    assert ranked[1:4] == ["old near raw","private screens (4096 equal)","shape draws"]
    for key in ranked:
        val = rows[key]
        print(f"{key:39} {float(val):.12f}  {val}  gap {C-val}")
    print("improvement", F(998195229059003,500000000000000)-C,
          "ordinary literal quota", b+J+xi, "explicit sweep", b*v)
