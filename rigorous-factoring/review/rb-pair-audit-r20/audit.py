"""Independent r20 cost certificate. No imports from any submitted ledger."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import ceil, floor, isqrt

C = F("1.946427657089792817269")
previous = F("1.946427657089793")
base = F(".842642213371009990601261")
degree = F("1.013668298044794996773370")
last_node = F(".738131251976306480604599")
scalar = F(".707106781186547524401")
slack = F(1, 10**22)
bands = 2**65
mesh = 10**25
joint = C - base - 2 * slack
aux_degree = 4 / (3 * base * joint)
rational = 1 / (3 * base * aux_degree)
n = 2**800 + 37
mb = n.bit_length()


def decimal(x):
    with localcontext() as ctx:
        ctx.prec = 32
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def sqrt_upper(x):
    resolution = 2**180
    lower = isqrt(floor(x * resolution**2))
    assert lower**2 <= x * resolution**2 < (lower + 1)**2
    return F(lower + 1, resolution)


def odd_degree(coefficient):
    target = coefficient**3 * n / mb
    lo, hi = 0, 1 << ((floor(target).bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 >= target:
            hi = mid
        else:
            lo = mid
    result = hi if hi % 2 else hi + 1
    assert (result - 2)**3 < target <= result**3
    return result


def width(child):
    # Solve the local price equation for g at the specified child.
    return (3 / aux_degree) * ((joint - rational) * child - rational)


def make_schedule():
    children = [F(1)]
    while children[-1] < bands:
        g = width(children[-1])
        # Largest integer satisfying both half-line constraints.
        units = min(floor(mesh * (g - slack)),
                    floor(mesh * (2*g - (joint + 3*slack)/base)), mesh * bands)
        parent = F(units, mesh)
        assert parent > children[-1]
        children.append(parent)
    assert len(children) == 120
    assert 1 < width(2) - width(1) < 2
    assert children[1] == F(2000000000000000000086053, 2*10**24)
    return children


def check_boxes(children, eb, da):
    minima = {}
    low_m, high_m = F(n-1, da)-1, F(n, da)
    sig = 4 * isqrt(da) * eb
    assert sig > 3*ceil(bands*eb) + 2*ceil(width(bands)*eb) + 100*mb
    print("box | child | parent | width | raw | area after two allowances")
    for index, (y, parent) in enumerate(zip(children, children[1:] + [children[-1]]), 1):
        entry = index == len(children)
        label = "entry" if entry else f"cleanup-{index}"
        g = width(y)
        point = (aux_degree*g/3 + rational)/y
        raw = base + point + rational + 2*slack
        assert point == 3*joint/4 and rational == joint/4 and raw == C
        debit = parent + (y if entry else 0)
        area = (2*g - debit)*base
        margins = {
            "absolute mean": area-joint-2*slack,
            "rational variance": area-rational,
            "width": g-parent,
            "upper width ratio": 2-g/y,
            "upper parent ratio": 2-parent/y,
            "G.32": g*base/aux_degree,
            "G.38": (15*g*base/aux_degree - 18/aux_degree**3)/32,
            "point floor": 36*aux_degree/25-point-slack,
            "joint floor": 25*aux_degree/12-joint-slack,
            "radius": 8*base*y-2*point,
            "G.57": F(15,4)-1/aux_degree**3,
            "unit mask": base-rational,
        }
        assert margins["absolute mean"] >= slack
        for name, gap in margins.items():
            assert gap > 0, (label, name)
            if name not in minima or gap < minima[name][0]:
                minima[name] = gap, label
        w, upper, lower = [ceil(eb*q) for q in (g,parent,y)]
        divisors = upper + (lower if entry else 0)
        assert w > upper + 6 and w + 3 < low_m
        assert 2*w-divisors > ceil((joint+slack)*da*mb/aux_degree) + slack*da*mb/aux_degree
        height = high_m+sig+da+40*mb
        assert height < F(15,4)*da**2*mb and 2*(height+da*w) < n-1
        assert aux_degree*(height+da*w)/(3*da*lower)+rational*(1+(w+1)/low_m) < joint+slack
        assert 15*(low_m+da*(w-1)-16*(divisors+da+mb)) > 33*(high_m+3*w+divisors)+32*da
        print(label, y, parent, g, raw, margins["absolute mean"], sep=" | ")
    for name, (gap, label) in minima.items():
        print("minimum", name, label, decimal(gap), gap)


def old_rows(eb, d, da, levels):
    tau = 2*scalar
    step = last_node / bands
    # Eliminate the unknown final mass by normalizing the weighted squares.
    interior = 3*tau*step
    square_sum = (bands-1)*bands*(2*bands-1)//6
    final = (F(2,3) - interior*step**2*square_sum)/last_node**2
    assert final > 0 and 2*scalar**2 > 1
    shape = base+slack+((bands-1)*interior+final)/3
    screen = base+slack+final/3+tau*last_node
    assert screen-shape == tau*step and interior/3 == tau*step
    cap = F(3,2)*degree*last_node**2
    H = (F(1,2)+F(1,100*bands))*cap
    ratio, s, r = F(7,10), F(51,100), F(8,25)
    x = ratio*H
    R = 1/(3*degree*base)
    g = (base + 3*slack + R*(1+2*H+F(1,bands)))/(2*base-degree/3)
    near = degree*g/3+R*(1+2*H)
    far = degree*s/(3*r)
    top = degree/(3*ratio)
    assert (2*g-1)*base-near-R/bands == 3*slack
    old_margins = {
        "local root": 2*H-(2+r)*x,
        "top progression": (255*(1-H)-513*x)/512,
        "internal progression": (15-33*x)/32,
        "near/far slope": r*(g+(1+2*H)/(degree**2*base))-s,
        "G.57": F(15,4)-(1+2*H)/degree**3,
        "raw height": F(1,2)-H,
        "G.38": (15*(1+2*H+g*base*degree**2)-33)/(32*degree**3),
        "G.32": 2*H/degree**3+g*base/degree,
        "variance": (2*g-1)*base-R*(1+s*x),
        "width above child": g-1,
        "top own area on smallest band": (2*H-cap)/bands**2,
        "joint floor": 25*degree/12-max(top+R,far+R*(1+s*x),near+R/bands)-slack,
        "point floor": 36*degree/25-max(top,far,near)-slack,
    }
    for key, val in old_margins.items():
        assert val > 0, key
        print("old guard", key, decimal(val))
    # The top path dominates the rounded internal levels. Use an upper bound
    # on the first ceiling and a lower bound on log_2(M) for the cushion.
    # A possible extra bit at the upper endpoint is harmless.
    topceil = ceil(x*n/d)
    nextceil = eb + floor(r*(topceil-eb))
    depths = []
    for h in (1,2,bands//8,bands//2,bands-1,bands):
        excess = floor(x*F(n,d)*F(h,bands)**2)-eb
        depth = 1
        while excess > 0:
            child = floor(r*excess)
            assert ceil(g*eb+s*excess) > eb+child+6
            excess = child
            depth += 1
        depths.append(depth)
    A = (max(depths)+levels+12)**3
    old_surplus = 2*floor(H*(F(n-1,d)-1))-2*topceil-nextceil-20*A**2*d*mb
    aux_surplus = 4*isqrt(da)*eb-3*ceil(bands*eb)-20*A**2*da*mb
    assert min(old_surplus,aux_surplus)>0
    print("old depths", depths, "root guard surplus bits", old_surplus, aux_surplus)
    # Check the first private-band limitation at this same test size.
    e1 = floor(cap*F(n,d)/bands**2)
    length = floor((cap/bands**2)*(interior/degree)*((n-1)//2-2))
    slots = ceil(F(length,e1))
    padded = slots + ceil(F(slots,slots.bit_length()))
    span = 1+floor(F(2*(padded*e1-length+padded),padded))
    assert span > e1//(2*bands)
    print("private band 1 at integer fixture: slot bits",slots.bit_length(),
          "required span",span,"allowed span",e1//(2*bands))
    # With n=2^s0, coarse uniform bounds use only log_2(n).
    s0 = 2**73
    assert cap/bands**2 > F(1,2**133) and min(interior,final)/degree > F(1,2**66)
    assert cap*max(interior,final)/degree <= 1
    assert s0//2-134 > (12*bands).bit_length() and s0//4-69 > 24*bands
    print("symbolic width checks passed for log2(n)=2^73")
    rows = {"private screens":screen, "shape draws":shape,
            "auxiliary raw (all)":C, "auxiliary recognition quota":base+2*slack+3*joint/4,
            "base sieve":base, "field/probe construction":F(0), "small-factor race":F(0),
            "retained probe signs":base, "expanded signs":2*base,
            "registration/sort":base, "tree admissions":base+slack,
            "dense assembly":2*base, "sparse dependence":2*base, "product/root":35*base/17}
    for key, incr in {"near raw":near+R/bands, "far raw":far+R*(1+s*x), "top raw":top+R,
                      "near recognition":near, "far recognition (upper)":far+F("2.01")*sqrt_upper(2*r*x/(3*degree)),
                      "top recognition (upper)":top+tau*sqrt_upper(2*x/(3*degree))}.items():
        rows[key] = base+2*slack+incr
    order = sorted(rows, key=rows.get, reverse=True)
    assert order[:6] == ["auxiliary raw (all)", "private screens", "near raw", "near recognition", "shape draws", "top recognition (upper)"]
    for key in order:
        print("price",key,decimal(rows[key]),rows[key])
    print("private headroom",decimal(C-screen),C-screen)
    assert F(267,10**24) < C-screen < F(268,10**24)
    assert previous-C == F(182731,10**21)


def cheaper_sampler():
    loss = F(".005")
    count = base + loss
    prices = {"one target":max(base,previous-base),
              "all public draws":count+F("1.09"),
              "target solve":base+count, "products/roots":35*count/17}
    for label, value in prices.items():
        print("conditional",label,decimal(value),value)
    assert max(prices.values()) == F("1.937642213371009990601261")
    assert 1-F(443,500)**2 == F(53751,250000)


if __name__ == "__main__":
    schedule = make_schedule()
    d, da = map(odd_degree, (degree,aux_degree))
    eb = ceil(base*d*mb/degree)
    check_boxes(schedule, eb, da)
    old_rows(eb, d, da, len(schedule)-1)
    cheaper_sampler()
