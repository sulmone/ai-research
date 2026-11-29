"""Exact cost and feasibility checks from the r12 inequalities and r13 input tuple."""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from math import ceil, isqrt, floor


def decimal(x):
    with localcontext() as ctx:
        ctx.prec = 24
        return Decimal(x.numerator) / Decimal(x.denominator)


def sqrt_bounds(x):
    scale = 1 << 112
    t = isqrt(floor(x * scale**2))
    return Q(t, scale), Q(t + 1, scale)


C = Q("2.017895735481804")
XI = Q("1e-19")
RATIO, S, R = map(Q, (".64", ".51", ".32"))


def exterior():
    # The regular outer bound (c/2 < 2 sqrt(2c)/3) and min P > 1
    # leave only these two closed intervals outside the desired window.
    c = Q("2.0179")
    assert (c/2)**2 < 8*c/9
    stack = [(Q(1, 4), Q(".825"), 0), (Q(".833"), c-1, 0)]
    width = sum(h-l for l,h,_ in stack)
    rejected = depth = 0
    total = Q(0)
    sqrt2 = sqrt_bounds(Q(2))[0]
    while stack:
        l, h, n = stack.pop()
        j = c-l
        # Maximize b(c-b)^2 and b(c-b) independently on this interval.
        t = max(l, min(h, c/3))
        A = 9*t*(c-t)**2/2
        d = (c-h)/h
        U = Q(1)
        if A/2-d > 1:
            a = A-d-1
            U = (a + sqrt_bounds(a*a-4*d)[1])/2
        t = max(l, min(h, c/2))
        square = 2*t*(c-t) - 2*sqrt_bounds(2*c*(1+1/U))[0]/3
        closed = square <= 0 or j**3 < Q(4,3)
        if not closed:
            end = sqrt_bounds(square)[1]
            # The lower private function is decreasing up to end.
            closed = 2*sqrt2*end**3 < Q(4,3) and 2/(9*end**2)+2*sqrt2*end/3 > j
        if closed:
            rejected += 1
            depth = max(depth, n)
            total += h-l
        else:
            assert n < 40
            mid = (l+h)/2
            stack.extend(((l,mid,n+1),(mid,h,n+1)))
    assert total == width
    print("Exterior exclusion: leaves, maximum depth, total width", rejected, depth, width)


def old_costs(kl, kh, bl, bh, gl, gh, hl, hh, ul, uh, tau, slack):
    """Bounds valid on the parameter box. Singletons give exact rational rows."""
    rmax = 1/(3*kl*bl)
    x = RATIO*hh
    near = kh*gh/3+(1+2*hh)*rmax
    near_joint = near + rmax/ul
    far = kh*S/(3*R)
    top = kh/(3*RATIO)
    far_joint = far + rmax*(1+S*x)
    near_min = kl*gl/3+(1+2*hl)/(3*kh*bh)
    geom = {
        "G.17": (15*(1-hh)-33*x)/32, "G.12": (15-33*x)/32,
        "conditioning": 2*hl-3*x, "raw height": Q(1,2)-hh,
        "G.57": Q(15,4)-(1+2*hh)/kl**3,
        "internal width below maximum": hl-S*x,
        "width at base": gl-1, "area slope": 2*S-1, "width slope": S-R,
        "old area elimination": 2*bl-kh/3,
        "near slope": R*(gl+(1+2*hl)/(kh**2*bh))-S,
        "unit mask": bl-rmax/ul,
        "far variance": (2*gl-1)*bl-rmax*(1+S*x),
        "G.38": (15*(1+2*hl+gl*bl*kl*kl)-33)/(32*kh**3),
        "G.32": 2*hl/kh**3+gl*bl/kh,
        "near dominates point": near_min-max(far,top),
        "near dominates joint": near_min+1/(3*kh*bh*uh)-max(far_joint,top+rmax),
        "point floor": 36*kl/25-near-slack, "joint floor": 25*kl/12-near_joint-slack,
    }
    assert min(geom.values()) > 0
    prefix = bh+2*slack
    rows = {
        "old near raw": prefix+near_joint, "old far raw": prefix+far_joint,
        "old top raw": prefix+top+rmax, "old near recognition": prefix+near,
        "old far recognition (upper)": prefix+far+Q("2.01")*sqrt_bounds(2*R*x/(3*kl))[1],
        "old top recognition (upper)": prefix+top+tau*sqrt_bounds(2*x/(3*kl))[1],
        "roughness sweep": bh*uh, "tree admissions": bh+slack,
        "probe and field setup": Q(0), "base sieve, retained signs and sparse sorting": bh,
        "matrix assembly, sparse dependence and expanded signs": 2*bh,
        "expanded products and integral roots": 35*bh/17,
    }
    return geom, rows


def contact_guards():
    # Rational enclosures on the smaller isolating rectangle.
    lo, hi = C-Q("1e-15"), C
    xl,xh = Q(".84105578"), Q(".84105579")
    price = lambda x: 4/(9*x*x)+2*x/3
    assert price(Q(".83")) > hi-Q(".825") and price(Q(".85")) < lo-Q(".833")
    jl,jh = price(xh),price(xl)
    bl,bh = lo-jh,hi-jl
    dl,dh = 2*bl*jl-xh*xh/2,2*bh*jh-xl*xl/2
    yl,yh = 9*dl**2/(8*hi),9*dh**2/(8*lo)
    ul,uh = 1/(yh-1),1/(yl-1)
    kl,kh = sqrt_bounds(2*yl/hi)[0],sqrt_bounds(2*yh/lo)[1]
    hl,hh = 3*kl*xl**2/8,3*kh*xh**2/8
    gl,gh = (1+jl/bh)/2,(1+jh/bl)/2
    ll,lh = jl/(bh*uh),jh/(bl*ul)
    assert Q(".65") < ll < lh < Q(".66")
    assert Q(".52") < (1+ll)/(1+uh) <= (1+lh)/(1+ul) < Q(".53")
    assert jl > xh
    amin,amax = 2*(1+1/uh)/(3*bh*jh),4/(3*bl*jl)
    assert 3*jl/(2*amax) > 1 and 1/amin**3 < Q(15,4)
    assert jh/2+1/(3*amin*bl) < 36*amin/25 and jh < 25*amin/12
    assert 15*(2+1/uh) > 33
    geom,rows = old_costs(kl,kh,bl,bh,gl,gh,hl,hh,ul,uh,sqrt_bounds(Q(2))[1],Q(0))
    del rows["old near raw"]   # equality at contact, via height and area equations
    assert max(rows.values()) < lo
    for label, pair in {"b":(bl,bh),"U":(ul,uh),"old degree":(kl,kh),
                         "tier degree":(amin,amax),"lambda":((1+ll)/(1+uh),(1+lh)/(1+ul))}.items():
        print("Contact",label,*(decimal(a) for a in pair))
    print("Largest other public row on contact box", decimal(max(rows.values())))


def finite_geometry(k, b, m, z, H, g, first, last, stages):
    n = 2**800+37
    nbits = n.bit_length()

    def odd_degree(kappa):
        left, right = 0, 1 << ((nbits+5)//3)
        while left+1 < right:
            mid = (left+right)//2
            if (2*mid+1)**3*nbits >= kappa**3*n:
                right = mid
            else:
                left = mid
        d = 2*right+1
        assert (d-2)**3*nbits < kappa**3*n <= d**3*nbits
        return d

    d = odd_degree(k)
    eb = ceil(b*d*nbits/k)
    for out, u, kk, width in stages:
        dj = odd_degree(kk)
        ml, mh = (n-1)//dj-1, Q(n,dj)
        w, cut = ceil(width*eb), ceil(u*eb)
        sigma = 4*isqrt(dj)*eb
        upper = mh+sigma+dj*w+dj+32*nbits
        assert eb+6 < w and ceil(out*eb) < cut < min(2*w,ml-2)
        assert 2*w+20*nbits < sigma < ml and upper*2 < n-1
        assert 15*(ml+dj*(w-1)) > 33*(mh+3*w+cut)+32*dj
        cap = C-b-2*XI
        joint = kk*upper/(3*dj*eb)+(1+Q(w+1,ml))/(3*kk*b*out)
        assert joint < cap+XI/4
        assert 2*w-cut-ceil((cap+XI)*dj*nbits/kk) >= XI*dj*nbits/kk

    ml, mh = (n-1)//d-1, Q(n,d)
    # Each gap scales with i^2, apart from sibling separation and G.17.
    f = 1-Q(1,2*m)
    assert (2*H*ml-z*mh)/m**2 > 3
    assert min((f*z-RATIO*H)*mh, (f*z-H)*mh, z*mh/(2*m))/m**2 > 3
    assert min(15*ml,15*(ml+H*ml-z*mh)-33*RATIO*H*mh) > 100
    assert RATIO*H*mh/m**2 > eb+2 and H*(ml-RATIO*mh)/m**2 > 7
    assert z*mh < ml
    split = isqrt(d)*eb
    raw_near = k*g/3+(1+2*H+1/stages[-1][1])/(3*k*b)
    raw_far = k*S/(3*R)+(1+S*RATIO*H)/(3*k*b)

    def next_excess(e):
        new = floor(R*e)
        w = ceil(g*eb+S*e)
        assert w >= eb+new+6 and 0 <= new < e
        near = e <= split
        rat = (1+Q(w,ml))/(3*k*b*(stages[-1][1] if near else 1))
        alg = k*(mh+2*ceil(H*mh)+d*w+d+32*nbits)/(3*d*(eb+new))
        allowed = raw_near if near else raw_far
        assert rat+alg < allowed+XI
        assert 2*w-eb-e-ceil((allowed+XI)*d*nbits/k) > XI*d*nbits/k
        return new

    for e in (1,split-1,split,split+1):
        next_excess(e)
    depths = []
    for i in (1,2,m//8,m//2,m-1,m):
        e = floor(RATIO*H*mh*Q(i*i,m*m))-eb
        depth = 1
        while e > 0:
            e = next_excess(e)
            depth += 1
        depths.append(depth)
    print("Finite geometry at n=2^800+37, 64 degree checks, old path depths",depths)
    assert depths == [256,257,322,325,326,326]
    # Sufficient uniform H.18 inequalities at n=2^h; never form n.
    h = 2**70
    assert z/m**2 > Q(1,2**118) and min(first,last)/k > Q(1,2**60)
    assert 1 < k < 2 and h//4 > (h+1).bit_length()
    assert h-118-60 > 6 and h//4-63 >= 24*m and h//2-119 > (12*m).bit_length()
    print("Symbolic H.18: z_i > 2^-118, alpha_i > 2^-60, bit(t_i) >= 24m, e_i >= 12m")


def fixed():
    k,b,t,l = map(Q,("1.20230915624015604",".828890696501763202",
                       ".594716249206336031",".70710678118654752441"))
    tau = 2*l
    assert 2*l*l > 1
    cap = C-b-2*XI
    m, grid = 2**58, 10**24
    u = Q(1)
    minima = {}
    charges = []
    stages = []
    # Apply the optimized map directly, with the per-step slack in area,
    # then recover the width independently from the raw budget.
    for i in range(1,65):
        out = u
        square_price = 9*b*cap**2/2
        bound = square_price*out/(1+out)-(cap+3*XI)/b
        u = Q(floor(grid*bound),grid)
        assert u <= bound < u+Q(1,grid)
        degree = 2*(out+1)/(3*b*cap*out)
        rat = 1/(3*degree*b)
        width = 3*(cap-rat*(1+1/out))/degree
        point = degree*width/3+rat
        joint = point+rat/out
        assert joint == cap and width*b*degree**2 == 1+1/out
        stages.append((out,u,degree,width))
        charges.append(b+2*XI+joint)
        area = (2*width-u)*b
        margins = {"advance": u-out, "width":width-1, "variance":area-rat/out,
                   "mean after two allowances":area-joint-2*XI,
                   "period":(15*(2+1/out)-33)/(32*degree**3),
                   "endpoint":width*b/degree, "height":Q(15,4)-1/degree**3,
                   "point floor":36*degree/25-point-XI, "joint floor":25*degree/12-joint-XI}
        assert min(margins.values()) > 0 and area-joint >= 3*XI
        for label,value in margins.items():
            minima[label] = min(minima.get(label,(value,i)),(value,i))
    assert set(charges)=={C}
    print("Final tier ceiling",u)
    for label,(value,i) in minima.items():
        print("Tier minimum",label,"at",i,decimal(value))
    dz = t/m
    z = 3*k*t*t/2
    f = 1-Q(1,2*m)
    H = z*(Q(1,2)+Q(1,100*m))
    assert RATIO*H < H < f*z < z < min(1,2*H)
    assert (2*H-z)/m**2 == z/(50*m**3)
    # At successive i the sibling gap f*i^2-(i-1)^2 increases for 1 <= i < m.
    assert 2-Q(2*m-1,2*m) > 0
    first = 3*tau*dz
    normalized = 3*dz**2*first*(m-1)*m*(2*m-1)/12
    last = (1-normalized)*2/(3*t*t)
    assert first > 0 and last > 0
    draw = b+XI+((m-1)*first+last)/3
    screen = b+XI+last/3+tau*t
    assert draw+tau*dz == screen
    g = (b+(1+2*H+1/u)/(3*k*b)+3*XI)/(2*b-k/3)
    margins,rows = old_costs(k,k,b,b,g,g,H,H,u,u,tau,XI)
    assert (2*g-1)*b - (rows["old near raw"]-b-2*XI) == 3*XI
    print("Least top area (log M)",decimal((2*H-z)/m**2))
    for label,value in margins.items():
        print("Old margin",label,decimal(value))
    rows.update({"auxiliary raw (64 equal)":max(charges), "private screens (all equal)":screen,
                 "initial shape draws":draw})
    ranked = sorted(rows,key=rows.get,reverse=True)
    assert ranked[:4] == ["auxiliary raw (64 equal)","private screens (all equal)",
                          "initial shape draws","old near raw"]
    for name in ranked:
        print(name,rows[name],decimal(rows[name]))
    for name in ranked[1:4]:
        print("Headroom",name,decimal(C-rows[name]),C-rows[name])
    print("Gain from r12",Q("2.0179")-C)
    finite_geometry(k,b,m,z,H,g,first,last,stages)


if __name__ == "__main__":
    exterior()
    contact_guards()
    fixed()
