"""Independent arithmetic from the frozen supplement. Run with Python 3.11+."""
from fractions import Fraction as Q
from math import ceil, floor, isqrt
from decimal import Decimal, localcontext

C = Q("1.9431417")
c = Q(3886273, 2000000)
b, kappa, T = map(Q, [".85058", "1.00508", ".73778"])
xi = Q(1, 10**8)
v, m = 2**20, 2**18
tau = 2 * Q(".707107")
L = Q(9, 4)


def dec(x):
    # Display only. All decisions below use integers or Fractions.
    with localcontext() as ctx:
        ctx.prec = 24
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def sqrt_box(q, grid):
    n = isqrt((q.numerator * grid**2) // q.denominator)
    lower = Q(n, grid)
    upper = Q(n + (lower**2 != q), grid)
    assert lower**2 <= q <= upper**2
    return lower, upper


def root_box(test, lo, hi, steps):
    # test is strictly increasing, with its zero in the closed interval.
    assert test(lo) <= 0 <= test(hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if test(mid) > 0:
            hi = mid
        else:
            lo = mid
    return lo, hi


def squares(n):
    return n * (n + 1) * (2 * n + 1) // 6


def witness():
    costs = {}

    def row(label, value, upper=None):
        hi = value if upper is None else upper
        assert value <= hi <= C, (label, hi - C)
        costs[label] = hi
        print("ROW", label, value, hi, dec(hi), C-hi, sep="\t")

    step = T / m
    e = tau * step
    timer = Q("1.94326")
    cuts = (0, 198236), (205102, 259158)
    pending = []
    time = []
    side_rebate = []
    for j, (share, (start, stop)) in enumerate(zip([Q(".435337"), Q(".564663")], cuts), 1):
        taken = Q(9, 2)*e*step**2*(squares(stop)-squares(start))
        mu = share - taken
        r = 2*mu/(9*T**2)
        assert mu > 0 and Q(9, 2)*r*T**2 + taken == share
        lo, hi = root_box(lambda z: z**3-mu, Q(0), Q(1), 30)
        assert lo**3 < mu < hi**3
        print("SIDE", j, "mu", mu, "rebate", r, "root ceil", hi)
        side_rebate.append(r)
        pending.append((stop-start)*e+r)
        time.append(timer*hi)
    r1, r2 = side_rebate
    P = sum(pending)
    base = b + xi
    row("H.3 small divisor batch", Q("2.01")*T)
    row("all draws", base+P)
    row("first lower, every occupied band", base+P+e)
    row("first residual", base+pending[1]+r1+time[0])
    row("second lower, every occupied band", base+(cuts[1][1]+1)*e+r2)
    row("second residual", base+r2+time[1])
    row("admissions", base)
    z = Q(3, 2)*kappa*T**2
    H = (Q(1, 2)+Q(1, 100*m))*z
    x = Q(".71437")*H
    shrink, slope = Q(".32"), Q(".51")
    assert 3*P/kappa-1/z > 2
    assert 2*H-(2+shrink)*x > 0
    assert (255*(1-H)-513*x)/512 > Q(3, 10**6)
    Ro = 1/(3*kappa*b)
    g = (b+Ro*(1+2*H+Q(1,v))+3*xi)/(2*b-kappa/3)
    near = kappa*g/3+Ro*(1+2*H)
    far = kappa*slope/(3*shrink)
    top = kappa/(3*Q(".71437"))
    fixed = b+2*xi
    row("old near raw", fixed+near+Ro/v)
    row("old near recognition", fixed+near)
    row("old far raw", fixed+far+Ro*(1+slope*x))
    row("old top raw", fixed+top+Ro)
    for name, point, scale, mult in [("far",far,shrink*x,Q("2.01")), ("top",top,x,tau)]:
        lo, hi = sqrt_box(2*scale/(3*kappa), 10**24)
        row("old "+name+" recognition", fixed+point+mult*lo, fixed+point+mult*hi)
    for label, val in [
        ("field setup and short probe construction",Q(0)), ("probe on retained occurrences", b),
        ("directory",b), ("assembly",2*b), ("expanded signs",2*b),
        ("sparse solve",2*b), ("products and verified roots",35*b/17),
    ]:
        row(label, val)

    J = C-fixed
    k = 4/(3*b*J)
    R = 1/(3*k*b)
    child = Q(1)
    i = 0
    surpluses = []
    print("AUX PARAMETERS J k R", J, k, R)
    while True:
        g = 3*((J-R)*child-R)/k
        at_entry = child == v
        uncut = Q(floor(min(g-xi, 2*g-(J+3*xi)/b)*10**12), 10**12)
        if at_entry:
            label = "rational entry"
            debit = 2*v
        else:
            i += 1
            label = f"ideal {i:02d}"
            debit = min(uncut, v)
            assert child < debit <= v
        point = (k*g/3+R)/child
        joint = point+R
        area = (2*g-debit)*b-joint-2*xi
        assert area >= xi and g > (v if at_entry else debit)
        assert joint == J and point+xi < 36*k/25 and joint+xi < 25*k/12
        assert 8*b*child > 2*point and 1/k**3 < Q(15,4)
        assert g*b/k > 0 and 15*(1+g*b*k**2)>33
        assert g/child < 2 and (at_entry or debit/child < 2)
        print("BOX", label, child, g, debit, area, sep="\t")
        row(label+" raw", fixed+joint)
        row(label+" recognition", fixed+point)
        surpluses.append((area,label))
        if at_entry:
            break
        child = debit
    assert min(surpluses)[0] > xi
    print("MIN AUX AREA AFTER ALLOWANCES", *min(surpluses))
    ties = [name for name, price in costs.items() if price == C]
    runner = max((price, name) for name, price in costs.items() if price < C)
    print("TIES", len(ties), ", ".join(ties))
    print("NEXT", runner[1], runner[0], dec(runner[0]), "headroom", C-runner[0], dec(C-runner[0]))


def peak38(A, j):
    d = 1/(A*c**3)
    lo, hi = root_box(lambda x: L*(5*d*x*x+7*d**2*x**4+3*d**3*x**6)-3/c**3,
                      Q(0), Q(2), 38)
    _, y = root_box(lambda t: t+d*t**3-j, Q(0), Q(2), 38)
    # Outward rounding of (121) term by term.
    peak = (hi/c)**3 - L*(d*lo**5+d**2*lo**7+d**3*lo**9/3)
    return peak + (L/3+1/c**3)*y**3


def universal_root():
    # u=d*x_*^2 removes A from the first stationary equation.
    return root_box(lambda u: L*c**3*(5*u+7*u**2+3*u**3)-3,
                    Q(0), Q(1), 72)


def peak72(A, j, ubox):
    dlo, dhi = ubox
    scale = A*c**3
    # G = x^3 [1/c^3 - L (u + u^2 + u^3/3)].
    xhi = sqrt_box(scale*dhi, 2**72)[1]
    bracket = 1/c**3-L*(dlo+dlo**2+dlo**3/3)
    assert bracket > 0
    yhi = root_box(lambda t: t+t**3/scale-j, Q(0), Q(2), 73)[1]
    return xhi**3*bracket + (L/3+1/c**3)*yhi**3


def cover(name, grid, bound):
    s = sqrt_box(2*c, grid)[0]
    stack = [(Q(0), c)]
    dead, kept = [], []
    while stack:
        left, right = stack.pop()
        vertex = min(right, max(left, c/2))
        product = vertex*(c-vertex)
        if 9*product**2 <= 4*c:
            dead.append((left, right))
            print("LEAF", name, left, right, "area", sep="\t")
            continue
        A = Q(9,2)*(2*product-2*s/3)
        j = c-left
        ub = bound(A, j)
        if ub < 1:
            kept.append((ub,left,right))
            print("LEAF", name, left, right, "size", dec(ub), sep="\t")
        else:
            mid = (left+right)/2
            assert right-left > Q(1, 2**100)
            stack.extend([(mid,right), (left,mid)])
    parts = sorted(dead + [(u,vv) for _,u,vv in kept])
    assert parts[0][0] == 0 and parts[-1][1] == c
    assert all(a[1] == z[0] for a,z in zip(parts,parts[1:]))
    ub, l, h = max(kept)
    print("COVER",name,"area",len(dead),"size",len(kept),"worst interval",l,h,
          "upper", dec(ub),"ceil at 1e-12", Q(ceil(ub*10**12), 10**12))
    return ub


def main():
    witness()
    no_raise = Q(9,2)*c*(c**2/2-4*sqrt_box(c, 10**15)[0]/3)
    assert no_raise < 1
    print("CUTOFF ONE upper size", no_raise, dec(no_raise))
    cover("manuscript", 10**15, peak38)
    ubox = universal_root()
    print("UNIVERSAL ROOT", *ubox)
    cover("universal", 2**72, lambda A,j: peak72(A,j,ubox))
    print("WITNESS LESS EXCLUDED difference in budgets (C+ minus c-)", C-c)


if __name__ == "__main__":
    main()
