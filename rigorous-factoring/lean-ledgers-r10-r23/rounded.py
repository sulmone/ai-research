"""Integer-scale guard certificates for the source's illustrative 800-bit exponent."""

from math import isqrt


def degree(k, n):
    target = k**3 * n
    lo, hi = 0, 2
    while hi**3 * 801 < target:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 * 801 < target:
            lo = mid
        else:
            hi = mid
    return hi + (hi % 2 == 0)


def emit(W, tag, tiers, levels):
    from certificate import Module

    M = Module("Rounded" + tag)
    M.lines[0] = "import " + W.name
    M.lines.insert(3, "open " + W.name)
    M.env.update(W.env)
    n = int(tag[:2])
    D, C, E = M.define, M.checks, M.env

    def defs(items):
        for key, expr in items:
            D(key, expr)

    D("nb", "2^800+37")
    D("mb", "801")

    def deg(coef, label):
        d = degree(E[coef], int(E["nb"]))
        D(label, str(d))
        C(
            label + "Bracket",
            f"({label}-2)^3*mb<{coef}^3*nb;{coef}^3*nb<={label}^3*mb;2*down({label}/2)+1=={label}",
        )
        return label

    deg("k", "dOld")
    defs(
        [
            ("scaleOld", "dOld*mb/k"),
            ("eb", "up(b*scaleOld)"),
            ("ml", "nb/dOld"),
            ("mlLow", "down((nb-1)/dOld)-1"),
            ("sqrtOld", str(isqrt(int(E["dOld"])))),
            ("splitAt", "sqrtOld*eb"),
            ("emax", "down(x*ml)-eb"),
            ("pr", "z*ml/m^2"),
            ("ch", "x*ml/m^2"),
            ("wl", "h*mlLow/m^2"),
            ("wu", "h*ml/m^2"),
        ]
    )
    local = n >= 19 and tag != "19Original"
    p, q = (255, 513) if local else (15, 33)
    C(
        "allBandEndpoints",
        f"sqrtOld^2<=dOld;dOld<(sqrtOld+1)^2;trim*pr>4;trim*pr-wu>4;trim*pr-ch>4;pr/(2*m)>4;2*wl-pr>4;mlLow-z*ml>4;ch>eb+2;wl-ch>7;{p}*mlLow>4;{p}*mlLow+({p}*(wl-pr)-{q}*ch)*m^2>4;emax>splitAt+1;width*eb+slope*emax+1<h*mlLow;(width-1)*eb>6",
    )
    C(
        "activeStepGaps",
        "eb>0;mlLow>2;shrink<1;2*slope>1;width>1;slope>shrink;trim*z>z*(s/m)^2",
    )
    for region, lo, hi, cutoff, allow in [
        ("Near", "1", "splitAt", "v", "nearJoint"),
        ("Far", "splitAt+1", "emax", "1", "farJoint"),
    ]:
        for end, e in [("Start", lo), ("End", hi)]:
            D(
                "point" + region + end,
                f"k*((1+2*h)*ml+32*(mb+dOld)+dOld*(width*eb+slope*({e})+1))/(3*dOld*(eb+shrink*({e})-1))",
            )
        rat = f"(1+(width*eb+slope*({hi})+1)/mlLow)*rho/({cutoff})"
        C(
            "all" + region + "Endpoints",
            f"0<eb+shrink*({lo})-1;max(point{region}Start,point{region}End)+({rat})<{allow}+xi;(2*width-1)*eb+(2*slope-1)*({lo})-up(({allow}+xi)*scaleOld)>xi*scaleOld",
        )
    if n >= 12:
        m = int(E["m"])
        sb, zb, ab = {
            "12": (24, 34, 19),
            "13": (70, 120, 60),
            "14": (20, 22, 11),
            "15": (75, 133, 67),
            "16": (20, 26, 14),
            "17Small": (28, 42, 22),
            "17": (74, 132, 67),
        }.get(tag, (m.bit_length() + 7, 2 * m.bit_length() + 1, m.bit_length()))
        D("tupleBits", f"2^{sb}")
        C(
            "symbolicTuple",
            f"1/2<=k;k<2;tupleBits>=64;tupleBits/4>{sb + 1}+3;1/2^{zb}<z/m^2;z<1;min(lastMass,mass)/k>1/2^{ab};lastMass*3*t^2/2<=1;tupleBits-{zb}-{ab}>6;tupleBits/2-{zb}-1>{(12 * m).bit_length()};tupleBits/4-{ab}-3>24*m",
        )
    if local:
        depth = 1
        e = int(E["emax"])
        while e:
            e = 8 * e // 25
            depth += 1
        C(
            "localModulus",
            f"2*down(h*mlLow)-2*down(x*ml)-(eb+down(shrink*(down(x*ml)-eb)))>20*({depth}+2+{levels}+10)^6*dOld*mb;2*up(h*ml)+10*mb+4<3*down(x*ml)",
        )
        M.theorem(
            "maximumSampleDepth",
            [
                f"afterShrink {depth - 1} emax.floor.toNat = 0",
                f"0 < afterShrink {depth - 2} emax.floor.toNat",
            ],
        )
    if n in (16, 17):
        D("yBits", "1+up(v*eb)")
        y = int(E["yBits"])
        lg = y.bit_length()
        D("ell", str(1 + isqrt(y * lg - 1)))
        C(
            "splitRace",
            f"2^{lg - 1}<=yBits;yBits<2^{lg};yBits<nb;(ell-1)^2<yBits*{lg};yBits*{lg}<=ell^2;ell>=1200;ell+up(101*ell/100)<xi*scaleOld",
        )

    def params(coef, ident):
        d = deg(coef, "d" + ident)
        sq = "sq" + ident
        D(sq, str(isqrt(int(E[d]))))
        C("sqrt" + ident, f"{sq}^2<={d};{d}<({sq}+1)^2")
        return d, "(nb/" + d + ")", f"(4*{sq}*eb)", f"({d}*mb/{coef})"

    def box(ident, coef, w, y, p, debit, divisor, joint, mode, params):
        d, ml, sigma, scale = params
        full = f"({ml}+{sigma}+{d}*up({w}*eb)+32*mb+{d})"
        point = f"{coef}*{full}/(3*{d}*up({y}*eb))"
        rho = f"(1/(3*{coef}*b))"
        rat = f"{rho}*(1+(up({w}*eb)+1)/({ml}-2))/({divisor})"
        rules = [
            f"2*{full}<nb-1",
            f"up({p}*eb)+2<{ml}",
            f"{sigma}<{ml}",
            f"{point}+{rat}<{joint}+xi" + ("/4" if mode == "tier" else ""),
            f"2*up({w}*eb)-({debit})-up(({joint}+xi)*{scale})>=xi*{scale}",
            f"15*({ml}+{d}*(up({w}*eb)-1))>33*({ml}+3*up({w}*eb)+({debit}))+32*{d}",
        ]
        if mode == "tier":
            rules.extend(
                [
                    f"up({w}*eb)>eb+6",
                    f"2*up({w}*eb)>up({p}*eb)",
                    f"up({divisor}*eb)<up({p}*eb)",
                    f"{sigma}>2*up({w}*eb)+20*mb",
                    f"2*up({p}*eb)<nb-1",
                ]
            )
        else:
            rules.extend(
                [f"up({w}*eb)>max(up({p}*eb),up({y}*eb))+6", f"up({w}*eb)+3<{ml}"]
            )
        C("rounded" + ident, ";".join(rules))

    child = "baseCeiling"
    for i in range(1, tiers + 1):
        key = "Tier" + str(i)
        coef = "degree" + str(i)
        parent = "ceiling" + str(i)
        box(
            key,
            coef,
            "tierWidth" + str(i),
            "1",
            parent,
            "up(" + parent + "*eb)",
            child,
            "j",
            "tier",
            params(coef, key),
        )
        child = parent
    bridges = {"14": 1, "15": 1, "16": 5, "17Small": 11, "17": 37}.get(tag, 0)
    for i in range(1, bridges + 1):
        k, h, p, g, cl = [
            t + str(i)
            for t in (
                "bridgeDegree",
                "bridgeHeight",
                "bridgeParent",
                "entryWidth",
                "cleanWidth",
            )
        ]
        key = "Bank" + str(i)
        par = params(k, key)
        d, ml, sigma, _ = par
        C(
            key + "Capacity",
            f"{sigma}>3*up({h}*eb)+2*up({g}*eb)+100*mb;up({h}*eb)<up({child}*eb);up({child}*eb)<up({p}*eb);up({p}*eb)+3<{ml}",
        )
        for role, width, y, parent, debit in [
            ("entry", g, h, p, f"up({p}*eb)+up({h}*eb)"),
            ("cleanup", cl, "1", h, f"up({h}*eb)"),
        ]:
            box(
                key + role,
                k,
                width,
                y,
                parent,
                debit,
                child,
                role + str(i) + "Joint",
                "bridge",
                par,
            )
        child = p
    if levels:
        pa = params("ka", "Bank")
        d, ml, sigma, _ = pa
        C(
            "bankCapacity",
            f"{sigma}>3*up(v*eb)+2*up(boxWidth{levels + 1}*eb)+100*mb;up(v*eb)<nb-2",
        )
        y = "baseCeiling"
        for i in range(1, levels + 2):
            p = "parent" + str(i)
            w = "boxWidth" + str(i)
            debit = f"up({p}*eb)" + (f"+up({y}*eb)" if i > levels else "")
            box("Ideal" + str(i), "ka", w, y, p, debit, "1", "j", "bank", pa)
            y = p
    if n == 11:
        C(
            "auxiliaryScale",
            "up(auxWidth*eb)>up(v*eb)+6;up(v*eb)<nb/2;4*splitAt-2*up(auxWidth*eb)>12*mb;2*up(auxWidth*eb)-up(v*eb)-up((auxJoint+xi)*scaleOld)>xi*scaleOld",
        )
    M.close()
