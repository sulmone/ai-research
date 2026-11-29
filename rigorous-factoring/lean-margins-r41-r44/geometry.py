"""Additional finite checks used for the old field and its private grids."""

from fractions import Fraction as F
from math import isqrt


def old_geometry(M, r, levels):
    D, C, E = M.define, M.checks, M.env
    for name, expr in {
        "oldLo": "down((n-1)/dOld)-1",
        "oldHi": "n/dOld",
        "oldScale": "dOld*mb/k",
        "pr": "z*oldHi/m^2",
        "ch": "x*oldHi/m^2",
        "wl": "h*oldLo/m^2",
        "wu": "h*oldHi/m^2",
        "sqrtOld": str(isqrt(int(E["dOld"]))),
        "splitAt": "sqrtOld*eb",
        "emax": "down(x*oldHi)-eb",
    }.items():
        D(name, expr)
    C(
        "roundedTopGuards",
        "sqrtOld^2<=dOld;dOld<(sqrtOld+1)^2;trim*pr>4;trim*pr-wu>4;trim*pr-ch>4;(1-trim)*pr>4;2*wl-pr>4;ch>eb+2;wl-ch>7;oldLo-z*oldHi>4;255*oldLo/512>2;(255*(oldLo+(wl-pr)*m^2)-513*ch*m^2)/512>2;emax>splitAt+1;width*eb+slope*emax+1<h*oldLo;(width-1)*eb>6",
    )
    for label, low, high, cut, cap in [
        ("Near", "1", "splitAt", "v", "nearJoint"),
        ("Far", "splitAt+1", "emax", "1", "farJoint"),
    ]:
        # The affine numerator/denominator bound needs only the two endpoints.
        for end, e in [("Start", low), ("End", high)]:
            D(
                "pt" + label + end,
                f"k*((1+2*h)*oldHi+32*(mb+dOld)+dOld*(width*eb+slope*({e})+1))/(3*dOld*(eb+shrink*({e})-1))",
            )
        rat = f"(1+(width*eb+slope*({high})+1)/oldLo)*rho/({cut})"
        C(
            "rounded" + label,
            f"max(pt{label}Start,pt{label}End)+({rat})<{cap}+xi;(2*width-1)*eb+(2*slope-1)*({low})-up(({cap}+xi)*oldScale)>xi*oldScale",
        )
    for i, e in enumerate(["1", "2", "splitAt-1", "splitAt", "splitAt+1"], 1):
        w = f"up(width*eb+slope*({e}))"
        nx = f"(eb+down(shrink*({e})))"
        near = i <= 4
        cap = "nearJoint" if near else "farJoint"
        rat = f"rho*(1+({w})/(oldHi-2))" + ("/v" if near else "")
        C(
            "breakpoint" + str(i),
            f"{nx}+6<={w};{w}<=up(h*oldHi);{nx}<eb+({e});k*(oldHi+2*up(h*oldHi)+dOld*({w})+dOld+32*mb)/(3*dOld*{nx})+{rat}<{cap}+xi;2*({w})-eb-({e})-up(({cap}+xi)*oldScale)>xi*oldScale",
        )
    depths = []
    for j, idx in enumerate(["1", "2", "m/8", "m/2", "m-1", "m"], 1):
        i = f"i{j}"
        D(i, idx)
        D("e" + str(j), f"down(ch*{i}^2)-eb")
        prev = f"down(pr*({i}-1)^2)"
        par = f"down(pr*{i}^2)"
        low = f"up(trim*{par})"
        child = f"down(ch*{i}^2)"
        w = f"up(wl*{i}^2)"
        C(
            "sampleTop" + str(j),
            f"max({prev},max(up(wu*{i}^2),{child}))<{low};{low}<{par};{par}<min(2*{w},oldLo);eb<{child};{child}+6<={w};513*{child}<255*(oldLo+{w}-{par})",
        )
        e = int(E["e" + str(j)])
        depth = 1
        while e:
            e = 8 * e // 25
            depth += 1
        depths.append(depth)
        M.theorem(
            "sampleDepth" + str(j),
            [
                f"afterShrink {depth - 1} e{j}.floor.toNat = 0",
                f"0 < afterShrink {depth - 2} e{j}.floor.toNat",
            ],
        )
    for n, expr in {
        "moment": f"({max(depths)}+2+{levels}+10)^3",
        "firstBits": "down(x*oldHi)",
        "secondBits": "eb+down(shrink*(firstBits-eb))",
    }.items():
        D(n, expr)
    C(
        "localRoots",
        "2*down(h*oldLo)-2*firstBits-secondBits>20*moment^2*dOld*mb;2*up(h*oldHi)+10*mb+4<3*down(x*oldLo);up(z*oldLo)>up(v*eb);sigma>3*up(v*eb)+2*up(g"
        + f"{levels + 1:02}*eb)+20*moment^2*da*mb",
    )
    if r == 41:
        bits = 1 + int(E["v"] * E["eb"])
        logbits = bits.bit_length()
        ell = 1 + isqrt(bits * logbits - 1)
        D("yBits", "1+up(v*eb)")
        D("bitCount", logbits)
        D("ellScale", ell)
        C(
            "ellipticSetup",
            f"2^({logbits}-1)<=yBits;yBits<2^{logbits};(ellScale-1)^2<yBits*bitCount;yBits*bitCount<=ellScale^2;yBits<n;ellScale+up(101*ellScale/100)<xi*oldScale",
        )
    elif r in (43, 44):
        for name, n in [
            ("Small", "41"),
            ("Medium", "1001"),
            ("Integral", "1000001"),
            ("Large", "n"),
        ]:
            D("bits" + name, n)
            for side in ["One", "Two"]:
                D("length" + side + name, f"down(share{side}*(bits{name}-1))-2")
                D(
                    "gate" + side + name,
                    f"down(mu{side}*length{side}{name}/share{side})",
                )
                C(
                    "gateBounds" + side + name,
                    f"0<=gate{side}{name};gate{side}{name}<=mu{side}*(bits{name}-1);gate{side}{name}<length{side}{name}",
                )
            C(
                "rectangle" + name,
                f"bits{name}-6<=lengthOne{name}+lengthTwo{name};lengthOne{name}+lengthTwo{name}<=bits{name}-5",
            )
    if r == 41:
        C(
            "symbolicBits",
            "2^36/4>37+3;2^36>=64;2^36-59-29>6;2^36/2-59-1>32;2^36/4-29-3>24*m;2*scalar^2>1;z*lastMass/k<1",
        )
    else:
        C(
            "symbolicBits",
            "3*(2^30/4)+31<2^30;2^30<3*(2^30/2-1)-3;2^30-58>4;2^30/2-41>23;2^30/4-19>24*m",
        )


def variant_b(M):
    D, C, R = M.define, M.checks, M.row
    for name, v in {
        "bo": ".75",
        "ko": "1.023",
        "terminalFast": ".655",
        "ee": ".70710679",
        "xiFast": ".00000001",
        "ba": ".84432",
        "privateAux": "1.10139",
        "rr": ".935",
        "fastCap": "1.910535",
    }.items():
        D(name, str(F(v)))
    for n, e in {
        "oldZ": "3*ko*terminalFast^2/2",
        "oldH": "oldZ*(1/2+1/(100*2^18))",
        "oldX": "(64/100)*oldH",
        "rhoFast": "1/(3*ko*bo)",
        "widthFast": "(bo+rhoFast*(1+2*oldH+1/2^20)+3*xiFast)/(2*bo-ko/3)",
        "nearFast": "ko*widthFast/3+rhoFast*(1+2*oldH)",
        "jOld": "2*xiFast+nearFast+rhoFast/2^20",
        "fastMass": "6*ee*terminalFast/2^18",
        "thetaFast": "(2/3-fastMass*(terminalFast/2^18)^2*squares(2^18-1))/terminalFast^2",
        "kFast": "4/(3*ba*(privateAux-2*xiFast))",
        "eFast": "(ba+1/(3*kFast*rr)+1/(3*kFast*ba))/(2-kFast/(3*ba))+1/10^4",
    }.items():
        D(n, e)
    for side, rad, pt, price in [
        ("Far", "2*shrink*oldX/(3*ko)", "ko*slope/(3*shrink)", "201/100"),
        ("Top", "2*oldX/(3*ko)", "ko/(3*(64/100))", "2*ee"),
    ]:
        n = "vRad" + side
        val = D(n, rad)
        grid = 2**96
        hi = F(isqrt(int(val * grid**2)) + 1, grid)
        D("upper" + side, str(hi))
        C(
            "fastBracket" + side,
            f"(upper{side}-1/2^96)^2<={n};{n}<upper{side}^2;2*xiFast+{pt}+({price})*upper{side}<jOld",
        )
    C(
        "fastOldMax",
        "2*xiFast+nearFast<jOld;2*xiFast+ko*slope/(3*shrink)+rhoFast*(1+slope*oldX)<jOld;2*xiFast+ko/(3*(64/100))+rhoFast<jOld;xiFast+thetaFast/3+2*ee*terminalFast<jOld;thetaFast>0",
    )
    for name, e in {
        "auxScan": "2*eFast+1/10^5",
        "scanAndResample": "max(2*eFast+1/10^5,max(2*(955265/10^6)+5/10^6,94/100))",
        "privateCollection": "757/1000+max(jOld,max(privateAux,max(ba,max(rr,max(92797/10^5,(10030+82767)/10^5)))))",
        "augmentedSolve": "2*(94/100)",
        "productsFast": "(129/64)*(94/100)",
    }.items():
        R(name, e, "fastCap")
    C(
        "variantDebit",
        "fastCap==382107/200000;cap-fastCap==7033/200000;scanAndResample==fastCap",
    )


def round_summary(M, r, levels, runner, names):
    if r == 41:
        equations = [
            (
                "allFirstBands",
                "offset + lastMass/3 + (s-i+1)*unit + i*unit = harvestOne",
                "harvestOne draws",
            )
        ]
    else:
        equations = [
            (
                "allFirstBands",
                "offset + (total-(i-1)*unit) + i*unit = harvestOne",
                "harvestOne draws",
            ),
            (
                "allSecondBands",
                "offset + tailTwo + (last-i+1)*unit + i*unit = harvestTwo",
                "harvestTwo",
            ),
        ]
    for name, expr, defs in equations:
        M.lines.extend(
            [f"theorem {name} (i : Q) : {expr} := by", f"  unfold {defs}", "  ring"]
        )
        M.names.append(name)
    # Use the ledger grid in the aggregate. Other square-root grids have individual proofs.
    old = [
        name
        for name in names
        if not any(w in name for w in ("Checker", "Audit", "Independent"))
    ]
    prices = old + [
        f"{kind}{i:02}" for i in range(1, levels + 2) for kind in ("raw", "recognition")
    ]
    M.lines.append("def charges : List Q := [\n  " + ",\n  ".join(prices) + "]")
    M.theorem(
        "roundMaximum",
        [
            "charges.max? = some cap",
            f"charges.count cap = {levels + 1}",
            f"(charges.filter (fun price => decide (price < cap))).max? = some {runner}",
        ],
    )
