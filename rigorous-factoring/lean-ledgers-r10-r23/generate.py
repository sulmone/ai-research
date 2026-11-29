"""Translate each fixed schedule into explicit rational formulas and comparisons."""

import sys
import csv
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import Module, F, q, exact, bracket_sqrt, rows, guards
from compare import Reference, comparisons

# coefficient, base, degree, top, slack, scalar, trials, bands, ordinary depth,
# rounding denominator, old input ceiling (None = ordinary output), ideal depth
specs = {
    "11": (
        "40878769/19065000",
        ".82",
        "1.24",
        ".64",
        ".0001",
        ".7071",
        ".7072",
        128,
        0,
        1,
        "1.6",
        0,
    ),
    "12": (
        "2.0179",
        ".82889",
        "1.2023",
        ".59472",
        "1e-8",
        ".70710678",
        ".70710679",
        65536,
        30,
        10**10,
        None,
        0,
    ),
    "13": (
        "2.017895735481804",
        ".828890696501763202",
        "1.20230915624015604",
        ".594716249206336031",
        "1e-19",
        ".70710678118654752441",
        None,
        2**58,
        64,
        10**24,
        None,
        0,
    ),
    "14": (
        "1.998",
        ".774",
        "1.18",
        ".569",
        ".0001",
        ".70711",
        None,
        1024,
        12,
        10**6,
        "2.58",
        0,
    ),
    "15": (
        "1.996390458118006",
        ".764880344994701403204607",
        "1.177128874171770157207357",
        ".563243457247951826910185",
        "1e-21",
        ".707106781186547524401",
        None,
        2**65,
        147,
        10**26,
        "2.610068975078495006529345",
        0,
    ),
    "16": (
        "1.96",
        ".82",
        "1.105",
        ".651",
        ".0001",
        ".70711",
        None,
        4096,
        30,
        10**8,
        "5.10",
        0,
    ),
    "17Small": (
        "1.9554",
        ".823885",
        "1.09458",
        ".661500",
        "1e-9",
        ".70710679",
        None,
        2**20,
        100,
        10**14,
        "5.835",
        0,
    ),
    "17": (
        "1.955393695276216",
        ".823894452002228644954502",
        "1.094562737612830159885295",
        ".661516828066160552720621",
        "1e-23",
        ".707106781186547524401",
        None,
        2**65,
        215,
        10**30,
        "5.83611366502494976316034",
        0,
    ),
    "18Small": (
        "1.9465",
        ".84250",
        ".976",
        ".737",
        "1e-8",
        ".70710679",
        None,
        2**18,
        0,
        10**8,
        1024,
        22,
    ),
    "18": (
        "1.946435",
        ".84262530",
        ".9982",
        ".73802",
        "1e-11",
        ".707106782",
        None,
        2**25,
        0,
        10**12,
        2**20,
        40,
    ),
    "19Original": (
        "1.94643271",
        ".84263054603",
        ".99834919867",
        ".73802843194",
        "1e-12",
        ".7071067812",
        None,
        2**34,
        0,
        10**16,
        2**34,
        59,
    ),
    "19": (
        "1.946427657089793",
        ".842642213371009990601261",
        "1.013668298044794996773370",
        ".738131251976306480604599",
        "1e-22",
        ".707106781186547524401",
        None,
        2**65,
        0,
        10**25,
        2**65,
        112,
    ),
    "20": (
        "1.946427657089792817269",
        ".842642213371009990601261",
        "1.013668298044794996773370",
        ".738131251976306480604599",
        "1e-22",
        ".707106781186547524401",
        None,
        2**65,
        0,
        10**25,
        2**65,
        119,
    ),
    "21": (
        "1.946",
        ".844",
        "1.014",
        ".7375",
        "1e-8",
        ".70710679",
        None,
        2**18,
        0,
        10**10,
        2**20,
        33,
    ),
    "22": (
        "1.94571",
        ".84432",
        "1.01386",
        ".73804",
        "1e-8",
        ".70710679",
        None,
        2**18,
        0,
        10**10,
        2**20,
        37,
    ),
}

summary = []
geometry = []


def witness(tag):
    n = int(tag[:2])
    cap, b, k, t, xi, scalar, trials, m, tiers, grid, v, levels = specs[tag]
    local = n >= 19 and tag != "19Original"
    prefix = {
        "17": "r17 close",
        "19": "r19 local guards",
        "19Original": "r19 original guards",
        "20": "r20 fixed",
    }.get(tag, f"r{n}")
    ref = Reference(n, prefix, tag == "18Small")
    M = Module("Round" + tag)
    D, C, E = M.define, M.checks, M.env
    values = {}

    def row(name, expr, label=None, printed=True):
        M.row(name, expr)
        values[name] = E[name]
        if printed:
            ref.match(label or name, E[name], cap=E["cap"])

    def definitions(items):
        for key, e in items.items():
            D(key, e)

    for name, val in zip(
        ("cap", "b", "k", "t", "xi", "scalar", "trials", "m", "grid"),
        (cap, b, k, t, xi, scalar, trials or scalar, m, grid),
    ):
        D(name, q(val))
    D("j", "cap-b-2*xi")
    child = "baseCeiling"
    D(child, "1")
    mins = {}
    for i in range(1, tiers + 1):
        d, g, p, z, a = [
            x + str(i) for x in ("degree", "tierWidth", "ceiling", "unitLoss", "point")
        ]
        D(d, f"2*(1+1/{child})/(3*b*j)")
        D(g, f"3*j/(2*{d})")
        rounding = f"down(grid*(2*{g}-(j+3*xi)/b))/grid"
        D(p, q(exact(rounding, E)))
        C("tierStep" + str(i), f"{p}=={rounding};{child}<{p};{g}>1;2*{g}>{p}")
        D(z, f"1/(3*{d}*b)")
        D(a, f"{d}*{g}/3+{z}")
        row("tierRaw" + str(i), f"b+2*xi+{a}+{z}/{child}", printed=False)
        ref.match("tier", i, "input/output", E[p], E[child], "degree/width", E[d], E[g])
        ref.match("auxiliary raw", E["tierRaw" + str(i)], cap=E["cap"])
        stage_guards = {
            "mean after two allowances": f"(2*{g}-{p})*b-j-2*xi",
            "G.18 area": f"(2*{g}-{p})*b-{z}/{child}",
            "period L": f"(15*(1+{g}*b*{d}^2)-33)/(32*{d}^3)",
            "endpoint L": f"{g}*b/{d}",
            "G.57": f"15/4-1/{d}^3",
            "point floor": f"36*{d}/25-{a}-xi",
            "joint floor": f"25*{d}/12-j-xi",
        }
        C(
            "tierGuards" + str(i),
            ";".join(e + ">0" for e in stage_guards.values())
            + ";"
            + stage_guards["mean after two allowances"]
            + ">=xi",
        )
        for key, e in stage_guards.items():
            val = exact(e, E)
            mins[key] = min(mins.get(key, val), val)
        geometry.append((M.name, "tier", i, E[child], E[p], E[d], E[g], E[p]))
        child = p
    for label, val in mins.items():
        ref.match("least auxiliary margin " + label, val)
    D("v", child if v is None else q(v))
    ratio = (
        ".65"
        if n == 11
        else ".659973337"
        if tag == "19Original"
        else ".66"
        if tag == "18"
        else ".70"
        if local
        else ".64"
    )
    definitions(
        {
            "ratio": q(ratio),
            "shrink": "29/100" if n == 11 else "8/25",
            "slope": "51/100",
            "price": "scalar+trials",
            "z": "3*k*t^2/2",
            "h": "z*(1/2+1/(100*m))",
            "x": "ratio*h",
            "rho": "1/(3*k*b)",
            "width": "131/100" if n == 11 else "(b+rho*(1+2*h+1/v)+3*xi)/(2*b-k/3)",
            "nearPoint": "k*width/3+(1+2*h)*rho",
            "nearJoint": "nearPoint+rho/v",
            "farPoint": "k*slope/(3*shrink)",
            "farJoint": "farPoint+rho*(1+slope*x)",
            "topPoint": "k/(3*ratio)",
            "pad": "b+2*xi",
            "offset": "b+xi",
            "stepSize": "t/m",
            "trim": "1-1/(2*m)",
        }
    )
    lane = {
        "G.17": "(255*(1-h)-513*x)/512" if local else "(15*(1-h)-33*x)/32",
        "G.12": "(15-33*x)/32",
        "conditioning": "2*h-(2+shrink)*x" if local else "2*h-3*x",
        "G.57": "15/4-(1+2*h)/k^3",
        "raw guard": "1/2-h",
        "period L": "(15*(1+2*h+width*b*k^2)-33)/(32*k^3)",
        "endpoint L": "2*h/k^3+width*b/k",
        "variance": "(2*width-1)*b-rho*(1+slope*x)",
        "point floor": "36*k/25-nearPoint-xi",
        "joint floor": "25*k/12-nearJoint-xi",
        "near ratio monotone": "shrink*(width+(1+2*h)/(k*k*b))-slope",
        "numerator after removing modulus multiples": "b-rho/v",
        "old mean after two allowances": "(2*width-1)*b-nearJoint-2*xi",
    }
    C(
        "fieldGuards",
        ";".join(e + ">0" for e in lane.values())
        + ";nearJoint>max(farJoint,topPoint+rho);nearPoint>max(farPoint,topPoint);width>1;2*b>k/3;shrink>0;slope>shrink;2*slope>1;h>slope*x",
    )
    if n != 11:
        C("oldMean", lane["old mean after two allowances"] + "==xi")
    C(
        "gridGuards",
        "2*scalar*trials>1;max(h,x)<trim*z;trim*z<z;z<min(2*h,1);h>x;1+h-z>=1-h;2*m-1-m/2>0",
    )
    for name, expr, label in [
        ("nearRaw", "pad+nearJoint", "raw near"),
        ("farRaw", "pad+farJoint", "raw far"),
        ("topRaw", "pad+topPoint+rho", "raw top"),
        ("nearTest", "pad+nearPoint", "recognition near"),
        ("trialDivision", "b", "trial division and setup"),
        ("assembly", "2*b", "assembly"),
        ("dependence", "2*b", "dependence"),
        ("products", "35*b/17", "products and root upper"),
        (
            "shortProbes",
            "0",
            "field bank and short probes" if n == 11 else "short probe setup",
        ),
        ("retainedSigns", "b", "retained signs"),
        ("expandedSigns", "2*b", "expanded signs"),
        ("admissions", "offset", "admissions"),
    ]:
        row(name, expr, label)
    for name, point, rad, price, label in [
        ("far", "farPoint", "2*shrink*x/(3*k)", "201/100", "recognition far"),
        ("top", "topPoint", "2*x/(3*k)", "price", "recognition top"),
    ]:
        endpoint = name + "Hi"
        D(endpoint, q(bracket_sqrt(exact(rad, E), 10**15)))
        lo = f"({endpoint}-1/10^15)"
        C(name + "Bracket", f"{lo}>=0;{lo}^2<={rad};{rad}<{endpoint}^2")
        row(name + "Test", f"pad+{point}+{price}*{endpoint}", label)
    D("s", str({21: 249615, 22: 249425}.get(n, m - 1)))
    definitions(
        {"mass": "3*price*stepSize", "lastMass": "(2/3-stepSize^2*mass*squares(s))/t^2"}
    )
    C(
        "massGuards",
        "1<=s;s<m;mass>0;lastMass>0;3*(stepSize^2*mass*squares(s)+t^2*lastMass)/2==1",
    )
    row("privateScreens", "offset+lastMass/3+price*(s+1)*stepSize", "private screens")
    row("shapeDraws", "offset+(s*mass+lastMass)/3", "shape draws")
    M.lines.extend(
        [
            "theorem allOccupiedBands (i : Q) :",
            "    offset + ((s-i+1)*mass+lastMass)/3 + price*i*stepSize = privateScreens := by",
            "  unfold privateScreens mass",
            "  ring",
        ]
    )
    M.names.append("allOccupiedBands")
    if n <= 20:
        C("lastBand", "offset+lastMass/3+price*t==privateScreens")
    else:
        D("mu", "3*lastMass*t^2/4")
        den = 2**30
        hi = den
        lo = 0
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if F(mid, den) ** 3 <= E["mu"]:
                lo = mid
            else:
                hi = mid
        D("cubeHi", q(F(hi, den)))
        C(
            "timerBracket",
            "mu>0;mu<1/2;cubeHi-1/2^30>=0;(cubeHi-1/2^30)^3<=mu;mu<cubeHi^3;1946427657089792817269/10^21<1947/1000",
        )
        ref.match("top mass", E["lastMass"], "residual log-size fraction", E["mu"])
        row(
            "residual", "offset+lastMass/3+(1947/1000)*cubeHi", "residual factorization"
        )
    if n >= 16:
        row("splitBatch", "0", "small-divisor split batch")
    else:
        row("sweep", "v*b", "roughness test" if n == 11 else "roughness sweep")
    if n == 11:
        D("auxWidth", "161/100")
        D("auxPoint", "k*auxWidth/3+rho")
        D("auxJoint", "auxPoint+rho")
        row("auxRaw", "pad+auxJoint", "auxiliary raw")
        extra = {
            "auxiliary mean after two allowances": "(2*auxWidth-v)*b-auxJoint-2*xi",
            "auxiliary G.18": "(2*auxWidth-v)*b-rho",
            "auxiliary denominator above parents": "auxWidth-v",
            "auxiliary G.38": "(15*(1+auxWidth*b*k^2)-33)/(32*k^3)",
            "auxiliary G.32": "auxWidth*b/k",
            "auxiliary point floor": "36*k/25-auxPoint-xi",
            "auxiliary joint floor": "25*k/12-auxJoint-xi",
            "G.17 bandwise": "(15*(1+h-z)-33*x)/32",
        }
        C("auxiliaryGuards", ";".join(e + ">0" for e in extra.values()))
        for label, e in (lane | extra).items():
            ref.match("margin " + label, exact(e, E))
    if n in (14, 15, 16, 17):
        bridges(tag, M, child, row, ref)
    if levels:
        cleanup(M, levels, row, ref)
    ranked = sorted(values, key=values.get, reverse=True)
    runner = next(key for key in ranked if values[key] < E["cap"])
    count = sum(value == E["cap"] for value in values.values())
    assert count == (tiers or levels + 1)
    # Establish maximum and runner-up without reducing large lists in one kernel call.
    M.lines.append("def charges : List Q := [\n  " + ",\n  ".join(values) + "]")
    M.theorem(
        "roundMaximum",
        [
            "charges.max? = some cap",
            f"charges.count cap = {count}",
            f"(charges.filter (fun p => decide (p < cap))).max? = some {runner}",
        ],
    )
    M.close()
    from rounded import emit

    emit(M, tag, tiers, levels)
    summary.append((tag, E["cap"], count, runner, E[runner], E["cap"] - E[runner]))


start_banks = [
    ("1.52", "1.194", "1.350", "2.140", "1.364"),
    ("2", "1.103", "1.418", "2.434", "1.422"),
    ("2.8", ".991", "1.566", "3.159", "1.570"),
    ("3.7", ".917", "1.737", "4.089", "1.741"),
    ("4.5", ".886", "1.861", "4.804", "1.865"),
    ("5", ".869", "1.936", "5.262", "1.940"),
]


def bridges(tag, M, child, row, ref):
    D, C, E = M.define, M.checks, M.env
    n = int(tag[:2])
    fixed = {
        14: [("2.58", "1.05", "1.50", "2.90", "1.55")],
        15: [(E["v"], "1.05", "1.50", "2.90", "1.55")],
        16: [
            ("1.65", "1.15", "1.36", "2.200", "1.375"),
            ("2.40", "1.04", "1.45", "2.620", "1.457"),
            ("3.65", ".95", "1.66", "3.656", "1.666"),
            ("4.65", ".90", "1.84", "4.661", "1.850"),
            ("5.10", ".88", "1.91", "5.113", "1.924"),
        ],
        17: [] if tag.endswith("Small") else start_banks,
    }[n]
    for i in range(1, 1 + ({"17Small": 11, "17": 37}.get(tag, len(fixed)))):
        p, k, h, ge, gc, r = [
            x + str(i)
            for x in (
                "bridgeParent",
                "bridgeDegree",
                "bridgeHeight",
                "entryWidth",
                "cleanWidth",
                "bridgeLoss",
            )
        ]
        if i <= len(fixed):
            for name, val in zip((p, k, h, ge, gc), fixed[i - 1]):
                D(name, q(val))
            D(r, f"1/(3*{k}*b)")
        else:
            small = tag.endswith("Small")
            eta = "1/10^6" if small else "1/10^22"
            trim = "1/10^7" if small else "xi"
            d = f"(11/5+1/{child})/(3*b*j)+{eta}"
            D(k, {"1": "1182/1000", "2": "1055/1000"}.get(str(i), d) if small else d)
            D(r, f"1/(3*{k}*b)")
            D(gc, f"3*(j-{r}*(1+1/{child}))/{k}-{trim}")
            D(
                h,
                (f"min({child},min({gc},2*{gc}-(j+3*xi)/b))" if small else gc)
                + "-"
                + eta,
            )
            D(ge, f"3*((j-{r}/{child})*{h}-{r})/{k}-{trim}")
            raw = (f"min({ge},2*{ge}-{h}-(j+3*xi)/b)" if small else ge) + "-" + eta
            den = "10^6" if small else "grid"
            step = f"min(v,down(({raw})*{den})/{den})"
            D(p, q(exact(step, E)))
            C("bridgeStep" + str(i), f"{p}=={step}")
        C(
            "bridgeOrder" + str(i),
            f"1<{h};{h}<{child};{child}<{p};{p}<{ge};{gc}>{h};b>{r}/{child};15*{k}^3/4>1",
        )
        for role, width, y, debit in [
            ("entry", ge, h, f"({p}+{h})"),
            ("cleanup", gc, "1", h),
        ]:
            base = role + str(i)
            pt, joint, raw = base + "Point", base + "Joint", base + "Raw"
            D(pt, f"({k}*{width}/3+{r})/{y}")
            D(joint, f"{pt}+{r}/{child}")
            row(raw, f"pad+{joint}", printed=False)
            label = (f"bank {i} " if n >= 16 else "") + role
            ref.match(
                label, "point", E[pt], "joint", E[joint], "raw", E[raw], cap=E["cap"]
            )
            margins = {
                "mean after allowances": f"(2*{width}-{debit})*b-{joint}-2*xi",
                "rational variance": f"(2*{width}-{debit})*b-{r}/{child}",
                "G.38": f"(15*(1+{width}*b*{k}^2)-33)/(32*{k}^3)",
                "G.32": f"{width}*b/{k}",
                "point floor": f"36*{k}/25-{pt}-xi",
                "joint floor": f"25*{k}/12-{joint}-xi",
            }
            C(
                base + "Guards",
                ";".join(e + ">0" for e in margins.values()) + f";{width}>{y}",
            )
            if n == 17:
                C(base + "Radius", f"{width}<3*{y};8*{y}*b>2*{pt}")
            for key, e in margins.items():
                ref.match(label + " " + key, exact(e, E))
            geometry.append(
                (M.name, role, i, E[child], E[p], E[k], E[width], exact(debit, E))
            )
        child = p
    C("bridgeEnds", f"{child}==v")


def cleanup(M, levels, row, ref):
    D, C, E = M.define, M.checks, M.env
    D("ka", "4/(3*b*j)")
    D("ra", "1/(3*ka*b)")
    C("bankGuards", "b>ra;15*ka^3/4>1")
    y = "baseCeiling"
    margins = []
    for i in range(1, levels + 2):
        entry = i > levels
        role = "rational entry" if entry else f"ideal {i}"
        g, par, a, raw = [
            x + str(i) for x in ("boxWidth", "parent", "boxPoint", "boxRaw")
        ]
        D(g, f"3*((j-ra)*{y}-ra)/ka")
        if entry:
            D(par, "v")
            C("entryCeiling", f"{y}==v")
        else:
            rounding = f"min(v,down(grid*min({g}-xi,2*{g}-(j+3*xi)/b))/grid)"
            D(par, q(exact(rounding, E)))
            C("idealStep" + str(i), f"{y}<{par};{par}=={rounding}")
        debit = f"({par}+{y})" if entry else par
        D(a, f"(ka*{g}/3+ra)/{y}")
        row(raw, f"pad+{a}+ra", printed=False)
        ref.match(
            role,
            "child",
            E[y],
            "parent",
            E[par],
            "width",
            E[g],
            "raw",
            E[raw],
            cap=E["cap"],
        )
        area = f"(2*{g}-{debit})*b-j-2*xi"
        C(
            "boxGuards" + str(i),
            f"{par}<{g};{a}+ra==j;{g}<2*{y};8*b*{y}>2*{a};{a}+xi<36*ka/25;j+xi<25*ka/12;15*(1+{g}*b*ka^2)>33;{area}>=xi",
        )
        margins.append(exact(area, E))
        geometry.append((M.name, role, i, E[y], E[par], E["ka"], E[g], exact(debit, E)))
        y = par
    C(
        "ceilingGrowth",
        "3*(j-ra)/ka>1;(boxWidth1-xi-1)*grid>1;(2*boxWidth1-(j+3*xi)/b-1)*grid>1",
    )
    ref.match(
        "fixed coefficient",
        E["cap"],
        "raw boxes",
        levels + 1,
        "least area surplus",
        min(margins),
    )


def table(path, headers, records):
    with Path(path).open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(headers.split("|"))
        w.writerows(records)


if __name__ == "__main__":
    for tag in specs:
        witness(tag)
    table(
        "margins.tsv",
        "module|row|cost|coefficient|margin|margin decimal|standing headroom",
        rows,
    )
    table("guards.tsv", "module|theorem|comparison|slack", guards)
    table(
        "geometry.tsv",
        "module|role|index|child or previous cutoff|parent|degree|width|debit",
        geometry,
    )
    table(
        "comparison.tsv",
        "round|label|frozen output|headroom from printed cost|comparison",
        comparisons,
    )
    table(
        "ranking.tsv",
        "round|coefficient|ties|runner-up|runner-up cost|headroom",
        summary,
    )
