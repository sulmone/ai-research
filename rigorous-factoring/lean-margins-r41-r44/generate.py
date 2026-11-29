"""Emit inspectable Lean arithmetic from rational formulas. Never import source scripts."""

import ast
import csv
import os
import re
import sys
from fractions import Fraction as F
from math import ceil, floor, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import itertools

from compare import compare_covers, summarize
from discrete_gen import emit as emit_discrete
from geometry import old_geometry, round_summary, variant_b

SOURCE = Path(
    os.getenv("FACTORING", "..")
)
OUT = Path(__file__).resolve().parent
rows, guards, boxes, leaves, diffs = [], [], [], [], []
funcs = {
    "squares": lambda n: n * (n + 1) * (2 * n + 1) / 6,
    "up": ceil,
    "down": floor,
    "min": min,
    "max": max,
}


def q(value):
    return str(F(value))


def exact(expr, env):
    """Keep all divisions rational, including constant subexpressions."""

    class Numbers(ast.NodeTransformer):
        def visit_Constant(self, node):
            return ast.Call(ast.Name("F", ast.Load()), [node], [])

    tree = Numbers().visit(ast.parse(expr.replace("^", "**"), mode="eval"))
    return F(
        eval(
            compile(ast.fix_missing_locations(tree), "<formula>", "eval"),
            {"__builtins__": {}, "F": F, **funcs},
            env,
        )
    )


def lean(expr):
    # Function names are the small, explicitly declared rational vocabulary.
    def render(node):
        if isinstance(node, ast.BinOp):
            op = {
                ast.Add: "+",
                ast.Sub: "-",
                ast.Mult: "*",
                ast.Div: "/",
                ast.Pow: "^",
            }[type(node.op)]
            return f"({render(node.left)} {op} {render(node.right)})"
        if isinstance(node, ast.Call):
            return (
                "(" + node.func.id + " " + " ".join(render(a) for a in node.args) + ")"
            )
        if isinstance(node, ast.Name):
            return node.id
        if isinstance(node, ast.UnaryOp):
            return f"(-{render(node.operand)})"
        return str(node.value)

    return render(ast.parse(expr.replace("^", "**"), mode="eval").body)


class Module:
    def __init__(self, name):
        self.name, self.env, self.names = name, {}, []
        self.lines = [
            "import Ledger",
            "",
            "open Ledger",
            f"namespace {name}",
            "set_option maxHeartbeats 4000000",
            "set_option maxRecDepth 8192",
            "",
        ]

    def define(self, name, expr):
        expr = str(expr)
        self.env[name] = exact(expr, self.env)
        self.lines.append(f"def {name} : Q := {lean(expr)}")
        return self.env[name]

    def theorem(self, name, props):
        self.lines.append(
            "theorem "
            + name
            + " :\n    "
            + " ∧\n    ".join(props)
            + " := by decide +kernel\n"
        )
        self.names.append(name)

    def checks(self, name, tests):
        props = []
        for test in tests.split(";"):
            left, op, right = re.split(r"\s*(<=|>=|==|<|>)\s*", test.strip())
            a, b = exact(left, self.env), exact(right, self.env)
            assert {"<": a < b, ">": a > b, "<=": a <= b, ">=": a >= b, "==": a == b}[
                op
            ], (name, test, a, b)
            gap = a - b if op.startswith(">") else b - a
            guards.append((self.name, name, test, q(gap)))
            props.append(
                f"({lean(left)} : Q) "
                + {"<=": "≤", ">=": "≥", "==": "="}.get(op, op)
                + f" ({lean(right)} : Q)"
            )
        self.theorem(name, props)

    def row(self, name, expr, cap="cap"):
        value = self.define(name, expr)
        margin = self.env[cap] - value
        self.checks(
            name + "Price",
            f"{name} {'==' if margin == 0 else '<'} {cap}; {cap}-{name} == {q(margin)}",
        )
        rows.append(
            (
                self.name,
                name,
                q(value),
                q(self.env[cap]),
                q(margin),
                format(float(margin), ".16g"),
                q(self.env["cap"] - value),
            )
        )

    def close(self):
        self.lines.extend("#print axioms " + n for n in self.names)
        self.lines.append("end " + self.name)
        (OUT / (self.name + ".lean")).write_text("\n".join(self.lines) + "\n")


def bracket_sqrt(x, grid):
    return F(isqrt(floor(x * grid**2)) + 1, grid)


def root(f, lo, hi, n):
    lo, hi = F(lo), F(hi)
    for _ in range(n):
        mid = (lo + hi) / 2
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


params = {
    41: (
        ".84434021",
        "1.01385783",
        ".73806225",
        "1e-10",
        ".7071067812",
        ".70",
        28,
        30,
        14,
        53,
        "1.94570",
        "1.945711",
    ),
    42: (
        ".85032",
        "1.002",
        ".7377",
        "1e-8",
        ".707107",
        ".715",
        18,
        20,
        12,
        36,
        "1.94325",
        "1.94572",
    ),
    43: (
        ".85058",
        "1.00508",
        ".73778",
        "1e-8",
        ".707107",
        ".71437",
        18,
        20,
        12,
        36,
        "1.94315",
        "1.94326",
    ),
    44: (
        ".85058",
        "1.00508",
        ".73778",
        "1e-8",
        ".707107",
        ".71437",
        18,
        20,
        12,
        38,
        "1.9431417",
        "1.94326",
    ),
}


def witness(r):
    M = Module("Round" + str(r))
    D, C, R, E = M.define, M.checks, M.row, M.env
    b, k, t, xi, s, ratio, m, v, grid, levels, cap, timer = params[r]
    for n, val in zip(
        ["b", "k", "t", "xi", "scalar", "ratio", "m", "v", "grid", "cap", "timer"],
        [b, k, t, xi, s, ratio, 2**m, 2**v, 10**grid, cap, timer],
    ):
        D(n, q(val))
    for n, expr in {
        "slope": "51/100",
        "shrink": "8/25",
        "z": "3*k*t^2/2",
        "h": "z*(1/2+1/(100*m))",
        "x": "ratio*h",
        "rho": "1/(3*k*b)",
        "width": "(b+rho*(1+2*h+1/v)+3*xi)/(2*b-k/3)",
        "nearPoint": "k*width/3+(1+2*h)*rho",
        "farPoint": "k*slope/(3*shrink)",
        "topPoint": "k/(3*ratio)",
        "nearJoint": "nearPoint+rho/v",
        "farJoint": "farPoint+(1+slope*x)*rho",
        "topJoint": "topPoint+rho",
        "pad": "b+2*xi",
        "offset": "b+xi",
        "delta": "t/m",
        "unit": "2*scalar*delta",
        "trim": "1-1/(2*m)",
        "j": "cap-b-2*xi",
        "ka": "4/(3*b*j)",
        "ra": "1/(3*ka*b)",
        "inner": "194571/100000" if r <= 42 else "7773/4000",
    }.items():
        D(n, expr)
    C(
        "fieldGuards",
        "2*b>k/3;shrink>0;slope>shrink;2*slope>1;nearPoint>max(farPoint,topPoint);nearJoint>max(farJoint,topJoint);(2*width-1)*b-nearJoint==3*xi;(2*width-1)*b>(1+slope*x)*rho;b>rho/v;width>1;shrink*(width+(1+2*h)/(k^2*b))>slope;h>slope*x;2*h-(2+shrink)*x>"
        + ("15/100" if r == 41 else "13/100")
        + ";1/2>h;15/4>(1+2*h)/k^3;(255*(1-h)-513*x)/512>"
        + ({41: "12/10000", 42: "1/1000"}.get(r, "3/1000000"))
        + ";15>33*x;2*h/k^3+width*b/k>0;15*(1+2*h+width*b*k^2)>33;36*k/25>nearPoint+xi;25*k/12>nearJoint+xi",
    )
    C(
        "gridGuards",
        "2*scalar^2>1;h<trim*z;x<trim*z;trim*z<z;z<min(2*h,1);2*m-1-m/2>0;1+h-z>=1-h;2-2*(1-trim)*m>0;h>x;1<k;k<2",
    )
    for n, expr in {
        "nearRaw": "pad+nearJoint",
        "farRaw": "pad+farJoint",
        "topRaw": "pad+topJoint",
        "nearTest": "pad+nearPoint",
        "trialDivision": "b",
        "assembly": "2*b",
        "dependence": "2*b",
        "products": "35*b/17",
        "shortProbes": "0",
        "retainedSigns": "b",
        "expandedSigns": "2*b",
        "admissions": "offset",
        "splitBatch": "0" if r == 41 else "201*t/100",
    }.items():
        R(n, expr)
    for side, rad, point, price in [
        ("far", "2*shrink*x/(3*k)", "farPoint", "201/100"),
        ("top", "2*x/(3*k)", "topPoint", "2*scalar"),
    ]:
        D(side + "Rad", rad)
        for label, den in [
            ("Ledger", 10**15),
            ("Checker", 2**64),
            ("Audit", 2 ** ({41: 96, 42: 96, 43: 120, 44: 72}[r])),
        ] + ([("Independent", 10**24)] if r == 44 else []):
            name = side + label
            D(name + "Hi", q(bracket_sqrt(E[side + "Rad"], den)))
            C(
                name + "Bracket",
                f"{name}Hi-1/{den}>=0;({name}Hi-1/{den})^2<={side}Rad;{side}Rad<{name}Hi^2",
            )
            R(name + "Test", f"pad+{point}+({price})*{name}Hi")
    if r == 41:
        D("s", 255358431)
        D("lastMass", "(2/3-3*unit*delta^2*squares(s))/t^2")
        D("mu", "3*lastMass*t^2/4")
        D("rootHi", "547948635/2^30")
        C(
            "privateGuards",
            "0<3*unit;3*unit<lastMass;0<mu;mu<1/2;0<rootHi-1/2^30;(rootHi-1/2^30)^3<mu;mu<rootHi^3;timer-inner==1/10^6;(timer-inner)*rootHi>5/10^7;trim>(s/m)^2;z/m^2>1/2^59;3*unit/k>1/2^29;z*lastMass/k<1;lastMass*3*t^2/2<=1;6/(24*m+1)+3/(12*m+1)<1-trim;2^36/4-29-3>24*m",
        )
        R("draws", "offset+lastMass/3+s*unit")
        R("harvestOne", "draws+unit")
        R("timerOne", "offset+lastMass/3+timer*rootHi")
        C(
            "runner",
            "timerOne<harvestOne;harvestOne<cap-2/10^8;inner-cap==1/10^5;cap-382107/200000==7033/200000;(49/64)/(49/64+1/8)==49/57;(49/57)*(1/2-1/16-1/2^512)>1/4",
        )
    else:
        a, b2, end, share, n1, n2 = (
            (207703, 215542, 259336, "1/2", 455611777, 569044062)
            if r == 42
            else (198236, 205102, 259158, "435337/10^6", 435971433, 569953169)
        )
        for name, val in [
            ("s", a),
            ("skipTo", b2),
            ("last", end),
            ("shareOne", share),
            ("shareTwo", "1-shareOne"),
        ]:
            D(name, val)
        for side, share, ss, num in [
            ("One", "shareOne", "squares(s)", n1),
            ("Two", "shareTwo", "(squares(last)-squares(skipTo))", n2),
        ]:
            mu, tail, hi = ["mu" + side, "tail" + side, "hi" + side]
            D(mu, f"{share}-(9/2)*unit*delta^2*{ss}")
            D(tail, f"2*{mu}/(9*t^2)")
            D(hi, f"{num}/2^30")
            C(
                "allocation" + side,
                f"0<{mu};{mu}<{share};{share}<1;0<{hi}-1/2^30;({hi}-1/2^30)^3<{mu};{mu}<{hi}^3;6*min(unit,{tail})/k>1/2^17;(timer-inner)*{hi}>4/10^6",
            )
        D("total", "(s+last-skipTo)*unit+tailOne+tailTwo")
        R("draws", "offset+total")
        R("harvestOne", "draws+unit")
        R("timerOne", "offset+(last-skipTo)*unit+tailOne+tailTwo+timer*hiOne")
        R("harvestTwo", "offset+(last+1)*unit+tailTwo")
        R("timerTwo", "offset+tailTwo+timer*hiTwo")
        C(
            "privateGuards",
            "0<s;s<skipTo;skipTo<last;last<m;trim>(last/m)^2;3*total/k-1/z>2;z/m^2>1/2^40;timer-inner==1/10^5;total-s*unit-tailOne==tailTwo+(last-skipTo)*unit;9/(24*m)<1-trim;5/16/(11/16)==5/11;5/11<1/2;2^30/4-19>24*m",
        )
        cmp = {
            42: "nearRaw<harvestOne;harvestOne<harvestTwo;harvestTwo<cap-5/10^5;19457/10000-cap==49/20000",
            43: "nearRaw<timerOne;timerOne<timerTwo;timerTwo<cap-8/10^6;inner-cap==1/10000",
            44: "timerOne<timerTwo;timerTwo<cap-8/10^8;38863/20000-cap==83/10^7;cap-3886273/2000000==13/2500000",
        }[r]
        C("runner", cmp)
    runner = "harvestOne" if r == 41 else "harvestTwo" if r == 42 else "timerTwo"
    C(
        "oldMaximum",
        ";".join(
            f"{n}<{runner}" for mod, n, *_ in rows if mod == M.name and n != runner
        ),
    )
    row_names = [n for mod, n, *_ in rows if mod == M.name]
    aux(M, r, levels)
    round_summary(M, r, levels, runner, row_names)
    old_geometry(M, r, levels)
    if r == 41:
        variant_b(M)
    compare_witness(M, r)
    summarize(M, r, levels, SOURCE, comparison, exact)
    M.close()


def degree(k, n):
    lo, hi = 0, 2
    target = k**3 * n / int(n).bit_length()
    while hi**3 < target:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 < target:
            lo = mid
        else:
            hi = mid
    return hi + (hi % 2 == 0)


def aux(M, r, levels):
    D, C, E, R = M.define, M.checks, M.env, M.row
    D("n", "2^800+37")
    D("mb", 801)
    for coeff, name in [("k", "dOld"), ("ka", "da")]:
        val = degree(E[coeff], E["n"])
        D(name, val)
        C(
            name + "Odd",
            f"{name}==2*{val // 2}+1;({name}-2)^3*mb<{coeff}^3*n;{coeff}^3*n<={name}^3*mb",
        )
    for name, expr in {
        "eb": "up(b*dOld*mb/k)",
        "loM": "(n-1)/da-1",
        "hiM": "n/da",
        "sqrtDa": q(isqrt(int(E["da"]))),
        "sigma": "4*sqrtDa*eb",
        "height": "hiM+sigma+32*(mb+da)",
        "scale": "da*mb/ka",
    }.items():
        D(name, expr)
    C(
        "commonAux",
        "2^800<=n;n<2^801;sqrtDa^2<=da;da<(sqrtDa+1)^2;0<ra;b>ra;15*ka^3/4>1;height<15*da^2*mb/4;3*(j-ra)/ka>1;3*(j-2*ra)/ka-xi>1+1/grid;6*(j-2*ra)/ka-(j+3*xi)/b>1+1/grid",
    )
    D("parent00", "1")
    areas = []
    for i in range(1, levels + 2):
        entry = i == levels + 1
        tag = f"{i:02}"
        child = "parent" + f"{i - 1:02}"
        g, par, debit, pt = "g" + tag, "parent" + tag, "debit" + tag, "pt" + tag
        D(g, f"3*((j-ra)*{child}-ra)/ka")
        allowed = f"min(v,down(grid*min({g}-xi,2*{g}-(j+3*xi)/b))/grid)"
        D(par, "v" if entry else q(exact(allowed, E)))
        D(debit, "2*v" if entry else par)
        D(pt, f"(ka*{g}/3+ra)/{child}")
        if not entry:
            C(
                "parentStep" + tag,
                f"{par}=={allowed};{child}<{par};{par}"
                + ("==v" if i == levels else "<v"),
            )
        else:
            C("entryCutoff", f"{child}==v;{par}==v;{debit}==2*v")
        D("area" + tag, f"(2*{g}-{debit})*b-j-2*xi")
        C(
            "guards" + tag,
            f"{par}<{g};{par}<2*{child};{g}<2*{child};area{tag}>xi;(2*{g}-{debit})*b>ra;{g}*b/ka>0;15*(1+{g}*b*ka^2)>33;{pt}+xi<36*ka/25;j+xi<25*ka/12;8*{child}*b>2*{pt};{pt}==3*j/4;ra==j/4",
        )
        R("raw" + tag, f"pad+{pt}+ra")
        R("recognition" + tag, f"pad+{pt}")
        areas.append((E["area" + tag], i))
        boxes.append(
            (
                M.name,
                tag,
                "entry" if entry else "ideal",
                q(E[child]),
                q(E[par]),
                q(E[g]),
                q(E[debit]),
                q(E["area" + tag]),
            )
        )
        # Integer rounding checks on the witness input. The floor/ceiling witnesses
        # have their own exact equalities so later proofs can reduce small terms.
        for name, expr in {
            "w": "up(" + g + "*eb)",
            "wc": f"up({child}*eb)",
            "wp": f"up({par}*eb)",
        }.items():
            D(name + tag, q(exact(expr, E)))
            C(name + "Rounded" + tag, f"{name}{tag}=={expr}")
        w, wc, wp = ("w" + tag, "wc" + tag, "wp" + tag)
        charged = wp + "+" + wc if entry else wp
        D("charge" + tag, charged)
        ch = "charge" + tag
        endpt = f"(loM+da*({w}-1)-16*({ch}+mb+da))"
        period = f"(hiM+3*{w}+{ch}+8)"
        fp = f"(ka*(height+da*{w})/(3*da*{wc}))"
        C(
            "rounded" + tag,
            f"{w}>max({wc},{wp})+6;max({w},up(v*eb))+3<loM;3*up(v*eb)+2*{w}+100*mb<sigma;sigma<loM;2*(height+da*{w})<n-1;{endpt}>{period};15*{endpt}>33*{period}+32*da;{fp}<{pt}+xi;{fp}+ra*(1+({w}+1)/loM)<j+xi;2*{w}-{ch}-up((j+xi)*scale)>xi*scale",
        )
    minarea, loc = min(areas)
    C(
        "leastArea",
        ";".join(f"area{loc:02}<=area{i:02}" for _, i in areas)
        + f";area{loc:02}=={q(minarea)}",
    )


def comparison(source, where, expected, actual):
    assert F(expected) == actual, (source, where, expected, actual)
    diffs.append((source, where, q(expected), q(actual), "0"))


def compare_witness(M, r):
    E = M.env
    src = OUT / "reference"
    checker = dict(
        zip(
            (
                "old near raw",
                "old far raw",
                "old top raw",
                "old near recognition",
                "old far recognition",
                "old top recognition",
                "shape draws",
                "private screens",
                "residual factorization",
                "admissions",
                "small prime table",
                "small-divisor split batch",
                "bank setup and short probes",
                "retained signs",
                "expanded signs",
                "assembly",
                "dependence",
                "products and roots",
                "coordinate 1 harvest",
                "coordinate 1 residual",
                "coordinate 2 harvest",
                "coordinate 2 residual",
            ),
            [
                "nearRaw",
                "farRaw",
                "topRaw",
                "nearTest",
                "farCheckerTest",
                "topCheckerTest",
                "draws",
                "harvestOne",
                "timerOne",
                "admissions",
                "trialDivision",
                "splitBatch",
                "shortProbes",
                "retainedSigns",
                "expandedSigns",
                "assembly",
                "dependence",
                "products",
                "harvestOne",
                "timerOne",
                "harvestTwo",
                "timerTwo",
            ],
        )
    )
    ledger = dict(
        zip(
            (
                "raw near",
                "raw far",
                "raw top",
                "recognition near",
                "recognition far",
                "recognition top",
                "shape draws",
                "admissions",
                "trial division and setup",
                "small-divisor split batch",
                "short probe setup",
                "retained signs",
                "expanded signs",
                "assembly",
                "dependence",
                "products and root upper",
                "first lower harvest",
                "first residual",
                "second lower harvest",
                "second residual",
            ),
            [
                "nearRaw",
                "farRaw",
                "topRaw",
                "nearTest",
                "farLedgerTest",
                "topLedgerTest",
                "draws",
                "admissions",
                "trialDivision",
                "splitBatch",
                "shortProbes",
                "retainedSigns",
                "expandedSigns",
                "assembly",
                "dependence",
                "products",
                "harvestOne",
                "timerOne",
                "harvestTwo",
                "timerTwo",
            ],
        )
    )
    f = src / f"check-sol-r{r}.out"
    for label, price, gap in re.findall(
        rf"^r{r} (.*?) ([\d/]+) headroom ([\d/]+)$", f.read_text(), re.MULTILINE
    ):
        key = checker.get(label)
        if key is None:
            key = "raw" + (
                f"{params[r][9] + 1:02}"
                if label == "entry raw"
                else f"{int(label.split()[1]):02}"
            )
        comparison(f.name, label, price, E[key])
        comparison(f.name, label + " headroom", gap, E["cap"] - E[key])
    mins = ast.literal_eval(
        next(
            line.split("margins ", 1)[1]
            for line in f.read_text().splitlines()
            if line.startswith("r18 minimum margins")
        )
    )
    comparison(
        f.name,
        "least auxiliary mean surplus",
        mins["mean after both allowances"],
        min(E[k] for k in E if re.fullmatch(r"area\d+", k)),
    )
    f = src / f"ledger-r{r}.out"
    if r == 41:
        for label in (
            "first lower harvest",
            "first residual",
            "second lower harvest",
            "second residual",
        ):
            ledger.pop(label)
        ledger.update(
            {"private screens": "harvestOne", "residual factorization": "timerOne"}
        )
    transcript = f.read_text().replace("r41 recovery ", "r41 ")
    for label, key in ledger.items():
        value = re.search(rf"^r{r} {label} ([\d/]+)$", transcript, re.MULTILINE)[1]
        comparison(f.name, label, value, E[key])
    matches = re.findall(
        r"^r\d+ (ideal \d+|rational entry) child ([\d/]+) parent ([\d/]+) width ([\d/]+) raw ([\d/]+)$",
        transcript,
        re.MULTILINE,
    )
    assert len(matches) == params[r][9] + 1
    for i, (label, y, p, g, raw) in enumerate(matches, 1):
        for field, v, key in [
            ("child", y, f"parent{i - 1:02}"),
            ("parent", p, f"parent{i:02}"),
            ("width", g, f"g{i:02}"),
            ("raw", raw, f"raw{i:02}"),
        ]:
            comparison(f.name, label + " " + field, v, E[key])
    if r == 41:
        f = SOURCE / "review/rb-pair-audit-r41/boxes.tsv"
        for line in csv.DictReader(f.open(), delimiter="\t"):
            i = int(line["index"])
            for key, field in [
                (f"parent{i - 1:02}", "child"),
                (f"parent{i:02}", "parent"),
                (f"g{i:02}", "width"),
                (f"debit{i:02}", "area debit"),
                (f"raw{i:02}", "charge"),
                (f"area{i:02}", "net mean surplus"),
            ]:
                comparison("r41/boxes.tsv", f"box {i} {field}", line[field], E[key])


def cover(label, parts, bits, sqrtgrid, published):
    c = F("1.9431365")
    L = F(9, 4)
    scale = 10**12
    M = Module("Cover" + label)
    M.lines[0] = "import Model\nopen Model"
    D, C, E = M.define, M.checks, M.env
    D("c", q(c))
    D("ceiling", q(F(published, scale)))
    for name, val in [("cut", c), ("s", 2 * c)]:
        D(name, q(bracket_sqrt(val, sqrtgrid) - F(1, sqrtgrid)))
        C(
            name + "Bracket",
            f"0<{name};{name}^2<={q(val)};{q(val)}<({name}+1/{sqrtgrid})^2",
        )
    D("cutoffOne", "9*c*(c^2/2-4*cut/3)/2")
    C("unchangedCutoff", "cutoffOne<1;up(cutoffOne*10^12)==255945887190;ceiling<1")
    u0, u1 = root(lambda u: L * (5 * u + 7 * u * u + 3 * u**3) - 3 / c**3, 0, 1, 72)
    universal = label in ("Binary", "Ternary")
    if universal:
        D("ul", q(u0))
        D("uh", q(u1))
        C("polynomialBranch", "(9/4)*c^3*uh*(1+uh)^2<1;uh-ul==1/2^72")
    stack = [(F(0), c)]
    closed = []
    while stack:
        lo, hi = stack.pop()
        v = min(hi, max(lo, c / 2))
        product = v * (c - v)
        ag = 4 * c - 9 * product**2
        if ag >= 0:
            closed.append((lo, hi, "area", ag, None))
            continue
        A = 9 * product - 3 * E["s"]
        d = 1 / (A * c**3)
        room = c - lo
        if universal:
            xh = bracket_sqrt(u1 / d, 2**72)
            xl = xh - F(1, 2**72)
            yl, yh = root(lambda y, d=d, room=room: y + d * y**3 - room, 0, 2, 73)
            peak = xh**3 * (1 / c**3 - L * (u0 + u0**2 + u0**3 / 3))
        else:
            xl, xh = root(
                lambda x, d=d: (
                    L * (5 * d * x * x + 7 * (d * x * x) ** 2 + 3 * (d * x * x) ** 3)
                    - 3 / c**3
                ),
                0,
                2,
                bits,
            )
            yl, yh = root(lambda y, d=d, room=room: y + d * y**3 - room, 0, 2, bits)
            peak = xh**3 / c**3 - L * (d * xl**5 + d**2 * xl**7 + d**3 * xl**9 / 3)
        ub = peak + (L / 3 + 1 / c**3) * yh**3
        if ub < 1:
            closed.append((lo, hi, "capacity", 1 - ub, (xl, xh, yl, yh, d, ub)))
        else:
            edges = [lo + i * (hi - lo) / parts for i in range(parts + 1)]
            stack.extend(reversed(list(itertools.pairwise(edges))))
    closed.sort()
    assert closed[0][0] == 0 and closed[-1][1] == c
    assert all(a[1] == z[0] for a, z in itertools.pairwise(closed))
    area_count = sum(kind == "area" for _, _, kind, _, _ in closed)
    assert (area_count, len(closed)) == ((16, 33) if parts == 3 else (12, 28))
    D("edge00", "0")
    pieces = []
    caps = []
    for i, (lo, hi, kind, gap, data) in enumerate(closed, 1):
        tag = f"{i:02}"
        prev = f"edge{i - 1:02}"
        edge = "edge" + tag
        D(edge, "c" if hi == c else q(hi))
        C("interval" + tag, f"{prev}<{edge}")
        leaves.append(
            (
                label,
                tag,
                q(lo),
                q(hi),
                kind,
                q(gap),
                q(1 - gap) if kind == "capacity" else "",
                str(float(gap)),
            )
        )
        args = f"c s ceiling {prev} {edge}"
        if kind == "area":
            M.theorem("area" + tag, [f"9*(vertexProduct {prev} {edge} c)^2 ≤ 4*c"])
            proof = f"area_cell area{tag}"
        else:
            xl, xh, yl, yh, d, ub = data
            for key, val in zip(("xl", "xh", "yl", "yh"), (xl, xh, yl, yh)):
                D(key + tag, q(val))
            extra = "ul uh " if universal else ""
            tagargs = " ".join(key + tag for key in ("xl", "xh", "yl", "yh"))
            meth = "Universal" if universal else "Direct"
            M.theorem("bounds" + tag, [f"{meth} {args} {extra}{tagargs}"])
            D("upper" + tag, q(ub))
            ubformula = (
                f"universalQ c ul xh{tag} yh{tag}"
                if universal
                else f"directQ c (dQ c s {prev} {edge}) xl{tag} xh{tag} yh{tag}"
            )
            M.theorem(
                "exactBound" + tag,
                [f"{ubformula} = upper{tag}", f"upper{tag} ≤ ceiling"],
            )
            # Check the source grid, and that the peak lies on the polynomial branch.
            width = F(1, 2**72) if universal else F(2, 2**bits)
            C("grids" + tag, f"xh{tag}-xl{tag}=={q(width)};yh{tag}-yl{tag}=={q(width)}")
            if not universal:
                M.theorem(
                    "peakBranch" + tag,
                    [
                        f"9/4*(xh{tag}+dQ c s {prev} {edge}*xh{tag}^3)^2 < rateQ c s {prev} {edge}"
                    ],
                )
            caps.append(("upper" + tag, ub))
            proof = ("universal_cell" if universal else "direct_cell") + f" bounds{tag}"
        piece = f"piece{tag}"
        M.lines.append(
            f"theorem {piece} : Covered c s ceiling {prev} {edge} := single ({proof})"
        )
        M.names.append(piece)
        pieces.append(piece)
    name, worst = max(caps, key=lambda pair: pair[1])
    assert ceil(worst * scale) == published
    C(
        "roundedWorst",
        ";".join(f"{v}<={name}" for v, _ in caps)
        + f";ceiling-1/10^12<{name};{name}<=ceiling;up({name}*10^12)=={published}",
    )

    def joined(p):
        if len(p) == 1:
            return p[0]
        mid = len(p) // 2
        return "(join " + joined(p[:mid]) + " " + joined(p[mid:]) + ")"

    M.lines.append(
        "theorem fullCover : Covered c s ceiling 0 c := by\n  simpa only [edge00, "
        + edge
        + ", Rat.cast_zero] using "
        + joined(pieces)
    )
    M.names.append("fullCover")
    M.lines.extend(
        [
            "theorem finiteExclusion : Excludes c s ∧ 9*(c:ℝ)*((c:ℝ)^2/2-4*Real.sqrt c/3)/2 < 1 := by",
            "  constructor",
            "  · apply excludes_of_cover _ _ fullCover",
            "    · have h := sqrt_lower (c := 2*c) (s := s) (by decide +kernel) (by decide +kernel)",
            "      simpa only [Rat.cast_mul, Rat.cast_ofNat] using h",
            "    · exact_mod_cast unchangedCutoff.2.2",
            "  · exact one_cutoff (s := cut) (by decide +kernel) (by decide +kernel) unchangedCutoff.1",
        ]
    )
    M.names.append("finiteExclusion")
    M.close()
    return label, area_count, len(caps), q(worst), published


def table(name, columns, data):
    with (OUT / name).open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(columns.split())
        w.writerows(data)


def main():
    for r in params:
        witness(r)
    covers = [
        cover(*args)
        for args in [
            ("Ledger", 2, 38, 10**15, 999999975187),
            ("Checker", 2, 48, 2**64, 999999975174),
            ("Binary", 2, 72, 2**72, 999999975174),
            ("Ternary", 3, 72, 2**72, 999999818287),
        ]
    ]
    compare_covers(covers, leaves, SOURCE, comparison)
    emit_discrete()
    table(
        "margins.tsv",
        "round row cost_exact comparison_cap headroom_exact headroom_decimal round_cap_minus_cost",
        rows,
    )
    table("guards.tsv", "module theorem comparison slack_exact", guards)
    table(
        "boxes.tsv",
        "round index role child parent width debit area_after_allowances",
        boxes,
    )
    table(
        "leaves.tsv",
        "cover leaf left right reason margin_exact capacity_upper margin_decimal",
        leaves,
    )
    table(
        "covers.tsv",
        "cover area_leaves capacity_leaves largest_upper_exact upward_ticks_1e-12",
        covers,
    )
    table("comparison.tsv", "source field printed reconstructed difference", diffs)


if __name__ == "__main__":
    main()
