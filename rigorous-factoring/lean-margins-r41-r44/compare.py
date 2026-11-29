"""Compare source text as data; only the local generator supplies Lean formulas."""

import ast
import re
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path


def aliases(records, names, expr):
    for name in names.split("|"):
        records[name] = expr


def summarize(M, r, levels, primary, comparison, exact):
    E, C = M.env, M.checks
    old = {}
    for names, expr in [
        (
            "own mean less joint and two slacks|old near mean after allowances|old near mean|old area after allowances",
            "(2*width-1)*b-nearJoint-2*xi",
        ),
        (
            "rational count|old rational variance|old variance",
            "(2*width-1)*b-(1+slope*x)*rho",
        ),
        ("point floor|old point floor", "36*k/25-nearPoint-xi"),
        ("joint floor|old joint floor", "25*k/12-nearJoint-xi"),
        ("old point and joint floors", "min(36*k/25-nearPoint,25*k/12-nearJoint)-xi"),
        ("base mask|old rational unit mask|old unit mask", "b-rho/v"),
        ("width above child at base|old width at base|old width separation", "width-1"),
        (
            "top above internal widths|old fixed top dominates internal width",
            "h-slope*x",
        ),
        (
            "near ratio decreases|old near ratio monotonicity|old near point monotonicity|old point monotonicity",
            "shrink*(width+(1+2*h)/(k^2*b))-slope",
        ),
        ("top G.17|old top G.17|old G.17", "(255*(1-h)-513*x)/512"),
        ("internal G.12|old internal G.12|old G.12", "(15-33*x)/32"),
        (
            "old (29)|old modulus (29)|old root modulus|old three roots",
            "2*h-(2+shrink)*x",
        ),
        ("input height guard|old raw guard|old raw size", "1/2-h"),
        ("old G.57|old height", "15/4-(1+2*h)/k^3"),
        ("old G.32", "2*h/k^3+width*b/k"),
        ("old G.38", "(15*(1+2*h+width*b*k^2)-33)/(32*k^3)"),
        (
            "internal area grows|old internal area slope|old area growth|old moving area slope",
            "2*slope-1",
        ),
        (
            "internal width gap grows|old denominator growth|old moving width slope",
            "slope-shrink",
        ),
        ("old denominator width slopes", "min(width-1,min(slope-shrink,h-slope*x))"),
        ("ECM trial surplus", "2*scalar^2-1"),
        ("least endpoint", "z/m^2"),
        ("least band trim", "(1-trim)*z/m^2"),
        ("least parent minus width", "(trim*z-h)/m^2"),
        (
            "least own area|smallest private area|old first own area|old individual top area",
            "(2*h-z)/m^2",
        ),
        ("old first incoming area|old incoming top area", "(2*h-x)/m^2"),
        ("least width minus child", "(h-x)/m^2"),
        ("largest private endpoint below one|private band room below Q", "1-z"),
        ("adjacent separation at i=1", "trim*z/m^2"),
        ("adjacent separation increases", "2-(2*s+1)*(1-trim)"),
        ("last jump separation", "z*(trim-(s/m)^2)"),
        ("smallest top ordering", "min(trim*z-h,min(h-x,(1-trim)*z))/m^2"),
    ]:
        aliases(old, names, expr)
    aux = {}
    checker = {}
    for code, names, key, fmt in [
        (
            "Mean",
            "mean|area after allowances|area",
            "mean after both allowances",
            "area{i}",
        ),
        (
            "Variance",
            "variance|rational variance",
            "rational variance",
            "(2*g{i}-debit{i})*b-ra",
        ),
        (
            "Denominator",
            "denominator|width over parent|parent separation|width minus parent",
            None,
            "g{i}-parent{i}",
        ),
        ("Width", "width ratio|width below 2y", "width ratio", "2*parent{p}-g{i}"),
        ("Parent", "height ratio|parent ratio", None, "2*parent{p}-parent{i}"),
        ("Point", "point floor", "point floor", "36*ka/25-pt{i}-xi"),
        ("Joint", "joint floor", "joint floor", "25*ka/12-j-xi"),
        ("Endpoint", "G.32", "G.32", "g{i}*b/ka"),
        ("Period", "G.38", "G.38", "(15*(1+g{i}*b*ka^2)-33)/(32*ka^3)"),
        ("Height", "G.57|height", "height", "15/4-1/ka^3"),
        ("Mask", "mask|unit|unit mask", "unit mask", "b-ra"),
        ("Radius", "radius", "radius deletion", "8*parent{p}*b-2*pt{i}"),
    ]:
        exprs = list(
            dict.fromkeys(
                fmt.format(i=f"{i:02}", p=f"{i - 1:02}") for i in range(1, levels + 2)
            )
        )
        least = min(exprs, key=lambda e: exact(e, E))
        value = exact(least, E)
        C(
            "minimum" + code,
            ";".join(
                [
                    f"{least}=={value}",
                    f"{least}>0",
                    *(f"{e}>={value}" for e in exprs if e != least),
                ]
            ),
        )
        aliases(aux, names, least)
        if key:
            checker[key] = value
    path = Path(__file__).with_name("reference") / f"check-sol-r{r}.out"
    d = ast.literal_eval(
        next(
            line.split("margins ", 1)[1]
            for line in path.read_text().splitlines()
            if line.startswith("r18 minimum margins")
        )
    )
    assert d.keys() == checker.keys()
    for key, v in d.items():
        comparison(path.name, key, v, checker[key])
    costs = {}
    for names, expr in [
        ("near raw|old near raw", "nearRaw"),
        ("near recognition|old near recognition", "nearTest"),
        ("far raw|old far raw", "farRaw"),
        ("top raw|old top raw", "topRaw"),
        ("far recognition|old far recognition", "farAuditTest"),
        ("top recognition|old top recognition", "topAuditTest"),
        (
            "53 ideal searches and entry|36 ideal levels and entry|36 ideals and entry|38 ideal searches and rational entry",
            "raw01",
        ),
        (
            "lower harvest (all stages)|coordinate 1 lower (207703 rows)|side 1 lower x198236|side 1 lower (198236 rows)",
            "harvestOne",
        ),
        (
            "coordinate 2 lower (43794 rows)|side 2 lower x54056|side 2 lower (54056 rows)",
            "harvestTwo",
        ),
        ("both residual slices|coordinate 1 residual|side 1 residual", "timerOne"),
        ("coordinate 2 residual|side 2 residual", "timerTwo"),
        ("initial shape draws|draws|draw and decode", "draws"),
        (
            "expanded products and roots|products and roots|products and verified roots|products and integral roots",
            "products",
        ),
        (
            "assembly, expanded signs and solve|expanded sign, assembly, kernel|assembly, expanded signs, solve|expanded signs, assembly and kernel",
            "assembly",
        ),
        ("tree admissions|admit|admissions|admission", "admissions"),
        (
            "sieve, labels and retained signs|base, sparse sort, retained probes|table, retained signs, sort|table, sort and retained probes",
            "retainedSigns",
        ),
        (
            "setup, short probes, small divisor|field and short-probe setup|short probes and setup|field setup and short probes",
            "shortProbes",
        ),
        ("small-prime batch|H.3 guard|small-divisor guard", "splitBatch"),
        ("auxiliary algebraic opportunities incl. tests", "recognition01"),
        ("auxiliary scan", "auxScan"),
        ("scan and resampling", "scanAndResample"),
        ("private collection", "privateCollection"),
        ("augmented solve", "augmentedSolve"),
        ("products and verification", "productsFast"),
        ("restart debit", "cap-fastCap"),
        (
            "runner-up headroom|gap to second timer",
            "cap-" + ({41: "harvestOne", 42: "harvestTwo"}.get(r, "timerTwo")),
        ),
        ("gain over r41", "19457/10000-cap"),
        ("r43 reduction", "38863/20000-cap"),
        ("interval width", "cap-3886273/2000000"),
    ]:
        aliases(costs, names, expr)
    other = {}
    for names, expr in [
        ("prefix mass per band", "3*unit"),
        ("last mass", "lastMass"),
        ("size fraction", "mu"),
        ("cube-root upper endpoint", "rootHi"),
        ("timer strict margin lower bound", "(timer-inner)*rootHi"),
        ("P|private P", "total"),
        (
            "K/d minus roughness bound|character gap|position surplus over omega bound",
            "3*total/k-1/z",
        ),
        ("auxiliary degree coefficient", "ka"),
    ]:
        aliases(other, names, expr)
    for j, s in enumerate(["One", "Two"], 1):
        for names, expr in [
            (f"coordinate {j} mu|side {j} mu|side {j} size", "mu" + s),
            (
                f"coordinate {j} terminal rebate|side {j} r|side {j} terminal rebate",
                "tail" + s,
            ),
            (f"side {j} u|side {j} cube ceiling", "hi" + s),
            (f"side {j} lower allocation", "share" + s + "-mu" + s),
        ]:
            aliases(other, names, expr)
    audited = primary / f"review/rb-pair-audit-r{r}/audit.out"
    count = 0
    guardcount = 0
    prev = None
    for line in audited.read_text().splitlines():
        if line.startswith("box "):
            _, ident, child, par, width, debit, one, two = line.split()
            raw, area = (two, one) if r == 42 else (one, two)
            i = int(ident) if ident.isdigit() else levels + 1
            for n, val in [
                (f"parent{i - 1:02}", child),
                (f"parent{i:02}", par),
                (f"g{i:02}", width),
                (f"debit{i:02}", debit),
                (f"area{i:02}", area),
                (f"raw{i:02}", raw),
            ]:
                comparison(f"r{r}/audit.out", f"box {i} {n}", val, E[n])
            continue
        match = (
            re.fullmatch(r"(.*?): ([\d/]+)  \(.+\)", line)
            if r == 44
            else re.fullmatch(r"\s*(.*?)\s{2,}[.0-9e+\-]+\s{2,}([\d/]+)", line)
        )
        if not match:
            continue
        key, value = match.groups()
        expr = None
        if key in old:
            expr = old[key]
            guardcount += 1
            C(f"printedFieldGuard{guardcount:02}", f"{expr}=={value};{expr}>0")
        elif key in costs:
            expr = costs[key]
            count += 1
            prev = expr
        elif key in other:
            expr = other[key]
        elif key == "headroom":
            expr = "cap-" + prev
        elif key.startswith(("aux ", "auxiliary minimum ")):
            nk = re.sub(r" min at \d+$| \(level \d+\)$", "", " ".join(key.split()[1:]))
            expr = aux[nk.removeprefix("minimum ")]
        if expr is not None:
            comparison(f"r{r}/audit.out", key, value, exact(expr, E))
    assert count > 15
    if r == 44:
        independent(M, primary, comparison)


def independent(M, primary, comparison):
    E = M.env
    ids = dict(
        zip(
            (
                "H.3 small divisor batch",
                "all draws",
                "first lower, every occupied band",
                "first residual",
                "second lower, every occupied band",
                "second residual",
                "admissions",
                "old near raw",
                "old near recognition",
                "old far raw",
                "old top raw",
                "old far recognition",
                "old top recognition",
                "field setup and short probe construction",
                "probe on retained occurrences",
                "directory",
                "assembly",
                "expanded signs",
                "sparse solve",
                "products and verified roots",
            ),
            [
                "splitBatch",
                "draws",
                "harvestOne",
                "timerOne",
                "harvestTwo",
                "timerTwo",
                "admissions",
                "nearRaw",
                "nearTest",
                "farRaw",
                "topRaw",
                "farIndependentTest",
                "topIndependentTest",
                "shortProbes",
                "retainedSigns",
                "trialDivision",
                "assembly",
                "expandedSigns",
                "dependence",
                "products",
            ],
        )
    )
    text = (primary / "review/rb-r44-recompute/independent.out").read_text()
    for line in text.splitlines():
        if line.startswith("BOX\t"):
            _, label, child, width, debit, area = line.split("\t")
            i = 39 if label == "rational entry" else int(label.split()[1])
            for n, v in [
                (f"parent{i - 1:02}", child),
                (f"g{i:02}", width),
                (f"debit{i:02}", debit),
                (f"area{i:02}", area),
            ]:
                comparison("independent.out", label + " " + n, v, E[n])
        if not line.startswith("ROW\t"):
            continue
        _, label, lo, hi, _, gap = line.split("\t")
        key = ids.get(label)
        if key is None:
            tag = "39" if label.startswith("rational entry") else label.split()[1]
            key = label.split()[-1] + tag
        v = E[key]
        comparison("independent.out", label + " high", hi, v)
        adjustment = {
            "farIndependentTest": F("2.01"),
            "topIndependentTest": 2 * E["scalar"],
        }.get(key, 0)
        comparison("independent.out", label + " low", lo, v - adjustment / F(10**24))
        comparison("independent.out", label + " headroom", gap, E["cap"] - v)


def compare_covers(covers, leaves, primary, comparison):
    def dec(value):
        with localcontext() as ctx:
            ctx.prec = 24
            v = F(value)
            return Decimal(v.numerator) / Decimal(v.denominator)

    lookup = {
        (name, F(l), F(r)): (reason, ub) for name, _, l, r, reason, _, ub, _ in leaves
    }
    root = primary / "review/rb-r44-recompute"
    for path in [root / "independent.out", root / "comparison.out"]:
        for line in path.read_text().splitlines():
            fields = line.split("\t")
            if fields[0] == "LEAF":
                _, kind, l, r, reason, *rest = fields
                label = {"universal": "Binary", "manuscript": "Ledger"}[kind]
            elif fields[0] == "TERNARY":
                _, l, r, reason, *rest = fields
                label = "Ternary"
            else:
                continue
            why, ub = lookup[label, F(l), F(r)]
            assert why == {"area": "area", "size": "capacity"}[reason]
            if ub:
                comparison(
                    path.name,
                    label + " capacity at " + l + " (printed precision)",
                    rest[0],
                    F(dec(ub)),
                )
    sources = {
        "Ledger": "ledger-r44.out",
        "Checker": "check-sol-r44.out",
        "Binary": "audit.out",
        "Ternary": "audit.out",
    }
    for label, area, capacity, _, ticks in covers:
        path = (
            primary / "review/rb-pair-audit-r44"
            if label in ("Binary", "Ternary")
            else primary / "code/checks-t3"
        ) / sources[label]
        if label == "Ledger":
            pat = r"upward mass in 1e-12 units [\d/]+ (\d+) (\d+) (\d+)"
        elif label == "Checker":
            pat = r"capacity ceiling \(1e-12 units\) \d+ (\d+) (\d+) (\d+)"
        else:
            pat = rf"base partition {2 if label == 'Binary' else 3} area leaves (\d+) capacity leaves (\d+) ceiling in 1e-12 (\d+)"
        for name, got, want in zip(
            ["area leaves", "capacity leaves", "upward ticks"],
            re.search(pat, path.read_text()).groups(),
            [area, capacity, ticks],
        ):
            comparison(path.name, label + " " + name, got, F(want))
