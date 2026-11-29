"""Check the separate-field subtotal and the expressly conditional public-pool prices."""

import ast
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import Module, F, table, rows
from compare import comparisons


def rows_dict(n, phrase):
    line = next(
        x
        for x in Path(f"reference/ledger-r{n}.out").read_text().splitlines()
        if x.startswith(phrase)
    )
    return {k: F(v) for k, v in ast.literal_eval(line[len(phrase) :]).items()}


def check_other(n):
    M = Module("Conditional" + str(n))
    D, C = M.define, M.checks
    if n == 20:
        D("b", str(F(".842642213371009990601261")))
        D("old", str(F("1.946427657089793")))
        D("cap", str(F("1.937642213371009990601261")))
        D("inflation", "5/1000")
        charges = {
            "target": ("max(b,old-b)", "one private target"),
            "sampling": ("b+inflation+109/100", "public sampling"),
            "solve": ("2*b+inflation", "prescribed solve"),
            "products": ("35*(b+inflation)/17", "products and verified roots"),
        }
        expected = rows_dict(20, "r20 conditional public-sampler ledger ")
    else:
        D("b", "84432/100000")
        D("old", "194571/100000")
        D("cap", "95527/50000")
        D("registry", "92797/100000")
        D("defect", "80/100")
        D("scan", "382107/200000")
        D("fields", "10030/100000")
        charges = {
            "privateRows": (
                "defect+max(b,old-b)",
                "private runs" if n == 22 else "private rows",
            ),
            "setup": ("fields", "field and probe setup" if n == 22 else "field setup"),
            "scanCost": (
                "scan",
                "capped pool scans" if n == 22 else "separate scans and prefix merges",
            ),
            "solve": ("2*registry", "augmented solve"),
            "products": ("35*registry/17", "products and verified roots"),
        }
        if n == 22:
            charges["resample"] = ("scan", "pool resampling")
            D("kd", "14135/10000")
            D("width", "955265/1000000")
            D("alg", "82767/100000")
            D("rLoss", "1/(3*kd*registry)")
            D("aLoss", "(1/kd+kd*width)/(3*alg)")
            C(
                "modelGuards",
                "registry>=alg+fields;2*width-rLoss-aLoss+fields-registry==21110390371003/2171285632827300000;2*width-rLoss-aLoss+fields-registry>0;aLoss<36*kd/25;rLoss+aLoss-fields<25*kd/12;width*kd^2>6/5;1/kd^3<15/4;max(defect,max(b,alg+fields))<=registry",
            )
            model = ["2*width", "2*width-rLoss+fields", "2*registry", "35*registry/17"]
            line = next(
                x
                for x in Path("reference/ledger-r22.out").read_text().splitlines()
                if x.startswith("r22 relaxed public model ")
            )
            want = ast.literal_eval(line.split("model ")[1].split(" supply surplus")[0])
            for i, (e, val) in enumerate(zip(model, want, strict=True)):
                key = "model" + str(i)
                M.row(key, e)
                assert M.env[key] == F(val)
                comparisons.append((22, key, str(val), M.env["cap"] - F(val), "exact"))
            C(
                "modelPeak",
                "max(model0,max(model1,max(model2,model3)))==191053/100000;model1<model0;model0<scan;scan<cap;cap<1923/1000",
            )
        else:
            D("k", "101386/100000")
            D("t", "73804/100000")
            D("m", "2^18")
            D("w", "955265/1000000")
            D("h", "(1/2+1/(100*m))*3*k*t^2/2")
            D("ap", "(1/2-1/200)*(1+2*h+k^2*(23/100))-1-1/200")
            D("supply", "max(46/100,2*w-1/(3*k*registry)-((1+2*h)/k+k*w)/(3*b))")
            C(
                "poolGuards",
                "ap>17/1000;2-k/(3*b)>0;supply==10019380030060444178014093/21691405399854940160000000;46/100<supply;supply<462/1000;47/100-supply>8/1000;b*2^20>2*w;3>2*w;47/100<defect;defect<81/100;8*(5/8)^8<1/4;2*defect==160/100",
            )
            data = Path("reference/ledger-r23.out").read_text()
            assert f"r23 smallest log-M progression margin {M.env['ap']}" in data
            assert (
                f"r23 main-field expected count exponent {M.env['supply']} Markov saving {F('.47') - M.env['supply']}"
                in data
            )
        expected = rows_dict(
            n, f"r{n} conditional " + ("sampler charges " if n == 22 else "costs ")
        )
    assert set(expected) == {label for e, label in charges.values()}
    for key, (e, label) in charges.items():
        M.row(key, e)
        assert M.env[key] == expected[label]
        comparisons.append(
            (n, label, expected[label], M.env["cap"] - expected[label], "exact")
        )
    if n > 20:
        C(
            "conditionalGap",
            "scan==max(privateRows,max(scanCost,max(setup,max(solve,products))));cap-scan==1/200000",
        )
    M.close()


def subtotal():
    src = Path(
        os.environ.get("FACTORING", "..")
    )
    data = (src / "code/checks-t3/ledger-r11.out").read_text().splitlines()
    pre = "r10 separate-field rows only "
    ref = dict(
        (line[len(pre) :].rsplit(" ", 1)) for line in data if line.startswith(pre)
    )
    M = Module("Subtotal10")
    D, C = M.define, M.checks
    for key, val in [
        ("k", "1.24"),
        ("b", ".82"),
        ("xi", ".0001"),
        ("t", ".64"),
        ("price", "1.4143"),
        ("ratio", ".65"),
        ("shrink", ".29"),
        ("slope", ".51"),
        ("m", "128"),
        ("cap", "56275187/28520000"),
    ]:
        D(key, str(F(val)))
    for key, e in [
        ("rho", "1/(3*k*b)"),
        ("width", "(b+2*rho+3*xi)/(2*b-k/3)"),
        ("a", "k*width/3+rho"),
        ("h", "(1/2+1/(100*m))*3*k*t^2/2"),
        ("x", "ratio*h"),
        ("pad", "b+2*xi"),
        ("offset", "b+xi"),
        ("privatePart", "2/(9*t^2)+price*t*(2/3+1/(2*m)-1/(6*m^2))"),
    ]:
        D(key, e)
    from certificate import bracket_sqrt, exact

    for key, expr in [("farRoot", "2*shrink*x/(3*k)"), ("topRoot", "2*x/(3*k)")]:
        D(key, str(bracket_sqrt(exact(expr, M.env), 10**15)))
        C(key + "Bracket", f"0<={key}-1/10^15;({key}-1/10^15)^2<={expr};{expr}<{key}^2")
    data = [
        ("nearRaw", "pad+a+rho", "raw near"),
        ("farRaw", "pad+k*slope/(3*shrink)+rho*(1+slope*x)", "raw far"),
        ("topRaw", "pad+k/(3*ratio)+rho", "raw top"),
        ("nearTest", "pad+a", "recognition near"),
        ("farTest", "pad+k*slope/(3*shrink)+(201/100)*farRoot", "recognition far"),
        ("topTest", "pad+k/(3*ratio)+price*topRoot", "recognition top"),
        ("trial", "b", "trial division and setup"),
        ("assembly", "2*b", "assembly"),
        ("dependence", "2*b", "dependence"),
        ("products", "35*b/17", "products and root upper"),
        ("screens", "offset+privatePart", "private screens"),
        ("draws", "screens-price*t/m", "shape draws"),
        ("admissions", "offset", "admissions"),
        ("probes", "0", "short probes"),
        ("retained", "b", "retained signs"),
        ("expanded", "2*b", "expanded signs"),
    ]
    assert set(ref) == {label for _, _, label in data}
    for name, e, label in data:
        M.row(name, e)
        assert M.env[name] == F(ref[label])
        comparisons.append(
            (10, label, ref[label], M.env["cap"] - F(ref[label]), "exact, subtotal")
        )
    M.close()


if __name__ == "__main__":
    subtotal()
    for n in (20, 22, 23):
        check_other(n)
    table(
        "supplementary-margins.tsv",
        "module|row|cost|budget|margin|margin decimal|headroom",
        rows,
    )
    table(
        "supplementary-comparison.tsv",
        "round|label|printed value|headroom|comparison",
        comparisons,
    )
