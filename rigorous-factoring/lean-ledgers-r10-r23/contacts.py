"""Produce interval extensions of the source's contact functions and guard tests."""

import ast
import sys
from fractions import Fraction as F
from math import isqrt, ceil, floor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import start_banks, table
from covers import emit


class Box:
    def __init__(self, lo, hi=None, expr=None):
        self.lo = F(lo)
        self.hi = F(hi if hi is not None else lo)
        assert self.lo <= self.hi
        self.expr = expr or (
            f"(pt ({self.lo}))"
            if self.lo == self.hi
            else f"(⟨{self.lo}, {self.hi}, true⟩ : I)"
        )

    def __add__(s, t):
        return Box(s.lo + t.lo, s.hi + t.hi, f"({s.expr} + {t.expr})")

    def __sub__(s, t):
        return Box(s.lo - t.hi, s.hi - t.lo, f"({s.expr} - {t.expr})")

    def __neg__(s):
        return Box(-s.hi, -s.lo, f"(-{s.expr})")

    def __mul__(s, t):
        prods = [a * b for a in (s.lo, s.hi) for b in (t.lo, t.hi)]
        return Box(min(prods), max(prods), f"({s.expr} * {t.expr})")

    def __truediv__(s, t):
        assert t.lo * t.hi > 0
        v = s * Box(1 / t.hi, 1 / t.lo)
        v.expr = f"({s.expr} / {t.expr})"
        return v


outputs = []


class Contact:
    def __init__(self, name):
        self.name = name
        self.env = {}
        self.names = []
        self.lines = [
            "import Bounds",
            "open Ledger Bounds",
            "namespace " + name,
            "set_option maxRecDepth 8192",
            "set_option maxHeartbeats 8000000",
        ]
        self.roots = 0

    def calc(self, e):
        def visit(node):
            if isinstance(node, ast.Name):
                return self.env[node.id]
            if isinstance(node, ast.Constant):
                return Box(str(node.value))
            if isinstance(node, ast.UnaryOp):
                return -visit(node.operand)
            if isinstance(node, ast.Call):
                w = visit(node.args[0])
                if node.func.id == "sqrt":
                    return self.root(w, 10**30)
                if node.func.id == "sqrt15":
                    return self.root(w, 10**15)
                if node.func.id == "lo":
                    return Box(w.lo, expr=f"(lower {w.expr})")
                if node.func.id == "hi":
                    return Box(w.hi, expr=f"(upper {w.expr})")
                raise ValueError(node.func.id)
            a, b = visit(node.left), visit(node.right)
            return {
                ast.Add: Box.__add__,
                ast.Sub: Box.__sub__,
                ast.Mult: Box.__mul__,
                ast.Div: Box.__truediv__,
            }[type(node.op)](a, b)

        return visit(ast.parse(e, mode="eval").body)

    def defn(self, n, val):
        w = self.calc(val) if isinstance(val, str) else val
        self.lines.append(f"def {n} : I := {w.expr}")
        self.env[n] = Box(w.lo, w.hi, n)
        return self.env[n]

    def th(self, n, props):
        if len(props) > 24:
            for i in range(0, len(props), 24):
                self.th(n + str(i // 24 + 1), props[i : i + 24])
            return
        self.names.append(n)
        self.lines.append(
            f"theorem {n} :\n  " + " ∧\n  ".join(props) + " := by decide +kernel"
        )

    def root(self, w, grid):
        def lower(x):
            return F(isqrt(floor(x * grid**2)), grid)

        r = self.defn(
            f"radical{self.roots}", Box(lower(w.lo), lower(w.hi) + F(1, grid))
        )
        self.roots += 1
        self.th(r.expr + "Bracket", [f"sqrtCheck {w.expr} {r.expr} (1/{grid}) = true"])
        return r

    def defs(self, items):
        for name, e in items:
            self.defn(name, e)

    def test(self, name, conditions):
        props = []
        for a, b in conditions:
            x, y = self.calc(a), self.calc(b)
            assert x.hi < y.lo, (self.name, name, a, b, x.hi, y.lo)
            props.extend(
                [
                    f"{x.expr}.ok = true",
                    f"{y.expr}.ok = true",
                    f"{x.expr}.hi < {y.expr}.lo",
                ]
            )
            outputs.append((self.name, name, a, b, x.hi, y.lo, y.lo - x.hi))
        self.th(name, list(dict.fromkeys(props)))

    def close(self):
        self.lines += ["#print axioms " + n for n in self.names] + ["end " + self.name]
        Path(self.name + ".lean").write_text("\n".join(self.lines) + "\n")


curve = [
    ("j", "4/(9*x*x)+2*x/3"),
    ("b", "c-j"),
    ("jp", "2/3-8/(9*x*x*x)"),
    ("jpp", "8/(3*x*x*x*x)"),
    ("height", "2*b*j-x*x/2"),
    ("hp", "2*(b-j)*jp-x"),
    ("hpp", "2*(b-j)*jpp-4*jp*jp-1"),
    ("y", "9*height*height/(8*c)"),
    ("yp", "9*height*hp/(4*c)"),
    ("ypp", "9*(hp*hp+height*hpp)/(4*c)"),
    ("d", "j/b"),
    ("dp", "c*jp/(b*b)"),
    ("dpp", "c*(jpp+2*jp*jp/b)/(b*b)"),
    ("a", "9*b*j*j/2"),
    ("ap", "9*(2*b-j)*j*jp/2"),
    ("app", "9*((2*b-j)*j*jpp+(2*b-4*j)*jp*jp)/2"),
    ("gy", "(2*y-1)*d-a+1"),
    ("g", "(y-1)*(d*y-a)+y"),
    ("gx", "gy*yp+(y-1)*(dp*y-ap)"),
    ("gxx", "gy*ypp+2*d*yp*yp+2*yp*((2*y-1)*dp-ap)+(y-1)*(dpp*y-app)"),
    ("yc", "9*height*(4*c*j-height)/(8*c*c)"),
    ("gc", "gy*yc+(y-1)*(-j*y/(b*b)-9*j*j/2)"),
]
cl13, ch13 = F("2.017895735481803"), F("2.017895735481804")


def interior():
    segment = []
    for i in range(100):
        l = F(".83") + F(i, 5000)
        r = l + F(1, 5000)
        m = Contact("Curvature")
        m.defs([("c", Box(cl13, ch13)), ("x", Box(l, r))])
        pos = len(m.lines)
        m.defs(curve)
        cond = [
            ("10", "gxx"),
            ("gc", "-5"),
            ("0", "height"),
            ("1", "y"),
            ("y", "2"),
            ("1", "a/2-d"),
        ]
        m.test("checks", cond)
        segment.append((l, r, (), 0, "curvature", min(x[-1] for x in outputs[-6:])))
        if i == 0:
            sc = m.lines[: pos - 2] + [
                "def tests (l r : Q) (_ : Unit) : Bool :=",
                "  let c : I := " + Box(cl13, ch13).expr,
                "  let x : I := ⟨l,r,true⟩",
            ]
            for line in m.lines[pos:-1]:
                if not line.startswith(("def g :", "def gx :")):
                    sc.append("  " + line.replace("def ", "let ", 1))
            sc.append(
                "  decide ("
                + m.lines[-1]
                .split(":\n  ")[1]
                .split(" := by")[0]
                .replace("\n  ", "\n    ")
                + ")"
            )
            # The generic test also certifies the order of its input endpoints.
            sc += [
                "theorem centerTest : tests (84/100) (8402/10000) () = true := by decide +kernel",
                "#print axioms centerTest",
                "end Curvature",
            ]
            Path("Curvature.lean").write_text("\n".join(sc) + "\n")
    emit("CurvatureCover", "Curvature.tests", "Unit", [segment])
    p = Path("CurvatureCover.lean")
    p.write_text(p.read_text().replace("import Cover", "import Curvature", 1))


def old(M, local=False, round13=False, bank=False):
    D, S = M.defn, M.test
    D("ratio", Box(".70" if local else ".64"))
    D("shrink", Box(".32"))
    D("slopeOld", Box(".51"))
    D("h", "3*k*t*t/4")
    D("rho", "1/(3*k*b)")
    D("width", "(b+rho*(1+2*h" + ("" if bank else "+1/v") + "))/(2*b-k/3)")
    D("xOld", "ratio*h")
    D("nearPoint", "k*width/3+(1+2*h)*rho")
    D("near", "nearPoint+rho/v")
    D("farA", "k*slopeOld/(3*shrink)")
    D("topA", "k/(3*ratio)")
    D("far", "farA+rho*(1+slopeOld*xOld)")
    D("topJ", "topA+rho")
    # Compare the limiting old field guards and all the nonbinding public rows.
    conditions = [
        ("far", "near"),
        ("topJ", "near"),
        ("farA", "nearPoint"),
        ("topA", "nearPoint"),
        ("1", "width"),
        ("k/3", "2*b"),
        ("slopeOld*xOld", "h"),
        ("0", "15-33*xOld"),
        ("0", "(255*(1-h)-513*xOld)" if local else "15*(1-h)-33*xOld"),
        ("0", "2*h-(2+shrink)*xOld" if local else "2*h-3*xOld"),
        ("(1+2*h)/(k*k*k)", "15/4"),
        ("2*h", "1"),
        ("33", "15*(1+2*h+width*b*k*k)"),
        ("0", "2*h/(k*k*k)+width*b/k"),
        ("rho*(1+slopeOld*xOld)", "(2*width-1)*b"),
        ("nearPoint", "36*k/25"),
        ("near", "25*k/12"),
        ("slopeOld", "shrink*(width+(1+2*h)/(k*k*b))"),
        ("rt*t", "j"),
        ("rho/v", "b"),
        ("b+far", "low"),
        ("b+topJ", "low"),
        ("2*b", "low"),
        ("35*b/17", "low"),
        ("b+farA+(201/100)*sqrt15(2*shrink*xOld/(3*k))", "low"),
        ("b+topA+rt*sqrt15(2*xOld/(3*k))", "low"),
    ]
    if not bank:
        conditions.append(("b+nearPoint", "low"))
    if round13:
        conditions.append(("b*v", "low"))
    if local:
        conditions.extend(
            [
                ("12/10000", "(255*(1-h)-513*xOld)/512"),
                ("15/100", "2*h-(2+shrink)*xOld"),
            ]
        )
    S("limitingOldGuards", conditions)


def ordinary(M, bottom):
    M.defn("childRange", Box(1, M.calc(bottom).hi))
    M.th(
        "childRangeEndpoints",
        ["childRange.lo = 1", f"childRange.hi = {M.calc(bottom).expr}.hi"],
    )
    M.defs(
        [
            ("ka", "2*(1+1/childRange)/(3*b*j)"),
            ("ga", "3*j/(2*ka)"),
            ("aa", "j/2+1/(3*ka*b)"),
        ]
    )
    M.test(
        "ordinaryGuards",
        [
            ("1", "ga"),
            ("1", "15*ka*ka*ka/4"),
            ("33", "15*(2+1/hi(childRange))"),
            ("aa", "36*ka/25"),
            ("j", "25*ka/12"),
        ],
    )


def r13():
    for tag, c, x, cond in [
        ("AnchorLow", Box(cl13), Box(".841055785391258"), [("0", "g-gx*gx/20")]),
        ("AnchorHigh", Box(ch13), Box(".841055785391258"), [("g", "0")]),
        ("Left", Box(cl13, ch13), Box(".84105578"), [("gx", "0")]),
        ("Right", Box(cl13, ch13), Box(".84105579"), [("0", "gx")]),
        ("Limits", Box(cl13, ch13), Box(".84105578", ".84105579"), []),
    ]:
        m = Contact("Contact13" + tag)
        m.defs([("c", c), ("x", x)] + curve)
        if cond:
            m.test("contactSign", cond)
        else:
            m.defs(
                [
                    ("low", Box(cl13)),
                    ("rt", "sqrt15(2)"),
                    ("v", "1/(y-1)"),
                    ("contraction", "a/((1+v)*(1+v))"),
                    ("k", "sqrt15(2*y/c)"),
                    ("t", "x/rt"),
                ]
            )
            m.test(
                "contactGuards",
                [
                    ("65/100", "j/(b*v)"),
                    ("j/(b*v)", "66/100"),
                    ("52/100", "contraction"),
                    ("contraction", "53/100"),
                    ("1", "v"),
                    ("4/(9*(85/100)*(85/100))+2*(85/100)/3", "lo(c)-833/1000"),
                    ("hi(c)-825/1000", "4/(9*(83/100)*(83/100))+2*(83/100)/3"),
                    ("(85/100)*(85/100)*(85/100)", "4/3"),
                ],
            )
            old(m, round13=True)
            ordinary(m, "v")
        m.close()


def common(m, c):
    m.defs(
        [
            ("c", c),
            ("rt", "sqrt(2)"),
            ("b", "(c-sqrt(c*c-8*sqrt(c)/3))/2"),
            ("j", "c-b"),
        ]
    )


def private(m):
    m.defs(
        [
            ("privateCost", "2/(9*t*t)+2*rt*t/3"),
            ("slopeP", "-4/(9*t*t*t)+2*rt/3"),
            ("residual", "j-privateCost"),
        ]
    )


def r15():
    low, high = F("1.996390458118005"), F("1.996390458118006")
    for tag, c in [("Low", Box(low)), ("High", Box(high)), ("Limits", Box(low, high))]:
        m = Contact("Contact15" + tag)
        common(m, c)
        m.defs([("rad", "sqrt(2*(c+b))"), ("t", "sqrt(2*b*j-2*rad/3)")])
        private(m)
        m.defn("noIncrease", "c*c/2-4*sqrt(c)/3")
        m.test("unchangedCutoff", [("0", "noIncrease"), ("c", "2/(9*noIncrease)")])
        m.test(
            "derivatives",
            [
                ("slopeP", "0"),
                ("-1-slopeP*(2*(c-2*b)-2/(3*rad))/(2*t)", "-1/10"),
                ("1", "1-slopeP*(2*b-2/(3*rad))/(2*t)"),
                ("(1/(3*sqrt(c))-b)/(c-2*b)", "0"),
            ],
        )
        if tag == "Limits":
            m.defs(
                [
                    ("low", Box(low)),
                    ("v", "c/b"),
                    ("k", "sqrt(2*(1+1/v)/c)"),
                    ("goal", Box("1.60")),
                    ("stop", Box("1.61")),
                    ("reverseStep", "9*b*j*j*goal/(2*(1+goal))-j/b"),
                ]
            )
            old(m)
            ordinary(m, "stop")
            m.test(
                "initialChain",
                [
                    ("stop", "j/b"),
                    ("goal", "reverseStep"),
                    ("reverseStep", "stop"),
                    ("stop", "v"),
                    ("v", "2.90"),
                ],
            )
            m.defn("kb", Box("1.05"))
            for role, g, y, z in [
                ("Entry", "2.90", "1.50", "v+1.50"),
                ("Cleanup", "1.55", "1", "1.50"),
            ]:
                m.defn("p" + role, f"(kb*{g}/3+1/(3*kb*b))/{y}")
                m.defn("j" + role, "p" + role + "+1/(3*kb*b*goal)")
                m.test(
                    role + "Guards",
                    [
                        ("1/(3*kb*b*goal)", "b"),
                        ("1", "15*kb*kb*kb/4"),
                        ("j" + role, "j"),
                        ("6/1000", f"(2*{g}-({z}))*b-j{role}"),
                        ("33", f"15*(1+{g}*b*kb*kb)"),
                        ("p" + role, "36*kb/25"),
                        ("j" + role, "25*kb/12"),
                    ],
                )
        else:
            m.test("sign", [("residual", "0") if tag == "Low" else ("0", "residual")])
        m.close()


def exclusions():
    for n, c, a, v in [
        (16, "1.955", ".824", "5.85"),
        (17, "1.95539", ".823901486", "5.8362"),
    ]:
        m = Contact(f"Exclusion{n}")
        m.defs(
            [
                ("c", Box(c)),
                ("b", Box(a)),
                ("v", Box(v)),
                ("j", "c-b"),
                ("size", "9*b*j*j"),
                ("z", "1/(11/5+1/v)"),
                ("t", "sqrt(2*b*j-2*sqrt(2*c*(1+1/v))/3)"),
                ("rt", "sqrt(2)"),
            ]
        )
        private(m)
        m.defn("noIncrease", "c*c/2-4*sqrt(c)/3")
        m.test("unchangedCutoff", [("0", "noIncrease"), ("c", "2/(9*noIncrease)")])
        m.test(
            "baseTests",
            [
                ("c/3", "b"),
                ("b", "c/2"),
                ("9*b*b*j*j", "4*c"),
                ("size/2", "v"),
                ("(1+1/v)*z", "1"),
                ("slopeP", "0"),
                ("residual", "-1/2000" if n == 16 else "-1/100000"),
                ("-1-slopeP*(c-2*b)/t", "-7/10"),
            ],
        )
        if n == 17:
            m.defn("parent", "size*size*z*z*(1-z/v)*(1-(1+1/v)*z)-size*z*z")
            m.test(
                "parentBounds",
                [
                    ("9/100", "2-3*(1+2/v)*z-2/size"),
                    ("parent", "5.83601"),
                    ("5.83601", "v"),
                ],
            )
            assert (
                str(m.env["parent"].hi) in Path("reference/ledger-r17.out").read_text()
            )
        else:
            m.defs(
                [
                    ("polA", "size*size-size"),
                    ("polB", "-size*size*(1+2/v)"),
                    ("polE", "size*size*(1+1/v)/v"),
                    ("derivFloor", "2*polA+3*polB*z"),
                    ("parentAtEnd", "z*z*(polA+z*(polB+z*polE))"),
                ]
            )
            m.test(
                "auditEndpoint",
                [
                    ("0", "derivFloor"),
                    ("polB", "0"),
                    ("0", "polE"),
                    ("parentAtEnd", "5.831"),
                    ("5.831", "v"),
                ],
            )
            import os

            record = Path(
                os.environ.get(
                    "FACTORING", ".."
                ),
                "review/rb-pair-audit-r16/audit.out",
            ).read_text()
            assert (
                f"exclusion derivative lower {m.env['derivFloor'].lo} maximum {m.env['parentAtEnd'].hi}"
                in record
            )
            val = (
                Path("reference/ledger-r16.out")
                .read_text()
                .split("largest upper bound ")[1]
                .split()[0]
            )
            m.defn("worst", Box(val))
            m.test("meshMaximum", [("worst", "5.842"), ("5.842", "v")])
            m.th("meshDomain", [f"z.lo = {1 / (F(11, 5) + 1 / F(v))}", "z.hi = z.lo"])
        m.close()
    m = Contact("Exclusion18")
    common(m, Box("1.94642765"))
    m.defs([("noIncrease", "c*c/2-4*sqrt(c)/3"), ("t", "sqrt(2*b*j-2*sqrt(2*c)/3)")])
    private(m)
    m.test(
        "noFeasibleHeight",
        [
            ("0", "noIncrease"),
            ("c", "2/(9*noIncrease)"),
            ("slopeP", "0"),
            ("residual", "-2/100000000"),
            ("-1-slopeP*(c-2*b)/t", "-94/100"),
        ],
    )
    m.close()


def r19():
    low, high = F("1.946427657089792"), F("1.946427657089793")
    for tag, c in [("Low", Box(low)), ("High", Box(high)), ("Limits", Box(low, high))]:
        m = Contact("Contact19" + tag)
        common(m, c)
        m.defs([("t", "sqrt((4-2*rt)*sqrt(c)/3)"), ("k", "sqrt(2/c)")])
        private(m)
        if tag == "Limits":
            m.defs(
                [
                    ("low", Box(low)),
                    ("noIncrease", "c*c/2-4*sqrt(c)/3"),
                    ("v", Box(2**65)),
                    ("ka", "4/(3*b*j)"),
                    ("speed", "9*j/(4*ka)"),
                    ("bottom", "3*j/(2*ka)"),
                ]
            )
            m.test(
                "limitingGuards",
                [
                    ("slopeP", "0"),
                    ("-1-slopeP*(c-2*b)/t", "-.94"),
                    ("0", "noIncrease"),
                    ("hi(c)", "2/(9*noIncrease)"),
                    ("1", "bottom"),
                    ("1", "speed"),
                    ("speed", "2"),
                    ("33", "15*(1+bottom*b*ka*ka)"),
                    ("1", "15*ka*ka*ka/4"),
                    ("j/4", "b"),
                    ("3*j/2", "8*b"),
                    ("3*j/4", "36*ka/25"),
                    ("j", "25*ka/12"),
                ],
            )
            old(m, local=True, bank=True)
        else:
            m.test("sign", [("residual", "0") if tag == "Low" else ("0", "residual")])
        m.close()


def stationary(m):
    m.defs(
        [
            ("size", "9*b*j*j"),
            ("span", Box(5, "5.84")),
            ("zz", "1/(11/5+1/span)"),
            ("deriv", "(4*(66/25)*size*size*zz*zz*zz-2*size*zz)*(zz/span)*(zz/span)"),
        ]
    )
    m.defn("noIncrease", "c*c/2-4*sqrt(c)/3")
    m.test("unchangedCutoff", [("0", "noIncrease"), ("c", "2/(9*noIncrease)")])
    m.test("contraction", [("0", "deriv"), ("deriv", "1/2")])
    grid = 10**26
    old = "span"
    for i in range(64):
        # Each endpoint uses the one-variable monotone map at that endpoint.
        for side in ("lo", "hi"):
            u = f"{side}({old})"
            z = m.defn(f"{side}Z{i}", f"1/(11/5+1/{u})")
            h = m.defn(f"{side}H{i}", f"(6/5)*size*{z.expr}*{z.expr}")
            m.defn(
                f"{side}Parent{i}",
                f"{h.expr}*((11/5)*size*{z.expr}*{z.expr})-size*{z.expr}*{z.expr}",
            )
        l = m.env[f"loParent{i}"]
        r = m.env[f"hiParent{i}"]
        if i == 0:
            m.test("stationaryEnds", [("lo(span)", l.expr), (r.expr, "hi(span)")])
        box = m.defn(
            f"span{i + 1}", Box(F(floor(l.lo * grid), grid), F(ceil(r.hi * grid), grid))
        )
        m.th(
            "outward" + str(i + 1),
            [
                f"{l.expr}.ok = true",
                f"{r.expr}.ok = true",
                f"{box.expr}.lo = down ({l.expr}.lo * 10^26) / 10^26",
                f"{box.expr}.hi = up ({r.expr}.hi * 10^26) / 10^26",
            ],
        )
        old = box.expr
    m.defs([("v", old), ("t", "sqrt(2*b*j-2*sqrt(2*c*(1+1/v))/3)")])
    private(m)
    m.test(
        "endpointGuards",
        [
            ("slopeP", "0"),
            ("-1-slopeP*(c-2*b)/t", "-7/10"),
            ("9/100", "2-3*(1+2/v)/(11/5+1/v)-2/size"),
            ("size/2", "v"),
            ("0", "3*b-c"),
        ],
    )


def r17():
    low, high = F("1.955393695276215"), F("1.955393695276216")
    for tag, c in [("Low", Box(low)), ("High", Box(high)), ("Limits", Box(low, high))]:
        m = Contact("Contact17" + tag)
        common(m, c)
        stationary(m)
        if tag != "Limits":
            l, r = (-31485, -31484) if tag == "Low" else (2562, 2563)
            m.test(
                "isolatingSigns",
                [
                    (str(l), "residual*10000000000000000000"),
                    ("residual*10000000000000000000", str(r)),
                ],
            )
        else:
            v = m.env["v"]
            assert (
                "stationary cutoff " + str(v.lo) + " " + str(v.hi)
                in Path("reference/ledger-r17.out").read_text()
            )
            m.defs(
                [("low", Box(low)), ("goal", Box("1.36")), ("k", "sqrt(2*(1+1/v)/c)")]
            )
            old(m)
            ordinary(m, "goal")
            m.test("chainStart", [("goal", "j/b"), ("0", "9*b*j/2-1/b")])
            u = "goal"
            for i, (p, k, h, g, cl) in enumerate(start_banks, 1):
                for key, value in [
                    ("parent", p),
                    ("kd", k),
                    ("ht", h),
                    ("entry", g),
                    ("clean", cl),
                ]:
                    m.defn(key + str(i), Box(value))
                p, k, h, g, cl = [
                    key + str(i) for key in ["parent", "kd", "ht", "entry", "clean"]
                ]
                R = "unit" + str(i)
                m.defn(R, f"1/(3*{k}*b)")
                m.test(
                    "bankOrder" + str(i),
                    [
                        ("1", h),
                        (h, u),
                        (u, p),
                        (p, g),
                        (h, cl),
                        (R + "/" + u, "b"),
                        ("1", f"15*{k}*{k}*{k}/4"),
                    ],
                )
                for role, wd, y, debit in [
                    ("Entry", g, h, p + "+" + h),
                    ("Cleanup", cl, "1", h),
                ]:
                    point = m.defn(
                        "point" + role + str(i), f"({k}*{wd}/3+{R})/{y}"
                    ).expr
                    joint = m.defn("joint" + role + str(i), f"{point}+{R}/{u}").expr
                    m.test(
                        "bank" + role + str(i),
                        [
                            (joint, "j"),
                            ("0", f"(2*{wd}-({debit}))*b-{joint}"),
                            (wd, f"3*{y}"),
                            ("2*" + point, f"8*{y}*b"),
                            (point, "36*" + k + "/25"),
                            (joint, "25*" + k + "/12"),
                            ("6/5", f"{wd}*b*{k}*{k}"),
                        ],
                    )
                u = p
            m.defs(
                [
                    ("zStar", "1/(11/5+1/span)"),
                    ("kdStar", "1/(3*b*j*zStar)"),
                    ("htStar", "(6/5)*size*zStar*zStar"),
                    (
                        "entryStar",
                        "(66/25)*size*size*zStar*zStar*zStar*zStar-size*zStar*zStar",
                    ),
                    ("unitStar", "1/(3*kdStar*b)"),
                ]
            )
            m.test(
                "stationaryBankGuards",
                [
                    ("1", "htStar"),
                    ("htStar", "span"),
                    ("unitStar/span", "b"),
                    ("j", "htStar*b"),
                    ("j", "(entryStar-htStar)*b"),
                    ("6/5", "entryStar*b*kdStar*kdStar"),
                    ("1", "15*kdStar*kdStar*kdStar/4"),
                    ("j-unitStar/span", "36*kdStar/25"),
                    ("j", "25*kdStar/12"),
                    ("entryStar", "3*htStar"),
                    ("htStar", "3"),
                    ("2*j", "8*b"),
                ],
            )
        m.close()


if __name__ == "__main__":
    interior()
    r13()
    r15()
    exclusions()
    r17()
    r19()
    table(
        "contact-guards.tsv",
        "module|test|left expression|right expression|left upper|right lower|strict margin",
        outputs,
    )
