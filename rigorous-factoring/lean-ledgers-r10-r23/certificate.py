"""Emit inspectable Lean arithmetic from rational formulas. Never import source scripts."""

import ast
import re
import sys
from fractions import Fraction as F
from math import ceil, floor, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))


OUT = Path(__file__).resolve().parent
rows, guards = [], []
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
