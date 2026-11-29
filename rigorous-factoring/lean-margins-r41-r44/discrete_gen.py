"""Emit a bounded-memory certificate for the optional 160-tick illustration."""

from fractions import Fraction as F
from pathlib import Path


def emit():
    ticks, step, rate, timer = 160, F(109, 16000), F(245, 100), F(38863, 20000)
    ordinary = [F(0)]
    best = [F(0)]
    attained = []

    def jump(i, j):
        return min(rate * (j - i) * step, (i * step / timer) ** 3)

    for j in range(1, ticks + 1):
        inc = step * min(rate, F(9, 4) * ((j - 1) * step) ** 2)
        ordinary.append(ordinary[-1] + inc)
        candidates = [ordinary[i] + jump(i, j) for i in range(j + 1)] + [best[-1] + inc]
        maximum = max(candidates)
        best.append(maximum)
        attained.append(candidates.index(maximum))
    out = [
        "import Model",
        "open Ledger Model",
        "namespace Discrete",
        "set_option maxHeartbeats 2000000",
        "set_option maxRecDepth 8192",
        "def step : Q := (109/100)/160",
        "def rate : Q := 245/100",
        "def timer : Q := 38863/20000",
        "def inc (i : ℕ) := step*min rate (9/4*(i*step)^2)",
        "def jump (i j : ℕ) := min (rate*((j-i : ℕ)*step)) ((i*step/timer)^3)",
    ]
    for label, vals in [("base", ordinary), ("best", best)]:
        out.append(
            f"def {label} : Array Q := #[\n  "
            + ",\n  ".join(str(x) for x in vals)
            + "]"
        )
    out.extend(
        [
            "def firstCandidate (i j : ℕ) := base[i]! + jump i j",
            "def startsFit (j : ℕ) : Bool := (List.range (j+1)).all fun i => decide (firstCandidate i j ≤ best[j]!)",
            "theorem start : base[0]! = 0 ∧ best[0]! = 0 ∧ base.size = 161 ∧ best.size = 161 := by decide +kernel",
            "def stateOK (j w : ℕ) : Prop := base[j]! = base[j-1]!+inc (j-1) ∧ startsFit j = true ∧",
            "  best[j-1]!+inc (j-1) ≤ best[j]! ∧",
            "  ((w ≤ j ∧ firstCandidate w j = best[j]!) ∨ best[j-1]!+inc (j-1) = best[j]!)",
            "instance (j w : ℕ) : Decidable (stateOK j w) := by unfold stateOK; infer_instance",
            "theorem all_starts {j i : ℕ} (h : startsFit j = true) (hi : i ≤ j) : firstCandidate i j ≤ best[j]! := by",
            "  have mem : i ∈ List.range (j+1) := List.mem_range.mpr (by omega)",
            "  exact of_decide_eq_true (List.all_eq_true.mp h i mem)",
        ]
    )
    for j, w in enumerate(attained, 1):
        out.append(f"theorem tick{j:03} : stateOK {j} {w} := by decide +kernel")
    for name, table, vals in [("single", "base", ordinary), ("double", "best", best)]:
        cands = [v + jump(i, 160) for i, v in enumerate(vals)]
        opt = max(cands)
        at = cands.index(opt)
        out.append(f"def {name} : Q := {opt}")
        out.append(
            f"theorem {name}Optimum : ((List.range 161).all fun i => decide ({table}[i]! + jump i 160 ≤ {name})) = true ∧ {table}[{at}]! + jump {at} 160 = {name} := by decide +kernel"
        )
    d = 1 / (rate * timer**3)

    def bracket(f, bits):
        lo, hi = F(0), F(2)
        for _ in range(bits):
            mid = (lo + hi) / 2
            if f(mid) < 0:
                lo = mid
            else:
                hi = mid
        return lo, hi

    out.append("def factorD : Q := 1/(rate*timer^3)")
    for bits in (38, 48):
        xl, xh = bracket(
            lambda x: (
                F(9, 4) * (5 * d * x * x + 7 * (d * x * x) ** 2 + 3 * (d * x * x) ** 3)
                - 3 / timer**3
            ),
            bits,
        )
        yl, yh = bracket(lambda y: y + d * y**3 - F(109, 100), bits)
        for var, val in [("xl", xl), ("xh", xh), ("yl", yl), ("yh", yh)]:
            out.append(f"def {var}{bits} : Q := {val}")
        out.append(
            f"def upper{bits} := directQ timer factorD xl{bits} xh{bits} yh{bits}"
        )
        out.append(
            f"theorem continuous{bits} : 0 ≤ xl{bits} ∧ xl{bits} < xh{bits} ∧ 0 ≤ yl{bits} ∧ yl{bits} < yh{bits} ∧ "
            f"peakSign (factorD*xl{bits}^2) timer < 0 ∧ 0 ≤ peakSign (factorD*xh{bits}^2) timer ∧ "
            f"yl{bits}+factorD*yl{bits}^3 < 109/100 ∧ 109/100 ≤ yh{bits}+factorD*yh{bits}^3 ∧ "
            f"double < upper{bits} ∧ upper{bits} < double+1/50 := by decide +kernel"
        )
    out.extend(
        [
            "theorem improved : single < double := by decide +kernel",
            *(
                "#print axioms " + n
                for n in [
                    "start",
                    "all_starts",
                    *(f"tick{j:03}" for j in range(1, 161)),
                    "singleOptimum",
                    "doubleOptimum",
                    "continuous38",
                    "continuous48",
                    "improved",
                ]
            ),
            "end Discrete",
        ]
    )
    Path(__file__).with_name("Discrete.lean").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    emit()
