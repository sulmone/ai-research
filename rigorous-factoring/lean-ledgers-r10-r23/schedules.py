"""Instantiate the all-index and real-price lemmas for each fixed program."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import specs


def main():
    lines = (
        ["import Schedule"] + ["import Round" + tag for tag in specs] + ["open Ledger"]
    )
    for tag, params in specs.items():
        n = int(tag[:2])
        m = params[7]
        s = {21: 249615, 22: 249425}.get(n, m - 1)
        lines += [
            "namespace Round" + tag,
            "namespace Consequences",
            f"def count : ℕ := {s}",
            "theorem massSum : (∑ i ∈ Finset.range count,",
            "    3*((i+1:ℕ):Q)^2*stepSize^2*mass/2) + 3*t^2*lastMass/2 = 1 :=",
            "  Schedule.normalized (by decide +kernel)",
            "theorem bandOrder (i : Q) (hi : 1 ≤ i) (him : i ≤ m) :",
            "    let f := (i/m)^2",
            "    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧",
            "      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by",
            "  apply Schedule.bands m trim z h x i (by decide +kernel) hi him <;> decide +kernel",
            "theorem farRecognition : (↑(pad+farPoint) : ℝ) + (201/100:Q)*Real.sqrt (↑(2*shrink*x/(3*k)):ℝ) ≤ (farTest:ℝ) :=",
            "  Schedule.recognition (pad+farPoint) (201/100) _ farHi (by decide +kernel) (by decide +kernel)",
            "theorem topRecognition : (↑(pad+topPoint) : ℝ) + (price:ℝ)*Real.sqrt (↑(2*x/(3*k)):ℝ) ≤ (topTest:ℝ) :=",
            "  Schedule.recognition (pad+topPoint) price _ topHi (by decide +kernel) (by decide +kernel)",
            "#print axioms massSum",
            "#print axioms bandOrder",
            "#print axioms farRecognition",
            "#print axioms topRecognition",
        ]
        if n >= 21:
            lines += [
                "theorem timerBound (y : ℝ) (hy : y^3 = (mu:ℝ)) :",
                "    (↑(offset+lastMass/3):ℝ) + (1947/1000:Q)*y ≤ (residual:ℝ) :=",
                "  Schedule.timer _ (1947/1000) mu cubeHi (by decide +kernel) y hy",
                "#print axioms timerBound",
            ]
        lines += ["end Consequences", "end Round" + tag]
    Path("Schedules.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
