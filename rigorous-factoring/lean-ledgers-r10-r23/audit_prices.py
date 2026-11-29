"""Cross-check each audit's priced radicals and its finite-witness ranking."""

import csv
import os
import sys
from fractions import Fraction as F
from math import floor, ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import specs, table
from certificate import bracket_sqrt

base = Path(
    os.environ.get("FACTORING", "..")
)
records = []


def audit(tag, number):
    src = base / "review" / f"rb-pair-audit-r{number}" / "audit.out"
    data = src.read_text().splitlines()
    cap, b, k, t, _, scalar, trials, m, *_ = specs[tag]
    cap, b, k, t, xi, scalar = map(F, (cap, b, k, t, specs[tag][4], scalar))
    tau = scalar + F(trials or scalar)
    ratio = F(
        ".65"
        if number == 11
        else ".659973337"
        if tag == "19Original"
        else ".66"
        if tag == "18"
        else ".70"
        if int(tag[:2]) >= 19
        else ".64"
    )
    shrink = F(".29" if number == 11 else ".32")
    z = 3 * k * t * t / 2
    x = ratio * (F(1, 2) + F(1, 100 * m)) * z
    bits = {
        11: 80,
        12: 90,
        13: 112,
        14: 112,
        15: 160,
        16: 120,
        17: 160,
        18: 144,
        20: 180,
        21: 100,
        22: 100,
        23: 120,
    }
    grid = 10**60 if number == 19 else 2 ** bits[number]
    lines = [f"namespace Audit{tag}R{number}", f"open Round{tag}"]
    for name, rad, formula, point, pt, scale, rate in [
        (
            "far",
            2 * shrink * x / (3 * k),
            "2*shrink*x/(3*k)",
            "farPoint",
            k * F(".51") / (3 * shrink),
            "201/100",
            F("2.01"),
        ),
        (
            "top",
            2 * x / (3 * k),
            "2*x/(3*k)",
            "topPoint",
            k / (3 * ratio),
            "price",
            tau,
        ),
    ]:
        hi = bracket_sqrt(rad, grid)
        cost = b + 2 * xi + pt + rate * hi
        if number == 19:
            low_cost = cost - rate / grid
            pair = f"[{floor(low_cost * 10**37)}, {ceil(cost * 10**37)}] / 10^37"
            match = next(
                (
                    s
                    for s in data
                    if s.startswith("rank " + name + " recognition ") and pair in s
                ),
                None,
            )
        else:
            match = next(
                (s for s in data if str(cost) in s.split() and name in s.lower()), None
            )
        assert match, (tag, number, name, cost)
        lines += [
            f"def {name}Root : Q := {hi}",
            f"def {name}Price : Q := pad+{point}+({scale})*{name}Root",
            f"theorem {name}Bracket : 0 ≤ {name}Root-1/{grid} ∧ ({name}Root-1/{grid})^2 ≤ {formula} ∧ {formula} < {name}Root^2 := by decide +kernel",
            f"theorem {name}Headroom : {name}Price < cap ∧ cap-{name}Price = {cap - cost} := by decide +kernel",
            f"#print axioms {name}Bracket",
            f"#print axioms {name}Headroom",
        ]
        if number == 19:
            lines.extend(
                [
                    f"theorem {name}Printed : down (({name}Price-({scale})/{grid})*10^37) = {floor(low_cost * 10**37)} ∧ up ({name}Price*10^37) = {ceil(cost * 10**37)} := by decide +kernel",
                    f"#print axioms {name}Printed",
                ]
            )
        records.append((tag, number, name + " recognition", match, cost, cap - cost))
    lines += ["end " + f"Audit{tag}R{number}"]
    runner, runner_value, headroom = rank[tag]
    if tag != "19Original":
        line = next(
            x
            for x in data
            if str(runner_value) in x.split()
            and (runner != "entry37Raw" or "bank 37 entry" in x)
        )
        records.append((tag, number, runner, line, runner_value, headroom))
    return lines


with open("ranking.tsv") as f:
    rank = {
        r["round"]: (r["runner-up"], F(r["runner-up cost"]), F(r["headroom"]))
        for r in csv.DictReader(f, delimiter="\t")
    }
if __name__ == "__main__":
    lines = ["import Round" + tag for tag in specs] + ["open Ledger"]
    for tag in specs:
        lines.extend(audit(tag, int(tag[:2])))
    lines.extend(audit("22", 23))
    Path("AuditPrices.lean").write_text("\n".join(lines) + "\n")
    table(
        "audit-prices.tsv",
        "witness|audit round|row|printed audit line|exact upper cost|headroom",
        records,
    )
