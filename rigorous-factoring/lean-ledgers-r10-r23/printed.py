"""Bind each printed guard, extremum and standalone headroom to a kernel equality."""

import csv, sys
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import specs, table
from certificate import lean
from compare import Reference, comparisons

buckets = defaultdict(list)
# guards.tsv is written by generate.py; the release stores it as guards.tsv.gz (see assemble.sh).
import gzip
with (open("guards.tsv") if Path("guards.tsv").exists() else gzip.open("guards.tsv.gz", "rt")) as f:
    for r in csv.DictReader(f, delimiter="\t"):
        buckets[(r["module"], r["theorem"])].append((r["comparison"], F(r["slack"])))
lines = ["import Round" + tag for tag in specs] + ["open Ledger"]
for tag, params in specs.items():
    n = int(tag[:2])
    module = "Round" + tag
    cap = F(params[0])
    slack = F(params[4])
    levels = params[-1]
    tiers = params[8]
    prefix = {
        "17": "r17 close",
        "19": "r19 local guards",
        "19Original": "r19 original guards",
        "20": "r20 fixed",
    }.get(tag, f"r{n}")
    ref = Reference(n, prefix, tag == "18Small")
    lines += [
        "namespace Printed" + tag,
        "open " + module,
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 4000000",
    ]

    def identity(key, eq):
        lines.extend(
            [f"theorem {key} : {eq} := by decide +kernel", f"#print axioms {key}"]
        )

    if n == 11:
        vals = (
            buckets[(module, "fieldGuards")][:13] + buckets[(module, "auxiliaryGuards")]
        )
        labels = [
            "G.17",
            "G.12",
            "conditioning",
            "G.57",
            "raw guard",
            "period L",
            "endpoint L",
            "variance",
            "point floor",
            "joint floor",
            "near ratio monotone",
            "numerator after removing modulus multiples",
            "old mean after two allowances",
            "auxiliary mean after two allowances",
            "auxiliary G.18",
            "auxiliary denominator above parents",
            "auxiliary G.38",
            "auxiliary G.32",
            "auxiliary point floor",
            "auxiliary joint floor",
            "G.17 bandwise",
        ]
        for j, ((e, val), label) in enumerate(zip(vals, labels, strict=True)):
            ref.match("margin " + label, val)
            identity("margin" + str(j + 1), f"({lean(e.split('>')[0])}:Q) = {val}")
    if tiers:
        keys = [
            "mean after two allowances",
            "G.18 area",
            "period L",
            "endpoint L",
            "G.57",
            "point floor",
            "joint floor",
        ]
        for j, key in enumerate(keys):
            vals = [
                buckets[(module, "tierGuards" + str(i))][j] for i in range(1, tiers + 1)
            ]
            price = min(v for _, v in vals)
            expr = ",\n   ".join(lean(e.split(">")[0]) for e, _ in vals)
            ref.match("least auxiliary margin " + key, price)
            identity(
                "leastTier" + str(j + 1),
                f"([\n   {expr}] : List Q).min? = some ({price})",
            )
    if n in (14, 15, 16, 17):
        count = {"14": 1, "15": 1, "16": 5, "17": 37, "17Small": 11}[tag]
        keys = [
            "mean after allowances",
            "rational variance",
            "G.38",
            "G.32",
            "point floor",
            "joint floor",
        ]
        extrema = defaultdict(list)
        for i in range(1, count + 1):
            for role in ["entry", "cleanup"]:
                label = (f"bank {i} " if n >= 16 else "") + role
                eq = []
                for key, (e, v) in zip(
                    keys, buckets[(module, role + str(i) + "Guards")][:6], strict=True
                ):
                    ref.match(label + " " + key, v)
                    e = lean(e.split(">")[0])
                    eq.append(f"({e}:Q) = {v}")
                    extrema[key].append((v, i, role, e))
                identity(role + str(i), " ∧\n   ".join(eq))
        if tag == "17Small":
            for j, key in enumerate(["mean after allowances", "G.38"]):
                v, i, role, _ = min(extrema[key])
                ref.match("least " + key, "bank", i, role, v)
                prices = ",\n  ".join(x[3] for x in extrema[key])
                identity(
                    "leastBank" + str(j + 1),
                    f"([\n  {prices}] : List Q).min? = some ({v})",
                )
    if levels:
        vals = [
            buckets[(module, "boxGuards" + str(i))][-1] for i in range(1, levels + 2)
        ]
        low = min(v for e, v in vals) + slack
        ref.match(
            "fixed coefficient", cap, "raw boxes", levels + 1, "least area surplus", low
        )
        expr = ",\n   ".join(lean(e.split(">=")[0]) for e, _ in vals)
        identity("leastArea", f"([\n   {expr}] : List Q).min? = some ({low})")
    if tag == "13":
        for name, label in [
            ("nearRaw", "raw near"),
            ("privateScreens", "private screens"),
        ]:
            price = buckets[(module, name + "Price")][0][1]
            ref.match("headroom " + label, price)
            identity("printed" + name, f"cap-{name} = {price}")
    identity("shapeGap", "privateScreens-shapeDraws = price*stepSize")
    if tag == "16":
        identity("singleAllowance", "b+j+xi = 19599/10000 ∧ cap-(b+j+xi) = xi")
    if n == 18:
        identity("oldOrdering", "privateScreens > shapeDraws ∧ shapeDraws > nearRaw")
    if tag == "19":
        identity(
            "chargeOrder",
            "privateScreens > nearRaw ∧ nearRaw > nearTest ∧ nearTest > shapeDraws ∧ shapeDraws > topTest",
        )
    lines.append("end Printed" + tag)
Path("PrintedMargins.lean").write_text("\n".join(lines) + "\n")
table(
    "printed-guards.tsv",
    "round|label|frozen output|cost headroom if applicable|comparison",
    comparisons,
)
