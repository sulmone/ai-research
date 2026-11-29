"""Compare each inherited row against its archived frozen ledger."""

import sys, os, csv
from pathlib import Path
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import table

root = Path(os.getenv("FACTORING", ".."))
src = (root / "code/checks-t3/ledger-r09.out").read_text()
claims = []
for kind, label, value in csv.reader(Path("../lean-ledger/values.tsv").open(), delimiter="\t"):
    if kind != "row":
        continue
    cost = F(value)
    budget = F("2.1546302153")
    key = {
        "products": "products and root upper",
        "root verification": "products and root upper",
    }.get(label, label)
    if label == "private screens":
        reference = f"r09 fine witness private screens, raw near headroom {cost} "
    elif label == "sorting":
        reference = f"r09 fine retained signs {cost}\n"  # separate sorting pass at the same base price
    else:
        reference = f"r09 fine {key} {cost}\n"
    assert reference in src
    note = (
        "r09 sorting row reuses the base price"
        if label == "sorting"
        else "archived r09 price"
    )
    claims.append((10, label, cost, budget, budget - cost, note))
with open("margins.tsv") as file:
    for row in csv.DictReader(file, delimiter="\t"):
        if row["module"] == "Round22":
            claims.append(
                (
                    23,
                    row["row"],
                    row["cost"],
                    row["coefficient"],
                    row["margin"],
                    "r22 program as carried by r23",
                )
            )
table("carry-margins.tsv", "round|row|cost|coefficient|margin|source", claims)
