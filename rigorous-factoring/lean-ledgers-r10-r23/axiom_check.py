"""Reject incomplete or unexpected axiom reports, including errors or placeholders."""

import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
absolute = Path(__file__).resolve().parent
module = sys.argv[1]
source = (absolute / (module + ".lean")).read_text()
log = (absolute / "axioms" / (module + ".log")).read_text()
expected = re.findall(r"^#print axioms (\w+)$", source, re.MULTILINE)
seen = []
for line in log.splitlines():
    m = re.fullmatch(
        r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
        line,
    )
    if not m:
        sys.exit(f"{module}: unexpected diagnostic: {line}")
    axioms = set(m[2].split(", ")) if m[2] else set()
    if axioms - allowed:
        sys.exit(f"{m[1]} uses {sorted(axioms - allowed)}")
    seen.append(m[1].split(".")[-1])
if sorted(seen) != sorted(expected) or not expected:
    sys.exit(f"{module}: incomplete axiom report")
print(f"{module} passed ({len(seen)} axiom reports)")
