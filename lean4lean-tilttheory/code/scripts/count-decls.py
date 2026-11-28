# usage: python3 -I count-decls.py EXPORT.ndjson
# Counts the declaration records of a lean4export (format 3.1.0) NDJSON file by kind, and their sum.
# lean4lean counts the four `quot` records as one declaration, so its "checked N declarations" is
# the sum minus 3 when all four are present.
import sys, collections
KINDS = ("def", "thm", "inductive", "axiom", "quot", "opaque")
c = collections.Counter()
for line in open(sys.argv[1]):
    if line.startswith('{"'):
        k = line[2:line.find('"', 2)]
        if k in KINDS:
            c[k] += 1
total = sum(c.values())
print(" ".join(f"{k}={c[k]}" for k in KINDS), f"total={total}", f"lean4lean-count={total - 3 if c['quot'] == 4 else total}")
