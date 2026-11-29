"""Compare the two submitted transcripts to the independent box calculations."""
from fractions import Fraction as F
from pathlib import Path
from re import fullmatch

independent = Path("audit.out").read_text().splitlines()
researcher = Path("build/ledger.out").read_text().splitlines()
checker = Path("build/check-sol.out").read_text().splitlines()
boxes = [list(map(F, line.split()[1:])) for line in independent if line.startswith("box ")]
other = []
for line in researcher:
    match = fullmatch(r"r21 (?:ideal \d+|rational entry) child (\S+) parent (\S+) width (\S+) raw (\S+)",line)
    if match:
        other.append(list(map(F,match.groups())))
checked = [list(map(F,line.split()[2:])) for line in checker if line.startswith("r21 box ")]
assert len(boxes) == len(other) == len(checked) == 34
for (num,y,h,g,debit,price), record, sol in zip(boxes, other, checked):
    assert record == [y,h,g,price] and sol == [num,y,h,g,debit]
print("All 34 boxes agree in order, child, parent and width. All 34 raw prices and area debits agree.")
