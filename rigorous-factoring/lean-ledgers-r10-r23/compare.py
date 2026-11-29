"""Match rational fields of the frozen standard output as data. No source import."""

from fractions import Fraction
from pathlib import Path
from collections import Counter

comparisons = []


class Reference:
    def __init__(self, number, prefix, alternate=False):
        lines = Path(f"reference/ledger-r{number}.out").read_text().splitlines()
        if number == 18:
            cut = [
                i for i, line in enumerate(lines) if line.startswith("r18 raw near ")
            ][1]
            lines = lines[:cut] if alternate else lines[cut:]
        self.prefix = prefix
        self.lines = Counter(" ".join(line.split()) for line in lines)
        self.number = number

    def match(self, label, *fields, cap=None):
        line = " ".join(map(str, (self.prefix, label, *fields)))
        line = " ".join(line.split())
        if line not in self.lines:
            raise ValueError(f"Missing frozen output: {line}")
        margin = "" if cap is None else str(cap - Fraction(fields[-1]))
        comparisons.append((self.number, label, line, margin, "exact"))
