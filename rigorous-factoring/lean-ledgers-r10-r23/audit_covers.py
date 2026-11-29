"""Rebuild the independent pair audits' shorter global exclusion partitions."""

import sys, os
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from covers import F, upper, emit, records, table


def make(n):
    c = F("2.01789" if n == 12 else "2.0179")
    grid = 2 ** (90 if n == 12 else 112)
    unit = F(1, grid)
    price = upper(F(2), grid) - unit

    def bound(x):
        u = upper(x, grid)
        return u - unit if n == 12 and (u - unit) ** 2 == x else u

    def walk(l, r, k=0):
        j = c - l
        v = min(r, max(l, c / 3))
        A = 9 * v * (c - v) ** 2 / 2
        d = (c - r) / r
        U = F(1)
        disc = F(0)
        if A / 2 - d > 1:
            a = A - d - 1
            disc = bound(a * a - 4 * d)
            U = (a + disc) / 2
        v = min(r, max(l, c / 2))
        lo = upper(2 * c * (1 + 1 / U), grid) - unit
        height = 2 * v * (c - v) - 2 * lo / 3
        w = F(0)
        if height <= 0:
            reason, margin = "height", -height
        elif j**3 < F(4, 3):
            reason, margin = "global private minimum", F(4, 3) - j**3
        else:
            w = bound(height)
            margin = 2 / (9 * w * w) + 2 * price * w / 3 - j
            if 2 * price * w**3 < F(4, 3) and margin > 0:
                reason = "decreasing private charge"
            else:
                assert k < 40
                yield from walk(l, (l + r) / 2, k + 1)
                yield from walk((l + r) / 2, r, k + 1)
                return
        yield (l, r, (disc, lo, w), k, reason, margin)

    starts = (
        [(F(1, 4), c - 1)] if n == 12 else [(F(1, 4), F(".825")), (F(".833"), c - 1)]
    )
    batches = [list(walk(l, r)) for l, r in starts]
    count = sum(map(len, batches))
    depth = max(v[3] for x in batches for v in x)
    width = sum(x[1] - x[0] for batch in batches for x in batch)
    ref = (
        Path(
            os.getenv("FACTORING", "..")
        )
        / "review"
        / f"rb-pair-audit-r{n}"
        / "audit.out"
    )
    token = (
        f"closed leaves {count} max depth {depth} covered length {width}"
        if n == 12
        else f"total width {count} {depth} {width}"
    )
    assert token in ref.read_text()
    name = f"AuditCover{n}"
    emit(name, f"AuditCells.test ({c}) {grid} ({price})", "ChainRoots", batches)
    p = Path(name + ".lean")
    p.write_text(p.read_text().replace("import Cover", "import AuditCells", 1))


if __name__ == "__main__":
    make(12)
    make(13)
    table(
        "audit-leaves.tsv",
        "module|left|right|depth|reject by|discriminant upper|height debit root lower|width upper|margin",
        records,
    )
