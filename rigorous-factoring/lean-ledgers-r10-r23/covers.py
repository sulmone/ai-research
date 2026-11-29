"""Propose the bisection tree, radical endpoints and adjacent-cell certificates."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import F, bracket_sqrt as upper, q, OUT
from generate import table

unit = F(1, 10**15)
anchor = F(".59472")
price = upper(F(2), 10**15) - unit
slope = 2 * price / 3 - 4 / (9 * anchor**3)


def chain(c, l, r, depth=0):
    j = c - l
    a = 9 * r * j * j / 2
    d = (c - r) / r
    disc_hi = F(0)
    u = F(1)
    if a / 2 - d > 1:
        s = a - d - 1
        disc_hi = upper(s * s - 4 * d, 10**15)
        u = (s + disc_hi) / 2
    rad_lo = upper(2 * c * (1 + 1 / u), 10**15) - unit
    height = 2 * r * j - 2 * rad_lo / 3
    width = upper(height, 10**15) if height > 0 else F(0)
    margin = (
        2 / (9 * anchor**2) + 2 * price * anchor / 3 + slope * (width - anchor) - j
        if height > 0
        else -height
    )
    if height <= 0 or margin > 0:
        yield (
            l,
            r,
            (disc_hi, rad_lo, width),
            depth,
            "height" if height <= 0 else "tangent",
            margin,
        )
        return
    assert depth < 32
    mid = (l + r) / 2
    yield from chain(c, l, mid, depth + 1)
    yield from chain(c, mid, r, depth + 1)


records = []


def emit(name, test, typ, intervals):
    source = [
        "import Cover",
        "open Ledger Cover",
        "namespace " + name,
        "set_option maxHeartbeats 4000000",
        "set_option maxRecDepth 8192",
    ]
    imports = []
    for segment, batch in enumerate(intervals):
        root = []
        for chunk, start in enumerate(range(0, len(batch), 20)):
            block = batch[start : start + 20]
            key = f"s{segment}c{chunk}"
            l = block[0][0]
            r = block[-1][1]
            entries = []
            for a, b, w, depth, reason, margin in block:
                data = "⟨" + ", ".join(map(q, w)) + "⟩" if w else "()"
                entries.append(f"⟨{b}, {data}⟩")
                records.append(
                    (name, a, b, depth, reason, *w, margin)
                    if w
                    else (name, a, b, depth, reason, "", "", "", margin)
                )
            source.extend(
                [
                    f"def {key} : List (Cell {typ}) := [",
                    ",\n".join(entries) + "]",
                    f"theorem check_{key} : Covered ({test}) ({l}) ({r}) :=",
                    f"  of_check (cells := {key}) (by decide +kernel) (by decide +kernel)",
                ]
            )
            imports.append("check_" + key)
            root.append((l, r, "check_" + key))
        while len(root) > 1:
            nxt = []
            for i in range(0, len(root), 2):
                if i + 1 == len(root):
                    nxt.append(root[i])
                    continue
                l, mid, a = root[i]
                mid2, r, b = root[i + 1]
                assert mid == mid2
                key = f"join{len(imports)}"
                source.append(
                    f"theorem {key} : Covered ({test}) ({l}) ({r}) := join {a} {b}"
                )
                imports.append(key)
                nxt.append((l, r, key))
            root = nxt
        l, r, key = root[0]
        target = f"finiteCover{segment + 1}"
        source.append(f"theorem {target} : Covered ({test}) ({l}) ({r}) := {key}")
        imports.append(target)
    source.extend("#print axioms " + a for a in imports)
    source.append("end " + name)
    (OUT / (name + ".lean")).write_text("\n".join(source) + "\n")


def main():
    for number, cc, segments, leaf_count, depth in [
        (12, "2.01789", [(".25", "1.01789")], 1862, 18),
        (13, "2.0179", [(".25", ".825"), (".833", "1.0179")], 572, 16),
    ]:
        c = F(cc)
        batches = [list(chain(c, F(l), F(r))) for l, r in segments]
        assert (
            sum(map(len, batches)) == leaf_count
            and max(v[3] for batch in batches for v in batch) == depth
        )
        ref = (OUT / "reference" / f"ledger-r{number}.out").read_text()
        assert (
            f"closed intervals {leaf_count} maximum depth {depth}"
            if number == 12
            else f"exterior base exclusions ({leaf_count}, {depth})"
        ) in ref
        emit(f"Cover{number}", f"chainTest ({c})", "ChainRoots", batches)
    c, a, v = map(F, ("1.955", ".824", "5.85"))
    size = 9 * a * (c - a) ** 2
    end = 1 / (F(11, 5) + 1 / v)
    mesh = []
    for i in range(1024):
        l, r = end * i / 1024, end * (i + 1) / 1024
        val = (size * r) ** 2 * (1 - l / v) * (1 - (1 + 1 / v) * l) - size * l * l
        mesh.append((l, r, val))
    worst = max(x[2] for x in mesh)
    assert (
        "largest upper bound " + str(worst)
        in (OUT / "reference/ledger-r16.out").read_text()
    )
    emit(
        "Cover16",
        f"bridgeTest (9*({a})*(({c})-({a}))^2) ({v}) ({worst})",
        "Unit",
        [[(l, r, (), 10, "bridge cap", v - val) for l, r, val in mesh]],
    )
    table(
        "leaves.tsv",
        "module|left|right|depth|reject by|discriminant upper|height debit root lower|width upper|margin",
        records,
    )


if __name__ == "__main__":
    main()
