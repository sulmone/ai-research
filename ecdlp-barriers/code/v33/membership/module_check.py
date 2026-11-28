"""Independent integer proof in an auxiliary triangular lattice, using python-flint."""

import json
import os
import sys
from pathlib import Path

import flint
import numpy as np
from flint import fmpz_mat

from parameters import parameters, v2


def block_inverse(h):
    """Return K,b with K=2^b h^-1 in integers, b minimal."""
    n = len(h)
    if n <= 30:
        K, d = fmpz_mat(h).inv().numer_denom()
        d = int(d)
        assert d > 0 and d & (d - 1) == 0
        return K, v2(d)
    m = n // 2
    U, a = block_inverse([r[:m] for r in h[:m]])
    V, b = block_inverse([r[m:] for r in h[m:]])
    Z = -(U * fmpz_mat([r[m:] for r in h[:m]]) * V)
    removable = min(a, b)
    if removable:
        for x in Z.entries():
            if x:
                removable = min(removable, v2(int(x)))
                if not removable:
                    break
    e = a + b - removable
    cross = (Z / (1 << removable)).tolist()
    result = [left + right for left, right in zip((U * (1 << (e - a))).tolist(), cross)]
    result.extend([0] * m + row for row in (V * (1 << (e - b))).tolist())
    return fmpz_mat(result), e


def read_h(path):
    return [
        [int(x) for x in line.strip().strip("[]").split(",")]
        for line in Path(path).open()
    ]


def run(L, bits, stem, tag):
    n = 1 + L * (2 * L - 1)
    ids = list(map(int, Path(f"data/states{L}.txt").read_text().split()))
    m = len(ids)
    param = parameters(L)
    h = read_h(f"data/{stem}.txt")
    assert len(h) == n and all(len(r) == n and not any(r[:i]) for i, r in enumerate(h))
    diag = [row[i] for i, row in enumerate(h)]
    assert all(d > 0 and d & (d - 1) == 0 for d in diag)
    index = sum(map(v2, diag))
    K, e = block_inverse(h)
    print("integer inverse scale exponent", e, "index", index, flush=True)
    assert e + 1 <= bits
    # Independently verify the entire inverse over Z, before using its residues.
    eq = K * fmpz_mat(h)
    assert eq.is_diagonal() and all(eq[i, i] == 1 << e for i in range(n))
    del eq
    mask = (2 << e) - 1
    km = fmpz_mat([[int(x) & mask for x in row] for row in K.tolist()])
    basis = {}
    chosen = []
    deficits = []
    prefixes = []
    for kind, filename, cols in [
        ("states", "replay", m),
        ("targets", "targets", n + len(param["slopes"]) + 1),
    ]:
        raw = np.memmap(
            f"data/{filename}{L}.{bits}",
            mode="r",
            dtype=f"V{bits // 8}",
            shape=(n, cols),
        )
        for start in range(0, cols, 256):
            stop = min(start + 256, cols)
            width = stop - start
            g = fmpz_mat(
                [
                    [int.from_bytes(x, "little") & mask for x in row]
                    for row in raw[:, start:stop].tolist()
                ]
            )
            prod = km * g
            # Low e bits test integrality, the next bit records the normalized parity.
            packed = np.zeros((n, width), dtype=np.uint8)
            need = [0] * width
            for i, row in enumerate(prod.tolist()):
                vals = [int(x) & mask for x in row]
                packed[i, :] = [x >> e for x in vals]
                for j, x in enumerate(vals):
                    if x and x != (1 << e):
                        need[j] = max(need[j], e - v2(x))
            if kind == "states":
                assert not any(need), ("state outside auxiliary lattice", start, need)
                for j, col in enumerate(
                    np.packbits(packed, axis=0, bitorder="little").T
                ):
                    v = int.from_bytes(col.tobytes(), "little")
                    while v:
                        p = v.bit_length() - 1
                        if p not in basis:
                            basis[p] = v
                            chosen.append(start + j)
                            break
                        v ^= basis[p]
                prefixes.append((stop, len(chosen)))
            else:
                deficits.extend(need)
            if start % 1024 == 0:
                print(kind, stop, "rank", len(chosen), flush=True)
    assert len(chosen) == n, ("sample did not span auxiliary lattice", len(chosen), n)
    record = {
        "L": L,
        "n": n,
        "bits": bits,
        "inverse_exponent": e,
        "index": index,
        "chosen_state_positions": chosen,
        "chosen_states": [ids[k] for k in chosen],
        "prefix_ranks": prefixes,
        "first_full_prefix": chosen[-1] + 1,
        "monomial_failures": [[i, d] for i, d in enumerate(deficits[:n]) if d],
        "tapered_shifts": deficits[n:-1],
        "control_shift": deficits[-1],
    }
    Path(f"data/check{tag}.json").write_text(json.dumps(record) + "\n")
    print(
        "first full prefix",
        chosen[-1] + 1,
        "monomial failures",
        len(record["monomial_failures"]),
        "tapers",
        deficits[n:-1],
        "control shift",
        deficits[-1],
        flush=True,
    )


if __name__ == "__main__":
    flint.ctx.threads = int(os.environ.get("FLINT_THREADS", "6"))
    run(int(sys.argv[1]), int(sys.argv[2]), *sys.argv[3:])
