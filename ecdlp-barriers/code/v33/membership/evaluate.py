"""Ordinary exact integer interpretation and optional expansion of an individual weight.
The independent all-target check is verify_vectors.py. This file gives a scalar
decoder with no symbolic-ring requirement. Full-size determinant expansion is costly.
"""

import argparse
import csv
import gzip
import json
import struct
import subprocess
from pathlib import Path

from flint import fmpz_mat


def identity(n):
    I = fmpz_mat(n, n)
    for i in range(n):
        I[i, i] = 1
    return I


def interpret(lines, A, V):
    """Reference semantics of every opcode, using only ordinary integers and matrices."""
    reg = {"A": A, "V": V}
    for line in lines:
        dest, op, *xs = line.split()
        if op == "identity":
            z = identity(int(xs[0]))
        elif op == "mul":
            z = reg[xs[0]] * reg[xs[1]]
        elif op == "exact_div_trace":
            q = reg[xs[0]]
            z, r = divmod(sum(int(q[i, i]) for i in range(q.nrows())), int(xs[1]))
            assert r == 0
        elif op == "scalar_identity_minus":
            z = reg[xs[0]] * reg["I"] - reg[xs[1]]
        elif op == "exact_shift_entry":
            source, i, j, k = xs
            z, r = divmod(int(reg[source][int(i), int(j)]), 1 << int(k))
            assert r == 0
        elif op == "exact_shift":
            divisor = 1 << int(xs[1])
            q = reg[xs[0]]
            z = q / divisor
            assert z * divisor == q
        else:
            raise ValueError(op)
        reg[dest] = z
        # Drop dead copies. The reference evaluator needs only a handful of matrices.
        if op == "scalar_identity_minus":
            del reg[xs[0]], reg[xs[1]]
        if op == "mul" and xs[1].startswith("U") and dest != "Q":
            del reg[xs[1]]
    return reg["C"], reg["h"]


def test():
    # Take the first two actual Newton blocks from the export. Bind concrete
    # integer matrices of size three and exhaustively check the scalar decoder.
    lines = (Path("certificate") / "vectors.slp").read_text().splitlines()
    toy = (
        ["I identity 3"]
        + lines[1:7]
        + [
            "Q mul A U2",
            "h exact_shift_entry Q 0 0 2",
            "W mul U2 V",
            "C exact_shift W 2",
        ]
    )
    A = fmpz_mat([[2, 0, 4], [0, 2, 2], [1, 0, 5]])
    V = fmpz_mat([[4, 6, 0], [2, 0, 4], [5, 3, 2]])
    C, h = interpret(toy, A, V)
    assert h == 3 and A * C == V * h
    for j in range(3):
        for i in range(3):
            M = fmpz_mat(A)
            for k in range(3):
                M[k, i] = V[k, j]
            assert 4 * C[i, j] == M.det()
    print(
        "ordinary integer opcode and signed-minor checks passed; h =",
        h,
        "; C =",
        C.tolist(),
    )


def input_matrix(root, n):
    A = fmpz_mat(n, n)
    with subprocess.Popen(
        ["zstd", "-q", "-d", "-c", str(root / "basis_coefficients.zst")],
        stdout=subprocess.PIPE,
    ) as z:
        for i in range(n):
            count, width = struct.unpack("<II", z.stdout.read(8))
            assert 0 < count <= n
            raw = z.stdout.read(count * width)
            assert len(raw) == count * width
            for j in range(count):
                A[j, i] = int.from_bytes(
                    raw[j * width : (j + 1) * width], "little", signed=True
                )
        assert z.stdout.read(1) == b"" and z.wait() == 0
    return A


def expand(args):
    root = Path(args.directory)
    meta = json.loads((root / "manifest.json").read_text())
    n = meta["n"]
    kappa = meta["integer_basis_det_exponent"]
    states = [
        int(r["state"])
        for r in csv.DictReader((root / "basis.tsv").open(), delimiter="\t")
    ]
    if args.target != "h":
        if args.state is None:
            raise SystemExit("give the state ID as well as the target")
        if not 0 <= args.state < 1 << meta["L"]:
            raise SystemExit("state outside packet range")
        with gzip.open(root / "target_inputs.jsonl.gz", "rt") as f:
            match = [
                entries for label, entries in map(json.loads, f) if label == args.target
            ]
        if len(match) != 1:
            raise SystemExit("unknown target")
        if args.state not in states:
            print("0x0")
            return
        col = states.index(args.state)
        if args.target == "T^0" and states[col] != 0:
            print("0x0")
            return
    A = input_matrix(root, n)
    if args.target != "h":
        coeff = {i: int(x, 16) for i, x in match[0]}
        for j in range(n):
            A[j, col] = coeff.get(j, 0)
    numerator = int(A.det())
    x, r = divmod(numerator, 1 << kappa)
    assert r == 0
    print(hex(x))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test", action="store_true")
    p.add_argument("--directory", default="certificate")
    p.add_argument("target", nargs="?", help="T^k, taper1..taper5, or h")
    p.add_argument("state", nargs="?", type=lambda x: int(x, 0))
    args = p.parse_args()
    if args.test:
        test()
    elif args.target:
        expand(args)
    else:
        p.error("use --test or supply a target")
