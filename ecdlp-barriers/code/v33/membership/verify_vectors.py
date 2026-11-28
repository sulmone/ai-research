"""Verify the shared integer circuit, its divisions, inputs and all output columns.
Run from the job directory. The certificate is self-contained apart from this
script, module_check.py (the exact triangular inverse), parameters.py and FLINT.
"""

import csv
import gzip
import hashlib
import json
import os
import struct
import subprocess
import sys
from math import prod
from multiprocessing import get_context
from pathlib import Path

import flint
import numpy as np
from flint import fmpz_mat, fmpz_mod_poly_ctx, fmpz_poly, nmod_mat

from module_check import block_inverse


def ord2(x):
    assert x
    return (x & -x).bit_length() - 1


def check_circuit(lines, n, kappa):
    """Evaluate the program in the characteristic polynomial algebra over Z.
    A power-polynomial of total weight k has coefficients c_j e_{k-j}.
    e_i denotes [z^i] det(I+zA), e_0=1. Store the signed *integers* c_j.
    No characteristic coefficients or giant output coordinates need expansion.
    """
    records = [line.split() for line in lines]
    destinations = [line[0] for line in records]
    assert len(set(destinations)) == len(destinations) and not {"A", "V"}.intersection(
        destinations
    )
    lines = iter(records)
    name, op, d = next(lines)
    assert name == "I" and op == "identity" and int(d) == n
    poly = [1]
    # Live registers have single use in the recurrence, except the final U.
    for k in range(1, n):
        y, op, a, b = next(lines)
        assert op == "mul" and a == "A" and b == name
        yp = [0] + poly
        s, op, inp, divisor = next(lines)
        assert op == "exact_div_trace" and inp == y
        # tr(yp) = sum_j yp[j] e_(k-j) tr(A^j). Newton's exact
        # coefficient identity from (det(I+zA))' / det(I+zA)
        # identifies this integer with k * e_k times yp[1].
        scale = yp[1]
        assert yp[0] == 0 and all(
            yp[j] == scale * (-1 if j % 2 == 0 else 1) for j in range(1, k + 1)
        )
        quotient, remainder = divmod(k * scale, int(divisor))
        assert remainder == 0
        name, op, scalar, matrix = next(lines)
        assert op == "scalar_identity_minus" and scalar == s and matrix == y
        poly = [quotient] + [-c for c in yp[1:]]
    q, op, a, b = next(lines)
    assert op == "mul" and a == "A" and b == name
    # Evaluate the product A*U exactly. Reduce the highest power with
    # det(xI-A) = sum_j (-1)^(n-j) e_(n-j) x^j (Cayley-Hamilton).
    product = [0] + poly
    leading = product.pop()
    for j in range(n):
        product[j] -= leading * (-1 if (n - j) % 2 else 1)
    assert product == [1] + [0] * (n - 1)
    h, op, source, r, c, shift = next(lines)
    assert (h, op, source, int(r), int(c), int(shift)) == (
        "h",
        "exact_shift_entry",
        q,
        0,
        0,
        kappa,
    )
    w, op, a, b = next(lines)
    assert op == "mul" and a == name and b == "V"
    out, op, a, shift = next(lines)
    assert (out, op, a, int(shift)) == ("C", "exact_shift", w, kappa)
    assert next(lines, None) is None
    # Therefore 2^kappa (A*C-h*V) is the zero operator applied to V.
    # The integer divisions in that last statement are checked separately.


def tree(polys):
    if len(polys) == 1:
        return polys[0], None, None
    half = len(polys) // 2
    left, right = tree(polys[:half]), tree(polys[half:])
    return left[0] * right[0], left, right


def remainders(poly, node):
    modulus, left, right = node
    rem = poly % modulus if poly.degree() >= modulus.degree() else poly
    if left is None:
        yield rem
    else:
        yield from remainders(rem, left)
        yield from remainders(rem, right)


def engine(L, e, p):
    global \
        length, \
        N, \
        nodes, \
        cp, \
        delta, \
        delta_v, \
        mask, \
        odd_inverse, \
        context, \
        root, \
        shifts, \
        terms, \
        prime
    flint.ctx.threads = 1
    length = L
    N = L * (2 * L - 1)
    prime = p
    grid = list(range(-L, L))
    nodes = [q for q in grid if q]
    cp = prod(-q for q in nodes)
    delta = cp**L
    delta_v = ord2(delta)
    mask = (2 << e) - 1
    odd_inverse = pow(delta >> delta_v, -1, mask + 1)
    context = fmpz_mod_poly_ctx((mask + 1) << delta_v)
    root = tree([context([-q, 1]) ** L for q in nodes])
    shifts = [context([q, 2 * L]) for q in nodes]
    gridpoly = prod(fmpz_poly([-q, 1]) for q in grid)
    cc = list(gridpoly)
    terms = {}
    # Synthetic division. It uses the one-variable integer coefficients.
    for d in range(1 - L, L):
        rev = [cc[-1]]
        for x in reversed(cc[1:-1]):
            rev.append(x + d * rev[-1])
        assert cc[0] + d * rev[-1] == 0
        terms[d] = fmpz_poly(rev[::-1])
    assert all(g.degree() == 2 * L - 1 for g in terms.values())


def basis_poly(state):
    active = [i for i in range(length) if state >> i & 1]
    factors = [
        cp - sum((terms[y - x] for y in active), fmpz_poly([])) for x in range(length)
    ]
    return prod(factors)


def encode(coeff):
    width = (max(abs(x).bit_length() for x in coeff) + 8) // 8
    packing = b"".join(x.to_bytes(width, "little", signed=True) for x in coeff)
    return len(coeff).to_bytes(4, "little") + width.to_bytes(4, "little") + packing


def checked_column(spec):
    kind, idx, value, check = spec
    if kind in ("basis", "sample"):
        poly = basis_poly(value)
        assert poly.degree() <= N and poly[0] == (delta if value == 0 else 0)
        coeff = list(map(int, poly))
        if kind == "basis":
            h, stored = check
            actual = encode(coeff)
            assert actual == stored and hashlib.sha256(stored).hexdigest() == h
    else:
        label = value
        loaded = {i: int(x, 16) for i, x in check}
        assert len(loaded) == len(check) and all(
            0 <= i <= N and x != 0 for i, x in loaded.items()
        )
        if idx <= N:
            assert label == f"T^{idx}" and loaded == {idx: delta}
            poly = fmpz_poly([delta]).left_shift(idx)
        else:
            u = idx - N
            assert label == f"taper{u}" and 1 <= u < length.bit_length()
            r = {q: length // u * max(0, u - ord2(q)) for q in nodes}
            degree = sum(r.values())
            denom = prod((-q) ** m for q, m in r.items())
            assert degree <= N and delta % denom == 0
            poly = prod(fmpz_poly([-q, 1]) ** m for q, m in r.items()) * (
                delta // denom
            )
            assert poly.degree() == degree and poly[0] == delta
            assert {i: int(c) for i, c in enumerate(poly) if c} == loaded
        coeff = list(map(int, poly))
    # Compute jets from the FULL multiplied integer polynomial. Remaindering
    # on (T-t)^L preserves all L requested coefficients of the shifted input.
    modulus_poly = context(poly)
    values = [int(modulus_poly[0])]
    for rem, shift in zip(remainders(modulus_poly, root), shifts, strict=True):
        local = rem.compose(shift)
        values.extend(int(local[j]) for j in range(length))
    assert len(values) == N + 1 and all((v & ((1 << delta_v) - 1)) == 0 for v in values)
    # The original rational polynomial is poly/delta. Retain exactly e+1 bits.
    packed = [((v >> delta_v) * odd_inverse) & mask for v in values]
    modcol = [x % prime for x in coeff] + [0] * (N + 1 - len(coeff))
    return idx, packed, modcol


def verify(rootdir):
    rootdir = Path(rootdir)
    meta = json.loads((rootdir / "manifest.json").read_text())
    for name, h in meta["files"].items():
        with (rootdir / name).open("rb") as f:
            assert hashlib.file_digest(f, "sha256").hexdigest() == h, (
                name,
                "digest mismatch",
            )
    L = int(meta["L"])
    n = L * (2 * L - 1) + 1
    assert L == 32 and n == meta["n"] == meta["degree"] + 1
    tags = list(csv.DictReader((rootdir / "basis.tsv").open(), delimiter="\t"))
    states = [int(r["state"]) for r in tags]
    assert len(tags) == len(set(states)) == n and all(0 <= s < 1 << L for s in states)
    assert len({r["position"] for r in tags}) == n
    with gzip.open(rootdir / "target_inputs.jsonl.gz", "rt") as f:
        targets = [json.loads(s) for s in f]
    tcount = len(targets)
    assert tcount == n + L.bit_length() - 1 == meta["number_of_targets"]
    with gzip.open(rootdir / "hnf.rows.gz", "rt") as f:
        h = [[int(x) for x in s.strip().strip("[]").split(",")] for s in f]
    assert len(h) == n and all(
        len(row) == n and not any(row[:i]) for i, row in enumerate(h)
    )
    diag = [h[i][i] for i in range(n)]
    assert all(d > 0 and (d & -d) == d for d in diag)
    index = sum(ord2(d) for d in diag)
    assert index == meta["basis_index_exponent"]
    flint.ctx.threads = int(os.environ.get("VERIFY_PROCS", "4"))
    K, e = block_inverse(h)
    assert e == 201 and index == 63580
    assert any(int(x) & 1 for x in K.entries())
    ident = K * fmpz_mat(h)
    assert ident.is_diagonal() and all(ident[i, i] == 1 << e for i in range(n))
    del ident, h
    mask = (2 << e) - 1
    km = fmpz_mat([[int(x) & mask for x in row] for row in K.tolist()])
    del K
    p = meta["residue_prime"]
    assert p == 65537
    full_delta = prod(-q for q in range(-L, L) if q) ** L
    assert int(meta["common_polynomial_multiplier"], 16) == full_delta
    # Newton interpolation, ordered by node then by derivative order.
    jetdet = 0
    done = []
    for t in range(-L, L):
        for j in range(L if t else 1):
            jetdet += j * ord2(2 * L) + sum(ord2(t - s) for s in done if s != t)
            done.append(t)
    assert jetdet == meta["jet_determinant_exponent"]
    kappa = n * ord2(full_delta) + index - jetdet
    assert 0 <= kappa == meta["integer_basis_det_exponent"]
    check_circuit((rootdir / "vectors.slp").read_text().splitlines(), n, kappa)
    print(
        "exact circuit product reduces to zero by Newton identities and Cayley-Hamilton; checking all integer divisions",
        flush=True,
    )
    jobs = [
        ("basis", i, s, row["sha256_of_integer_polynomial"])
        for i, (s, row) in enumerate(zip(states, tags))
    ]
    jobs.extend(("target", i, label, coeff) for i, (label, coeff) in enumerate(targets))
    sample_file = (rootdir / "states32.txt").read_bytes()
    assert hashlib.sha256(sample_file).hexdigest() == "0caecdd62941433e0082f2b850f5eabeef02fb4cc06d3871ad586ba7ff38baa1"
    sample = list(map(int, sample_file.split()))
    assert len(set(sample)) == len(sample) == meta["sample_size"] == 4096
    assert all(0 <= s < 1 << L for s in sample)
    assert all(sample[int(row["position"])] == s for row, s in zip(tags, states))
    selected = set(states)
    jobs.extend(("sample", i, s, None) for i, s in enumerate(sample) if s not in selected)
    modrows = np.empty((n + tcount, n), dtype=np.uint32)
    pivots = {}
    workers = int(os.environ.get("VERIFY_PROCS", "4"))
    flint.ctx.threads = 1
    with (
        subprocess.Popen(
            ["zstd", "-q", "-d", "-c", str(rootdir / "basis_coefficients.zst")],
            stdout=subprocess.PIPE,
        ) as packed,
        get_context("fork").Pool(
            workers, initializer=engine, initargs=(L, e, p)
        ) as pool,
    ):
        # Do not fork new workers while FLINT has active multiplication threads.
        for start in range(0, len(jobs), 96):
            specs = jobs[start : start + 96]
            for j, (kind, idx, s, check) in enumerate(specs):
                if kind == "basis":
                    header = packed.stdout.read(8)
                    count, width = struct.unpack("<II", header)
                    assert 1 <= count <= n and 1 <= width <= 4096
                    raw = packed.stdout.read(count * width)
                    assert len(raw) == count * width
                    specs[j] = (kind, idx, s, (check, header + raw))
            results = list(pool.imap(checked_column, specs, chunksize=1))
            norm = km * fmpz_mat([jets for _, jets, _ in results]).transpose()
            for k, ((idx, _, col), v) in enumerate(
                zip(results, norm.transpose().tolist())
            ):
                assert idx == specs[k][1]
                if start + k < n + tcount:
                    modrows[start + k] = col
                data = [int(x) & mask for x in v]
                assert all(x in (0, 1 << e) for x in data), (
                    "nonintegral coordinate",
                    start + k,
                )
                if start + k < n:
                    parity = int.from_bytes(
                        np.packbits(
                            np.array([x >> e for x in data], dtype=np.uint8),
                            bitorder="little",
                        ).tobytes(),
                        "little",
                    )
                    while parity:
                        i = parity.bit_length() - 1
                        if i in pivots:
                            parity ^= pivots[i]
                        else:
                            pivots[i] = parity
                            break
                    assert parity, ("dependent basis column", start + k)
            if start % 480 == 0:
                print(
                    "verified integer polynomial columns",
                    start + len(specs),
                    "of",
                    len(jobs),
                    flush=True,
                )
        assert packed.stdout.read(1) == b"" and packed.wait() == 0
    assert len(pivots) == n
    print(f"All {len(sample)} sampled columns lie in the certified jet lattice.", flush=True)
    flint.ctx.threads = int(os.environ.get("VERIFY_PROCS", "4"))
    # H^-1 J(G) integral of odd determinant gives the exact valuation of det A.
    # H^-1 J(v) integral then implies adj(A)V is divisible by 2^kappa in Z.
    # The circuit proof above can now cancel that integer power of two.
    A = nmod_mat(modrows[:n].T.tolist(), p)
    V = nmod_mat(modrows[n:].T.tolist(), p)
    d = int(A.det())
    assert d
    oddpart = d * pow(2, -kappa, p) % p
    assert meta["odd_multiplier_residue"] == oddpart
    residues = np.load(rootdir / "vector_residues.npy", allow_pickle=False)
    assert (
        residues.shape == (tcount, n)
        and residues.dtype == np.dtype("<u4")
        and residues.max() < p
    )
    assert A * nmod_mat(residues.T.tolist(), p) == V * oddpart
    print(
        "PASS exact circuit identities and integer shifts for",
        tcount,
        "vectors;",
        n * tcount,
        "integer entries; odd multiplier mod 65537 =",
        oddpart,
    )
    print(
        "independent whole-polynomial replay index exponent",
        index,
        "largest Smith exponent",
        e,
        "v2(det A)",
        kappa,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O; checks use assertions")
    verify(sys.argv[1] if len(sys.argv) > 1 else "certificate")
