"""Materialize the genuine columns in a common integer polynomial basis, with no jets or PARI."""

import os
import sys
from hashlib import sha256
from math import prod
from multiprocessing import get_context
from pathlib import Path

from flint import fmpz_poly

from parameters import v2


def init(L):
    global length, D, Cprime, delta, W, pieces
    length = L
    grid = range(-L, L)
    D = L * (2 * L - 1)
    Cprime = prod(-t for t in grid if t)
    delta = Cprime**L
    C = prod(fmpz_poly([-t, 1]) for t in grid)
    W = {d: C // fmpz_poly([-d, 1]) for d in range(1 - L, L)}
    assert all(
        p.degree() == 2 * L - 1 and p * fmpz_poly([-d, 1]) == C for d, p in W.items()
    )
    pieces = {}
    for x in range(L):
        for group in range(L // 4):
            short = [fmpz_poly([0])]
            for i in range(4):
                p = W[4 * group + i - x]
                short.extend([q + p for q in short])
            pieces[x, group] = short


def polynomial(state):
    factors = [
        Cprime - sum(pieces[x, g][(state >> (4 * g)) & 15] for g in range(length // 4))
        for x in range(length)
    ]
    assert all(f.degree() <= 2 * length - 1 for f in factors)
    while len(factors) > 1:
        factors = [a * b for a, b in zip(factors[::2], factors[1::2])]
    p = factors[0]
    assert p.degree() <= D and p[0] == (delta if state == 0 else 0)
    return p


def tapered(u):
    L = length
    mult = {q: (L // u) * max(0, u - v2(q)) for q in range(-L, L) if q}
    den = prod((-q) ** m for q, m in mult.items())
    assert delta % den == 0
    p = (delta // den) * prod(fmpz_poly([-q, 1]) ** m for q, m in mult.items())
    assert p.degree() == sum(mult.values()) <= D and p[0] == delta
    return p


def word_encoding(poly):
    vals = [int(x) for x in poly]
    width = max((abs(x).bit_length() + 8) // 8 for x in vals)
    raw = b"".join(x.to_bytes(width, "little", signed=True) for x in vals)
    return len(vals).to_bytes(4, "little") + width.to_bytes(4, "little") + raw


def compute_one(record):
    pos, state, prime = record
    p = polynomial(state)
    h = sha256(word_encoding(p)).hexdigest()
    a = [int(x % prime) for x in p]
    a.extend([0] * (D + 1 - len(a)))
    packed = b"".join(x.to_bytes(4, "little") for x in a)
    return pos, state, h, packed


def save(L, prime):
    ids = list(map(int, Path(f"data/states{L}.txt").read_text().split()))
    target = Path(f"data/exact{L}")
    with (
        get_context("fork").Pool(
            int(os.environ.get("EXACT_PROCS", "6")), initializer=init, initargs=(L,)
        ) as pool,
        target.with_suffix(".sha").open("w") as hashes,
        target.with_suffix(".mod").open("wb") as mod,
    ):
        for pos, state, h, packed in pool.imap(
            compute_one, ((k, s, prime) for k, s in enumerate(ids)), chunksize=4
        ):
            print(pos, state, h, file=hashes)
            mod.write(packed)
    print("exact polynomials", len(ids), "mod prime", prime, flush=True)


if __name__ == "__main__":
    save(*map(int, sys.argv[1:]))
