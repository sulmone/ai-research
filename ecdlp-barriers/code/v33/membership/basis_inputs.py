"""Publish the concrete integer input matrix, with one length-delimited signed column per record."""

import csv
import hashlib
import json
import os
import subprocess
from multiprocessing import get_context
from pathlib import Path

import exact_columns as ec


def one(r):
    data = ec.word_encoding(ec.polynomial(int(r["state"])))
    assert hashlib.sha256(data).hexdigest() == r["sha256_of_integer_polynomial"]
    return data


def publish():
    root = Path("certificate")
    rows = list(csv.DictReader((root / "basis.tsv").open(), delimiter="\t"))
    out = root / "basis_coefficients.zst"
    with (
        out.open("wb") as f,
        subprocess.Popen(
            ["zstd", "-q", "-2", "-T2", "-c"], stdin=subprocess.PIPE, stdout=f
        ) as z,
        get_context("fork").Pool(int(os.environ.get("VERIFY_PROCS", "4")), initializer=ec.init, initargs=(32,)) as pool,
    ):
        for raw in pool.imap(one, rows, chunksize=1):
            z.stdin.write(raw)
        pool.close()
        pool.join()
        z.stdin.close()
        assert z.wait() == 0
    with out.open("rb") as f:
        h = hashlib.file_digest(f, "sha256").hexdigest()
    path = root / "manifest.json"
    meta = json.loads(path.read_text())
    assert h == meta["files"][out.name], "regenerated archive differs from the recorded digest"
    print(
        "published",
        len(rows),
        "integer columns;",
        out.stat().st_size,
        "compressed bytes;",
        h,
    )


if __name__ == "__main__":
    publish()
