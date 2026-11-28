"""Reconstruct the imported Formalpedia sources from an offline copy of its public export."""

import json
import sys
from hashlib import sha256
from pathlib import Path


def reconstruct(checkout, destination, pins):
    inputs = json.loads((pins / "sources.json").read_text())
    edits = json.loads((pins / "edits.json").read_text())
    order = (pins / "dependency-order.txt").read_text().splitlines()
    if len(order) != 785 or len(set(order)) != len(order) or set(order) != inputs.keys():
        raise ValueError("invalid dependency order")
    if not edits.keys() <= inputs.keys():
        raise ValueError("patch supplied for an unknown source")
    destination.mkdir()
    for name in order:
        row = inputs[name]
        data = (checkout / row["input"]).read_bytes()
        if sha256(data).hexdigest() != row["input_sha256"]:
            raise ValueError(f"upstream source digest mismatch: {name}")
        lines = data.decode("utf-8").splitlines(keepends=True)
        # Coordinates are zero-based, end-exclusive ranges in the original file.
        end = len(lines)
        for start, stop, replacement in reversed(edits.get(name, [])):
            if not 0 <= start <= stop <= end:
                raise ValueError(f"overlapping or invalid edit: {name}")
            lines[start:stop] = [replacement]
            end = start
        source = "".join(lines).encode("utf-8")
        if sha256(source).hexdigest() != row["output_sha256"]:
            raise ValueError(f"reconstructed source digest mismatch: {name}")
        path = destination / Path(*name.split(".")).with_suffix(".lean")
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(source)
    print(f"Matched upstream and reconstructed source hashes for {len(order)} dependencies.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: prepare.py FORMALPEDIA_CHECKOUT NEW_SOURCE_DIRECTORY")
    reconstruct(Path(sys.argv[1]), Path(sys.argv[2]), Path(__file__).resolve().parent / "pins")
