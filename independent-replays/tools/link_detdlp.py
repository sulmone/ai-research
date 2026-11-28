"""Reconstruct the selected DetDLP project from a pinned Formalpedia checkout."""

import argparse
import csv
import hashlib
import json
import re
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "records/detdlp"


def records(name):
    return [json.loads(line) for line in (DATA / name).read_text().splitlines()]


def checked(path, expected):
    content = path.read_bytes()
    if hashlib.sha256(content).hexdigest() != expected:
        raise ValueError(f"source digest mismatch: {path}")
    return content


def generate(checkout, output):
    modules = {r["module"]: r for r in records("sources.jsonl")}
    output.mkdir(parents=True, exist_ok=False)
    for link in records("linkage.jsonl"):
        source = checked(checkout / link["upstream"], link["sha256"])
        parts = link.get("parts")
        if parts is not None:
            source = b"".join(
                source[p[0] : p[1]] if isinstance(p, list) else p.encode()
                for p in parts
            )
        row = modules[link["module"]]
        if hashlib.sha256(source).hexdigest() != row["sha256"]:
            raise ValueError(f"linked digest mismatch: {row['module']}")
        target = output / row["file"]
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source)
    print(f"Matched all {len(modules)} reconstructed module digests.")

    # Independent downstream type tests: Lean must accept the proved constant
    # itself at the published type. The expected type comes from upstream.
    fixtures = output / "Compare"
    fixtures.mkdir()
    with (DATA / "templates.tsv").open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            text = checked(checkout / row["upstream"], row["sha256"]).decode()
            name = re.search(r"^-- name\s*:\s*(\S+)", text, re.MULTILINE)[1]
            prefix, _, terminal = name.rpartition(".")
            decl = (
                r"^(?:theorem|lemma)\s+(?:(?:_root_\.)?"
                + re.escape(prefix)
                + r"\.)?"
                + re.escape(terminal)
                + r"\b"
            )
            text, n = re.subn(
                decl, "axiom _root_.Comparison.expected", text, flags=re.MULTILINE
            )
            if n != 1:
                raise ValueError(f"ambiguous template: {name}")
            text = re.sub(r"^alias [^\n]+$", "", text, flags=re.MULTILINE)
            text, n = re.subn(r":=\s*by\s+sorry\s*(?=\nend\b|\s*\Z)", "\n", text)
            if n != 1:
                raise ValueError(f"ambiguous reference hole: {name}")
            stem = row["stem"]
            probe = f"""
run_cmd do
  let reference ← Lean.getConstInfo `Comparison.expected
  let proof ← Lean.getConstInfo `{name}
  let levels := reference.levelParams.map Lean.Level.param
  Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .thmDecl {{
    name := `Comparison.assignment, type := reference.type,
    levelParams := reference.levelParams, value := Lean.mkConst proof.name levels }}
  if reference.type == proof.type && reference.levelParams == proof.levelParams then
    Lean.logInfo "MATCH expression"
  else Lean.logInfo "MATCH conversion"
#print axioms {name}
"""
            fixture = "import Theorems.Thm_" + stem + "\n" + text + probe
            (fixtures / (stem + ".lean")).write_text(fixture)
    print("Generated 30 downstream type assignments from public templates.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path, help="new directory")
    args = parser.parse_args()
    generate(args.checkout, args.output)
