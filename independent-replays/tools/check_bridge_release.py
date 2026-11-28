"""Check a GPL bridge checkout against the historical replay manifest plus the named release delta.

usage: python3 -IB tools/check_bridge_release.py GPL_ROOT [PACKAGE_A_COMMIT]

The historical manifest (records/bridge/sources.sha256) is the input of the replay and is never
changed. records/bridge/release-delta.tsv names every later change in the published revision:
  - a row with a release_sha256 is a documentation file whose published bytes must have that digest;
  - a row whose release_sha256 is PIN is a Lake file that the release pins to package A. Give the
    full package-A commit as the second argument. The file must not contain the placeholder
    PACKAGE_A_COMMIT, and it must match its historical digest after that commit is replaced by
    the placeholder. Without the argument (an unpinned
    working copy) the file must match its historical digest directly.
Every other historical path must be byte-identical to the replay input. Files outside the manifest
(for example other projects in the GPL repository) are not checked. Exit 0 only if all checks pass.
"""

import csv
import hashlib
import re
import sys
from pathlib import Path

RECORDS = Path(__file__).resolve().parents[1] / "records" / "bridge"
PLACEHOLDER = b"PACKAGE_A_COMMIT"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    root = Path(sys.argv[1])
    commit = sys.argv[2] if len(sys.argv) == 3 else None
    if commit is not None and not re.fullmatch("[0-9a-f]{40}", commit):
        sys.exit("PACKAGE_A_COMMIT must be a full 40-character commit hash")
    historical = {}
    for line in (RECORDS / "sources.sha256").read_text().splitlines():
        h, path = line.split("  ", 1)
        historical[path] = h
    with (RECORDS / "release-delta.tsv").open() as stream:
        delta = {r["path"]: r for r in csv.DictReader(stream, delimiter="\t")}
    failures = []
    for path, row in delta.items():
        if path not in historical:
            failures.append(f"{path}: delta row has no historical entry")
        elif row["historical_sha256"] != historical[path]:
            failures.append(f"{path}: delta row disagrees with the historical manifest")
    same = documented = pinned = 0
    for path, h in sorted(historical.items()):
        file = root / path
        if not file.is_file():
            failures.append(f"{path}: missing")
            continue
        data = file.read_bytes()
        row = delta.get(path)
        if row is not None and row["release_sha256"] == "PIN":
            if commit is not None:
                if PLACEHOLDER in data:
                    failures.append(f"{path}: still contains the placeholder PACKAGE_A_COMMIT")
                    continue
                if commit.encode() not in data:
                    failures.append(f"{path}: pinned commit {commit} not found")
                    continue
                data = data.replace(commit.encode(), PLACEHOLDER)
            if digest(data) != h:
                failures.append(f"{path}: differs from the replay input beyond the package-A pin")
                continue
            pinned += 1
        elif row is not None:
            if digest(data) != row["release_sha256"]:
                failures.append(f"{path}: digest is not the documented release digest")
                continue
            documented += 1
        else:
            if digest(data) != h:
                failures.append(f"{path}: differs from the replay input and is not in the release delta")
                continue
            same += 1
    for f in failures:
        print("FAIL:", f)
    print(
        f"historical entries: {len(historical)}; identical: {same}; "
        f"documented release changes: {documented}; Lake files checked against the pin "
        f"({'commit ' + commit if commit else 'unpinned'}): {pinned}"
    )
    if failures:
        sys.exit(1)
    print("OK: release revision = replay input + documented delta")


if __name__ == "__main__":
    main()
