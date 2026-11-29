"""Locate the DLP access wording. Output locations only, including historical copies."""

import hashlib
import re
import subprocess
import tarfile
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MONO = Path.home() / "github/ai-research"
ROOTS = [str(ROOT), str(MONO)]
RG = ["rg", "--hidden", "--no-ignore", "--threads", "2"]
for skip in [".git", ".lake", "node_modules", HERE.name]:
    RG.extend(["-g", f"!{skip}", "-g", f"!**/{skip}/**"])

# Found by a wider search for access, publication and replay language near
# DetDLP, the paper number, Prove2Me and the names of the affected reports.
PATTERNS = [
    r"(?:those |its )?proofs (?:are |were )?not public",
    r"proofs, axiom lists and dependencies",
    r"proofs not visible without a login",
    r"cards show statements only|form we cannot inspect",
    r"without a login we did not see proofs",
    r"(?:the )?statements, but not the proofs",
    r"source of `OAI\.Algorithms\.SubexponentialSAT` and of the `Definitions",
    r"[Tt]he proof files and their submission ids",
    r"source of the dependencies (?:are|is) not public",
    r"proofs? login[- ]gated|proof sources need login",
    r"no public Lean artifact|no public Prove2Me mission",
    r"no formalization of any part|cannot say which steps overlap",
    r"lean claim cannot be checked|publish the Prove2Me artifact",
    r"none of any step of ePrint 2026/3020",
    r"primitive root via its Theorem 2\.2\) is a different route and is not formalized",
]
PATTERN = "|".join(PATTERNS)
HITS = defaultdict(set)


def label(path):
    if path.is_relative_to(MONO):
        return "ai-research/" + str(path.relative_to(MONO))
    return "research/" + str(path.relative_to(ROOT))


def scan_text():
    # Only the path and line number of each hit survive the search.
    cmd = RG + ["-Hino", "--no-heading", "--color=never", PATTERN, *ROOTS]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE)
    for row in proc.stdout:
        path, line, _ = row.decode(errors="replace").split(":", 2)
        if not Path(path).is_relative_to(HERE):
            HITS[label(Path(path))].add(int(line))
    if proc.wait() not in (0, 1):
        raise RuntimeError("text scan failed")


def scan_pdfs():
    paths = subprocess.check_output(RG + ["--files", "-g", "*.pdf", *ROOTS])
    cache = {}
    for name in paths.decode().splitlines():
        path = Path(name)
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").digest()
        if digest not in cache:
            body = subprocess.check_output(["pdftotext", "-layout", str(path), "-"])
            pages = body.decode(errors="replace").split("\f")
            cache[digest] = [
                i for i, page in enumerate(pages, 1)
                if re.search(PATTERN, " ".join(page.split()), re.I)
            ]
        if cache[digest]:
            HITS[label(path)].update(cache[digest])
    return len(paths.splitlines()), len(cache)


def scan_snapshot():
    path = ROOT / "followups/G11/data/package-r3-before-monorepo-sync.tar.gz"
    with tarfile.open(path) as archive:
        for member in archive:
            if not member.isfile() or Path(member.name).suffix not in {".md", ".tex", ".txt"}:
                continue
            for i, line in enumerate(archive.extractfile(member), 1):
                if re.search(PATTERN, line.decode(errors="replace"), re.I):
                    HITS[label(path) + "!" + member.name].add(i)


if __name__ == "__main__":
    scan_text()
    pdf_count, unique_pdfs = scan_pdfs()
    scan_snapshot()
    with (HERE / "locations.tsv").open("w") as out:
        print("path\tunit\tlocations", file=out)
        for path, positions in sorted(HITS.items()):
            unit = "PDF page" if path.endswith(".pdf") else "line"
            print(path, unit, ",".join(map(str, sorted(positions))), sep="\t", file=out)
    print(f"{len(HITS)} paths matched. Read {pdf_count} PDFs ({unique_pdfs} distinct).")
