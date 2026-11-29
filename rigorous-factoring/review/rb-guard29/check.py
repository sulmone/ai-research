"""Check the source locations and witness arithmetic used in RESULT.md."""
import hashlib
import re
import subprocess
from fractions import Fraction as F
from pathlib import Path

frozen = Path("../../../publish/release-1.1/frozen")
pdf = Path("../../factoring/F3/src-manuscript/sjtu.pdf")
digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
assert digest == "2b534eaf77fb2b9712018879059d8d4667c40c0a4adf2fff90efc22fb356cfc9"
pages = subprocess.check_output(["pdftotext", "-layout", pdf, "-"]).decode().split("\f")
assert len(pages) == 145 and not pages[-1].strip()
cube_pages = [i for i, p in enumerate(pages, 1) if re.search(r"Y13\b", p)]
assert cube_pages == [109, 123, 126]
print("Literal cube in layout extraction, printed pages", cube_pages)

def guard_text(rung):
    tex = (frozen / f"supplement-r{rung}.tex").read_text()
    start = tex.index(r"\paragraph{The root modulus used by a pair of tests.}")
    end = tex.index(r"\paragraph{The limiting contact.}", start)
    return tex[start:end]

assert guard_text(19) == guard_text(23)
for rung in (19, 23):
    name = f"ledger-r{rung}.py"
    assert Path(name).read_bytes() == (frozen / name).read_bytes()
print("Frozen (29) passages match. Both ledger copies match the originals.")

q0, r = F(".70"), F(".32")
for rung, k, top, bands in (
    ("r19/r20", "1.013668298044794996773370", ".738131251976306480604599", 2**65),
    ("r21", "1.014", ".7375", 2**18),
    ("r22/r23 standing", "1.01386", ".73804", 2**18),
):
    height = (F(1, 2) + F(1, 100 * bands)) * 3 * F(k) * F(top)**2 / 2
    first = q0 * height
    local = 2 * height - (2 + r) * first
    cubic = 2 * height - 3 * first
    rational = (255 * (1 - height) - 513 * first) / 512
    assert local > F(".15") and cubic < 0 and rational > 0
    if rung == "r19/r20":
        assert local > F(".15574429") and rational > F(".00123330")
    print(rung, "local, cubic and G.17 margins (rounded)",
          *(f"{float(v):.10f}" for v in (local, cubic, rational)))
