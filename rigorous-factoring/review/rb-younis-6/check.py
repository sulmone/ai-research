"""Check the documentary and rational parts of the audit, using only local reads."""

from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path


job = Path(__file__).resolve().parent
frozen = job.parents[2] / "publish/release-1.1/frozen"
sources = {
    "r08": frozen / "supplement-c2.169.tex",
    "r09": frozen / "supplement-c2.15463.tex",
}
for number in range(11, 15):
    folder = job.parent / f"rb-pair-audit-r{number}"
    sources[f"r{number}"] = folder / "snapshot/work/T3/supplement.tex"

start = rb"\paragraph{Smooth orders in short intervals at prime centers.}"
end = rb"\paragraph{From the orders to a checked split.}"
first = None
for name, path in sources.items():
    source = path.read_bytes()
    assert source.count(start) == source.count(end) == 1
    proof = source[source.index(start):source.index(end)]
    assert rb"\tag{6}" in proof and rb"\tag{7}" in proof
    if first is None:
        first = proof
    assert first == proof
    print(name, len(proof), sha256(proof).hexdigest())

shift = 2 * (Q(3, 5) - 1) + Q(2, 50) + Q(1, 2)
low = -Q(1, 4) + 2 * Q(1, 20)  # amplitude, apart from log X
inner = Q(1, 50) - Q(1, 4) + Q(1, 20)
outer = Q(1, 50) - 8 * Q(1, 2)
tail = 1 - 8 * Q(1, 2)  # amplitude, apart from log X
assert max(2 * low, 2 * inner, 2 * outer, 2 * tail) < shift
assert shift == -Q(13, 50) < -Q(1, 5)
assert 1 + shift == Q(37, 50) < Q(4, 5) < Q(5, 6)
print("squared vertical exponent:", shift)
print("remaining amplitude exponents:", low, inner, outer, tail)

parameters = {
    "r08": ("3/4", "17/25"),
    "r09 small; r10 subtotal; r11": (".7071", ".7072"),
    "r09 fine": (".707106781186548", ".707106781186548"),
    "r12": (".70710678", ".70710679"),
    "r13": (".70710678118654752441", ".70710678118654752441"),
    "r14": (".70711", ".70711"),
}
for name, (scalar, trials) in parameters.items():
    margin = 2 * Q(scalar) * Q(trials) - 1
    assert margin > 0
    print(name, "2*l*t'-1 =", margin)
