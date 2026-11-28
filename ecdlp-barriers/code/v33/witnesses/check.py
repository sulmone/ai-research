"""Compare the reciprocal-sum and direct row-polynomial computations."""
from content import contents_set
from verify import CASES, check

EXPECTED = {4096: (54881, 54882), 8192: (118077, 118080)}

for length, expected in EXPECTED.items():
    assert tuple(ell for score, ell in check(length)) == expected
    added, removed = CASES[length]
    indices = (set(range(256, length // 2)) | set(added)) - set(removed)
    sites = sorted(2 * j + 1 for j in indices)
    nodes = (length - 1, 1 - length)
    result = contents_set(length.bit_length() - 1, sites, nodes)
    assert tuple(result[t][0] for t in nodes) == expected
    print(f"PASS L={length} endpoints={expected} pair={sum(expected)}", flush=True)
