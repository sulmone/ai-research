"""Exact tests of jump search, run counts, and simultaneous projection pins."""

import sys
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from itertools import groupby, pairwise, product
from math import gcd, prod
from pathlib import Path
from subprocess import run


def lattice_generators(systems, modulus):
    """Dualize the HNF of the row lattice enlarged by M times the identity."""
    commands = []
    for rows in systems:
        matrix = ";".join(",".join(map(str, row)) for row in rows)
        commands.extend(
            [
                f"D=mathnfmodid([{matrix}]~,{modulus});",
                f"K=mathnf({modulus}*D~^-1);",
                "print(vector(matsize(K)[2],i,Vec(K[,i])));",
            ]
        )
    result = run(
        ["gp", "-fq"],
        input="\n".join(commands),
        text=True,
        capture_output=True,
        check=True,
    )
    assert not result.stderr, result.stderr
    bases = list(map(literal_eval, result.stdout.splitlines()))
    assert len(bases) == len(systems)
    return bases


def anchored_system(blocks, maps):
    # U uses field representative order. Jumps use hash address order.
    numeric_slots = [sorted(block) for block in blocks for _ in range(2)]
    least = {1: ()}
    for slot in numeric_slots:
        extended = {}
        for residue, prefix in least.items():
            for x in slot:
                z = residue * x % 101
                candidate = prefix + (x,)
                if z not in extended or candidate < extended[z]:
                    extended[z] = candidate
        least = extended
    assert len(least) == 100
    variables = sorted({1, 2, 11}.union(*blocks))
    forms = [Counter({1: 1}), Counter({2: 1})]
    for x in variables:
        for c, shift in maps:
            row = Counter({x: c})
            row.subtract(least[pow(x, c, 101) * pow(2, shift, 101) % 101])
            forms.append(row)
    return variables, [[f[x] for x in variables] for f in forms]


def adjacent_edges(blocks):
    return [(x, y) for block in blocks for x, y in pairwise(block)]


def radius_one(variables, rows, edges):
    # For each allowed edge set, identify the endpoints of all other edges.
    # Include singleton cells for any extra coordinates outside the blocks.
    maps, systems = [], []
    for allowed in range(-1, len(edges)):
        cells = {v: v for v in variables}
        for i, (x, y) in enumerate(edges):
            if i != allowed and cells[x] != cells[y]:
                old, new = cells[y], cells[x]
                cells = {v: new if a == old else a for v, a in cells.items()}
        ids = {v: i for i, v in enumerate(sorted(set(cells.values())))}
        cols = [ids[cells[v]] for v in variables]
        compressed = []
        for row in rows:
            totals = [0] * len(ids)
            for col, value in zip(cols, row):
                totals[col] += value
            compressed.append(totals)
        maps.append(cols)
        systems.append(compressed)
    feasible = []
    for allowed, (cols, basis) in enumerate(
        zip(maps, lattice_generators(systems, 100)), -1
    ):
        gen = next((g for g in basis if any(x % 100 for x in g)), None)
        if gen is None:
            continue
        h = {v: gen[k] % 100 for v, k in zip(variables, cols)}
        assert all(
            sum(a * h[v] for v, a in zip(variables, row)) % 100 == 0 for row in rows
        )
        assert all(h[x] == h[y] for j, (x, y) in enumerate(edges) if j != allowed)
        feasible.append((allowed, h))
    return feasible


def histogram(slots, prime):
    counts = Counter({1: 1})
    for slot in slots:
        extended = Counter()
        for z, n in counts.items():
            for x in slot:
                extended[z * x % prime] += n
        counts = extended
    return counts


def validate_ranges(block, seed, h):
    a, offset = seed
    address = lambda x: (a * x + offset) % 101
    intervals = [
        (label, address(xs[0]), address(xs[-1]))
        for label, xs in split_runs([block], h)[0]
    ]
    by_address = {address(x): x for x in block}
    # k = ceil(log2(2T)). The core excludes the missing field zero and
    # every padded word, even if it lies between the endpoints of a run.
    for word in range(128):
        x = (word - offset) * pow(a, -1, 101) % 101
        valid = word < 40 and x != 0
        found = [label for label, lo, hi in intervals if valid and lo <= word <= hi]
        assert found == ([h[by_address[word]]] if word in by_address else [])


def split_runs(blocks, h):
    return [
        [(v, list(xs)) for v, xs in groupby(block, key=h.__getitem__)]
        for block in blocks
    ]


def paired_count(left, right, prime=101, shift=2):
    return sum(n * right.get(z * shift % prime, 0) for z, n in left.items())


def run_count(blocks, h):
    runs = split_runs(blocks, h)
    slot_runs = [choices for choices in runs for _ in range(2)]
    halves = []
    for selected in product(*slot_runs):
        labels, slots = zip(*selected)
        halves.append((sum(labels) % 100, slots, histogram(slots, 101)))
    total, example = 0, None
    for v, left, lh in halves:
        for w, right, rh in halves:
            if v != w:
                n = paired_count(lh, rh)
                total += n
                if n and example is None:
                    example = left + right
    assert example is not None
    # Pin canonical field words MSB first inside this positive run box.
    slots = list(example)
    for i in range(len(slots)):
        for k in reversed(range(7)):
            old = slots[i]
            slots[i] = [x for x in old if not x & (1 << k)]
            if not paired_count(histogram(slots[:4], 101), histogram(slots[4:], 101)):
                slots[i] = [x for x in old if x & (1 << k)]
    pair = tuple(s[0] for s in slots)
    assert all(len(s) == 1 for s in slots)
    assert prod(pair[4:]) % 101 == 2 * prod(pair[:4]) % 101
    assert (sum(h[x] for x in pair[4:]) - sum(h[x] for x in pair[:4])) % 100
    # Independent unpartitioned dynamic program keeps the homogeneous label.
    counts = Counter({(1, 0): 1})
    for block in [block for block in blocks for _ in range(2)]:
        extended = Counter()
        for (a, v), n in counts.items():
            for x in block:
                extended[a * x % 101, (v + h[x]) % 100] += n
        counts = extended
    by_product = Counter()
    for (a, _), n in counts.items():
        by_product[a] += n
    direct = sum(
        n * (by_product[2 * a % 101] - counts[2 * a % 101, v])
        for (a, v), n in counts.items()
    )
    assert direct == total
    return [len(r) for r in runs], total, pair


def image_order(values):
    return 100 // gcd(100, *values)


def jump_count(edges, h):
    return sum(h[x] != h[y] for x, y in edges)


def small():
    seed = ((62, 47), (1, 25))
    blocks = [
        [v for address in range(40) if (v := (address - b) * pow(a, -1, 101) % 101)]
        for a, b in seed
    ]
    hist = histogram(blocks, 101)
    mu = Fraction(4000, 101) ** 2
    phi = (
        100 * sum(n * n for n in hist.values()) + 64 * (sum(hist.values()) - mu) ** 2
    ) / mu**2
    assert phi < Fraction(64, 57)
    print(
        "p=101 one-pick W,C,phi",
        sum(hist.values()),
        sum(n * n for n in hist.values()),
        phi,
    )
    for name, ordered, maps in [
        ("initial+identity", blocks, [(1, 0)]),
        ("swapped initial+identity", blocks[::-1], [(1, 0)]),
        ("anchored", blocks, [(1, 0), (5, 0), (1, 1)]),
        ("swapped", blocks[::-1], [(1, 0), (5, 0), (1, 1)]),
    ]:
        assert histogram(ordered, 101) == hist
        variables, rows = anchored_system(ordered, maps)
        edges = adjacent_edges(ordered)
        (basis,) = lattice_generators([rows], 100)
        size = 100 ** len(variables) // prod(col[i] for i, col in enumerate(basis))
        idx = variables.index
        qtarget = image_order(c[idx(11)] for c in basis)
        orders = [
            [image_order(c[idx(y)] - c[idx(x)] for c in basis) for x, y in pairwise(b)]
            for b in ordered
        ]
        feasible = radius_one(variables, rows, edges)
        # 6 < B < 6.5 here, so the only divisor of 100 above 2^B is 100.
        js = [1 + a.count(100) for a in orders]
        print(
            name,
            "|H|, target, J, successful supports/tested",
            size,
            qtarget,
            js,
            (len(feasible), 1 + len(edges)),
            "adjacency orders",
            [dict(Counter(a)) for a in orders],
        )
        if name == "initial+identity":
            assert qtarget == 100 and not feasible
        if feasible:
            edge, h = feasible[0]
            for block, hash_seed in zip(ordered, seed[::-1]):
                validate_ranges(block, hash_seed, h)
            runs, n, pair = run_count(ordered, h)
            cut = Counter(pair[4:])
            cut.subtract(pair[:4])
            new_rows = rows + [[cut[x] for x in variables]]
            (child,) = lattice_generators([new_rows], 100)
            child_target = 100 // gcd(100, *(c[idx(11)] for c in child))
            child_test = radius_one(variables, new_rows, edges)
            child_js = [
                1
                + sum(
                    image_order(c[idx(y)] - c[idx(x)] for c in child) == 100
                    for x, y in pairwise(block)
                )
                for block in ordered
            ]
            print("swapped child J on a fresh projection pass", child_js)
            cut_index = image_order(
                sum(c[i] * cut[x] for i, x in enumerate(variables)) for c in basis
            )
            print(
                name,
                "one-jump endpoint pair",
                edges[edge],
                "runs, shifted violations, pair",
                runs,
                n,
                pair,
                "index",
                cut_index,
                "child target, one-jump successes",
                child_target,
                len(child_test),
            )
            assert (qtarget, len(feasible), cut_index, child_target, child_test) == (
                100,
                1,
                100,
                100,
                [],
            )
            assert n == 5563196804
            # Find an affordable fallback in the two additional anchor families.
            _, extra = anchored_system(ordered, [(5, 0), (1, 1)])
            for j, row in enumerate(extra[2:]):
                values = [sum(a * c for a, c in zip(row, col)) for col in child]
                index = 100 // gcd(100, *values)
                if index > 1:
                    print(
                        "swapped child fallback: element, (c,shift), cut index",
                        variables[j // 2],
                        [(5, 0), (1, 1)][j % 2],
                        index,
                    )
                    break
            else:
                raise AssertionError("missing fallback")

        if name == "swapped":
            assert (size, qtarget, js, feasible) == (1, 1, [1, 1], [])
        if name != "anchored":
            continue
        assert (size, qtarget, js, feasible) == (25, 5, [1, 1], [])
        hs = []
        for u, v in product(range(5), repeat=2):
            h = {x: 20 * (u * (x == 11) + v * (x == 76)) for x in variables}
            assert all(
                sum(a * h[x] for a, x in zip(row, variables)) % 100 == 0 for row in rows
            )
            hs.append(h)
        spectrum = Counter(jump_count(edges, h) for h in hs)
        assert sum(spectrum.values()) == size and min(k for k in spectrum if k) == 3
        h = next(h for h in hs if h[76] == 20 and not h[11])
        for block, hash_seed in zip(ordered, seed):
            validate_ranges(block, hash_seed, h)
        runs, n, pair = run_count(ordered, h)
        assert n == 10463990994
        print(
            "anchored jump spectrum",
            dict(sorted(spectrum.items())),
            "runs, shifted violations, pair",
            runs,
            n,
            pair,
        )
        row = Counter(pair[4:])
        row.subtract(pair[:4])
        surviving = [v for v in hs if sum(row[x] * v[x] for x in row) % 100 == 0]
        print(
            "after this true row, |H|, jump spectrum",
            len(surviving),
            dict(Counter(jump_count(edges, h) for h in surviving)),
        )
        # Verify affine pinning with a nontrue starting representative.
        logs = {pow(2, a, 101): a for a in range(100)}
        x0 = {x: (logs[x] + h[x]) % 100 for x in variables}
        pins = []
        for x, y in edges:
            dset = {(x0[y] - x0[x] + v[y] - v[x]) % 100 for v in hs}
            winners = [d for d in dset if pow(2, d, 101) * x % 101 == y]
            assert len(winners) == 1
            pins.append(winners[0])
        survivors = [
            v
            for v in hs
            if all(
                (x0[y] + v[y] - x0[x] - v[x] - d) % 100 == 0
                for (x, y), d in zip(edges, pins)
            )
        ]
        assert len(survivors) == 1
        print(
            "simultaneous affine difference pins recover log_2(11) =",
            (x0[11] + survivors[0][11]) % 100,
        )


def trace():
    p, g, target, width = 12289, 11, 13, 8192
    partner = {x: g * pow(x, -1, p) % p for x in range(1, width + 1)}
    pairs = [(u, v) for u, v in partner.items() if u < v <= width]
    assert pairs[0] == (1, g) and len(pairs) == 2732
    assert all(v != u for u, v in partner.items())
    h = {x: (x == target) - (x == partner[target]) for x in partner}
    assert h[1] == h[g] == 0 and h[target] == 1
    assert all(h[u] + h[v] == 0 for u, v in pairs)
    jumps = sum(h[x] != h[x + 1] for x in range(1, width))
    assert jumps == 4 and partner[target] == 6618
    assert (g * target) % p == 143 and h[143] - h[target] == -1
    coincident = [x for x in range(1, width) if partner[x] == x + 1]
    assert coincident == [2554]
    assert all(x not in (1, g) or x + 1 not in (1, g) for x in range(1, width))
    print(
        "p=12289 trace: states",
        len(pairs),
        "target image",
        p - 1,
        "jumps",
        2 * jumps,
        "run boxes",
        (1 + jumps) ** 8,
        "cut index",
        p - 1,
    )
    print("J in both blocks at all states", width, "adjacent companion", coincident)


if __name__ == "__main__":
    small()
    trace()
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from power_fixture import projections

    projections(lattice_generators)
