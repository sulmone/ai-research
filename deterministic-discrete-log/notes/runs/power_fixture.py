"""Full-modulus projection audit of the 12289 fifth-power fixture."""

from collections import Counter, defaultdict, deque
from math import gcd, prod


def projections(lattice_generators):
    p, modulus, n, g = 12289, 12288, 8192, 11
    inv = [0] + [pow(x, -1, p) for x in range(1, n + 1)]
    # The initial equations identify the two block copies. The fifth power
    # of 1 forces h[1]=0, and the generator anchor forces h[g]=0.
    rows = [{1: 1}, {g: 1}]
    for a in range(1, n + 1):
        target = pow(a, 5, p)
        for u in range(1, n + 1):
            v = target * inv[u] % p
            if v <= n:
                break
        else:
            raise ValueError(target)
        row = Counter({a: 5})
        row.subtract([u, v])
        rows.append({x: c for x, c in row.items() if c})

    incident = defaultdict(list)
    for i, row in enumerate(rows):
        for x in row:
            incident[x].append(i)
    remaining = list(map(len, rows))
    queue = deque(i for i, k in enumerate(remaining) if k == 1)
    by_degree = iter(sorted(incident, key=lambda x: -len(incident[x])))
    expressions = {}
    dimension = 0

    def combine(row, omit=None):
        acc = Counter()
        for x, c in row.items():
            if x != omit:
                for j, v in expressions[x].items():
                    acc[j] += c * v
        return {j: v % modulus for j, v in acc.items() if v % modulus}

    while len(expressions) < n:
        if queue:
            i = queue.popleft()
            if remaining[i] == 0:
                continue
            row = rows[i]
            (x,) = (v for v in row if v not in expressions)
            if gcd(row[x], modulus) != 1:
                continue
            coeff = -pow(row[x], -1, modulus)
            expressions[x] = {
                j: coeff * v % modulus for j, v in combine(row, x).items()
            }
        else:
            x = next(v for v in by_degree if v not in expressions)
            expressions[x] = {dimension: 1}
            dimension += 1
        for i in incident[x]:
            remaining[i] -= 1
            if remaining[i] == 1:
                queue.append(i)

    residual = []
    for row in rows:
        eq = combine(row)
        if eq:
            residual.append([eq.get(j, 0) for j in range(dimension)])
    (basis,) = lattice_generators([residual], modulus)
    size = modulus**dimension // prod(c[j] for j, c in enumerate(basis))
    image_rows = {
        x: [sum(c[j] * v for j, v in form.items()) % modulus for c in basis]
        for x, form in expressions.items()
    }
    for row in rows:
        assert all(
            sum(c * image_rows[x][j] for x, c in row.items()) % modulus == 0
            for j in range(dimension)
        )
    target_size = modulus // gcd(modulus, *image_rows[13])
    sizes = Counter()
    for a in range(1, n):
        gen = (u - v for u, v in zip(image_rows[a + 1], image_rows[a]))
        sizes[modulus // gcd(modulus, *gen)] += 1
    assert size == 2**55 * 3**13 and target_size == 1
    assert sizes == {1: 1877, 2: 2037, 4: 3526, 6: 4, 24: 524, 48: 53, 192: 170}
    print(
        "p=12289 fifth powers: parameters, residual rows, |H|, target image",
        dimension,
        len(residual),
        size,
        target_size,
    )
    print("one-block adjacency orders", dict(sorted(sizes.items())))
