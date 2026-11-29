"""Finite checks of the integer weights and the port-equality representation."""
from itertools import combinations, product
from math import prod


def powers(base, width, prime):
    result = []
    for _ in range(width):
        result.append(base)
        base = base * base % prime
    return result


def integer_weight(word, table):
    return prod(value for k, value in enumerate(table) if (word >> k) & 1)


def check_filter():
    instances = queries = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        n = p - 1
        b = n.bit_length()
        for a, h in product(range(1, p), repeat=2):
            j_table = powers(h, b, p)
            z_table = powers(pow(a, -1, p), 2 * b, p)
            j_weights = [integer_weight(j, j_table) for j in range(n)]
            # Each row sums ordinary integer products, before reduction mod p.
            rows = [
                sum(j_weights[j] * integer_weight(i * j, z_table)
                    for j in range(n))
                for i in range(n)
            ]
            expected = [i for i in range(n) if pow(a, i, p) == h]
            c = (-sum(rows)) % p
            assert c == len(expected)
            queries += 1
            if c:
                d = n // c
                answer = 0
                for k in range(b):
                    digit = (-sum(rows[i] for i in range(d) if (i >> k) & 1)) % p
                    assert digit in (0, 1)
                    answer += digit << k
                assert answer == expected[0]
                queries += b
            instances += 1
    return instances, queries


def check_ports():
    # Four edges, including two parallel edges. Endpoints have distinct port slots.
    ends = [(0, 1), (0, 1), (1, 2), (2, 0)]
    ports = [[2 * e + side for e, pair in enumerate(ends)
              for side, node in enumerate(pair) if node == v] for v in range(3)]

    def local(v, values):
        x = [values[j] for j in ports[v]]
        if v == 0:
            return int((x[0] ^ x[1]) == x[2])
        if v == 1:
            return 1 + x[0] + 3 * x[1] + 5 * x[2]
        return 1 + 7 * x[0] * x[1]

    def equal(values, e):
        return values[2 * e] == values[2 * e + 1]

    edge_sum = 0
    for bits in product(range(2), repeat=len(ends)):
        values = [bit for bit in bits for _ in range(2)]
        edge_sum += prod(local(v, values) for v in range(3))

    groupings = 0
    for group in product(range(3), repeat=3):
        inside = [e for e, (v, w) in enumerate(ends) if group[v] == group[w]]
        crossing = [e for e in range(len(ends)) if e not in inside]
        total = 0
        for values in product(range(2), repeat=2 * len(ends)):
            weights = []
            for g in range(3):
                weight = prod(local(v, values) for v in range(3) if group[v] == g)
                if any(not equal(values, e) for e in inside if group[ends[e][0]] == g):
                    weight = 0
                weights.append(weight)
            if all(equal(values, e) for e in crossing):
                total += prod(weights)
        assert total == edge_sum
        groupings += 1
    return groupings, edge_sum


def check_retrieval():
    # Tiny instance of MP Theorem 8, k=2, q=1, d=0. The sole hint is the total.
    # For target S, every other T is at distance at least 2. Inclusion-exclusion
    # over the supersets of the empty hint reduces to subtracting those entries.
    positions = list(combinations(range(4), 2))
    checks = 0
    for data in product(range(2), repeat=len(positions)):
        for s, target in enumerate(positions):
            decoded = sum(data)
            for size in (1, 2):
                for subset in combinations(target, size):
                    read = [t for t, other in enumerate(positions)
                            if set(subset).isdisjoint(other)]
                    assert all(len(set(positions[t]) ^ set(target)) >= 2 for t in read)
                    decoded += (-1) ** size * sum(data[t] for t in read)
            assert decoded == data[s]
            checks += 1
    return checks


if __name__ == "__main__":
    pairs, calls = check_filter()
    groupings, value = check_ports()
    print(f"Weighted filter: {pairs} base-target pairs, {calls} exact count checks")
    print(f"Port equalities: {groupings} groupings, common contraction {value}")
    print(f"RIR: {check_retrieval()} target/database checks")
