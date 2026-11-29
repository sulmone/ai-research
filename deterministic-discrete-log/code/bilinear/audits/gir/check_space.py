"""Check the streamed operator coefficient against Anthropic recurrence (O2)."""
from collections import Counter
from itertools import product
from math import comb, factorial, prod


def partitions(n, largest=None):
    if n == 0:
        yield ()
        return
    for first in range(min(largest or n, n), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def choose(n, k):
    if n >= 0:
        return comb(n, k)
    return (-1) ** k * comb(-n + k - 1, k)


def powerset_counts(bounds):
    return product(*(range(b + 1) for b in bounds))


def linear_coefficient(matrix, counts):
    if len(matrix) != sum(counts):
        return 0
    total = 0
    for alpha in powerset_counts(counts):
        factor = (-1) ** (sum(counts) - sum(alpha))
        factor *= prod(comb(v, j) for v, j in zip(counts, alpha))
        total += factor * prod(sum(x * y for x, y in zip(row, alpha)) for row in matrix)
    denominator = prod(factorial(v) for v in counts)
    assert total % denominator == 0
    return total // denominator


def streamed(parts, source, target):
    initial = Counter(source)
    final = Counter(target)
    labels = sorted(initial)
    total = 0
    for removed in powerset_counts([initial[j] for j in labels]):
        remaining = initial.copy()
        remaining.subtract(dict(zip(labels, removed)))
        if any(remaining[j] > final[j] for j in remaining):
            continue
        created = final - remaining
        signed = {j: d for j, d in zip(labels, removed) if d}
        signed.update({-j: d for j, d in created.items()})
        matrix = [[choose(-k - 1, part - 1) for k in signed] for part in parts]
        deriv = prod(j ** d * comb(initial[j], d) * factorial(d)
                     for j, d in zip(labels, removed))
        total += deriv * linear_coefficient(matrix, list(signed.values()))
    return total


def recurrence(parts, source, target):
    if not parts:
        return int(source == target)
    n, *rest = parts
    value = 0
    for k in set(target):
        if k >= n:
            smaller = list(target)
            smaller.remove(k)
            value += comb(k - 1, n - 1) * recurrence(rest, source, tuple(smaller))
    for k, multiplicity in Counter(source).items():
        smaller = list(source)
        smaller.remove(k)
        value += (choose(-k - 1, n - 1) * k * multiplicity
                  * recurrence(rest, tuple(smaller), target))
    return value


def check_crossing(h):
    def a_entry(mu, i, source, target):
        value = 0
        for w in range(h + 1):
            for nu in partitions(w):
                mult = Counter(nu)
                matrix = [[(-1) ** (n - 1) * comb(n, j) for j in mult] for n in mu]
                coeff = linear_coefficient(matrix, list(mult.values()))
                if coeff:
                    value += coeff * comb(w + h, i) * streamed(nu, source, target)
        return value

    def b_entry(mu, source, target):
        z = prod(j ** d * factorial(d) for j, d in Counter(mu).items())
        return (factorial(h) // z) * streamed(mu, source, target)

    checks = 0
    for x, y, u, v in product(partitions(h), repeat=4):
        total = 0
        for s in range(-2 * h, 2 * h + 1):
            row = col = 0
            for i in range(2 * h + 1):
                if s + i >= 0:
                    for mid in partitions(s + i):
                        row += (-1) ** i * a_entry(x, i, y, mid) * b_entry(v, mid, u)
                if 2 * h - s - i >= 0:
                    for mid in partitions(2 * h - s - i):
                        col += (-1) ** i * b_entry(v, y, mid) * a_entry(x, i, mid, u)
            assert row == col
            total += row
            checks += 1
        assert total == factorial(h) * int(x == v and y == u)
    return checks


if __name__ == "__main__":
    states = [p for weight in range(6) for p in partitions(weight)]
    checks = 0
    for nu, source, target in product(states, repeat=3):
        assert streamed(nu, source, target) == recurrence(nu, source, target)
        checks += 1
    print(f"Streamed matrix elements: {checks} matched recurrence (O2), weights 0 through 5")
    print(f"Appendix B: {check_crossing(2)} row/column pieces matched; all 16 crossings recovered")
