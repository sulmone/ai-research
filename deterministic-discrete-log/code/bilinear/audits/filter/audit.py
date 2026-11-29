"""Independent finite checks of borrow multiplicity and the historical kernel."""
from itertools import product


def check_comparators():
    cases = 0
    for width in range(1, 6):
        for word, limit in product(range(1 << width), repeat=2):
            extensions = 0
            for middle in product((0, 1), repeat=width - 1):
                wires = (0, *middle, 1)
                if all(
                    wires[k + 1] == (((word >> k) & 1) < ((limit >> k) & 1) + wires[k])
                    for k in range(width)
                ):
                    extensions += 1
            assert extensions == int(word < limit)
            cases += 1
    print("Strict comparators, including rejected assignments:", cases)


def check_historical_formula():
    cases = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        n = p - 1
        for a in range(1, p):
            powers = [pow(a, i, p) for i in range(1, n + 1)]
            if len(set(powers)) != n:
                continue
            for index, h in enumerate(powers, 1):
                polynomial = sum(
                    pow(h, j, p) * pow(1 - pow(a, j, p), -1, p) for j in range(1, n)
                )
                weighted = sum(
                    i * pow(h, j, p) * pow(a, -i * j, p)
                    for i in range(1, n + 1)
                    for j in range(n)
                )
                assert weighted * pow(n, -1, p) % p == polynomial % p == index
                cases += 1
    print("Positive-index logs matching both the kernel and the dense polynomial:", cases)


if __name__ == "__main__":
    check_comparators()
    check_historical_formula()
