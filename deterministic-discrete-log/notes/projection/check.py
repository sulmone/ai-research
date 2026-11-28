"""Exact controls for the row certificate, digit recursion, and sparse lookup."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd, prod


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def check_matrices(modulus, prime):
    residues = list(product(range(modulus), repeat=2))
    weights = list(product(range(prime), repeat=2))
    torsion = [x for x in residues if all(prime * a % modulus == 0 for a in x)]
    hidden = certificates = 0
    for first, second in product(residues, repeat=2):
        kernel = [
            x
            for x in residues
            if dot(first, x) % modulus == dot(second, x) % modulus == 0
        ]
        killed = [x for x in torsion if x in kernel]
        assert set(killed) == {
            tuple((modulus // prime) * t for t in x)
            for x in weights
            if dot(first, x) % prime == dot(second, x) % prime == 0
        }
        # Target is the second coordinate. Swapping matrix columns covers the first.
        invisible = all(x[1] == 0 for x in killed)
        cert = next(
            (
                u
                for u in weights
                if all(
                    (int(j == 1) - u[0] * first[j] - u[1] * second[j]) % prime == 0
                    for j in range(2)
                )
            ),
            None,
        )
        assert invisible == (cert is not None)
        if cert is None:
            continue
        hidden += any(x[1] for x in kernel)
        v = [
            (int(j == 1) - cert[0] * first[j] - cert[1] * second[j]) // prime
            for j in range(2)
        ]
        for x in residues:
            rhs = (dot(first, x) % modulus, dot(second, x) % modulus)
            assert (x[1] - dot(cert, rhs) - prime * dot(v, x)) % modulus == 0
            certificates += 1
    return modulus**4, hidden, certificates


def check_digit_routes(p, base, prime, depth):
    modulus = p - 1
    order = prime**depth
    assert modulus % order == 0 and pow(base, modulus // prime, p) != 1
    recovered = 0
    for exponent in range(modulus):
        target = pow(base, exponent, p)
        # Classical branch. Compare field elements to identify each digit.
        partial = 0
        for level in range(depth):
            reduced = target * pow(base, -partial, p) % p
            test = pow(reduced, modulus // prime ** (level + 1), p)
            digit = next(
                d for d in range(prime) if pow(base, d * (modulus // prime), p) == test
            )
            partial += prime**level * digit
        assert partial == exponent % order

        # Fixture generator supplies true rows and public elements, separately from the solver.
        # The affine row is -prime*x_aux + x_target = rhs modulo M.
        fixtures = []
        quotient = exponent
        for level in range(depth):
            digit = quotient % prime
            quotient = (quotient - digit) // prime + 1
            auxiliary = pow(base, quotient, p)
            fixtures.append((auxiliary, (digit - prime) % modulus))
        current = target
        factors = []
        for auxiliary, rhs in fixtures:
            assert current == pow(base, rhs, p) * pow(auxiliary, prime, p) % p
            factors.append(rhs)
            current = auxiliary
        lifted = 0
        for remaining, rhs in enumerate(reversed(factors), start=1):
            lifted = (rhs + prime * lifted) % prime**remaining
        assert lifted == exponent % order
        recovered += 1
    return recovered


def jet(power, degree):
    return [
        comb(power, j) if power >= 0 else (-1) ** j * comb(j - power - 1, j)
        for j in range(degree + 1)
    ]


def check_lookup():
    # One block suffices to test the four signs, padding and overlapping pins.
    # Native addresses 0,1,3 represent field elements 1,2,4. Address 2 is invalid.
    field = {0: 1, 1: 2, 3: 4}
    labels = {0: 1, 1: 2, 3: 2}
    prime, width = 3, 2
    degree = 4 * width + 2

    def filt(d):
        return prod((d - j * prime) ** 2 for j in range(-width, width + 1))

    coeffs = [
        sum((-1) ** (j - t) * comb(j, t) * filt(t) for t in range(j + 1))
        for j in range(degree + 1)
    ]
    precision = 2 + 8 + degree * (2 * width * 6 + 1).bit_length()
    ring = 1 << precision

    signs = (-1, -1, 1, 1)
    tables = []
    for sign in signs:
        base = jet(sign, degree)
        corrections = [
            (a, [v - d for v, d in zip(jet(sign * labels[a], degree), base)])
            for a in labels
            if labels[a] != 1
        ]
        tables.append([(None, base), *corrections])

    weights = []
    for term in product(*tables):
        values = [1] + [0] * degree
        for _, poly in term:
            values = [
                sum(values[k] * poly[j - k] for k in range(j + 1)) % ring
                for j in range(degree + 1)
            ]
        weights.append(([a for a, _ in term], dot(values, coeffs) % ring))

    direct, expanded = Counter(), Counter()
    positive = pairs = 0
    for word in product(range(4), repeat=4):
        # Check padding separately on every assignment, even off the public shift.
        ok = all(a in field for a in word)
        computed = (
            sum(
                value
                for pins, value in weights
                if ok and all(pin is None or pin == a for pin, a in zip(pins, word))
            )
            % ring
        )
        expected = filt(sum(s * labels[a] for s, a in zip(signs, word))) if ok else 0
        assert computed == expected
        if (
            not ok
            or (field[word[2]] * field[word[3]] - 2 * field[word[0]] * field[word[1]])
            % 7
        ):
            continue
        pairs += 1
        positive += expected > 0
        bits = "".join(f"{a:02b}" for a in word)
        for k in range(len(bits) + 1):
            direct[bits[:k]] += expected
            expanded[bits[:k]] = (expanded[bits[:k]] + computed) % ring
    assert 0 < direct[""] < ring and direct == expanded
    assert 0 < positive < pairs
    prefix = ""
    for _ in range(8):
        prefix += "0" if expanded[prefix + "0"] > 0 else "1"
        assert expanded[prefix] > 0
    witness = [int(prefix[i : i + 2], 2) for i in range(0, 8, 2)]
    assert sum(s * labels[a] for s, a in zip(signs, witness)) % prime
    return len(weights), 4**4, pairs, positive, direct[""]


def check_reconstruction(p, base, powers):
    modulus = p - 1
    assert prod(powers) == modulus
    table = {pow(base, j, p): j for j in range(modulus)}
    assert len(table) == modulus
    for log in table.values():
        terms = []
        for q in powers:
            other = modulus // q
            terms.append((log % q) * other * pow(other, -1, q))
        assert sum(terms) % modulus == log
    count = 0
    for g, u in table.items():
        orbit = {}
        value = 1
        while value not in orbit:
            orbit[value] = len(orbit)
            value = value * g % p
        for target, v in table.items():
            d = gcd(u, modulus)
            n = modulus // d
            if v % d:
                result = None
            else:
                result = 0 if n == 1 else ((v // d) * pow(u // d, -1, n)) % n
            assert result == orbit.get(target)
            count += 1
    return count


def check_admissible_cut():
    # Two indexed copies of [1,8192], with U(a)=(1,1,1,a), as in the coset handoff.
    p, generator, target, auxiliary = 12289, 11, 44, 2
    modulus = p - 1
    block = range(1, 8193)
    logs = {pow(generator, j, p): j for j in range(modulus)}
    assert len(logs) == modulus
    assert generator * auxiliary**2 % p == target
    # The two copies coincide by the second-block consistency rows.
    # Their common table has 3*y_1=0 and y_11=1.
    identities = [v for v in range(modulus) if 3 * v % modulus == 0]
    order_two_ids = [v for v in identities if 2 * v % modulus == 0]
    # New shift row: y_44 + y_1 - 2*y_2 = 1, after cancelling common slots.
    image = {(1 - v + 2 * a) % modulus for v in identities for a in range(modulus)}
    torsion_image = {
        (2 * a - v) % modulus for v in order_two_ids for a in (0, modulus // 2)
    }
    assert image == set(range(1, modulus, 2)) and torsion_image == {0}
    pre_cut = {a: modulus // 2 if a == target else 0 for a in block}
    assert pre_cut[1] == pre_cut[generator] == 0
    assert (
        pre_cut[target] + pre_cut[1] - 2 * pre_cut[auxiliary]
    ) % modulus == modulus // 2
    # Check the unreduced, indexed equations on representatives of each family.
    for identity, aux, direction in [
        (0, 0, False),
        (4096, 19, False),
        (8192, 27, False),
        (0, 1, True),
    ]:
        first = {a: 0 for a in block}
        rhs = int(not direction)
        first.update(
            {
                1: identity,
                generator: rhs,
                auxiliary: aux,
                target: (rhs - identity + 2 * aux) % modulus,
            }
        )
        second = dict(first)
        for a in block:
            representation = (2 * first[1] + second[1] + second[a]) % modulus
            assert first[a] == second[a] == representation
        assert (
            sum([first[1], first[1], second[1], second[target]])
            - sum([first[1], first[1], second[auxiliary], second[auxiliary]])
        ) % modulus == rhs
    # Add 3*y_1=0 to the new row: the public root is 2 * 1**(-2).
    assert (logs[target] - 1 - 2 * (logs[auxiliary] - 2 * logs[1])) % modulus == 0
    return len(image), len(torsion_image), auxiliary, logs[target]


if __name__ == "__main__":
    for modulus, prime in [(4, 2), (6, 2), (6, 3), (8, 2), (9, 3)]:
        matrices, hidden, lifts = check_matrices(modulus, prime)
        print(
            f"M={modulus} r={prime}: matrices={matrices} invisible_with_nonzero_full_image={hidden} lift_identities={lifts}"
        )
    for args in [(17, 3, 2, 4), (19, 2, 3, 2), (109, 6, 3, 3), (101, 2, 5, 2)]:
        print(
            f"p, P, r, e={args}: both digit routes agree for {check_digit_routes(*args)} exponents"
        )
    for args in [(19, 2, (2, 9)), (109, 6, (4, 27))]:
        print(
            f"CRT and membership for p={args[0]}: {check_reconstruction(*args)} ordered inputs"
        )
    m_power = Fraction(1, 4)
    assert m_power * (1 + Fraction(3, 10)) - Fraction(1, 2) == -Fraction(7, 40)
    assert 1 + m_power * Fraction(6, 5) == Fraction(13, 10)
    print(
        "admissible shift: full affine size, torsion image size, root, target log:",
        check_admissible_cut(),
    )
    print(
        "lookup terms, words, shifted pairs, positive pairs, weighted total:",
        check_lookup(),
    )
