"""Two explicit pure-parity counterexamples. Standard library only."""

# Start with [256,L/2) in the index j. Physical occupied sites are 2*j+1.
CASES = {
    4096: ((4, 119, 127, 236), (578, 582, 785, 1101)),
    8192: ((125, 136, 149, 176), (1302, 1307, 3279, 3658)),
}


def valuation(residue):
    if residue == 0:
        raise ArithmeticError("zero residue: increase the modulus")
    return (residue & -residue).bit_length() - 1


def check(L):
    a = L.bit_length() - 1
    m = L // 2
    add, remove = CASES[L]
    J = sorted((set(range(256, m)) | set(add)) - set(remove))
    assert len(J) == m - 256 and J[-1] == m - 1
    modulus = 1 << 64
    inv = [pow(2 * i + 1, -1, modulus) for i in range(L)]
    powers = [inv, [v * v % modulus for v in inv], [pow(v, 3, modulus) for v in inv]]
    target = L * (a + 1)
    print(f"L={L} |J|={len(J)} M={target}")
    # Certificate for all odd shifts from nine consecutive values and the
    # ninth forward difference. Use signed denominators and extended Euclid.
    short = [
        sum(pow(1 + 2 * (i - j), -1, 1 << 16) for j in J) % (1 << 16) for i in range(9)
    ]
    print("nine residues mod 65536:", short)
    assert short == [0] * 9
    vals = []
    for sign in (1, -1):
        B = 2 if sign == 1 else 0
        ell = 1 if sign == 1 else 0
        row_min = 64
        for x in J:
            offsets = [m - 1 + sign * (x - y) for y in J]
            v1 = valuation(sum(inv[i] for i in offsets) % modulus)
            row_min = min(row_min, v1)
            linear = a + 1 + v1
            B += linear
            bound = linear
            for k in (2, 3):
                if k * (a + 1) >= bound:
                    break
                residue = sum(powers[k - 1][i] for i in offsets) % modulus
                if residue:
                    bound = min(bound, k * (a + 1) + valuation(residue))
                else:
                    assert k * (a + 1) + 64 >= bound
            assert 4 * (a + 1) >= bound
            ell += bound
        vals.append((B, ell))
        print(f"endpoint={sign * (L - 1)} min_v1={row_min} B={B} ell={ell}")
        assert row_min >= 16 and ell > target and B > target + 1
    print("actual pair", sum(v[1] for v in vals), "proposed ceiling", 2 * target - 1)
    return vals


if __name__ == "__main__":
    for length in CASES:
        check(length)
