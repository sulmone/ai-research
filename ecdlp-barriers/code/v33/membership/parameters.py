from math import prod


def v2(x):
    assert x
    return (abs(x) & -abs(x)).bit_length() - 1


def parameters(L):
    a = L.bit_length() - 1
    assert L == 1 << a
    m = {t: L if t else 1 for t in range(-L, L)}
    D = L * (2 * L - 1)
    assert sum(m.values()) == D + 1
    slopes = [L // u for u in range(1, a + 1)]
    degrees = [
        sum(c * max(0, u - v2(q)) for q in m if q) for u, c in enumerate(slopes, 1)
    ]
    assert max(degrees) <= D
    exponent = max(
        sum(ms * v2(t - s) for s, ms in m.items() if s != t) + (a + 1) * (mt - 1)
        for t, mt in m.items()
    )
    Cp = prod(-q for q in m if q)
    K = min(
        sum(min(a + 1, v2(t - i)) if t != i else a + 1 for i in range(D)) for t in m
    )
    return {
        "L": L,
        "D": D,
        "slopes": slopes,
        "degrees": degrees,
        "jet_exponent": exponent,
        "control_content": K,
        "column_denominator_v2": L * v2(Cp),
    }


if __name__ == "__main__":
    for L in (8, 16, 32):
        print(parameters(L))
