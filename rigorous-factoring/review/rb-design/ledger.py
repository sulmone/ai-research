"""Exact finite minimax, search costs, and feasibility margins. No external packages."""

from decimal import Decimal as D
from decimal import getcontext
from fractions import Fraction as Q
from itertools import pairwise

getcontext().prec = 76
k0, b0 = Q(3, 4), Q(19, 20)
slope, intercept, ratio = Q(51, 100), Q(247, 300), Q(51, 430)
L, U = Q(17, 60), Q(5, 9)
y1 = ratio * U
alpha = Q(43, 40)
slack = Q(1, 10000)


def dec(x):
    x = Q(x)
    return D(x.numerator) / D(x.denominator)


def show(x):
    return f"{(x if isinstance(x, D) else dec(x)):.12f}"


def g(z, k=k0):
    return 2 * dec(2 * z / (3 * k)).sqrt()


def private(l, u, k=k0, b=b0):
    return dec(b + k / (3 * u)) + (2 * g(u, k) + dec(l / u) * g(l, k)) / 3


def grid(start, stop, n, floor_frac, boxes, k=k0, b=b0, scale=Q(1, 2)):
    # z = scale*w^2. The chosen scales make g(w) rational exactly.
    gscale = 2 * dec(2 * scale / (3 * k)).sqrt()
    c = Q(gscale).limit_denominator(10**8)
    assert c * c == 8 * scale / (3 * k)
    w = [start + (stop - start) * j / (n - 1) for j in range(n)]
    z = [scale * x * x for x in w]
    test = [c * x for x in w]
    prev = 0
    for end in z:
        v, ceiling, y = boxes(end)
        assert prev < floor_frac * end < end < ceiling
        assert v < floor_frac * end and y < v and y < 2 * v
        assert 2 * v > end and end < 1
        assert 33 * y - 15 * (1 + v - end) < -8
        prev = end
    # Abel's identity gives a lower bound for any weights on these nodes.
    cap = (
        b
        + (k / 3 + sum((hi - lo) * price for hi, lo, price in zip(z, [0] + z, test)))
        / z[-1]
    )
    tails = [(cap - b - price) * 3 / k for price in test] + [0]
    a = [x - y for x, y in pairwise(tails)]
    assert min(a) > 0 and sum(x * y for x, y in zip(a, z)) == 1
    tail = 0
    for weight, price in reversed(list(zip(a, test))):
        tail += weight
        assert b + tail * k / 3 + price == cap
    return cap, test[-1]


def public(v, y, next_y, k=k0, b=b0, top=False, a=None):
    # The top quota uniformly charges a cofactor at most M.
    a = k * v / (3 * next_y) if a is None else a
    r = (1 if top else 1 + v) / (3 * k * b)
    if not top:
        assert y < 2 * v and 33 * y - 15 * (1 + v) < -8
    return b + a + r, dec(b + a) + g(next_y, k)


def topcheck(v, ceiling, y, width):
    H = (1 + 2 * width) / k0**3
    assert width >= v > y and 2 * width > 3 * y
    assert H < Q(15, 4) and v < Q(1, 2)
    assert ceiling < 2 * v and y < 2 * v and ceiling < 1
    err = (33 * y - 15 * (1 + v - ceiling)) / 32
    assert err < -Q(1, 4)
    print(
        "top",
        show(v),
        "cofactor minimum",
        show(1 + v - ceiling),
        "single / aggregate geometry",
        show(2 * v - ceiling),
        show(2 * v - y),
        "G.17",
        show(err),
    )


def back(k, b):
    return [
        dec(b),
        dec(8 * k / 3),
        dec(b + 2 * k),
        dec(5 * b / 2),
        dec(b) * (1 + D(3).ln() / D(2).ln()),
    ]


def main():
    raw, _ = public(L * ratio, y1, ratio * y1, a=alpha)
    alg = dec(b0 + alpha) + g(y1)
    assert raw - b0 - alpha == Q(5926, 12255)
    spec = lambda z: (L, U, y1)
    priv, last = grid(Q(".753"), Q("1.054"), 128, Q(4095, 4096), spec)
    assert dec(priv) < dec(raw) < alg
    assert priv == Q(16855569684563, 6719236561500)
    assert [show(x) for x in (priv, raw, alg)] == [
        "2.508554287423",
        "2.508557731538",
        "2.509025611327",
    ]
    print("baseline private, raw, recognizer", *(show(x) for x in [priv, raw, alg]))
    print(
        "full slacks",
        show(priv + slack + slack * last / 2),
        show(raw + 2 * slack),
        show(alg + dec(2 * slack) + dec(slack) * g(y1) / 2),
    )
    print(
        "setup, probes, evaluations, dependence, products/root",
        *(show(x) for x in back(k0, b0)),
    )
    vh, vl = Q(".279"), Q(".18")
    ceiling = Q(".558")  # Always use an interior endpoint.
    for v, upper in [
        (L, U),
        (vh, U),
        (vl, Q(".35")),
        (vh, Q(".5579")),
        (L, Q(".5666")),
    ]:
        topcheck(v, upper, y1, L)
    new_v1 = Q(".501") * y1
    public_rows = [
        public(vh, U, y1, top=True),
        public(vl, U, y1, top=True),
        public(new_v1, y1, ratio * y1),
        public(L * ratio**2, ratio * y1, ratio**2 * y1, a=alpha),
    ]
    print("high top, low top, first internal, level 2 (raw, recognition)")
    for r, a in public_rows:
        print(show(r), show(a))
    print(
        "first internal geometry",
        show(2 * new_v1 - y1),
        "G.12",
        show((33 * y1 - 15 * (1 + new_v1)) / 32),
    )
    for name, start, split, end, upper in [
        ("A", ".7471", False, "1.05408", U),
        ("B", ".6325", True, "1.05408", U),
        ("A+C", ".7471", False, "1.0563", ceiling),
        ("A+B+C", ".6325", True, "1.0563", ceiling),
    ]:
        cap, price = grid(
            Q(start),
            Q(end),
            512,
            Q(65535, 65536),
            lambda z, split=split, upper=upper: (
                vl if split and z <= Q(".35") else vh,
                upper,
                y1,
            ),
        )
        rows = [
            dec(cap),
            *(dec(r) for r, _ in public_rows),
            *(a for _, a in public_rows),
        ]
        full = max(
            dec(cap + slack * (1 + price / 2)),
            dec(public_rows[-1][0] + 2 * slack),
            public_rows[0][1] + dec(2 * slack) + dec(slack) * g(y1) / 2,
        )
        print(
            name,
            "private",
            show(cap),
            "maximum",
            show(max(rows)),
            "full slacks",
            show(full),
        )
    cap, _ = grid(
        Q(".753"), Q("1.0644"), 512, Q(65535, 65536), lambda z: (L, 2 * L, y1)
    )
    assert dec(cap) < dec(raw)
    print("C finite private, global max", show(cap), show(alg))
    print(
        "continuous private baseline, A, A+C, B, B+C, C",
        *(
            show(private(l, u))
            for l, u in [
                (L, U),
                (vh, U),
                (vh, ceiling),
                (vl, U),
                (vl, ceiling),
                (L, 2 * L),
            ]
        ),
    )
    zstar = (dec(L) ** D("1.5") + D(9) / (16 * D(2).sqrt())) ** (D(2) / 3)
    cstar = dec(b0) + 4 * (2 * zstar).sqrt() / 3
    print(
        "unconstrained endpoint, private, variance gap, G.17",
        show(zstar),
        show(cstar),
        show(dec(2 * L) - zstar),
        show((dec(33 * y1) - 15 * (1 + dec(L) - zstar)) / 32),
    )
    print(
        "F threshold in price multiplier, maximum gain",
        show(2 - dec(raw - b0 - alpha) / (g(y1) / 2)),
        show(alg - dec(raw)),
    )
    print("original bottom fixed-point, height, mean, G.38 slack")
    assert b0 / k0 > Q(1125, 890)
    assert (1 + 2 * L) / k0**3 < Q(15, 4)
    assert 5 * b0 / 3 - (Q(25, 12) + Q(1, 50)) * k0 > 0
    assert (Q(33, 32) * Q(12, 5) - Q(15, 32) * (Q(37, 10) + Q(4, 3) * b0 / k0)) == -Q(
        49, 960
    )
    # Same feasibility with slightly smaller B, including the *original* dyadic floors.
    b = Q(".949")
    assert (
        b / k0 > Q(1125, 890)
        and alpha + (1 + L * ratio) / (3 * k0 * b) < Q(25, 12) * k0
    )
    assert 5 * b / 3 - (Q(25, 12) + Q(1, 50)) * k0 > 0
    assert Q(33, 32) * Q(12, 5) - Q(15, 32) * (Q(37, 10) + Q(4, 3) * b / k0) < -Q(1, 25)
    for base in [b0, b]:
        original = dec(base + Q(9, 20) + k0 * Q(36, 25)) + g(y1) * D("1.005")
        print("original H.9 leading maximum at b =", show(base), show(original))
    print(
        "at b=.97, raw and product cost",
        show(public(L * ratio, y1, y1 * ratio, b=Q(".97"), a=alpha)[0]),
        show(back(k0, Q(".97"))[-1]),
    )


if __name__ == "__main__":
    main()
