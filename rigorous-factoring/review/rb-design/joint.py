"""Algebraic optima of the explicit single-box models in RESULT.md."""

from decimal import Decimal as D
from fractions import Fraction as Q

from ledger import (
    b0,
    back,
    dec,
    g,
    grid,
    k0,
    private,
    public,
    ratio,
    show,
    slope,
)

m = Q(225, 178)  # minimum b/k from the affine internal recurrence
H = Q(15, 4)
A = Q(43, 30)
a = slope


def witness(k, b, v, y, u, w0, wm, old=False):
    bmin = b / k - m
    height = H - (1 + 2 * v) / k**3
    power = (33 - 15 * (1 + 2 * v + Q(4, 3) * b * k * k)) / (32 * k**3)
    alpha_int = A * k
    rbase = 1 / (3 * k * b)
    assert min(bmin, height, -power) > 0
    assert 2 * v > 3 * y and v < 1 / 2 and a * y < v and y < 2 * v
    assert 33 * y - 15 * (1 + v - u) < -8 and 33 * y - 15 * (1 + a * y) < -8
    assert (a + Q(247, 300)) * b / k > 1 and 2 * a > 1
    bottom_mean = 5 * b / 3 - alpha_int - rbase - k / 50
    assert bottom_mean > 0
    assert 5 * b / 3 > rbase  # root-average margin
    # For fixed k the internal reference and floors remain uniform to the clamp.
    if old:
        assert v / y <= Q(43, 10)
        assert alpha_int + rbase * (1 + a * y) < Q(25, 12) * k
        assert alpha_int < Q(36, 25) * k and 5 * b / 3 > (Q(25, 12) + Q(1, 50)) * k
    c, _ = grid(w0, wm, 512, Q(65535, 65536), lambda z: (v, u, y), k, b, 3 * k / 2)
    top_r, top_a = public(v, u, y, k, b, True)
    int_r, int_a = public(a * y, y, ratio * y, k, b, a=alpha_int)
    scores = [dec(c), dec(top_r), top_a, dec(int_r), int_a, *back(k, b)]
    assert max(scores) == dec(int_r)
    print("witness", *[show(x) for x in [k, b, v, y, u]])
    print(
        "private, top raw, top tests, first raw, first tests",
        *[show(x) for x in scores[:5]],
    )
    print(
        "clamp, height, G.38 and bottom mean slacks",
        *[show(x) for x in [bmin, height, -power, bottom_mean]],
    )
    return int_r


def boundary(p, old=False):
    v = (Q(6, 5) - Q(4, 3) * p) / 2
    k = dec(p / m) ** (D(1) / 3)
    if old:
        y = dec(v / Q(43, 10))
    else:
        # Positive root of a y^2/p + 3 A y = v.
        y = 2 * dec(v) / (3 * dec(A) + (9 * dec(A) ** 2 + 4 * dec(a * v / p)).sqrt())
    b = dec(m) * k
    r = k / (3 * dec(p))
    objective = b + k * dec(A) + r * (1 + dec(a) * y)
    test = b + k * dec(v) / (3 * y) + 2 * (2 * y / (3 * k)).sqrt()
    u = 2 * dec(v)
    priv = (
        b
        + k / (3 * u)
        + (
            2 * 2 * (2 * u / (3 * k)).sqrt()
            + dec(v) / u * 2 * (2 * dec(v) / (3 * k)).sqrt()
        )
        / 3
    )
    assert max(priv, test) < objective
    assert dec(5 * m / 3 - A - Q(1, 50)) > 1 / (3 * dec(p))
    print(
        "boundary k,b,v,y, private at 2v, top tests, optimum",
        *[show(x) for x in [k, b, v, y, priv, test, objective]],
    )
    return objective


def direction():
    # Monotone crossing, sign determined by squaring a positive rational.
    v = Q(5, 18)

    def gap(y):
        raw = b0 + k0 * A + (1 + a * y) / (3 * k0 * b0)
        rem = raw - b0 - k0 * v / (3 * y)
        return rem > 0 and rem**2 > 8 * y / (3 * k0)

    left, right = Q(".06"), Q(".07")
    assert not gap(left) and gap(right)
    for _ in range(220):
        y = (left + right) / 2
        if gap(y):
            right = y
        else:
            left = y
    raw = lambda y: b0 + k0 * A + (1 + a * y) / (3 * k0 * b0)
    assert raw(right) - raw(left) < Q(1, 10**60)
    assert b0 + k0 * v / (3 * left) + 1 / (3 * k0 * b0) < raw(left)
    assert private(v, 2 * v) < dec(raw(left))
    print(
        "nondecreasing b,k,U: y, optimum, legacy height-cap optimum",
        show(left),
        show(raw(left)),
        show(raw(v / Q(43, 10))),
    )


def combined(k, b, wmax, old):
    v, y, u = map(Q, [".259", ".061", ".516"])
    assert b / k > m and (1 + 2 * v) / k**3 < H
    assert 2 * v + Q(4, 3) * b * k * k > Q(6, 5)
    assert 5 * b / 3 > k * A + 1 / (3 * k * b) + k / 50
    assert 2 * v > 3 * y and 2 * Q(".18") > Q(".35")
    assert 33 * y - 15 * (1 + v - u) < -8
    public_rows = [
        public(v, u, y, k, b, True),
        public(Q(".18"), Q(".35"), y, k, b, True),
        public(Q(".501") * y, y, ratio * y, k, b),
        public(slope * ratio * y, ratio * y, ratio**2 * y, k, b, a=k * A),
    ]
    if old:
        assert v / y < Q("4.3") and k * A < Q(36, 25) * k
        assert all(raw - b < Q(25, 12) * k for raw, _ in public_rows)
        assert 5 * b / 3 > (Q(25, 12) + Q(1, 50)) * k
    print(
        "combined top, low top, level 1, level 2",
        [(show(r), show(t)) for r, t in public_rows],
    )
    for first, low in [(Q(".484"), v), (Q(".425"), Q(".18"))]:
        private_row, price = grid(
            first,
            wmax,
            512,
            Q(65535, 65536),
            lambda z, low=low: (low if z <= Q(".35") else v, u, y),
            k,
            b,
            3 * k / 2,
        )
        e = Q(".0001")
        fixed = [dec(private_row + e * (1 + price / 2))]
        for (raw, test), x in zip(public_rows, [y, y, ratio * y, ratio**2 * y]):
            fixed += [dec(raw + 2 * e), test + dec(2 * e) + g(x, k) * dec(e) / 2]
        rows = [
            dec(private_row),
            *back(k, b),
            *(dec(r) for r, _ in public_rows),
            *(t for _, t in public_rows),
        ]
        print(
            "combined private, max, fixed max",
            show(private_row),
            show(max(rows)),
            show(max(fixed)),
        )


def main():
    p = (Q(11, 5)) / (H / m + Q(4, 3))
    assert p > Q(".51") and p < 1
    value = boundary(p)
    assert D("2.491822214432") < value < D("2.491822214434")
    # In the old G.13 density certificate y >= v/4.3, and
    # 3 p (25/12 - A) >= 1+a*y. Equality gives the least product p.
    old_p = (1 + a * Q(3, 5) / Q("4.3")) / (
        3 * (Q(25, 12) - A) + a * Q(2, 3) / Q("4.3")
    )
    assert old_p > p and H * old_p / m > 1 + Q(6, 5) - Q(4, 3) * old_p
    old_value = boundary(old_p, True)
    assert D("2.50209") < old_value < D("2.50210")
    witness(*map(Q, [".7398", ".9353", ".259", ".05942", ".516", ".484", ".6815"]))
    witness(
        *map(Q, [".74755", ".94510", ".2482", ".05775", ".495", ".471", ".664"]),
        old=True,
    )
    direction()
    combined(Q(".7398"), Q(".9353"), Q(".6815"), False)
    combined(Q(".742"), Q(".939"), Q(".6805"), True)


if __name__ == "__main__":
    main()
