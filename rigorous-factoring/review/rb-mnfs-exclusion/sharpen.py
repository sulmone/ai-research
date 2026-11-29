"""Exact bounds for the real-valued rows in floor_mnfs.py. See RESULT.md."""
from fractions import Fraction as F


def private_price(u):
    # u = sqrt(2) T
    return 4 / (9 * u**2) + 2 * u / 3


def tier_requires_larger_D(C, d):
    """At budget C, exclude all D <= d by maximizing over all a and r."""
    j_min, D_max, C_max = F("1.10"), F(".847"), F("1.947")
    assert j_min**3 < F(4, 3) and C < C_max and C_max - j_min == D_max
    assert 4 * D_max**3 < 6  # strictly negative endpoint in the convexity test

    cut, slope = F(".66"), F("1.74")
    assert slope**2 * cut < 2 and F("1.48")**2 < 2 * j_min
    assert 3 * C_max - slope > 6 * cut
    assert cut * (3 * (C_max - cut) - slope) < F("1.48")
    assert cut * j_min > D_max**2  # for larger a, minimizing r gives r = D

    # Unique positive stationary point of a^2(C-a)^2/(d+a) on (0,C).
    def derivative_sign(a):
        return 2 * d * C + (C - 4 * d) * a - 3 * a**2

    assert 0 < d < D_max < C
    lo, hi = F(0), C
    for _ in range(80):
        mid = (lo + hi) / 2
        if derivative_sign(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert derivative_sign(lo) >= 0 >= derivative_sign(hi)
    assert hi < C / 2
    assert 9 * d * (hi * (C - hi))**2 < 2 * C * (d + lo)


def exclude_old(C, d, v):
    """For D >= d the old box and private price are incompatible."""
    # Upper-bound the old box's u by v + (D-d).
    difference = 4 * d * (C - d) - v**2
    assert v > 0 and difference > 0 and 9 * difference**2 < 32 * C
    assert 4 * (C - 2 * d) < 2 * v
    derivative = F(2, 3) - 8 / (9 * v**3)
    assert -1 < derivative < 0 and private_price(v) > C - d


def witness(C, D, a, kappa, u, old):
    """Supply the cost rows at one point, using e = (r+j)/2."""
    r, delta, j = D, D - a, C - D
    e = (r + j) / 2
    assert 0 < a <= D and 0 < kappa < 6 * a and u > 0
    R = 1 / (3 * kappa * r)
    A = (1 / kappa + kappa * e) / (3 * a)
    X = R + max(A - delta, 0)
    assert 2 * e - r >= X and D + max(X, A) <= C
    assert max(2 * D, 35 * D / 17, D + private_price(u)) <= C
    if old:
        # b = D, one old field, infinite rational cutoff.
        margin = 6 * D * j - 3 * u**2 / 2
        assert margin > 0 and margin**2 >= 8 * C
    # Four auxiliary terminal guards reported separately by the builder.
    # Evaluate at the minimal-area point returned by tier().
    X_linear = (R + 1 / (3 * kappa * a) + kappa * r / (6 * a) - delta) / (
        1 - kappa / (6 * a)
    )
    X_tight = max(R, X_linear)
    e_tight = (r + X_tight) / 2
    A_tight = (1 / kappa + kappa * e_tight) / (3 * a)
    assert X_tight == R + max(A_tight - delta, 0) and X_tight <= X
    assert A_tight < 36 * kappa / 25 and X_tight < 25 * kappa / 12
    assert e_tight * kappa**2 > F(6, 5) and 1 / kappa**3 < F(15, 4)


def main():
    lower, upper = F("1.945374170869"), F("1.945374170870")
    d = F(".84473175457165")
    tier_requires_larger_D(lower, d)
    assert 0 < lower - d and (lower - d)**3 < F(4, 3)
    witness(upper, d, F(".83468134677456"), F("1.42966005638006"),
            F("1.10064241629821"), old=False)
    print("c5: excluded at 1.945374170869; feasible at 1.945374170870")

    lower, upper = F("1.946366259242"), F("1.946366259243")
    d = F(".84256740642644")
    tier_requires_larger_D(lower, d)
    exclude_old(lower, d, F("1.04375854055980"))
    witness(upper, d, F(".83488423680854"), F("1.43029424542251"),
            F("1.04375854055979"), old=True)
    print("c1 and c2: excluded at 1.946366259242; feasible at 1.946366259243")


if __name__ == "__main__":
    main()
