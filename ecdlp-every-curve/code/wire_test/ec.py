"""Plain elliptic-curve arithmetic over F_p and the brute-force reference count X_R.

Points: None is O; otherwise (x, y) with 0 <= x, y < p.  No tensor networks here: this is the
independent reference side of the test.
"""
import math


def is_prime(n):
    if n < 2:
        return False
    for k in range(2, int(n ** 0.5) + 1):
        if n % k == 0:
            return False
    return True


def nonsingular(p, a, b):
    return (4 * a ** 3 + 27 * b ** 2) % p != 0


def points(p, a, b):
    pts = [None]
    for x in range(p):
        r = (x ** 3 + a * x + b) % p
        for y in range(p):
            if (y * y) % p == r:
                pts.append((x, y))
    return pts


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def order(P, p, a):
    k, Q = 1, P
    while Q is not None:
        Q = add(Q, P, p, a)
        k += 1
    return k


def structure(p, a, b):
    """Return (n1, n2) with E(F_p) = Z/n1 x Z/n2, n1 | n2 (n2 = group exponent)."""
    pts = points(p, a, b)
    n = len(pts)
    ex = 1
    for P in pts[1:]:
        o = order(P, p, a)
        ex = ex * o // math.gcd(ex, o)
    return n // ex, ex


def enc(P):
    x, y = P
    return 2 * x + (y & 1)


def in_F(P, alpha, beta, s, tau):
    return P is not None and (alpha * enc(P) + beta) % s < tau


def X_R(p, a, b, R, seed, s, tau, pts=None):
    """Brute force: number of (A_1..A_m), A_i in F_i, with A_1+...+A_m = R.  seed = [(alpha_i, beta_i)]."""
    if pts is None:
        pts = points(p, a, b)
    m = len(seed)
    F = [[P for P in pts if in_F(P, al, be, s, tau)] for (al, be) in seed]
    # dynamic programme over partial sums (exact, no network involved)
    dist = {None: 1}
    for i in range(m):
        nd = {}
        for S, c in dist.items():
            for A in F[i]:
                T = add(S, A, p, a)
                nd[T] = nd.get(T, 0) + c
        dist = nd
    # dist starts at O, so after m steps it is the sum A_1+...+A_m
    return dist.get(R, 0)
