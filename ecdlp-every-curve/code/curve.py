"""Shared small-curve module for checks d, e, f.  Plain-python affine arithmetic,
identity = None.  Index form: point index 0 is O, indices 1..M-1 are the affine points
sorted by (x,y).  ADD is an MxM numpy table built from the affine formulas."""
import numpy as np


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def primes_between(lo, hi):
    return [n for n in range(lo, hi + 1) if is_prime(n)]


def next_prime(n):
    while not is_prime(n):
        n += 1
    return n


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def count_points(p, a, b):
    """|E(F_p)| = p + 1 + sum_x chi(x^3+ax+b), by Euler criterion table."""
    chi = [0] * p
    for y in range(1, p):
        chi[y * y % p] = 1
    tot = 1  # O
    for x in range(p):
        r = (x ** 3 + a * x + b) % p
        tot += 1 if r == 0 else (2 if chi[r] else 0)
    return tot


class Curve:
    def __init__(self, p, a, b):
        assert p > 3 and (4 * a ** 3 + 27 * b ** 2) % p != 0
        self.p, self.a, self.b = p, a, b
        sq = {}
        for y in range(p):
            sq.setdefault(y * y % p, []).append(y)
        pts = []
        for x in range(p):
            for y in sq.get((x ** 3 + a * x + b) % p, []):
                pts.append((x, y))
        self.points = [None] + sorted(pts)
        self.M = len(self.points)
        self.idx = {pt: i for i, pt in enumerate(self.points)}
        M = self.M
        self.ADD = np.zeros((M, M), dtype=np.int32)
        for i in range(M):
            for j in range(M):
                self.ADD[i, j] = self.idx[self.add(self.points[i], self.points[j])]
        self.NEG = np.array([self.idx[self.neg(P)] for P in self.points], dtype=np.int32)
        assert all(self.ADD[i, self.NEG[i]] == 0 for i in range(M))

    # ---- affine arithmetic on tuples / None
    def neg(self, P):
        return None if P is None else (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P == Q:
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

    def on_curve(self, P):
        return P is None or (P[1] ** 2 - P[0] ** 3 - self.a * P[0] - self.b) % self.p == 0

    # ---- index arithmetic
    def mul(self, k, i):
        """k * point_index i, k any integer."""
        if k < 0:
            k, i = -k, int(self.NEG[i])
        r, base = 0, i
        while k:
            if k & 1:
                r = int(self.ADD[r, base])
            base = int(self.ADD[base, base])
            k >>= 1
        return r

    def order(self, i):
        k, r = 1, i
        while r != 0:
            r = int(self.ADD[r, i])
            k += 1
        return k

    def enc(self, i):
        x, y = self.points[i]
        return 2 * x + (y % 2)

    def structure(self):
        """('cyclic' or 'non-cyclic', #E[2], max point order)"""
        orders = [self.order(i) for i in range(self.M)]
        two = sum(1 for i in range(self.M) if self.mul(2, i) == 0)
        return ("cyclic" if max(orders) == self.M else "non-cyclic"), two, max(orders)

    def prime_order_generator(self, q, rng):
        """a point of exact prime order q (q | M, q prime, gcd(q, M/q) may be >1 only if q^2|M)."""
        h = self.M // q
        for _ in range(10000):
            T = int(rng.integers(1, self.M))
            P = self.mul(h, T)
            if P != 0 and self.mul(q, P) == 0:
                return P
        raise RuntimeError("no generator")


def verify_card_pari(c):
    try:
        import cypari2
        pari = cypari2.Pari()
        return int(pari(f"ellcard(ellinit([{c.a},{c.b}],{c.p}))")) == c.M
    except Exception:
        return None


def find_cofactor_curves(pmax=103, hs=(1, 4, 8)):
    """All (p,a,b) with M = h*q, h in hs, q prime >= 5.  Returns dict (p,M)->list of (a,b)."""
    out = {}
    for p in primes_between(5, pmax):
        for a in range(p):
            for b in range(p):
                if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                    continue
                M = count_points(p, a, b)
                for h in hs:
                    if M % h == 0 and M // h >= 5 and is_prime(M // h):
                        out.setdefault((p, M), []).append((a, b))
    return out


def select_curves(per_h=5, mlo=40, mhi=130, pmax=103, seed_pairs=6):
    """Deterministic selection: per cofactor, up to per_h curves with mlo<=M<=mhi, distinct p,
    non-cyclic structure preferred first when it exists.  Returns (selected, all_classes)."""
    allc = find_cofactor_curves(pmax)
    rows = []
    for (p, M), abl in sorted(allc.items()):
        h = next(h for h in (1, 4, 8) if M % h == 0 and M // h >= 5 and is_prime(M // h))
        rows.append((h, p, M, M // h, len(abl), abl))
    sel = []
    for h in (1, 4, 8):
        cands = [r for r in rows if r[0] == h and mlo <= r[2] <= mhi]
        withstruct = []
        for (hh, p, M, q, nab, abl) in cands:
            for (a, b) in abl[:seed_pairs]:
                c = Curve(p, a, b)
                st = c.structure()
                withstruct.append((p, M, q, a, b, st[0], st[1], nab))
        noncyc = [w for w in withstruct if w[5] == "non-cyclic"]
        cyc = [w for w in withstruct if w[5] == "cyclic"]
        chosen, usedp = [], set()
        for pool in (noncyc, cyc):
            # spread over M: sort by M descending alternate to get variety
            for w in sorted(pool, key=lambda w: (-w[1], w[0])):
                if len(chosen) >= per_h or w[0] in usedp:
                    continue
                if pool is noncyc and len([c for c in chosen if c[5] == "non-cyclic"]) >= 2 and h > 1:
                    continue
                chosen.append(w)
                usedp.add(w[0])
        for w in chosen:
            sel.append((h,) + w)
    return sel, rows
