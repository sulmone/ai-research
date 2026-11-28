"""CHECK k (corollary criterion).  Run: uv run --no-project --with numpy python3 -I summand_criterion.py

Claim tested (note, Theorem 7.5 and Corollary 7.6): the unmodified Stage II congruences of ePrint 2026/3020
(label modulus r = ord(P), right-hand side 1) are feasible iff <P> is a direct summand of G.  So SOME change
to them is needed exactly when <P> is NOT a direct summand; the anchor (modulus M, right-hand side c = M/r)
is one change that always works, not the only one.  A prime shared by the cofactor h = M/r (called c in the
note) and r is NOT the criterion for splitting: gcd(h, r) = 1 implies "summand", but the converse fails
(C2 x C2 with P of order 2 has h = r = 2 and <P> splits).  This script tests the splitting criterion only.
Expected totals (asserted): 1,100 abstract and 9,805 curve cases with a shared prime and <P> a summand.

Part A (abstract): every group Z/n1 x Z/n2 with n1 | n2 (the shape of every E(F_p)), n1*n2 <= 72,
every P != 0.  <P> is a direct summand iff some homomorphism psi: G -> Z/r has psi(P) = 1 (a
retraction).  Homomorphisms are psi(x, y) = a x + b y mod r with n1 a = n2 b = 0 mod r.
Part B (curves): every nonsingular y^2 = x^3 + a x + b over F_p, 5 <= p <= 31, every P != O.
Write E = Z/n1 x Z/n2 with an explicit basis found by brute force, express P in it, apply Part A.
Hand-checkable: Z/2 x Z/2, P = (1,0): r = 2, h = 2, summand (psi(x,y) = x).  Z/4, P = 2: not a summand.
"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from curve import Curve, is_prime


def order_ab(P, n1, n2):
    x, y = P
    return math.lcm(n1 // math.gcd(n1, x) if x else 1, n2 // math.gcd(n2, y) if y else 1)


def is_summand(P, n1, n2):
    r = order_ab(P, n1, n2)
    for a in range(r):
        if (n1 * a) % r:
            continue
        for b in range(r):
            if (n2 * b) % r:
                continue
            if (a * P[0] + b * P[1]) % r == 1 % r:
                return True
    return False


def part_a(limit=72):
    stats = {"cases": 0, "gcd1": 0, "summand": 0, "gcd1_not_summand": 0, "summand_shared_prime": 0}
    examples = []
    for n2 in range(1, limit + 1):
        for n1 in range(1, n2 + 1):
            if n2 % n1 or n1 * n2 > limit:
                continue
            M = n1 * n2
            for x in range(n1):
                for y in range(n2):
                    if (x, y) == (0, 0):
                        continue
                    r = order_ab((x, y), n1, n2)
                    h = M // r
                    g1 = math.gcd(h, r) == 1
                    s = is_summand((x, y), n1, n2)
                    stats["cases"] += 1
                    stats["gcd1"] += g1
                    stats["summand"] += s
                    if g1 and not s:
                        stats["gcd1_not_summand"] += 1
                    if s and not g1:
                        stats["summand_shared_prime"] += 1
                        if len(examples) < 5:
                            examples.append(f"Z/{n1} x Z/{n2}, P=({x},{y}), r={r}, h={h}")
    return stats, examples


def basis(c):
    """Return (n1, n2, coords) with E = Z/n1 x Z/n2 and coords[i] = (x, y) of point index i."""
    M = c.M
    orders = [c.order(i) for i in range(M)]
    n2 = max(orders)
    n1 = M // n2
    g2 = orders.index(n2)
    cyc2 = []
    v = 0
    for _ in range(n2):
        cyc2.append(v)
        v = int(c.ADD[v, g2])
    in2 = set(cyc2)
    for g1 in range(M):
        if orders[g1] != n1:
            continue
        coords = {}
        u = 0
        ok = True
        for x in range(n1):
            if x > 0 and u in in2:
                ok = False
                break
            for y in range(n2):
                coords[int(c.ADD[u, cyc2[y]])] = (x, y)
            u = int(c.ADD[u, g1])
        if ok and len(coords) == M:
            return n1, n2, coords
    raise AssertionError("no basis found")


def part_b(pmax=31):
    stats = {"curves": 0, "points": 0, "summand_shared_prime": 0, "gcd1_not_summand": 0,
             "not_summand": 0}
    first = None
    for p in range(5, pmax + 1):
        if not is_prime(p):
            continue
        for a in range(p):
            for b in range(p):
                if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                    continue
                c = Curve(p, a, b)
                n1, n2, coords = basis(c)
                stats["curves"] += 1
                for i in range(1, c.M):
                    P = coords[i]
                    r = c.order(i)
                    assert r == order_ab(P, n1, n2)
                    h = c.M // r
                    s = is_summand(P, n1, n2)
                    g1 = math.gcd(h, r) == 1
                    stats["points"] += 1
                    stats["not_summand"] += (not s)
                    if g1 and not s:
                        stats["gcd1_not_summand"] += 1
                    if s and not g1:
                        stats["summand_shared_prime"] += 1
                        if first is None or c.M < first[0]:
                            first = (c.M, f"y^2 = x^3 + {a}x + {b} over F_{p}: E = Z/{n1} x Z/{n2}, "
                                          f"P = {c.points[i]}, r = {r}, h = {h}")
    return stats, first


if __name__ == "__main__":
    sa, ex = part_a()
    print("Part A (abstract groups Z/n1 x Z/n2, n1 | n2, n1*n2 <= 72):", sa)
    print("  first examples with a shared prime but <P> a direct summand:")
    for e in ex:
        print("   ", e)
    assert is_summand((1, 0), 2, 2)
    assert not is_summand((0, 2), 1, 4)
    sb, first = part_b()
    print("Part B (all curves over F_p, 5 <= p <= 31):", sb)
    print("  smallest curve example (shared prime, summand):", first[1] if first else None)
    ok = (sa["gcd1_not_summand"] == 0 and sb["gcd1_not_summand"] == 0
          and sa["summand_shared_prime"] == 1100 and sb["summand_shared_prime"] == 9805
          and sa["cases"] == 3984 and sb["curves"] == 3190 and sb["points"] == 78770)
    print("PASS" if ok else "FAIL",
          "- gcd(h,r)=1 always gives a summand; a shared prime does not rule one out")
    print("CHECK k:", "PASS" if ok else "FAIL", "abstract shared-prime summands =", sa["summand_shared_prime"],
          "; curve shared-prime summands =", sb["summand_shared_prime"])
    sys.exit(0 if ok else 1)
