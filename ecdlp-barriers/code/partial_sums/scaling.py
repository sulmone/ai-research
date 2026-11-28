"""Barrier 3 (partial sums): group-law scaling of the cut requirements at larger toy sizes (no network contraction).
For box (shared, Kaarelson-style) and hashed (independent per block, Bochum-style) factor
bases: log2 |Im S_{<=j}| per chain cut j (Theorem 2), log2 |Im S_{-i}| (Theorem 1, one i),
their sums, E2's synthetic min(j*k, b), b(m-1)/2, and the explicit-coordinate chain's wires
(m-1)*2*ceil(log2 p). Sums ignore Kaarelson's genericity conditions (effect is lower order).
Usage: python3 -I scaling.py SCRIPTDIR OUTJSON"""
import json, math, random, sys
sys.path.insert(0, sys.argv[1])
from nets import Curve, is_prime, legendre


def curve_fast(p, rnd):
    while True:
        a, b = rnd.randrange(p), rnd.randrange(1, p)
        if (4 * a ** 3 + 27 * b * b) % p == 0:
            continue
        r = p + 1 + sum(legendre(x * x * x + a * x + b, p) for x in range(p))
        if is_prime(r) and r != p:
            return a, b, r


def add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    if P == Q:
        l = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)


def sqrt_mod(n, p):
    n %= p
    if n == 0: return [0]
    if pow(n, (p - 1) // 2, p) != 1: return []
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        return [y, p - y]
    # Tonelli-Shanks
    q, s = p - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1: z += 1
    M, c, t, R = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1: tt = tt * tt % p; i += 1
        bb = pow(c, 1 << (M - i - 1), p)
        M, c, t, R = i, bb * bb % p, t * bb * bb % p, R * bb % p
    return [R, p - R]


def images(blocks, p, a):
    cur = set(blocks[0])
    out = [len(cur)]
    for B in blocks[1:]:
        cur = set(add(S, P, p, a) for S in cur for P in B)
        cur.discard(None)
        out.append(len(cur))
    return out


def main():
    rnd = random.Random(99)
    res = []
    for p in (65521, 1048573):
        a, b, r = curve_fast(p, rnd)
        L = math.ceil(math.log2(p))
        bb = math.log2(r)
        for m in (3, 4, 5, 6):
            if p == 65521 and m > 5: continue
            # box: points with x < Bx (both signs), shared by all blocks
            Bx = 1
            box = []
            while len(box) < round(r ** (1 / m)):
                for y in sqrt_mod(Bx ** 3 + a * Bx + b, p):
                    box.append((Bx, y))
                Bx += 1
            # hashed: independent random subsets of size T = 2 r^(1/m) (Bochum density)
            T = round(2 * r ** (1 / m))
            def rand_point():
                while True:
                    x = rnd.randrange(p)
                    ys = sqrt_mod(x ** 3 + a * x + b, p)
                    if ys:
                        return (x, rnd.choice(ys))
            hashed = [list(set(rand_point() for _ in range(T))) for _ in range(m)]
            for name, blocks in (("box (shared)", [box] * m), ("hashed (independent)", hashed)):
                im = images(blocks[:m - 1], p, a)          # |Im S_{<=j}|, j = 1..m-1
                k = [math.log2(len(B)) for B in blocks]
                rows = []
                for j in range(1, m):
                    rows.append(dict(j=j, log2_Im=round(math.log2(im[j - 1]), 2),
                                     e2_synth=round(min(sum(k[:j]), bb), 2)))
                th2 = sum(math.log2(x) for x in im)
                th1 = math.log2(im[m - 2])              # |Im S_{-i}| for i = m-1 (m-1 blocks)
                rec = dict(p=p, r=r, b=round(bb, 2), m=m, base=name, block_sizes=[len(B) for B in blocks],
                           cuts=rows, thm2_sum_bits=round(th2, 1), thm1_per_block_bits=round(th1, 2),
                           thm1_total_bits=round(m * th1 / 2, 1), b_m1_over2=round(bb * (m - 1) / 2, 1),
                           explicit_chain_wires=(m - 1) * 2 * L, free_bits=round(sum(k), 1))
                print(json.dumps(rec), flush=True)
                res.append(rec)
    json.dump(res, open(sys.argv[2], "w"), indent=1)

main()
