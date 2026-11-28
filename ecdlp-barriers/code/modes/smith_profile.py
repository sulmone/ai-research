r"""Barrier 1 (mode weights): exact 2-adic Smith (elementary-divisor) profiles of the cross-group blocks of the
Cauchy deformation W(T) of OpenAI Appendix D, (D.7), at T = t + alpha*zeta.

Run: python3 -I smith_profile.py [a] [u]      (default a=6, u=5: the grid S={-64..63} used by Astra)

What it computes, for every node t in S minus {0} with i = v2(t) < u, in a FULL packet (all L slots real)
whose two symbols differ in coordinate i:
  * the crossing pairs (x,y): bit i of x == bit i of y, as in D.4.5;
  * c = v2(t - y + x) on crossings (Astra's test: c = i occurs, e.g. x = y);
  * the elementary divisors (exact, over Z_(2), via complete minimal-valuation pivoting) of
      - the c=i sub-block of one tile   (rows x = y0 mod 2^{i+1}, columns y = y0 mod 2^{i+1}),
      - the full tile block             (all crossing rows, columns of one tile),
      - the merged source-group block   (all crossing rows, all columns of that group in the packet);
  * the closed form e_k = (a+1) - i + 2(k-1) + 2 v2((k-1)!) predicted for the c=i sub-block;
  * the min-over-rows valuation of the power-basis (paper) and Newton-basis (Vandebroek) mode
    coefficients, computed exactly from the series, for comparison.
All arithmetic is exact (fractions.Fraction).  zeta = 1 (any unit zeta gives the same valuations).
"""
import sys
from fractions import Fraction
from math import comb


def v2int(n):
    n = abs(n)
    if n == 0:
        return 10**9
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def v2(q):
    q = Fraction(q)
    if q == 0:
        return 10**9
    return v2int(q.numerator) - v2int(q.denominator)


def v2fact(n):
    s, k = 0, 2
    while k <= n:
        s += n // k
        k *= 2
    return s


def smith_valuations(M):
    """Elementary divisors (as 2-adic valuations, ascending) of a matrix over Q, viewed over Z_(2).
    Complete pivoting on the entry of least valuation; multipliers then lie in Z_(2)."""
    A = [[Fraction(x) for x in row] for row in M]
    n, m = len(A), len(A[0]) if A else 0
    out = []
    rows = list(range(n))
    cols = list(range(m))
    while rows and cols:
        best = None
        for r in rows:
            for c in cols:
                if A[r][c] != 0:
                    vv = v2(A[r][c])
                    if best is None or vv < best[0]:
                        best = (vv, r, c)
        if best is None:
            break
        vv, pr, pc = best
        out.append(vv)
        piv = A[pr][pc]
        rows.remove(pr)
        cols.remove(pc)
        for r in rows:
            if A[r][pc] != 0:
                f = A[r][pc] / piv
                Ar, Ap = A[r], A[pr]
                for c in cols:
                    if Ap[c] != 0:
                        Ar[c] -= f * Ap[c]
                Ar[pc] = Fraction(0)
    return out


def main():
    a = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    u = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    L = 2 ** a
    S = list(range(-L, L))
    alpha = 2 ** (a + 1)
    zeta = 1
    Cp0 = 1
    for q in S:
        if q != 0:
            Cp0 *= (0 - q)

    def W(T, x, y):
        # (D.7): C(T) / (C'(0) (T - (y - x))), computed exactly
        num = 1
        for q in S:
            if q != y - x:
                num *= (T - q)
        return Fraction(num, Cp0)

    print(f"a={a} L={L} u={u} alpha=2^{a+1} zeta={zeta}; full packet, symbols differ in coordinate i")
    print("k-th elementary divisor e_k; 'pred' = (a+1)-i+2(k-1)+2v2((k-1)!) for the c=i sub-block")
    allok = True
    for i in range(u):
        D = L // 2 ** i
        ts = [t for t in S if t != 0 and v2int(t) == i]
        for t in ts[:3] + ([ts[-1]] if len(ts) > 3 else []):
            T = t + alpha * zeta
            beta = 0  # rows/cols with bit i == 0 (the other group is symmetric)
            R = [x for x in range(L) if (x >> i) & 1 == beta]
            Ccols = [y for y in range(L) if (y >> i) & 1 == beta]
            cvals = {}
            for x in R:
                for y in Ccols:
                    cvals[v2int(t - y + x)] = cvals.get(v2int(t - y + x), 0) + 1
            y0 = 0  # a tile base with bit i == 0
            tile = [y for y in Ccols if y % 2 ** (i + 1) == y0]
            subrows = [x for x in R if x % 2 ** (i + 1) == y0]
            Msub = [[W(T, x, y) for y in tile] for x in subrows]
            Mtile = [[W(T, x, y) for y in tile] for x in R]
            esub = smith_valuations(Msub)
            etile = smith_valuations(Mtile)
            pred = [(a + 1) - i + 2 * (k - 1) + 2 * v2fact(k - 1) for k in range(1, len(tile) + 1)]
            ok = (esub == pred)
            allok &= ok
            # power basis (paper): coefficient of j^b in row x is C(T)/(C'(0)A) (2^{i+1}/A)^b, A=T-y0+x
            # Newton basis (Vandebroek): k-th forward difference in j of 1/(A-2^{i+1}j), times C(T)/C'(0)
            pow_w, newt_w = [], []
            for b in range(min(12, len(tile))):
                vp, vn = 10**9, 10**9
                for x in R:
                    A = T - y0 + x
                    base = W(T, x, y0) * (T - (y0 - x))  # = C(T)/C'(0)
                    vp = min(vp, v2(base / A * Fraction(2 ** (i + 1), A) ** b))
                    # forward difference Delta^b f(0), f(j) = base/(A - 2^{i+1} j)
                    d = sum((-1) ** (b - l) * comb(b, l) * Fraction(1, A - 2 ** (i + 1) * l) for l in range(b + 1))
                    vn = min(vn, v2(base * d))
                pow_w.append(vp)
                newt_w.append(vn)
            print(f"\ni={i} t={t} D={D}  tile cols={len(tile)}  crossing c-distribution {dict(sorted(cvals.items()))}")
            print(f"  c=i sub-block e_k : {esub}")
            print(f"  closed form       : {pred}   match={ok}")
            print(f"  full tile block   : {etile}")
            print(f"  power-basis w_b   : {pow_w}  (b=0..)")
            print(f"  Newton-basis w_b  : {newt_w}")
            if len(R) <= (int(sys.argv[3]) if len(sys.argv) > 3 else 32) and t == ts[0]:
                Mg = [[W(T, x, y) for y in Ccols] for x in R]
                eg = smith_valuations(Mg)
                # block-additivity prediction: union over the 2^i tiles of the sub-block profile
                union = sorted(pred * (2 ** i))[:len(Ccols)]
                print(f"  merged group block ({len(R)}x{len(Ccols)}) e_k: {eg}")
                print(f"  2^i copies of c=i profile (sorted)        : {union}")
                pre_g = [sum(eg[:k]) for k in range(1, len(eg) + 1)]
                pre_u = [sum(union[:k]) for k in range(1, len(union) + 1)]
                print(f"  prefix sums merged <= copies at every k: {all(p <= q for p, q in zip(pre_g, pre_u))}")
    print(f"\nALL c=i sub-blocks match closed form: {allok}")


if __name__ == "__main__":
    main()
