# Check g: deterministic point recovery on all y^2=x^3+ax+b over F_p, 5<=p<=31.
# Hand-check: p=5, (a,b)=(1,0): x=0 rhs=0 -> (0,0) only; x=1 rhs=2 nonres(squares mod5={1,4}) -> none;
#   x=2 rhs=10=0 -> (2,0); x=3 rhs=30=0 -> (3,0); x=4 rhs=68=3 nonres -> none. |E|=1+3=4.
# Least nonresidue: p=5 ->2; p=7 ->3; p=11 ->2; p=13 ->2; p=17 ->3; p=23 ->5; p=31 ->3.
import math, csv, sys, os
import cypari2
pari = cypari2.Pari()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out')

def euler(r, p): return pow(r, (p-1)//2, p)   # 1 square, p-1 nonsquare, 0 zero
def least_nonres(p):
    z = 2
    while euler(z, p) != p-1: z += 1
    return z
def tonelli(n, p, z):
    # n nonzero square, z least nonresidue (deterministic)
    q, s = p-1, 0
    while q % 2 == 0: q //= 2; s += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q+1)//2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1: tt = tt*tt % p; i += 1
        b = pow(c, 1 << (m-i-1), p)
        m, c = i, b*b % p
        t, r = t*c % p, r*b % p
    return r
def recover(x, a, b, p, z):
    rhs = (x**3 + a*x + b) % p
    if rhs == 0: return [(x, 0)]
    if euler(rhs, p) != 1: return []
    y = tonelli(rhs, p, z)
    assert y*y % p == rhs
    return [(x, y), (x, p-y)]

tot = dict(curves=0, xtests=0, setmis=0, cardmis=0, nonsq=0, zero=0, encinj=0, encrec=0, encbad=0)
rows = []; lnr_fail = 0
for p in [q for q in range(5, 32) if all(q % d for d in range(2, q))]:
    z = least_nonres(p)
    lnr_ok = z < math.log(p)**2
    if not lnr_ok: lnr_fail += 1
    rows.append((p, z, round(math.log(p)**2, 3), lnr_ok))
    sq = {y*y % p for y in range(p)}
    for a in range(p):
        for b in range(p):
            if (4*a**3 + 27*b*b) % p == 0: continue
            tot['curves'] += 1
            pts_alg, pts_enum = set(), set()
            for x in range(p):
                rhs = (x**3+a*x+b) % p
                tot['xtests'] += 1
                if rhs == 0: tot['zero'] += 1
                elif rhs not in sq: tot['nonsq'] += 1
                for P in recover(x, a, b, p, z): pts_alg.add(P)
                for y in range(p):
                    if (y*y - rhs) % p == 0: pts_enum.add((x, y))
            if pts_alg != pts_enum: tot['setmis'] += 1; print('SETMISMATCH', p, a, b)
            card = int(pari.ellcard(pari.ellinit([pari(a)*pari(1).Mod(p) if False else pari('Mod(%d,%d)' % (a, p)), pari('Mod(%d,%d)' % (b, p))])))
            if card != 1 + len(pts_alg): tot['cardmis'] += 1; print('CARDMISMATCH', p, a, b)
            # enc(A)=2x+(y mod 2): injective; inverse given x via parity of y
            encs = {}
            for (x, y) in pts_enum:
                e = 2*x + (y % 2)
                if e in encs: tot['encinj'] += 1
                encs[e] = (x, y)
                cand = [P for P in recover(x, a, b, p, z) if P[1] % 2 == y % 2]
                if cand == [(x, y)]: pass
                else: tot['encrec'] += 1
            for (x, y) in pts_enum:
                if y != 0 and (y % 2) == ((p-y) % 2): tot['encbad'] += 1
bad = sum(tot[k] for k in ('setmis', 'cardmis', 'encinj', 'encrec', 'encbad')) + lnr_fail
with open(os.path.join(OUT, 'g_least_nonresidue.csv'), 'w') as f:
    w = csv.writer(f); w.writerow(['p', 'least_nonres', 'log_p_sq', 'lt_log_sq']); w.writerows(rows)
with open(os.path.join(OUT, 'g_summary.txt'), 'w') as f:
    f.write(repr(tot) + '\nlnr_fail=%d\n' % lnr_fail)
print(tot, 'lnr_fail', lnr_fail)
for r in rows: print(r)
print('CHECK g: %s (curves=%d, x-tests=%d, nonsquare-rhs cases=%d, y=0 cases=%d, mismatches=%d)' %
      ('PASS' if bad == 0 else 'FAIL', tot['curves'], tot['xtests'], tot['nonsq'], tot['zero'], bad))
sys.exit(0 if (bad == 0 and lnr_fail == 0) else 1)
