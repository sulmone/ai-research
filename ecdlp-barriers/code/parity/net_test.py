"""Barrier 2 (parity), experiment B: test parity-only versions of D.1's Hermite step on tiny decomposition networks.

Network (lookup style, as 2026/3020's Stage II / E2's toy model): toy curve E/F_p of prime order,
m independent "hash slots", slot i has a factor base F_i of 2^k distinct random points, addressed by
k index bits. Bipartite BTN: row side = m slot vertices (slot i owns its k index edges; pinning a
prefix bit zeroes the table entries that disagree), column side = one sum-check vertex
(table = 1 iff F_1[idx_1] + ... + F_m[idx_m] = R).  M = m*k edges.  Z(G, pin) = number of
decompositions with that pinned prefix (parsimonious by construction).

D.1 deformation (OpenAI App. D, (D.7)-(D.8)): packets of L = 2^a consecutive edges, each edge at the
same slot at both ends; W_xy(T) = C(T) / (C'(0) (T - (y - x))) inside a packet, 0 across packets;
F(T) = sum_{X,Y} A(Y) B(X) prod_x l_{Y_x}((W(T) X)_x).  F(0) = Z.  deg F <= M(2L-1).

Recurrences tested (each a candidate "parity-only" rule):
  R0  D.9 Hermite with exact jets                                  (sanity: must equal Z)
  R1  D.9 with jets known mod 2^{p_t}, p_t = D.1's p + 8hD_t + 8M(a+1)  (sanity: parity correct)
  R2  D.9 with jets known only mod 2 (children computed parity-only)   (the candidate)
  R3  D.9 with jets known mod 2^c, c = 2..cmax, uniform               (how much lift is needed)
  Pair test (Lemma A): G+ = G plus an isolated edge with tables (0,1),(0,1) in its own packet,
  G- = same graph with tables (0,1),(1,0).  Z(G+) = Z(G), Z(G-) = 0, but all mod-2 jets agree.
Run: python3 -I net_test.py [seed]
"""
import sys, random, math, itertools
from fractions import Fraction as Fr

def v2(x):
    x = abs(int(x)); return (x & -x).bit_length() - 1 if x else 10**9

def v2q(q):
    q = Fr(q)
    if q == 0: return 10**9
    return v2(q.numerator) - v2(q.denominator)

def mod2k(q, k):
    """canonical residue in [0, 2^k) of q in Z_(2)"""
    q = Fr(q); assert v2(q.denominator) == 0
    m = 1 << k
    return q.numerator * pow(q.denominator, -1, m) % m

# ---------- toy curve ----------
def curve_points(p, A, B):
    sq = {}
    for y in range(p): sq.setdefault(y * y % p, []).append(y)
    pts = [None]
    for x in range(p):
        for y in sq.get((x ** 3 + A * x + B) % p, []): pts.append((x, y))
    return pts

def add(P, Q, p, A):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    l = ((3 * x1 * x1 + A) * pow(2 * y1, -1, p) if P == Q else (y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)

# ---------- polynomials over Q (lists of Fractions, low degree first) ----------
def pmul(a, b, trunc=None):
    n = len(a) + len(b) - 1 if trunc is None else min(trunc, len(a) + len(b) - 1)
    out = [Fr(0)] * n
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b):
            if i + j >= n: break
            out[i + j] += x * y
    return out

def peval(a, x):
    r = Fr(0)
    for c in reversed(a): r = r * x + c
    return r

def interpolate(xs, ys):
    """exact Newton interpolation"""
    n = len(xs); coef = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    poly = [Fr(0)]
    for i in range(n - 1, -1, -1):
        poly = pmul(poly, [Fr(-xs[i]), Fr(1)]) if poly != [Fr(0)] else [Fr(0)]
        poly[0] += coef[i]
        if i > 0:
            pass
    # redo cleanly (Horner on Newton form)
    poly = [coef[n - 1]]
    for i in range(n - 2, -1, -1):
        poly = pmul(poly, [Fr(-xs[i]), Fr(1)]); poly[0] += coef[i]
    return poly

def taylor_shift_scale(F, t, al):
    """coefficients of F(t + al z) in z"""
    n = len(F); out = [Fr(0)] * n
    for k, c in enumerate(F):
        if c == 0: continue
        for j in range(k + 1):
            out[j] += c * math.comb(k, j) * Fr(t) ** (k - j) * Fr(al) ** j
    return out

# ---------- network and its deformed polynomial ----------
class Net:
    def __init__(self, slot_tables, k, Bset):
        self.slot_tables = slot_tables   # list of dicts idx(tuple of k bits) -> 0/1
        self.k = k; self.m = len(slot_tables)
        self.Bset = Bset                 # set of X (tuple of M bits) with B(X)=1
        self.M = self.m * k

    def Z(self):
        return sum(1 for X in self.Bset if all(self.slot_tables[i][X[i * self.k:(i + 1) * self.k]] for i in range(self.m)))

def W_entry(T, d, S, Cp0):
    num = Fr(1)
    for s in S:
        if s != d: num *= (T - s)
    return num / Cp0

def F_at(net, T, L, S, Cp0, extra=None):
    """F(T) for the packet-diagonal deformation; packets = consecutive groups of L edges."""
    M = net.M; k = net.k
    # kernel entries depend only on y - x
    Wd = {d: W_entry(T, d, S, Cp0) for d in range(-(L - 1), L)}
    total = Fr(0)
    for X in net.Bset:
        w = []
        for x in range(M):
            pk, sx = divmod(x, L)
            acc = Fr(0)
            for sy in range(L):
                y = pk * L + sy
                if y < M and X[y]: acc += Wd[sy - sx]
            w.append(acc)
        prod = Fr(1)
        for i in range(net.m):
            tab = net.slot_tables[i]; s = Fr(0)
            for Yb in itertools.product((0, 1), repeat=k):
                if not tab[Yb]: continue
                term = Fr(1)
                for b, yb in enumerate(Yb):
                    wx = w[i * k + b]
                    term *= wx if yb else (1 - wx)
                s += term
            prod *= s
            if prod == 0: break
        total += prod
    if extra is not None:   # isolated edge in its own packet: diagonal entry W_00(T)
        total *= extra(Wd[0])
    return total

def deformed_poly(net, a, extra=None):
    L = 2 ** a; S = list(range(-L, L)); Cp0 = Fr(1)
    for s in S:
        if s != 0: Cp0 *= (0 - s)
    Mtot = net.M + (1 if extra else 0)
    N = Mtot * (2 * L - 1)
    xs = [Fr(1000 + 7 * i) for i in range(N + 1)]
    ys = [F_at(net, x, L, S, Cp0, extra) for x in xs]
    F = interpolate(xs, ys)
    return F, N

# ---------- Hermite recovery (D.9) ----------
def schedule(a, u, Mtot, p_root=1):
    L = 2 ** a; h = -(-3 * Mtot // u); q = {}; pD = {}
    for t in range(-L, L):
        if t == 0: continue
        i = v2(t); qt = h * max(0, u - i)
        if qt > 0:
            q[t] = qt; pD[t] = p_root + 8 * h * (L >> i) + 8 * Mtot * (a + 1)
    return q, pD

def hermite(jets, q, a):
    """jets[t] = list of q_t coefficients of F(t+al z). Returns the D.9 value (rational)."""
    al = 2 ** (a + 1); total = Fr(0)
    for t, qt in q.items():
        # E_t(t + al z) truncated to qt, and E_t(0)
        Et = [Fr(1)]; Et0 = Fr(1)
        for s, qs in q.items():
            if s == t: continue
            # ((t - s + al z)/(t - s))^qs = (1 + al z/(t-s))^qs
            base = [Fr(1), Fr(al, t - s)]
            fac = [Fr(1)]
            for _ in range(qs): fac = pmul(fac, base, qt)
            Et = pmul(Et, fac, qt)
            Et0 *= (Fr(-s, t - s)) ** qs
        # inverse series of Et mod z^qt
        inv = [Fr(0)] * qt; inv[0] = 1 / Et[0]
        for n in range(1, qt):
            inv[n] = -sum(Et[j] * inv[n - j] for j in range(1, min(n, len(Et) - 1) + 1)) / Et[0]
        quo = pmul(jets[t], inv, qt)
        total += Et0 * peval(quo, Fr(-t, al))
    return total

def run(seed=1, p=17, A=2, B=2, cases=((2, 3), (3, 2), (2, 4)), a=2, u=2, cmax=40):
    pts = curve_points(p, A, B); r = len(pts)
    print(f"curve y^2=x^3+{A}x+{B} over F_{p}, order {r}")
    rnd = random.Random(seed)
    al = 2 ** (a + 1)
    summary = []
    for (m, k) in cases:
        tau = 2 ** k
        F_slots = [rnd.sample(pts, tau) for _ in range(m)]
        R = pts[rnd.randrange(1, r)]
        Bset = set()
        for X in itertools.product((0, 1), repeat=m * k):
            s = None
            for i in range(m):
                idx = int(''.join(map(str, X[i * k:(i + 1) * k])), 2)
                s = add(s, F_slots[i][idx], p, A)
            if s == R: Bset.add(X)
        # all pinned prefixes (length 0..m*k), every assignment
        nets = []
        for plen in range(0, m * k + 1):
            for pre in itertools.product((0, 1), repeat=plen):
                tabs = []
                for i in range(m):
                    tab = {}
                    for Yb in itertools.product((0, 1), repeat=k):
                        ok = all(Yb[b] == pre[i * k + b] for b in range(k) if i * k + b < plen)
                        tab[Yb] = 1 if ok else 0
                    tabs.append(tab)
                nets.append((pre, Net(tabs, k, Bset)))
        stats = dict(n=0, odd=0, r0=0, r1=0, r2_wrong=0, r2_nonint=0, cmin=[])
        for pre, net in nets:
            Zt = net.Z()
            F, N = deformed_poly(net, a)
            assert F[0] == Zt, (pre, F[0], Zt)
            q, pD = schedule(a, u, net.M)
            exact = {t: taylor_shift_scale(F, t, al)[:q[t]] for t in q}
            for t in q:
                assert all(v2q(c) >= 0 for c in exact[t]), "jet not integral"
            stats['n'] += 1; stats['odd'] += Zt % 2
            if hermite(exact, q, a) == Zt: stats['r0'] += 1
            def at_prec(prec):
                jets = {t: [Fr(mod2k(c, prec[t])) for c in exact[t]] for t in q}
                val = hermite(jets, q, a)
                return val
            v = at_prec(pD)
            if v2q(v) >= 0 and mod2k(v, 1) == Zt % 2: stats['r1'] += 1
            v = at_prec({t: 1 for t in q})
            if v2q(v) < 0: stats['r2_nonint'] += 1
            elif mod2k(v, 1) != Zt % 2: stats['r2_wrong'] += 1
            # minimal uniform c for which D.9 with jets mod 2^c returns the right parity
            c = next((c for c in range(1, cmax + 1)
                      if (lambda w: v2q(w) >= 0 and mod2k(w, 1) == Zt % 2)(at_prec({t: c for t in q}))), None)
            stats['cmin'].append(c)
        cm = [c for c in stats['cmin'] if c is not None]
        line = (f"m={m} k={k} M={m*k} N={N}: {stats['n']} pinned networks ({stats['odd']} odd); "
                f"R0 exact-jet D.9 correct {stats['r0']}/{stats['n']}; R1 D.1-precision parity correct {stats['r1']}/{stats['n']}; "
                f"R2 parity-only children: wrong parity {stats['r2_wrong']}, non-integral {stats['r2_nonint']} "
                f"(so correct on {stats['n']-stats['r2_wrong']-stats['r2_nonint']}); "
                f"min uniform c with D.9 parity correct: min {min(cm) if cm else None} max {max(cm) if cm else None} "
                f"(None for {len(stats['cmin'])-len(cm)}) ; max D.1 p_t = {max(pD.values())}")
        print(line, flush=True); summary.append(line)
        # Lemma A pair test on the unpinned network
        net = nets[0][1]
        Fp, Np = deformed_poly(net, a, extra=lambda w00: w00)          # tables (0,1),(0,1): factor l_1(W00*1)=W00
        Fm = [Fr(0)]                                                  # tables (0,1),(1,0): factor l_1(0) = 0
        q, pD = schedule(a, u, net.M + 1)
        jp = {t: taylor_shift_scale(Fp, t, al)[:q[t]] for t in q}
        minval = min(v2q(c) for t in q for c in jp[t])
        print(f"   Lemma A pair: Z(G+)={Fp[0]} Z(G-)=0; min 2-adic valuation of all G+ jet coefficients at active nodes = {minval} "
              f"(so mod-2 and mod-{2**min(minval,30)} child data of G+ and G- coincide); "
              f"nodes: {sorted(set(v2(t) for t in q))} levels, a+1-max level = {a + 1 - max(v2(t) for t in q)}", flush=True)
    return summary

if __name__ == '__main__':
    run(seed=int(sys.argv[1]) if len(sys.argv) > 1 else 1)
