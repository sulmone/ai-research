"""Toy model of (71): public smooth records vs private entry rows, several cubic fields.
Standard library only. Run: python3 -I toy.py [seed]
Columns: shared rational primes (<= Br) + sign; per field: degree-1 ideals (<= Ba), sign of F,
occurrence bit, 3 quadratic characters. O = shared rational primes <= Bo and the rational sign.
Public records: points (x,y), |x|<=X, 1<=y<=Y, gcd 1, G_j=x-m_j y Br-smooth, F_j Ba-smooth.
Private row: random 'old' part (primes in (Bo,Ba]) + one entry atom of field j whose rational
side is p*u' (p prime in (Br,Pmax], u' Ba-smooth) and F_j Ba-smooth, with p cancelled
(the old atom carries the same p). Projection mod O drops coordinates of O.
Reports c = dim(Vbar/Wbar_*), the union-bound sum of (71) at H = Wbar_*^perp, and Liouville hits."""
import sys, random, math
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
rng = random.Random(seed)

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def factor_smooth(v, plist):
    v = abs(v); out = {}
    if v == 0: return None
    for p in plist:
        if p * p > v: break
        while v % p == 0:
            v //= p; out[p] = out.get(p, 0) + 1
    if v > 1:
        if v <= plist[-1]: out[v] = out.get(v, 0) + 1
        else: return None
    return out

def run(X, Y, J=3, Bo=30, Ba=150, Br=150, Pmax=3000, nprivate=400, draws_mult=(1, 3, 10), raw=False):
    P_r = primes_upto(Br); P_a = primes_upto(Ba)
    fields = []
    for j in range(J):
        while True:
            c = [rng.randint(-9, 9) for _ in range(3)]
            f = lambda x, c=c: x**3 + c[0]*x*x + c[1]*x + c[2]
            if all(f(t) != 0 for t in range(-20, 21)): break
        m = rng.randint(30, 300)
        roots = {l: [r for r in range(l) if (r**3 + c[0]*r*r + c[1]*r + c[2]) % l == 0] for l in P_a}
        chars = []
        for q in primes_upto(4000)[-200:]:
            rs = [r for r in range(q) if (r**3 + c[0]*r*r + c[1]*r + c[2]) % q == 0]
            if rs: chars.append((q, rs[0]))
            if len(chars) == 3: break
        fields.append((c, m, roots, chars))
    # column indexing
    col = {}
    def cid(key):
        if key not in col: col[key] = len(col)
        return col[key]
    def in_O(key):
        return key == ('rsign',) or (key[0] == 'r' and key[1] <= Bo)
    def leg(a, q):
        a %= q
        return 0 if a == 0 else (1 if pow(a, (q - 1) // 2, q) == q - 1 else 0)
    def atom(j, x, y, rat_drop=None):
        c, m, roots, chars = fields[j]
        G = x - m * y
        F = x**3 + c[0]*x*x*y + c[1]*x*y*y + c[2]*y**3
        if G == 0 or F == 0: return None
        gf = factor_smooth(G // rat_drop if rat_drop else G, P_r if not rat_drop else P_a)
        if gf is None: return None
        if rat_drop and G % rat_drop: return None
        ff = factor_smooth(F, P_a)
        if ff is None: return None
        keys = []
        if G < 0: keys.append(('rsign',))
        for p, e in gf.items():
            if e & 1: keys.append(('r', p))
        if F < 0: keys.append(('fsign', j))
        for l, e in ff.items():
            if not e & 1: continue
            if y % l == 0:
                keys.append(('bad', j, l)); continue
            r = (x * pow(y, -1, l)) % l
            keys.append(('I', j, l, r) if r in roots[l] else ('bad', j, l))
        keys.append(('occ', j))
        for (q, s) in chars:
            if leg(x - s * y, q): keys.append(('chi', j, q))
        return keys
    def vec(keys, project=True):
        v = 0
        for k in keys:
            if project and in_O(k): continue
            v ^= 1 << cid(k)
        return v
    pub = []
    lio = [0, 0]
    for j in range(J):
        for y in range(1, Y + 1):
            for x in range(-X, X + 1):
                if math.gcd(x, y) != 1: continue
                k = atom(j, x, y)
                if k is None: continue
                pub.append((j, vec(k)))
                s = sum(1 for kk in k if kk[0] == 'I')
                lio[s & 1] += 1
    # private rows
    bigp = [p for p in primes_upto(Pmax) if p > Br]
    priv = []
    tries = 0
    while len(priv) < nprivate and tries < 200000:
        tries += 1
        j = rng.randrange(J); p = rng.choice(bigp)
        c, m, roots, chars = fields[j]
        # points with x - m y = p*u', u' small: choose y, u'
        y = rng.randint(1, 3 * Y); u = rng.randint(-60, 60)
        if u == 0: continue
        x = p * u + m * y
        if math.gcd(x, y) != 1: continue
        k = atom(j, x, y, rat_drop=p)
        if k is None: continue
        old = [('r', q) for q in P_a if Bo < q <= Ba and rng.random() < 3.0 / len(P_a)]
        priv.append(vec(k + old))
    if raw: return pub, priv, col
    # GF(2) rank helpers
    def insert(basis, v):
        while v:
            h = v.bit_length() - 1
            if h in basis: v ^= basis[h]
            else: basis[h] = v; return True
        return False
    Bp = {}
    for _, v in pub: insert(Bp, v)
    rp = len(Bp)
    Bv = dict(Bp); c = 0
    for v in priv:
        if insert(Bv, v): c += 1
    ncols_nonO = sum(1 for k in col if not in_O(k))
    priv_cols = set()
    for v in priv:
        while v:
            b = v & -v; priv_cols.add(b.bit_length() - 1); v ^= b
    pub_cols = set()
    for _, v in pub:
        while v:
            b = v & -v; pub_cols.add(b.bit_length() - 1); v ^= b
    only_priv = len(priv_cols - pub_cols)
    # sampling: W from m0 iid uniform public draws; union-bound sum at H = Wstar^perp is
    # 2^c * (E 2^{dim Wstar - dim W} - 1)
    res = []
    for mult in draws_mult:
        m0 = mult * len(pub); trials = 30; acc = 0.0; miss = 0
        for _ in range(trials):
            Bw = {}
            for _ in range(m0): insert(Bw, pub[rng.randrange(len(pub))][1])
            d = rp - len(Bw); acc += 2 ** d - 1; miss += d > 0
        res.append((mult, miss / trials, (2 ** c) * acc / trials))
    return dict(X=X, Y=Y, records=len(pub), cols_nonO=ncols_nonO, rank_pub=rp,
                private=len(priv), c=c, only_private_cols=only_priv,
                liouville_odd=lio[1] / max(1, sum(lio)), sampling=res)

if __name__ == '__main__':
    for X, Y in [(40, 8), (80, 15), (150, 25), (300, 40), (500, 60)]:
        r = run(X, Y)
        print(r, flush=True)
