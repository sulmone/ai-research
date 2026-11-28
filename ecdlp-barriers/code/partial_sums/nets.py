"""Barrier 3 (partial sums): small Bochum-style and Kaarelson-style decomposition networks as word-level
constraint (tensor) networks, with exact contraction of the left side of a cut.

A network is a list of variables (words of a given bit length; 'open' = free/index
variables, 'internal' = summed) and constraints (vertices). Each constraint has a
predicate (weight 1 if it holds, else 0) and a solver that, given values of some of its
variables, enumerates ALL values of its unknown variables with weight 1. Solvers are
checked against brute force on a tiny prime by check_solvers().

The weight of an open assignment x is W(x) = sum over internal assignments of the product
of constraint weights. For a cut (left constraints Lc, right constraints Rc) the cut
variables are the variables touched by both sides; their bit lengths are the wires that
cross the cut. The left tensor L(x_left, sigma_cut) is computed by backtracking.

Python 3 stdlib only. Run with python3 -I.
"""
import random

# ---------------------------------------------------------------- arithmetic

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def bitlen(n):
    return max(1, (n - 1).bit_length()) if n > 1 else 1


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


class Curve:
    def __init__(self, p, a, b):
        self.p, self.a, self.b = p, a, b
        self.sqrt = {}
        for y in range(p):
            self.sqrt.setdefault(y * y % p, []).append(y)
        self.order = p + 1 + sum(legendre(x * x * x + a * x + b, p) for x in range(p))

    def points(self):
        p, a, b = self.p, self.a, self.b
        out = []
        for x in range(p):
            for y in self.sqrt.get((x * x * x + a * x + b) % p, []):
                out.append((x, y))
        return out

    def add(self, P, Q):
        p, a = self.p, self.a
        if P is None:
            return Q
        if Q is None:
            return P
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P == Q:
            l = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
        else:
            l = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (l * l - x1 - x2) % p
        return (x3, (l * (x1 - x3) - y1) % p)

    def neg(self, P):
        return None if P is None else (P[0], (-P[1]) % self.p)


def prime_order_curve(p, rnd):
    while True:
        a, b = rnd.randrange(p), rnd.randrange(1, p)
        if (4 * a ** 3 + 27 * b * b) % p == 0:
            continue
        E = Curve(p, a, b)
        if is_prime(E.order) and E.order != p:
            return E


def sumpoly3(x1, x2, x3, a, b, p):
    """Semaev's third summation polynomial S3 mod p."""
    return ((x1 - x2) ** 2 * x3 * x3 - 2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3
            + (x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p

# ---------------------------------------------------------------- network


class Var:
    def __init__(self, name, bits, kind="internal", domain=None):
        self.name, self.bits, self.kind = name, bits, kind
        self.domain = domain if domain is not None else range(1 << bits)


class Con:
    """pred(vals) -> bool, vals is a dict over self.vars.
    solve(vals, unknown_names) -> iterable of dicts (assignments of the unknowns);
    None means 'fall back to brute force over the domains'."""

    def __init__(self, name, vars_, pred, solve=None, group=0, home=None):
        self.name, self.vars, self.pred, self.solve = name, list(vars_), pred, solve
        self.group, self.home = group, home      # home: block whose seed the table uses


class Net:
    def __init__(self):
        self.vars, self.cons = {}, []

    def var(self, name, bits, kind="internal", domain=None):
        self.vars[name] = Var(name, bits, kind, domain)
        return name

    def con(self, *a, **k):
        c = Con(*a, **k)
        self.cons.append(c)
        return c

    def open_vars(self):
        return [v for v in self.vars.values() if v.kind == "open"]

    def cut_vars(self, left):
        """Variables touched by constraints on both sides of the split."""
        lset = set(id(c) for c in left)
        lv, rv = set(), set()
        for c in self.cons:
            (lv if id(c) in lset else rv).update(c.vars)
        return sorted(lv & rv)

    def enumerate(self, cons, fixed, budget=10 ** 7, allow_brute=True):
        """All assignments of the variables touched by `cons` (beyond `fixed`) that
        give weight 1 to every constraint in `cons`. Returns a list of dicts.
        At each step it picks a remaining constraint whose solver can handle its
        unknowns (fewest unknowns first); if none can, it brute-forces the domains."""
        cons = list(cons)
        out = []
        stats = {"nodes": 0}
        V = self.vars

        def rec(rem, vals):
            stats["nodes"] += 1
            if stats["nodes"] > budget:
                raise RuntimeError("enumeration budget exceeded")
            if not rem:
                out.append(dict(vals))
                return
            order = sorted(rem, key=lambda c: sum(1 for v in c.vars if v not in vals))
            chosen, cands, bu = None, None, None
            for c in order:
                u = [v for v in c.vars if v not in vals]
                if not u:
                    if not c.pred({v: vals[v] for v in c.vars}):
                        return
                    chosen, cands, bu = c, [{}], []
                    break
                if c.solve is not None:
                    r = c.solve({v: vals[v] for v in c.vars if v in vals}, u)
                    if r is not None:
                        chosen, cands, bu = c, r, u
                        break
            if chosen is None:
                if not allow_brute:
                    raise RuntimeError("no solver applies: " + order[0].name)
                chosen = order[0]
                bu = [v for v in chosen.vars if v not in vals]
                cands = brute(chosen, vals, bu, V)
            nrem = [c for c in rem if c is not chosen]
            for asg in cands:
                if any(v not in asg for v in bu):
                    continue
                if any(kk in vals and vals[kk] != asg[kk] for kk in asg):
                    continue
                asg = {v: asg[v] for v in bu}
                if not all(asg[v] in V[v].domain for v in bu):
                    continue
                full = {v: (asg[v] if v in asg else vals[v]) for v in chosen.vars}
                if not chosen.pred(full):
                    continue          # solvers may over-generate, never under-generate
                vals.update(asg)
                rec(nrem, vals)
                for v in bu:
                    del vals[v]

        rec(cons, dict(fixed))
        return out


def brute(c, vals, unknown, V):
    import itertools
    doms = [V[u].domain for u in unknown]
    for tup in itertools.product(*doms):
        asg = dict(zip(unknown, tup))
        full = {v: (asg[v] if v in asg else vals[v]) for v in c.vars}
        if c.pred(full):
            yield asg


def check_solvers(net, trials=200, rnd=None):
    """Compare each constraint's solver with brute force on random partial assignments.
    Returns number of mismatches (missing solutions)."""
    rnd = rnd or random.Random(7)
    bad = 0
    for c in net.cons:
        if c.solve is None:
            continue
        for _ in range(trials):
            # pick one or two unknowns, fix the rest at random (or from a true solution)
            k = rnd.choice([1, 1, 2]) if len(c.vars) > 1 else 1
            unknown = rnd.sample(c.vars, min(k, len(c.vars)))
            if any(len(net.vars[u].domain) > 5000 for u in unknown) and len(unknown) > 1:
                unknown = unknown[:1]
            known = {v: rnd.choice(net.vars[v].domain) for v in c.vars if v not in unknown}
            ref = set(tuple(sorted(a.items())) for a in brute(c, known, unknown, net.vars))
            got = c.solve(known, unknown)
            if got is None:
                continue
            got = [a for a in got if not any(kk in known and known[kk] != a[kk] for kk in a)]
            got = [{u: a[u] for u in unknown} for a in got if all(u in a for u in unknown)]
            got = set(tuple(sorted(a.items())) for a in got
                      if all(a.get(u) in net.vars[u].domain for u in unknown)
                      and c.pred({v: (a[v] if v in a else known[v]) for v in c.vars}))
            if not ref <= got:
                bad += 1
    return bad

# ---------------------------------------------------------------- identity builders


def cong(net, name, words, E, kE, wsolve, group, home=None):
    """Integer-lifted congruence E(vals) == 0 (mod p), as E + kE*p == q*p, q in [0, 2kE].
    wsolve: dict word -> f(known) giving candidate residues of that word mod p."""
    p = net.p
    qn = net.var("q_" + name, bitlen(2 * kE + 1), domain=range(2 * kE + 1))

    def pred(v):
        return E(v) + kE * p == v[qn] * p

    def solve(known, unknown):
        uw = [w for w in unknown if w != qn]
        if len(uw) == 0:
            t = E(known) + kE * p
            return [{qn: t // p}] if t % p == 0 else []
        if len(uw) == 1 and uw[0] in wsolve:
            w = uw[0]
            if qn not in unknown:
                pass
            res = []
            for r in wsolve[w](known):
                kk = dict(known)
                kk[w] = r
                t = E(kk) + kE * p
                if t % p:
                    continue
                if qn in unknown:
                    res.append({w: r, qn: t // p})
                elif t // p == known[qn]:
                    res.append({w: r})
            return res
        return None

    return net.con(name, list(words) + [qn], pred, solve, group, home)


def inv(a, p):
    a %= p
    return pow(a, -1, p) if a else None


def build_point(net, E, i, xname, yname, group):
    """u_i = x_i^2 and y_i^2 = u_i x_i + a x_i + b, both mod p with quotients."""
    p, a, b = E.p, E.a, E.b
    un = net.var(f"u{i}", bitlen(p), domain=range(p))
    cong(net, f"sq{i}", [un, xname], lambda v: v[un] - v[xname] ** 2, p,
         {un: lambda k: [k[xname] ** 2 % p]}, group)
    cong(net, f"cv{i}", [yname, un, xname],
         lambda v: v[yname] ** 2 - (v[un] * v[xname] + a * v[xname] + b), 3 * p + 1,
         {yname: lambda k: E.sqrt.get((k[un] * k[xname] + a * k[xname] + b) % p, []),
          un: lambda k: ([(k[yname] ** 2 - a * k[xname] - b) * inv(k[xname], p) % p]
                         if k[xname] % p else list(range(p)))},
         group)
    return un


def build_add(net, E, k, P, S0, S1, group):
    """Kaarelson Section 3.1 chord-addition identities for S1 = S0 + P.
    P, S0, S1 are pairs of variable names or integer constants."""
    p = E.p
    val = lambda v, t: t if isinstance(t, int) else v[t]
    (x, y), (sx0, sy0), (sx1, sy1) = P, S0, S1
    wn = net.var(f"w{k}", bitlen(p), domain=range(p))
    ln = net.var(f"l{k}", bitlen(p), domain=range(p))
    wl = lambda ws: [w for w in ws if not isinstance(w, int)]

    def d(v):
        return (val(v, x) - val(v, sx0)) % p

    cong(net, f"inv{k}", wl([wn, x, sx0]), lambda v: v[wn] * (val(v, x) - val(v, sx0)) - 1, p + 1,
         {wn: lambda kk: [inv(d(kk), p)] if d(kk) else []}, group)

    def lam_solve(kk):
        dd = d(kk)
        if dd == 0:
            return list(range(p)) if (val(kk, y) - val(kk, sy0)) % p == 0 else []
        return [(val(kk, y) - val(kk, sy0)) * inv(dd, p) % p]

    cong(net, f"lam{k}", wl([ln, x, sx0, y, sy0]),
         lambda v: v[ln] * (val(v, x) - val(v, sx0)) - (val(v, y) - val(v, sy0)), p + 1,
         {ln: lam_solve}, group)
    sx_solve = {}
    if not isinstance(sx1, int):
        sx_solve[sx1] = lambda kk: [(kk[ln] ** 2 - val(kk, sx0) - val(kk, x)) % p]
    cong(net, f"x3{k}", wl([ln, sx0, x, sx1]),
         lambda v: v[ln] ** 2 - (val(v, sx0) + val(v, x) + val(v, sx1)), p + 3, sx_solve, group)
    sy_solve = {}
    if not isinstance(sy1, int):
        sy_solve[sy1] = lambda kk: [(kk[ln] * (val(kk, sx0) - val(kk, sx1)) - val(kk, sy0)) % p]
    cong(net, f"y3{k}", wl([ln, sx0, sx1, sy1, sy0]),
         lambda v: v[ln] * (val(v, sx0) - val(v, sx1)) - (val(v, sy1) + val(v, sy0)), p + 2,
         sy_solve, group)


def kaarelson_chain(E, m, Bx, R):
    """Box factor base {x < Bx} with sign bits; open words x_i (bx bits) and s_i (1 bit).
    Points P_0..P_{m-1}; S_0 = P_0, S_k = S_{k-1} + P_k, S_{m-1} = R (constant).
    Group k holds point k and addition k; chain cut j (between groups j, j+1) for j < m-1."""
    p = E.p
    net = Net()
    net.p = p
    pts = []
    for i in range(m):
        xn = net.var(f"x{i}", bitlen(Bx), "open", domain=range(Bx))
        sn = net.var(f"s{i}", 1, "open", domain=range(2))
        yn = net.var(f"y{i}", bitlen(p), domain=range(p))
        net.con(f"sgn{i}", [yn, sn], lambda v, yn=yn, sn=sn: v[sn] == (1 if v[yn] > (p - 1) // 2 else 0),
                lambda k, u, yn=yn, sn=sn: ([{sn: 1 if k[yn] > (p - 1) // 2 else 0}] if u == [sn] else None),
                group=i)
        build_point(net, E, i, xn, yn, i)
        pts.append((xn, yn))
    S = pts[0]
    for k in range(1, m):
        if k < m - 1:
            S1 = (net.var(f"sx{k}", bitlen(p), domain=range(p)), net.var(f"sy{k}", bitlen(p), domain=range(p)))
        else:
            S1 = R
        build_add(net, E, k, pts[k], S, S1, k)
        S = S1
    return net


def bochum_chain(E, m, seeds, s, tau, R, model="index"):
    """Bochum hashed factor bases F_i = {A : (alpha_i enc(A) + beta_i) mod s < tau},
    enc(A) = 2x + (y mod 2). model='index': open word h_i in [0,tau) (the hash value is the
    k-bit index; the seed-dependent vertex hash_i maps it to enc(A_i)). model='coord': open
    words x_i, y_i (Bochum Lemma 11's free variables); h_i internal with range check < tau.
    Chain layout as in kaarelson_chain. Vertices hash_i have home = i (seed-local)."""
    p = E.p
    net = Net()
    net.p = p
    pts = []
    for i in range(m):
        al, be = seeds[i]
        if model == "index":
            hn = net.var(f"h{i}", bitlen(tau), "open", domain=range(tau))
            xn = net.var(f"x{i}", bitlen(p), domain=range(p))
            yn = net.var(f"y{i}", bitlen(p), domain=range(p))
        else:
            hn = net.var(f"h{i}", bitlen(tau), domain=range(tau))
            xn = net.var(f"x{i}", bitlen(p), "open", domain=range(p))
            yn = net.var(f"y{i}", bitlen(p), "open", domain=range(p))
        en = net.var(f"e{i}", bitlen(2 * p), domain=range(2 * p))
        tn = net.var(f"t{i}", 1, domain=range(2))
        zn = net.var(f"z{i}", bitlen((p + 1) // 2), domain=range((p + 1) // 2))
        qn = net.var(f"qh{i}", bitlen(s), domain=range(s))
        ainv = pow(al, -1, s)

        def hpred(v, al=al, be=be, hn=hn, en=en, qn=qn):
            return al * v[en] + be == v[hn] + v[qn] * s

        def hsolve(k, u, al=al, be=be, hn=hn, en=en, qn=qn, ainv=ainv):
            if set(u) == {en, qn} or set(u) == {en}:
                e = (k[hn] - be) * ainv % s
                q, r = divmod(al * e + be - k[hn], s)
                return [{en: e, qn: q}] if r == 0 else []
            if set(u) <= {hn, qn} and en in k:
                t = al * k[en] + be
                return [{hn: t % s, qn: t // s}]
            return None

        net.con(f"hash{i}", [hn, en, qn], hpred, hsolve, group=i, home=i)

        def epred(v, en=en, xn=xn, tn=tn):
            return v[en] == 2 * v[xn] + v[tn]

        def esolve(k, u, en=en, xn=xn, tn=tn):
            if en in k and set(u) <= {xn, tn}:
                return [{xn: k[en] >> 1, tn: k[en] & 1}]
            if en in u and xn in k and tn in k:
                return [{en: 2 * k[xn] + k[tn]}]
            if en in u and xn in k and tn in u:
                return [{en: 2 * k[xn] + t, tn: t} for t in (0, 1)]
            return None

        net.con(f"enc{i}", [en, xn, tn], epred, esolve, group=i)

        def ppred(v, yn=yn, zn=zn, tn=tn):
            return v[yn] == 2 * v[zn] + v[tn]

        def psolve(k, u, yn=yn, zn=zn, tn=tn):
            if yn in k and set(u) <= {zn, tn}:
                return [{zn: k[yn] >> 1, tn: k[yn] & 1}]
            return None

        net.con(f"par{i}", [yn, zn, tn], ppred, psolve, group=i)
        build_point(net, E, i, xn, yn, i)
        pts.append((xn, yn))
    S = pts[0]
    for k in range(1, m):
        if k < m - 1:
            S1 = (net.var(f"sx{k}", bitlen(p), domain=range(p)), net.var(f"sy{k}", bitlen(p), domain=range(p)))
        else:
            S1 = R
        build_add(net, E, k, pts[k], S, S1, k)
        S = S1
    return net


def s3_chain(E, m, Bx, xR):
    """Semaev x-only S3 chain on the box {x < Bx}: open x_i; auxiliary u_1..u_{m-2};
    S3(x0,x1,u1)=0, S3(u_{k-1},x_k,u_k)=0, S3(u_{m-2},x_{m-1},xR)=0; validity of each x_i.
    Group k holds val_k and the S3 vertex that introduces x_k. Not parsimonious."""
    p, a, b = E.p, E.a, E.b
    net = Net()
    net.p = p
    xs = []
    for i in range(m):
        xn = net.var(f"x{i}", bitlen(Bx), "open", domain=range(Bx))
        net.con(f"val{i}", [xn], lambda v, xn=xn: legendre(v[xn] ** 3 + a * v[xn] + b, p) >= 0, None, group=i)
        xs.append(xn)

    def s3con(name, v1, v2, v3, group):
        names = [t for t in (v1, v2, v3) if not isinstance(t, int)]
        g = lambda v, t: t if isinstance(t, int) else v[t]

        def pred(v):
            return sumpoly3(g(v, v1), g(v, v2), g(v, v3), a, b, p) == 0

        def solve(k, u):
            if len(u) != 1:
                return None
            w = u[0]
            f = lambda val: sumpoly3(*[(val if t == w else g(k, t)) for t in (v1, v2, v3)], a, b, p)
            f0, f1, f2 = f(0), f(1), f(2)
            A = (f2 - 2 * f1 + f0) * inv(2, p) % p
            B = (f1 - f0 - A) % p
            C = f0
            if A == 0:
                if B == 0:
                    return [{w: t} for t in range(p)] if C == 0 else []
                return [{w: (-C) * inv(B, p) % p}]
            D = (B * B - 4 * A * C) % p
            rts = set((-B + r) * inv(2 * A, p) % p for r in E.sqrt.get(D, []))
            return [{w: t} for t in rts]

        net.con(name, names, pred, solve, group=group)

    us = [net.var(f"u{k}", bitlen(p), domain=range(p)) for k in range(1, m - 1)]
    prev = xs[0]
    for k in range(1, m):
        nxt = us[k - 1] if k < m - 1 else xR
        s3con(f"s3_{k}", prev, xs[k], nxt, k)
        prev = nxt
    return net


def kaarelson_tree(E, Bx, R):
    """m = 4, balanced tree: S_a = P0 + P1 (group 0), S_b = P2 + P3 (group 1), S_a + S_b = R
    (group 2). Same identities as kaarelson_chain."""
    p = E.p
    net = Net()
    net.p = p
    pts = []
    for i in range(4):
        g = 0 if i < 2 else 1
        xn = net.var(f"x{i}", bitlen(Bx), "open", domain=range(Bx))
        sn = net.var(f"s{i}", 1, "open", domain=range(2))
        yn = net.var(f"y{i}", bitlen(p), domain=range(p))
        net.con(f"sgn{i}", [yn, sn], lambda v, yn=yn, sn=sn: v[sn] == (1 if v[yn] > (p - 1) // 2 else 0),
                lambda k, u, yn=yn, sn=sn: ([{sn: 1 if k[yn] > (p - 1) // 2 else 0}] if u == [sn] else None),
                group=g)
        build_point(net, E, i, xn, yn, g)
        pts.append((xn, yn))
    Sa = (net.var("sxa", bitlen(p), domain=range(p)), net.var("sya", bitlen(p), domain=range(p)))
    Sb = (net.var("sxb", bitlen(p), domain=range(p)), net.var("syb", bitlen(p), domain=range(p)))
    build_add(net, E, "a", pts[1], pts[0], Sa, 0)
    build_add(net, E, "b", pts[3], pts[2], Sb, 1)
    build_add(net, E, "r", Sb, Sa, R, 2)
    return net


def s3_chain_open_target(E, m, Bx):
    """s3_chain with x_R as an open word (R-oblivious version, for Theorem 2's requirement)."""
    p = E.p
    net = s3_chain(E, m, Bx, 0)
    xr = net.var("xR", bitlen(p), "open", domain=range(p))
    last = net.cons[-1]
    a, b = E.a, E.b
    prev, xk = last.vars[0], last.vars[1]
    net.cons.pop()

    def pred(v):
        return sumpoly3(v[prev], v[xk], v[xr], a, b, p) == 0

    def solve(k, u):
        if u == [xr]:
            f = lambda val: sumpoly3(k[prev], k[xk], val, a, b, p)
            f0, f1, f2 = f(0), f(1), f(2)
            A = (f2 - 2 * f1 + f0) * inv(2, p) % p
            B = (f1 - f0 - A) % p
            C = f0
            if A == 0:
                if B == 0:
                    return [{xr: t} for t in range(p)] if C == 0 else []
                return [{xr: (-C) * inv(B, p) % p}]
            D = (B * B - 4 * A * C) % p
            return [{xr: t} for t in set((-B + r) * inv(2 * A, p) % p for r in E.sqrt.get(D, []))]
        return None

    net.con("s3_last", [prev, xk, xr], pred, solve, group=m - 1)
    return net
