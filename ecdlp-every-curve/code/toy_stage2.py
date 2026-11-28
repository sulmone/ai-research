# Toy check of generalized Prop 4.1: shift by P, modulus Mlab, anchor c.
# Solution set of (4.1')+(4.2') computed by brute force (numpy).
import itertools, random, sys
import numpy as np

def run(n1, n2, P, Q, Mlab, c, sizes, seed):
    G = [(a, b) for a in range(n1) for b in range(n2)]
    add = lambda u, v: ((u[0]+v[0]) % n1, (u[1]+v[1]) % n2)
    nz = [g for g in G if g != (0, 0)]
    rnd = random.Random(seed)
    for _ in range(5000):
        F = [rnd.sample(nz, s) for s in sizes]
        coords = [(i, A) for i, Fi in enumerate(F) for A in Fi]
        idx = {ca: k for k, ca in enumerate(coords)}
        N0 = len(coords); N = N0 + 2
        tuples = []
        for X in itertools.product(*[list(itertools.product(Fi, Fi)) for Fi in F]):
            cnt = [0]*N; v = (0, 0)
            for i, (a, b) in enumerate(X):
                cnt[idx[(i, a)]] += 1; cnt[idx[(i, b)]] += 1
                v = add(add(v, a), b)
            tuples.append((v, tuple(cnt)))
        reps = {}
        for v, cnt in tuples: reps.setdefault(v, cnt)
        if len(reps) == len(G): break
    else:
        return None
    rows, rhs = [], []
    # (4.1'): y_{N0+1} = c ; y_j - Lambda(U(j)) = 0
    e = [0]*N; e[N0] = 1; rows.append(e); rhs.append(c)
    targets = [A for (_, A) in coords] + [P, Q]
    for j, A in enumerate(targets):
        r = [-x for x in reps[A]]; r[j] += 1; rows.append(r); rhs.append(0)
    # (4.2'): Lambda(Y)-Lambda(X) = c whenever val(Y)=val(X)+P
    byval = {}
    for v, cnt in tuples: byval.setdefault(v, set()).add(cnt)
    diffs = set()
    for v, cs in byval.items():
        for cx in cs:
            for cy in byval[add(v, P)]:
                diffs.add(tuple(a-b for a, b in zip(cy, cx)))
    for d in diffs: rows.append(list(d)); rhs.append(c)
    A = np.array(rows, dtype=np.int64) % Mlab; bvec = np.array(rhs, dtype=np.int64) % Mlab
    sols = []
    for chunk in itertools.islice(iter(lambda: None, 0), 1):
        pass
    S = []
    grid = np.array(list(itertools.product(range(Mlab), repeat=N-3)), dtype=np.int64)
    for head in itertools.product(range(Mlab), repeat=3):
        ys = np.hstack([np.tile(np.array(head, dtype=np.int64), (len(grid), 1)), grid])
        ok = np.all((ys @ A.T - bvec) % Mlab == 0, axis=1)
        S.extend(ys[ok].tolist())
    S = np.array(S, dtype=np.int64).reshape(-1, N)
    return N0, len(diffs), S

def order(g, n1, n2):
    t, v = 1, g
    while v != (0, 0):
        v = ((v[0]+g[0]) % n1, (v[1]+g[1]) % n2); t += 1
    return t

cases = [c for c in [
    (4, 1, (2, 0), "Z/4, P=2 (non-summand)", [2, 2]),
    (2, 2, (1, 0), "Z/2xZ/2, P=(1,0) (summand, non-cyclic)", [2, 2]),
    (6, 1, (2, 0), "Z/6, P=2 (r=3,h=2, gcd 1)", [2, 2]),
    (8, 1, (4, 0), "Z/8, P=4 (non-summand)", [2, 2]),
    (4, 2, (2, 0), "Z/4xZ/2, P=(2,0) (non-summand)", [2, 3]),
    (4, 2, (0, 1), "Z/4xZ/2, P=(0,1) (summand)", [2, 3]),
    (3, 3, (1, 0), "Z/3xZ/3, P=(1,0) (summand, non-cyclic)", [2, 3]),
    (9, 1, (3, 0), "Z/9, P=3 (non-summand)", [2, 3]),
] if c[0]*c[1] >= int(sys.argv[1])]
def is_summand(P, n1, n2, r):
    """<P> is a direct summand iff some hom psi(x,y)=a x + b y mod r has psi(P)=1."""
    return any((a*P[0] + b*P[1]) % r == 1 % r for a in range(r) for b in range(r)
               if (n1*a) % r == 0 and (n2*b) % r == 0)

failures = []
for n1, n2, P, name, sizes in cases:
    M = n1*n2; r = order(P, n1, n2)
    summ = is_summand(P, n1, n2, r)
    print("==", name, "M=%d r=%d" % (M, r))
    sub = []
    v = (0, 0)
    for t in range(r): sub.append((v, t)); v = ((v[0]+P[0]) % n1, (v[1]+P[1]) % n2)
    outside = [g for g in [(a, b) for a in range(n1) for b in range(n2)] if g not in dict(sub)]
    for label, Mlab, c in [("paper-as-is Mlab=r,c=1", r, 1), ("Mlab=M,c=1", M, 1), ("Mlab=M,c=M/r", M, M//r)]:
        res_all = []
        for Q, t in sub:
            out = run(n1, n2, P, Q, Mlab, c, sizes, seed=1)
            if out is None: res_all.append("nocover"); continue
            N0, nd, S = out
            if len(S) == 0: res_all.append("infeasible"); continue
            yQ = set(int(s[N0+1]) for s in S)
            good = all((yq % c == 0) and ((yq//c) % r == t) for yq in yQ) if Mlab == M else all(yq % r == t for yq in yQ)
            res_all.append("ok(%d sols)" % len(S) if good else "WRONG yQ=%s t=%d" % (sorted(yQ), t))
        msg = "; ".join(res_all)
        allok = all(x.startswith("ok") for x in res_all)
        allinf = all(x == "infeasible" for x in res_all)
        expect_ok = summ if label.startswith("paper") else (label == "Mlab=M,c=M/r")
        if any(x.startswith("WRONG") or x == "nocover" for x in res_all) or not (allok if expect_ok else allinf):
            failures.append((name, label, msg))
        if outside:
            Q = outside[0]
            N0, nd, S = run(n1, n2, P, Q, Mlab, c, sizes, seed=1)
            if len(S):
                # does any solution pass verification [yQ/c]P = Q ?
                def mul(k): return ((k*P[0]) % n1, (k*P[1]) % n2)
                passes = any(int(s[N0+1]) % c == 0 and mul(int(s[N0+1])//c) == Q for s in S)
                msg += " | Q outside <P>: %d sols, verification passes for some: %s" % (len(S), passes)
                if passes:
                    failures.append((name, label, "false verification for Q outside <P>"))
            else:
                msg += " | Q outside <P>: infeasible"
        print("  ", label, ":", msg)
print("CHECK toy_stage2:", "PASS" if not failures else "FAIL %r" % failures,
      "- unmodified system feasible exactly in the summand cases; anchored system feasible and correct in all cases")
sys.exit(0 if not failures else 1)
