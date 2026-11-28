"""Barrier 3 (partial sums) validation: solvers vs brute force, and network values vs brute-force counts."""
import itertools, random, sys
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else ".")
from nets import *

def generic_ok(E, tup, R):
    """Kaarelson genericity: every step a chord addition, no partial sum O."""
    S = tup[0]
    for P in tup[1:]:
        if S is None or P is None or S[0] == P[0]:
            return False
        S = E.add(S, P)
    return S == R

def full_weights(net, opens):
    W = {}
    for vals in itertools.product(*[net.vars[o].domain for o in opens]):
        fixed = dict(zip(opens, vals))
        n = len(net.enumerate(net.cons, fixed))
        if n:
            W[vals] = n
    return W

rnd = random.Random(11)
for p in (67, 101):
    E = prime_order_curve(p, rnd)
    pts = E.points()
    print(f"p={p} curve a={E.a} b={E.b} order={E.order}")
    for m in (2, 3):
        Bx = max(3, round(p ** (1 / m)) + 2)
        box = [P for P in pts if P[0] < Bx]
        # pick R with several decompositions
        best = None
        for R in rnd.sample(pts, 15):
            c = sum(1 for t in itertools.product(box, repeat=m) if generic_ok(E, t, R))
            if best is None or c > best[1]:
                best = (R, c)
        R, cnt = best
        net = kaarelson_chain(E, m, Bx, R)
        bad = check_solvers(net, trials=60, rnd=rnd)
        opens = [v.name for v in net.open_vars()]
        W = full_weights(net, opens)
        print(f"  Kaarelson chain m={m} Bx={Bx}: solver mismatches={bad}; network total={sum(W.values())}, "
              f"brute generic decompositions={cnt}, max weight={max(W.values()) if W else 0}")
        # Bochum index model
        s = next(q for q in range(2 * p, 4 * p + 1) if is_prime(q))
        tau = max(2, round(s * (E.order ** (1 / m)) * 1.5 / E.order))
        seeds = [(rnd.randrange(1, s), rnd.randrange(s)) for _ in range(m)]
        enc = lambda P: 2 * P[0] + (P[1] & 1)
        F = [[P for P in pts if (al * enc(P) + be) % s < tau] for (al, be) in seeds]
        cntB = sum(1 for t in itertools.product(*F) if generic_ok(E, t, R))
        for model in ("index",):
            netB = bochum_chain(E, m, seeds, s, tau, R, model)
            badB = check_solvers(netB, trials=40, rnd=rnd)
            WB = full_weights(netB, [v.name for v in netB.open_vars()])
            print(f"  Bochum {model} m={m} s={s} tau={tau} |F_i|={[len(f) for f in F]}: solver mismatches={badB}; "
                  f"network total={sum(WB.values())}, brute generic decompositions={cntB}, max weight={max(WB.values()) if WB else 0}")
        # S3 chain
        if m >= 3:
            net3 = s3_chain(E, m, Bx, R[0])
            bad3 = check_solvers(net3, trials=60, rnd=rnd)
            W3 = full_weights(net3, [v.name for v in net3.open_vars()])
            # brute: x-tuples (valid) with some sign pattern giving x(sum) = x(R) and chains
            xs = sorted(set(P[0] for P in box))
            ref = {}
            for xt in itertools.product(range(Bx), repeat=m):
                if not all(legendre(x ** 3 + E.a * x + E.b, p) >= 0 for x in xt):
                    continue
                # count u-chains by brute force
                cnt3 = 0
                for us in itertools.product(range(p), repeat=m - 2):
                    seq = [xt[0]] + list(us)
                    ok = sumpoly3(xt[0], xt[1], (us[0] if m > 2 else R[0]), E.a, E.b, p) == 0
                    for k in range(2, m):
                        prev = us[k - 2]
                        nxt = us[k - 1] if k < m - 1 else R[0]
                        ok = ok and sumpoly3(prev, xt[k], nxt, E.a, E.b, p) == 0
                    if ok:
                        cnt3 += 1
                if cnt3:
                    ref[xt] = cnt3
            print(f"  S3 chain m={m}: solver mismatches={bad3}; network weights equal brute force: {W3 == ref}; "
                  f"support={len(W3)}, total={sum(W3.values())}, weight histogram={sorted(set(W3.values()))}")
