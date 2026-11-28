"""Barrier 3 (partial sums) committee revision: Proposition 5 under genericity.
(a) Astra's example: blocks {P},{P}, R = 2P. The U_j chain of the original Prop. 5 accepts
    (P,P), but Kaarelson's generic network value is 0 (doubling excluded).
(b) Repair: trie of solution prefixes. On Kaarelson-3.1 toy chains, compare per cut:
    distinct prefix sums of Sol (equal to the fixed-R rank for plain sums only; with a genericity
    predicate the rank can exceed it, see note Prop. 4.6), trie states (distinct prefixes of Sol),
    and false accepts of the original U_j chain."""
import itertools, json, random, sys
sys.path.insert(0, sys.argv[1])
from nets import *

def generic_sum(E, t):
    S = t[0]
    for P in t[1:]:
        if S is None or P is None or S[0] == P[0]:
            return "bad"
        S = E.add(S, P)
        if S is None:
            return "bad"
    return S

rnd = random.Random(5)
E = prime_order_curve(1009, rnd)
pts = E.points()
P = pts[3]
R = E.add(P, P)
Bx = P[0] + 1
net = kaarelson_chain(E, 2, Bx, R)
opens = [v.name for v in net.open_vars()]
# x-string of (P, P): x, sign bit
s = 1 if P[1] > (E.p - 1) // 2 else 0
W = len(net.enumerate(net.cons, {"x0": P[0], "s0": s, "x1": P[0], "s1": s}))
U1 = {P} & {E.add(R, E.neg(P))}
print(json.dumps(dict(case="Astra singleton blocks {P},{P}, R=2P", p=E.p, network_value=W,
                      original_U1=len(U1), original_chain_accepts=(E.add(P, P) == R and len(U1) == 1))))
out = []
for p, m in ((1009, 3), (1009, 4), (4099, 3)):
    E = prime_order_curve(p, rnd)
    pts = E.points()
    Bx = round(p ** (1 / m)) + (2 if m == 4 else 1)
    box = [Q for Q in pts if Q[0] < Bx]
    best = None
    for _ in range(15):
        t = [rnd.choice(box) for _ in range(m)]
        R = generic_sum(E, t)
        if R == "bad":
            continue
        sol = [u for u in itertools.product(box, repeat=m) if generic_sum(E, u) == R]
        if best is None or len(sol) > len(best[1]):
            best = (R, sol)
    R, sol = best
    for j in range(1, m):
        pref = set(u[:j] for u in sol)
        psums = set(generic_sum(E, u[:j]) if j > 1 else u[0] for u in sol)
        # original U_j chain: tuples whose plain prefix sums stay in U_j and end at R
        imL = [set() for _ in range(m + 1)]
        allt = list(itertools.product(box, repeat=m))
        rec = dict(p=p, m=m, cut=f"after block {j}", solutions=len(sol), prefix_sums=len(psums),
                   trie_states=len(pref))
        out.append(rec)
    # false accepts of the original construction (plain sums, no genericity)
    plain = 0
    for u in itertools.product(box, repeat=m):
        S = None
        for Q in u:
            S = E.add(S, Q)
        if S == R:
            plain += 1
    out.append(dict(p=p, m=m, plain_sum_tuples=plain, generic_solutions=len(sol),
                    original_chain_false_accepts=plain - len(sol)))
for r in out:
    print(json.dumps(r))
