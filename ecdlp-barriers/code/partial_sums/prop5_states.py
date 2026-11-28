"""Barrier 3 (partial sums), publication round 2: simulate the fixed-target chains of Proposition 4.6
on the same three toy instances as prop5_check.py (same random seed and call sequence), and count
what each chain accepts.

Chains (state at bond j = a point; core j maps (state, P_j) to state + P_j):
  (orig)   states U_j = plain prefix sums of plain-sum solutions (the original construction), no
           genericity tests;
  (gen)    states U_j = prefix sums of generic solutions, no local genericity tests;
  (local)  states as in (gen), plus Kaarelson's local tests on (S_{k-1}, P_k) in every core.
A tuple is accepted iff every prefix sum lies in the state set of its bond and the full sum is R
(and, for (local), every local test passes).  Reported: accepted tuples, and accepted tuples that
are not generic solutions (false accepts).
Usage: python3 -I prop5_states.py SCRIPTDIR"""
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


def plain_prefixes(E, u):
    S, out = None, []
    for Q in u:
        S = E.add(S, Q)
        out.append(S)
    return out


rnd = random.Random(5)
E = prime_order_curve(1009, rnd)          # same calls as prop5_check.py (singleton case)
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
    solset = set(sol)
    allt = list(itertools.product(box, repeat=m))
    plain_sol = [u for u in allt if plain_prefixes(E, u)[-1] == R]
    U_orig = [{plain_prefixes(E, u)[j] for u in plain_sol} for j in range(m - 1)]
    U_gen = [{plain_prefixes(E, u)[j] for u in sol} for j in range(m - 1)]

    def accepts(u, U, local):
        pre = plain_prefixes(E, u)
        if pre[-1] != R:
            return False
        if any(pre[j] not in U[j] for j in range(m - 1)):
            return False
        if local and generic_sum(E, u) == "bad":
            return False
        return True

    rec = dict(p=p, m=m, generic_solutions=len(sol), plain_sum_tuples=len(plain_sol))
    for name, U, local in (("orig", U_orig, False), ("gen", U_gen, False), ("local", U_gen, True)):
        acc = [u for u in allt if accepts(u, U, local)]
        rec[f"{name}_accepts"] = len(acc)
        rec[f"{name}_false_accepts"] = sum(1 for u in acc if u not in solset)
        rec[f"{name}_misses"] = sum(1 for u in sol if not accepts(u, U, local))
    print(json.dumps(rec), flush=True)
