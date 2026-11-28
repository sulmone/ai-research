"""Cross-check without open words or block split: build the literal hard-coded network N(S, R)
(alpha_i, beta_i and R pinned as public constants, exactly as in Lemma 4.3), contract the WHOLE
network in one sweep to a single number, and compare with the brute-force X_R.
Usage: python3 -I monolithic.py [samples_per_config]"""
import os
import sys
import json
import random
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gadgets import build_decomposition
from contract import contract_all
import ec

K = int(sys.argv[1]) if len(sys.argv) > 1 else 40
CONF = [(5, 0, 1, 2, 11, 3), (5, 1, 0, 2, 13, 4), (5, 4, 0, 3, 11, 5), (7, 0, 2, 2, 17, 5), (7, 3, 0, 2, 23, 11),
        (11, 2, 0, 2, 23, 7), (13, 0, 5, 2, 29, 9), (13, 7, 0, 2, 29, 9)]
if len(sys.argv) > 2 and sys.argv[2] == 'large':
    CONF = [(17, 0, 1, 2, 37, 12), (19, 0, 5, 2, 41, 13), (23, 1, 2, 2, 47, 15), (29, 4, 7, 2, 59, 19),
            (31, 0, 1, 2, 67, 22), (31, 0, 11, 2, 113, 37), (11, 1, 9, 3, 23, 11)]
rng = random.Random(7 if len(sys.argv) <= 2 else 8)
tot = bad = nonzero = 0
for (p, a, b, m, s, tau) in CONF:
    pts = ec.points(p, a, b)
    t0 = time.time()
    cb = 0
    for _ in range(K):
        seed = [(rng.randrange(1, s), rng.randrange(s)) for _ in range(m)]
        R = rng.choice(pts)
        Rw = (1, 0, 0) if R is None else (0, R[0], R[1])
        N, info = build_decomposition(p, a, b, m, s, tau, seed=seed, R=Rw)
        T = contract_all(N, ())
        got = T.total()
        want = ec.X_R(p, a, b, R, seed, s, tau, pts)
        tot += 1
        nonzero += want > 0
        if got != want:
            bad += 1
            cb += 1
            print('MISMATCH', json.dumps({'p': p, 'a': a, 'b': b, 'm': m, 's': s, 'tau': tau, 'seed': seed, 'R': R,
                                          'contract': got, 'X_R': want}), flush=True)
    print(f'p={p} y^2=x^3+{a}x+{b} m={m} s={s} tau={tau}: {K} hard-coded networks, mismatches {cb}, '
          f'{time.time() - t0:.0f}s', flush=True)
print(f'TOTAL {tot} hard-coded networks contracted whole; X_R > 0 in {nonzero}; mismatches {bad}')
