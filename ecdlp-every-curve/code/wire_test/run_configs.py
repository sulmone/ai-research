"""Driver: run wire_test.run_config over the configuration list in parallel; append JSON lines to
out/results.jsonl.  Usage: python3 -I run_configs.py [workers] [filter]   (filter: 'small' | 'large' | 'all' | 'extra')"""
import os
import sys
import json
import time
import traceback
import multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ec

HERE = os.path.dirname(os.path.abspath(__file__))

# (p, aE, bE): cyclic curves and curves with a non-cyclic group (Z/n1 x Z/n2, n1 > 1)
CURVES = [
    (5, 0, 1), (5, 1, 1), (5, 1, 0), (5, 4, 0),
    (7, 0, 5), (7, 3, 1), (7, 3, 0), (7, 0, 1), (7, 0, 2),
    (11, 0, 1), (11, 1, 6), (11, 2, 0), (11, 1, 9),
    (13, 0, 2), (13, 2, 1), (13, 4, 0), (13, 7, 0), (13, 0, 5),
    (17, 0, 1), (17, 1, 3), (17, 6, 3), (17, 1, 0),
    (19, 0, 2), (19, 1, 0), (19, 0, 5), (19, 2, 0),
    (23, 0, 1), (23, 1, 4), (23, 1, 2),
    (29, 0, 1), (29, 4, 9), (29, 4, 7), (29, 1, 0),
    (31, 1, 0), (31, 1, 19), (31, 0, 11), (31, 0, 1), (31, 1, 11),
]


def primes_in(p):
    return [q for q in range(2 * p, 4 * p + 1) if ec.is_prime(q)]


def configs(which='all'):
    out = []
    for (p, a, b) in CURVES:
        ss = primes_in(p)
        s1, s2 = ss[0], ss[-1]
        out.append((p, a, b, 2, s1, max(1, s1 // 3), 'gated'))
        out.append((p, a, b, 2, s2, max(1, s2 // 2), 'gated'))
    for (p, a, b) in CURVES:
        if p <= 7:
            s1 = primes_in(p)[0]
            out.append((p, a, b, 3, s1, max(1, s1 // 2), 'gated'))
    for (p, a, b) in [(5, 0, 1), (5, 1, 0), (7, 0, 5), (7, 3, 0), (11, 2, 0), (11, 0, 1), (13, 0, 5)]:
        s1 = primes_in(p)[0]
        out.append((p, a, b, 2, s1, max(1, s1 // 3), 'product'))
    if which == 'extra':
        out = []
        for (p, a, b) in CURVES:
            s1 = primes_in(p)[0]
            if p in (11, 13):
                out.append((p, a, b, 3, s1, max(1, s1 // 2), 'gated'))
            if p <= 7:
                out.append((p, a, b, 4, s1, max(1, (2 * s1) // 3), 'gated'))
                out.append((p, a, b, 2, s1, 1, 'gated'))         # tau = 1 (tiny factor bases)
                out.append((p, a, b, 2, s1, s1, 'gated'))        # tau = s (F_i = all of E \ O)
            if p == 5:
                out.append((p, a, b, 5, s1, max(1, (2 * s1) // 3), 'gated'))
        out.sort(key=lambda c: (c[3], c[0]))
        return out
    if which == 'small':
        out = [c for c in out if c[0] <= 13]
    elif which == 'large':
        out = [c for c in out if c[0] > 13]
    # cheapest first (m = 2 small p first, so the >= 20 configuration criterion is met early)
    out.sort(key=lambda c: (c[3], c[0], c[6] != 'gated'))
    return out


def work(c):
    from wire_test import run_config
    t = time.time()
    try:
        r = run_config(*c)
    except Exception as ex:
        r = {'config': c, 'error': repr(ex), 'trace': traceback.format_exc()[-2000:]}
    r['wall'] = round(time.time() - t, 1)
    return r


if __name__ == '__main__':
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else min(8, os.cpu_count() or 1)
    which = sys.argv[2] if len(sys.argv) > 2 else 'all'
    cs = configs(which)
    path0 = os.path.join(HERE, 'out', 'results.jsonl')
    done = set()
    if os.path.exists(path0):
        for line in open(path0):
            r = json.loads(line)
            if 'error' not in r:
                done.add((r['p'], r['aE'], r['bE'], r['m'], r['s'], r['tau'], r['mode']))
    cs = [c for c in cs if tuple(c) not in done]      # resume: skip configurations already recorded
    print(f'{len(cs)} configurations, {workers} workers', flush=True)
    path = os.path.join(HERE, 'out', 'results.jsonl')
    with mp.get_context('fork').Pool(workers, maxtasksperchild=1) as pool:
        for r in pool.imap_unordered(work, cs):
            with open(path, 'a') as f:
                f.write(json.dumps(r, default=str) + '\n')
            print(r.get('p'), r.get('aE'), r.get('bE'), r.get('m'), r.get('s'), r.get('mode'),
                  'PASS' if r.get('pass') else ('ERROR ' + r.get('error', '') if 'error' in r else 'FAIL'),
                  r.get('wall'), flush=True)
