"""Make the configuration table (recorded/summary_all.md) from out/results.jsonl (latest record per config).
Usage: python3 -I summarize.py [results file in out/] [curves]"""
import os
import sys
import json

HERE = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(HERE, 'out', sys.argv[1] if len(sys.argv) > 1 else 'results.jsonl')
recs = {}
for line in open(path):
    r = json.loads(line)
    if 'error' in r:
        key = tuple(r['config'])
        recs[key] = r
        continue
    key = (r['p'], r['aE'], r['bE'], r['m'], r['s'], r['tau'], r['mode'])
    recs[key] = r
rows = sorted(recs.items(), key=lambda kv: (kv[0][3], kv[0][0], kv[0][1], kv[0][2], kv[0][4], kv[0][6]))
print('| p | curve | group | m | s | tau | switch | edges | max deg | seeds per target | targets | (seed, target) pairs checked | DP samples | chain tensor | hash tensor | result |')
print('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|')
npass = nfail = nerr = 0
for key, r in rows:
    if 'error' in r:
        nerr += 1
        print(f'| {key[0]} | a={key[1]} b={key[2]} | | {key[3]} | {key[4]} | {key[5]} | {key[6]} | | | | | | | | | ERROR {r["error"][:60]} |')
        continue
    n1, n2 = r['structure']
    grp = f'Z/{n2}' if n1 == 1 else f'Z/{n1} x Z/{n2}'
    ns = r['s'] * (r['s'] - 1)
    if r['seeds'] == 'all':
        seeds = f'all {ns}^{r["m"]}'
    elif r['m'] == 2:
        seeds = f'all {ns} x sample {r["seed_target_pairs_checked"] // r["targets"] // ns} of {ns}'
    else:
        seeds = f'sample {r["seed_target_pairs_checked"] // r["targets"]} of {ns}^{r["m"]}'
    res = 'PASS' if r['pass'] else 'FAIL'
    npass += r['pass']
    nfail += not r['pass']
    print(f'| {r["p"]} | y^2=x^3+{r["aE"]}x+{r["bE"]} | {grp} (#E={r["order"]}) | {r["m"]} | {r["s"]} | {r["tau"]} | {r["mode"]} | '
          f'{r["edges"]} | {r["max_degree"]} | {seeds} | {r["targets"]} (all of E) | {r["seed_target_pairs_checked"]} | {r["dp_samples"]} | '
          f'{"exact" if r["chain_tensor_ok"] else "WRONG"} | {"exact" if r["hash_tensor_ok"] else "WRONG"} | {res} |')
print()
print(f'configurations: {len(rows)}; PASS {npass}; FAIL {nfail}; ERROR {nerr}')
curves = {(k[0], k[1], k[2]) for k, r in rows if 'error' not in r and r['pass']}
noncyc = {(k[0], k[1], k[2]) for k, r in rows if 'error' not in r and r['pass'] and r['structure'][0] > 1}
print(f'distinct curves passing: {len(curves)} (non-cyclic group: {len(noncyc)})')

# compact per-curve table (stderr-free second section)
if len(sys.argv) > 2 and sys.argv[2] == 'curves':
    print()
    print('| p | curve | group | #E | configs | m tested | s tested | switch modes | seeds | result |')
    print('|---|---|---|---|---|---|---|---|---|---|')
    byc = {}
    for key, r in rows:
        if 'error' in r:
            continue
        byc.setdefault((r['p'], r['aE'], r['bE']), []).append(r)
    for (p, a, b), L in sorted(byc.items()):
        n1, n2 = L[0]['structure']
        grp = f'Z/{n2}' if n1 == 1 else f'Z/{n1} x Z/{n2}'
        ms = sorted({r['m'] for r in L})
        ss = sorted({r['s'] for r in L})
        modes = sorted({r['mode'] for r in L})
        sd = 'all' if all(r['seeds'] == 'all' for r in L) else ('all for m=2, s=' + str(min(ss)) if any(r['seeds'] == 'all' for r in L) else 'sampled')
        print(f'| {p} | y^2=x^3+{a}x+{b} | {grp} | {L[0]["order"]} | {len(L)} | {ms} | {ss} | {"/".join(modes)} | {sd} | '
              f'{"PASS" if all(r["pass"] for r in L) else "FAIL"} |')
