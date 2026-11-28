"""Compare a fresh out/results.jsonl with recorded/results.jsonl on every deterministic field.
Exit 0 only if both files hold the same 132 configurations, every fresh configuration PASSes,
and no deterministic field differs (timings and peak-row statistics are ignored).
Usage: python3 -I compare.py [fresh] [recorded]"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FIELDS = ['order', 'structure', 'edges', 'vertices', 'max_degree', 'd', 'ds', 'chain_rows', 'shared_bits_per_slot',
          'chain_tensor_ok', 'chain_tensor_detail', 'hash_tensor_ok', 'seeds', 'seed_tuples_per_target', 'targets',
          'seed_target_pairs_checked', 'dp_samples', 'dp_mismatches', 'n_mismatch', 'pass']


def load(path):
    out = {}
    for line in open(path):
        r = json.loads(line)
        if 'error' in r:
            out[tuple(r['config'])] = {'error': r['error']}
            continue
        out[(r['p'], r['aE'], r['bE'], r['m'], r['s'], r['tau'], r['mode'])] = r
    return out


fresh = load(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'out', 'results.jsonl'))
rec = load(sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, 'recorded', 'results.jsonl'))
bad = []
if set(fresh) != set(rec):
    bad.append(f'configuration sets differ: {len(fresh)} fresh, {len(rec)} recorded')
for k in sorted(set(fresh) & set(rec)):
    f, r = fresh[k], rec[k]
    if 'error' in f:
        bad.append(f'{k}: fresh run raised {f["error"]}')
        continue
    if not f['pass']:
        bad.append(f'{k}: fresh run FAILS')
    for fld in FIELDS:
        if f.get(fld) != r.get(fld):
            bad.append(f'{k}: field {fld} differs: fresh {f.get(fld)!r}, recorded {r.get(fld)!r}')
ok = [v for v in fresh.values() if v.get('pass')]
print(f'configurations: fresh {len(fresh)}, recorded {len(rec)}; fresh PASS {len(ok)}; '
      f'all-seed {sum(1 for v in ok if v["seeds"] == "all")}; '
      f'curves {len({k[:3] for k in fresh})} (non-cyclic {len({k[:3] for k, v in fresh.items() if v.get("structure", [1])[0] != 1})}); '
      f'(seed, target) pairs checked {sum(v["seed_target_pairs_checked"] for v in ok)}')
for b in bad[:20]:
    print('MISMATCH', b)
print('CHECK wire_test: ' + ('PASS (all deterministic fields equal the recorded run)' if not bad else f'FAIL ({len(bad)} problems)'))
sys.exit(0 if not bad else 1)
