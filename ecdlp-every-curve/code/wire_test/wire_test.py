"""Main test: Contract(N(S, R)) == X_R for the paper's Lemma 4.3, at wire level (2026-11-27).

For one configuration (curve p, aE, bE; m; prime s in [2p, 4p]; tau; switch mode):
 1. build the bit-level network N(S, R) with alpha_i, beta_i and R as OPEN words (pinning them to
    constants gives exactly the hard-coded network of Lemma 4.3);
 2. contract it EXACTLY by sparse variable elimination (contract.py), in the elimination order
    "internal edges of block 'chain' / of each block 'hash<i>' first, then the edges shared between
    blocks": block tables T_chain(x_i, y_i, R, boundary) and T_hash<i>(boundary, alpha_i, beta_i);
 3. last elimination step over the shared boundary edges, for every target R and every seed
    (all seeds when feasible, else a uniform sample): Contract(N(S,R)) = sum_k T_chain[k, R] prod_i T_hash<i>[k_i, S_i];
 4. compare with X_R computed by brute force from plain curve arithmetic (ec.py):
    (a) all seeds/targets via the membership matrix of F_i, (b) a sample through the independent
    dynamic programme ec.X_R;
 5. also compare the block tensors themselves with the intended relations (tensor-level check).

Usage: python3 -I wire_test.py p aE bE m s tau [mode] [max_seed_tuples]
"""
import os
import sys
import json
import time
import random
import itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from gadgets import build_decomposition, dbits
from contract import contract_block, column_values
import ec


class Flat:
    """Union of sparse tables over the same edge set (rows of different tables are disjoint because
    they differ on a pinned kept word)."""
    def __init__(self, parts):
        live = [T for T in parts if T.nrows() > 0]
        self.cols = sorted(set().union(*[set(T.cols) for T in live])) if live else []
        self._bits = {e: np.concatenate([T.bit(e) for T in live]) for e in self.cols}
        self.cnt = np.concatenate([T.cnt for T in live]) if live else np.zeros(0, np.int64)
        self.peak = max(T.peak for T in parts)

    def nrows(self):
        return len(self.cnt)

    def bit(self, e):
        return self._bits[e]


def run_config(p, aE, bE, m, s, tau, mode='gated', max_seed_tuples=25_000_000, sample_dp=300, rng_seed=1):
    t0 = time.time()
    res = {'p': p, 'aE': aE, 'bE': bE, 'm': m, 's': s, 'tau': tau, 'mode': mode}
    pts = ec.points(p, aE, bE)
    res['order'] = len(pts)
    res['structure'] = ec.structure(p, aE, bE)
    N, info = build_decomposition(p, aE, bE, m, s, tau, seed=None, R='open', mode=mode)
    st = N.stats()
    res.update(edges=st['edges'], vertices=st['vertices'], max_degree=st['max_degree'], d=info['d'], ds=info['ds'])
    blocks = {}
    for v, tg in enumerate(N.tag):
        blocks.setdefault(tg, []).append(v)
    d, ds = info['d'], info['ds']
    # ---- block contractions
    keep_chain = [e for w in info['x'] + info['y'] + list(info['R']) for e in w]
    t1 = time.time()
    Tc = contract_block(N, blocks['chain'], keep_chain)
    res['chain_peak_rows'] = int(Tc.peak)
    res['chain_rows'] = int(Tc.nrows())
    res['t_chain'] = round(time.time() - t1, 1)
    Th = []
    t1 = time.time()
    for i in range(m):
        # The open word alpha_i is split into its 2^ds values: each sub-contraction is the hash block
        # with alpha_i hard-coded (exactly Lemma 4.3's network); the union of the tables is the
        # tensor with alpha_i open.  beta_i stays open.
        keep = [e for w in (info['alpha'][i], info['beta'][i]) for e in w]
        parts = []
        for av in range(1 << ds):
            pins = {e: (av >> j) & 1 for j, e in enumerate(info['alpha'][i])}
            parts.append(contract_block(N, blocks[f'hash{i}'], keep, pins=pins))
        Th.append(Flat(parts))
    res['hash_peak_rows'] = int(max(T.peak for T in Th))
    res['hash_split'] = f'alpha split into {1 << ds} pinned sub-contractions per slot' 
    res['t_hash'] = round(time.time() - t1, 1)
    # ---- shared (boundary) edges between chain and hash<i>
    colc = set(Tc.cols)
    shared = []
    for i in range(m):
        sh = sorted(set(Th[i].cols) & colc)
        assert set(Th[i].cols) - colc == set(info['alpha'][i]) | set(info['beta'][i]), 'unexpected hash boundary'
        shared.append(sh)
    res['shared_bits_per_slot'] = [len(sh) for sh in shared]
    # origin decoding (only for the semantic tensor check, not for the contraction)
    orig = lambda e: N.origin.get(e, e)
    # ---- dense forms
    def key(T, sh):
        k = np.zeros(T.nrows(), dtype=np.int64)
        for j, e in enumerate(sh):
            k |= T.bit(e).astype(np.int64) << j
        return k
    ns = s * (s - 1)                      # seeds per slot: alpha in F_s^*, beta in F_s
    Ms = []
    for i in range(m):
        T = Th[i]
        k = key(T, shared[i])
        al, be = column_values(T, [info['alpha'][i], info['beta'][i]])
        Mi = np.zeros((1 << len(shared[i]), ns), dtype=np.float64)
        sel = (al >= 1) & (al < s) & (be < s)      # seed space F_s^* x F_s (pinning alpha_i, beta_i)
        np.add.at(Mi, (k[sel], (al[sel] - 1) * s + be[sel]), T.cnt[sel].astype(np.float64))
        Ms.append(Mi)
    kc = [key(Tc, shared[i]) for i in range(m)]
    iR, xR, yR = column_values(Tc, list(info['R']))
    xs = column_values(Tc, info['x'])
    ys = column_values(Tc, info['y'])
    # ---- tensor-level semantic check of the block tensors
    bad = []
    trip = lambda P: (1, 0, 0) if P is None else (0, P[0], P[1])
    got = {}
    for r in range(Tc.nrows()):
        kk = tuple((int(xs[i][r]), int(ys[i][r])) for i in range(m)) + ((int(iR[r]), int(xR[r]), int(yR[r])),)
        got[kk] = got.get(kk, 0) + int(Tc.cnt[r])
    affine = pts[1:]
    exp = set()
    for tup in itertools.product(affine, repeat=m):
        S = None
        for A in tup:
            S = ec.add(S, A, p, aE)
        exp.add(tuple(tup) + (trip(S),))
    extra = [k for k in got if k not in exp]
    missing = [k for k in exp if k not in got]
    multi = [(k, c) for k, c in got.items() if c != 1]
    res['chain_tensor_ok'] = not extra and not missing and not multi
    res['chain_tensor_detail'] = {'extra': extra[:5], 'missing': missing[:5], 'multi': multi[:5]}
    hash_ok = True
    for i in range(m):
        T = Th[i]
        pos = {}
        for j, e in enumerate(info['x'][i]):
            pos[e] = ('x', j)
        pos[info['y'][i][0]] = ('y0', 0)
        dec = [pos[orig(e)] for e in shared[i]]
        k = key(T, shared[i])
        al, be = column_values(T, [info['alpha'][i], info['beta'][i]])
        X = np.zeros(T.nrows(), dtype=np.int64)
        Y = np.zeros(T.nrows(), dtype=np.int64)
        for j, (nm, b) in enumerate(dec):
            bitj = (k >> j) & 1
            if nm == 'x':
                X |= bitj << b
            else:
                Y |= bitj
        code = ((X * 2 + Y) * s + al) * s + be
        okmult = bool((T.cnt == 1).all()) and len(np.unique(code)) == len(code) and bool((al < s).all()) and bool((be < s).all())
        XX, YY, AA, BB = np.meshgrid(np.arange(1 << d), np.arange(2), np.arange(s), np.arange(s), indexing='ij')
        E = 2 * XX + YY
        want = (E < s) & (((AA * E + BB) % s) < tau)
        ecode = np.sort((((XX * 2 + YY) * s + AA) * s + BB)[want])
        okh = okmult and np.array_equal(np.sort(code), ecode)
        hash_ok &= okh
    res['hash_tensor_ok'] = bool(hash_ok)
    # ---- per-target, per-seed comparison Contract(N(S,R)) vs X_R
    # brute-force membership matrix of F_i (independent of the network): rows = affine points
    encs = np.array([ec.enc(P) for P in affine], dtype=np.int64)
    A_ = np.repeat(np.arange(1, s), s)
    B_ = np.tile(np.arange(s), s - 1)
    Fmem = (((encs[:, None] * A_[None, :] + B_[None, :]) % s) < tau).astype(np.float64)  # |affine| x ns
    pidx = {P: j for j, P in enumerate(affine)}
    targets = pts
    rng = random.Random(rng_seed)
    all_seeds = ns ** m <= max_seed_tuples
    res['seeds'] = 'all' if all_seeds else 'sample'
    res['seed_tuples_per_target'] = ns ** m if all_seeds else None
    mismatches = []
    nchecked = 0
    if not all_seeds:
        K = max(1, max_seed_tuples // (ns if m == 2 else ns * ns) // 4)
        samp = [[rng.randrange(ns) for _ in range(m - 1)] for _ in range(K)]
    for R in targets:
        tR = trip(R)
        rowsel = (iR == tR[0]) & (xR == tR[1]) & (yR == tR[2])
        # wire side: C_R[k_1..k_m]
        shape = tuple(1 << len(sh) for sh in shared)
        C = np.zeros(shape, dtype=np.float64)
        np.add.at(C, tuple(kc[i][rowsel] for i in range(m)), Tc.cnt[rowsel].astype(np.float64))
        # brute side: B_R[A_1..A_m] = [sum A_i = R], over affine points
        if m == 2:
            Bm = np.zeros((len(affine), len(affine)))
            for j, A1 in enumerate(affine):
                A2 = ec.add(R, None if A1 is None else (A1[0], (-A1[1]) % p), p, aE)
                if A2 is not None:
                    Bm[j, pidx[A2]] = 1
            if all_seeds:
                W = Ms[0].T @ C @ Ms[1]
                X = Fmem.T @ Bm @ Fmem
                diff = np.argwhere(W != X)
                nchecked += W.size
            else:
                W = Ms[0].T @ C
                X = Fmem.T @ Bm
                cols = np.array([t[0] for t in samp])
                W = W @ Ms[1][:, cols]
                X = X @ Fmem[:, cols]
                diff = [(int(a), int(cols[b])) for a, b in np.argwhere(W != X)]
                nchecked += W.size
            for a, b in list(diff)[:3]:
                mismatches.append({'R': R, 'seed_index': (int(a), int(b))})
        elif m >= 4:
            # m >= 4: sampled seed tuples, wire side summed over the chain rows, brute side by ec.X_R
            rows = np.nonzero(rowsel)[0]
            for _ in range(200):
                sidx = [rng.randrange(ns) for _ in range(m)]
                v = Tc.cnt[rows].astype(np.float64)
                for i in range(m):
                    v = v * Ms[i][kc[i][rows], sidx[i]]
                wire = int(v.sum())
                seed = [(j // s + 1, j % s) for j in sidx]
                bf = ec.X_R(p, aE, bE, R, seed, s, tau, pts)
                nchecked += 1
                if wire != bf:
                    mismatches.append({'R': R, 'seed': seed, 'wire': wire, 'brute': bf})
        else:
            # m == 3: contract over sampled seed triples
            Bt = np.zeros((len(affine),) * 3)
            for j1, A1 in enumerate(affine):
                for j2, A2 in enumerate(affine):
                    S2 = ec.add(A1, A2, p, aE)
                    A3 = ec.add(R, None if S2 is None else (S2[0], (-S2[1]) % p), p, aE)
                    if A3 is not None:
                        Bt[j1, j2, pidx[A3]] = 1
            if all_seeds:
                W = np.einsum('abc,ai,bj,ck->ijk', C, Ms[0], Ms[1], Ms[2], optimize=True)
                X = np.einsum('abc,ai,bj,ck->ijk', Bt, Fmem, Fmem, Fmem, optimize=True)
                diff = np.argwhere(W != X)
                nchecked += W.size
            else:
                W1 = np.einsum('abc,ai->ibc', C, Ms[0])
                X1 = np.einsum('abc,ai->ibc', Bt, Fmem)
                diff = []
                for (j2, j3) in samp:
                    w = np.einsum('ibc,b,c->i', W1, Ms[1][:, j2], Ms[2][:, j3])
                    x = np.einsum('ibc,b,c->i', X1, Fmem[:, j2], Fmem[:, j3])
                    nchecked += len(w)
                    for a in np.nonzero(w != x)[0][:3]:
                        diff.append((int(a), j2, j3))
            for t in list(diff)[:3]:
                mismatches.append({'R': R, 'seed_index': tuple(int(u) for u in t)})
    res['targets'] = len(targets)
    res['seed_target_pairs_checked'] = int(nchecked)
    # ---- independent DP cross-check on random seeds (ec.X_R, no matrices) against the wire contraction
    dp_bad = 0
    for _ in range(sample_dp):
        sidx = [rng.randrange(ns) for _ in range(m)]
        seed = [(j // s + 1, j % s) for j in sidx]
        R = rng.choice(targets)
        tR = trip(R)
        rowsel = (iR == tR[0]) & (xR == tR[1]) & (yR == tR[2])
        wire = 0.0
        for r in np.nonzero(rowsel)[0]:
            v = float(Tc.cnt[r])
            for i in range(m):
                v *= Ms[i][kc[i][r], sidx[i]]
            wire += v
        if int(wire) != ec.X_R(p, aE, bE, R, seed, s, tau, pts):
            dp_bad += 1
            mismatches.append({'R': R, 'seed': seed, 'wire': wire, 'dp': ec.X_R(p, aE, bE, R, seed, s, tau, pts)})
    res['dp_samples'] = sample_dp
    res['dp_mismatches'] = dp_bad
    res['mismatches'] = [str(x) for x in mismatches[:10]]
    res['n_mismatch'] = len(mismatches)
    res['pass'] = bool(res['chain_tensor_ok'] and res['hash_tensor_ok'] and not mismatches)
    res['t_total'] = round(time.time() - t0, 1)
    return res


if __name__ == '__main__':
    a = sys.argv[1:]
    p, aE, bE, m, s, tau = map(int, a[:6])
    mode = a[6] if len(a) > 6 else 'gated'
    mx = int(a[7]) if len(a) > 7 else 25_000_000
    r = run_config(p, aE, bE, m, s, tau, mode, mx)
    print(json.dumps(r, default=str))
