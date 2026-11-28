"""Exact 2-adic contents of fully pinned one-packet networks (A = B = indicator of state X, so F(0) = 1).
F_X(T) = prod_{X_x=1} (W X)_x * prod_{X_x=0} (1 - (W X)_x);  cont F_X(t+alpha z) = sum_x cont(row factor) (Gauss lemma).
Row local polynomials are computed exactly (integer arithmetic), reduced mod 2^K; contents >= K are flagged (cap).
Usage: python3 -I pinned_content.py a [--exhaustive] """
import sys, itertools
import numpy as np
from fractions import Fraction as Fr

def v2(n):
    n = abs(int(n)); return (n & -n).bit_length() - 1 if n else 10**9

def local_entry_polys(a, K):
    """P[t][d] = coefficients (mod 2^K, as int64 array len 2L) of W_{0,d}(t + alpha z), d = y - x in [-(L-1), L-1].
    Exact: C(t + alpha z) is expanded once per t and divided exactly by (t - d + alpha z)."""
    L = 2 ** a; S = list(range(-L, L)); al = 2 * L; mod = 1 << K
    Cp0 = 1
    for s in S:
        if s: Cp0 *= -s
    e0 = v2(Cp0); odd0 = Cp0 >> e0
    inv = pow(odd0 % mod, -1, mod)
    P = {}
    for t in S:
        if t == 0: continue
        full = [1]
        for q in S:
            new = [0] * (len(full) + 1)
            for k, c in enumerate(full): new[k] += c * (t - q); new[k + 1] += c * al
            full = new
        P[t] = {}
        for d in range(-(L - 1), L):
            c0 = t - d; n = len(full) - 1          # divide full (degree n = 2L) by c0 + al z
            q = [0] * n; rem = list(full)
            for k in range(n, 0, -1):
                qk = rem[k] // al; assert qk * al == rem[k]
                q[k - 1] = qk; rem[k] -= qk * al; rem[k - 1] -= qk * c0
            assert rem[0] == 0
            out = []
            for c in q:
                if c == 0: out.append(0); continue
                assert v2(c) >= e0, ("non-integral", t, d)
                out.append(((c >> e0) * inv) % mod)
            P[t][d] = np.array(out, dtype=np.int64)
    return P

def contents_for_states(a, states, K=40, centers=None):
    """states: int array of bitmasks. Returns dict t -> array of total contents (capped info) and cap flag array."""
    L = 2 ** a
    bits = ((states[:, None] >> np.arange(L)[None, :]) & 1).astype(np.int64)   # (n, L)
    return contents_for_bits(a, bits, K, centers)

def contents_for_bits(a, bits, K=40, centers=None):
    L = 2 ** a; mod = 1 << K; mask = mod - 1
    P = local_entry_polys(a, K)
    states = bits[:, 0]
    res = {}; capped = np.zeros(len(states), dtype=bool)
    if centers is None: centers = [t for t in range(-L, L) if t]
    def cont(arr):  # arr (n, 2L) int64 mod 2^K -> min valuation per row, K if all zero
        a_ = arr & mask
        low = a_ & (-a_)
        val = np.where(a_ == 0, K, np.log2(np.where(low == 0, 1, low)).round().astype(np.int64))
        return val.min(axis=1)
    for t in centers:
        tot = np.zeros(len(states), dtype=np.int64)
        for x in range(L):
            Mx = np.stack([P[t][y - x] for y in range(L)])     # (L, 2L)
            row = (bits @ Mx) & mask                            # (n, 2L)  sums < L*2^K fits
            one = np.zeros(2 * L, dtype=np.int64); one[0] = 1
            rowf = np.where(bits[:, x:x + 1] == 1, row, (one[None, :] - row) & mask)
            c = cont(rowf)
            capped |= (c >= K)
            tot += c
        res[t] = tot
    return res, capped

def pattern_states(a):
    L = 2 ** a; out = {}
    out['INT-A alternating'] = sum(1 << x for x in range(0, L, 2))
    for u in range(1, a + 1):
        m = 2 ** u
        R = {r for r in range(m) if bin(r).count('1') % 2 == 0}
        out[f'INT-T u={u}'] = sum(1 << x for x in range(L) if x % m in R)
    out['single slot {0}'] = 1
    for i in range(1, a):
        out[f'block bit{i}=0'] = sum(1 << x for x in range(L) if not (x >> i) & 1)
        out[f'alt at scale 2^{i} (x = 0 mod 2^{i+1})'] = sum(1 << x for x in range(L) if x % (2 ** (i + 1)) == 0)
        out[f'x mod 2^{i+1} < 2^{i} shifted'] = sum(1 << x for x in range(L) if (x + 2 ** (i - 1)) % (2 ** (i + 1)) < 2 ** i)
    out['all ones'] = (1 << L) - 1
    return out

if __name__ == '__main__':
    a = int(sys.argv[1]); L = 2 ** a
    K = 40
    pats = pattern_states(a)
    names = list(pats)
    st = np.array([pats[n] for n in names], dtype=np.int64)
    res, cap = contents_for_states(a, st, K)
    print(f"L={L} a={a}: per-level minimum content of named pinned states (cap K={K}; capped={cap.any()})")
    for k, n in enumerate(names):
        prof = [min(res[t][k] for t in res if v2(t) == i) for i in range(a + 1)]
        print(f"  {n:22s} X={pats[n]:#x}  min content by level i=0..{a}: {prof}")
    if '--exhaustive' in sys.argv:
        allst = np.arange(1 << L, dtype=np.int64)
        res, cap = contents_for_states(a, allst, K)
        print(f"exhaustive over all {1<<L} states, capped rows: {cap.sum()}")
        lev = {i: np.min(np.stack([res[t] for t in res if v2(t) == i]), axis=0) for i in range(a + 1)}
        for i in range(a + 1):
            best = lev[i].max(); arg = np.flatnonzero(lev[i] == best)
            print(f"  level i={i}: max over X of min_{{v2(t)=i}} content = {best}, attained by {len(arg)} states, e.g. {[hex(int(s)) for s in arg[:6]]}")
        # joint: max over X of min over levels i<u of content / (L/2^i)  (normalised by D_t)
        for u in range(1, a + 1):
            sc = np.min(np.stack([lev[i] * (2 ** i) for i in range(u)]), axis=0)   # content * 2^i = content*L/D
            best = sc.max(); arg = np.flatnonzero(sc == best)
            print(f"  u'={u}: max_X min_{{i<u'}} 2^i*content_i = {best} (states {len(arg)}, e.g. {hex(int(arg[0]))}: profile {[int(lev[i][arg[0]]) for i in range(a+1)]})")
        np.savez_compressed(f"pinned_levels_a{a}.npz", **{f"lev{i}": lev[i] for i in lev})
