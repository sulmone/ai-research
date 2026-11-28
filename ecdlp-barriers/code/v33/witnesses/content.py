"""Independent exact contents ell_X(t) of fully pinned one-packet states (package C, paper sec. 1.3 and 3.3).

Definition implemented (package C, paper sec. 1.3, 3.3; code/L16/pinned_content.py docstring):
  L = 2^a, alpha = 2L, S = {-L..L-1}, C(T) = prod_{q in S} (T - q),
  W_{xy}(T) = C(T) / (C'(0) (T - (y - x))),  x, y in {0..L-1},
  F_X(T) = prod_{x: X_x=1} (W X)_x  *  prod_{x: X_x=0} (1 - (W X)_x),   (W X)_x = sum_{y in X} W_{xy}(T),
  ell_X(t) = min 2-adic valuation of the coefficients in z of F_X(t + alpha z)
           = sum over rows x of the content of the row factor (Gauss lemma over Z_(2)).

Method (method A, product form, no division):
  For d != t:  W_{0,d}(t+alpha z) = c_t * beta_d * z * prod_{s in S, s != t, d} (1 + beta_s z)
  For d == t:  W_{0,t}(t+alpha z) = c_t * prod_{s in S, s != t} (1 + beta_s z)
  with beta_s = alpha/(t-s) (a 2-adic integer of valuation >= 1) and c_t = C'(t)/C'(0) (a 2-adic unit).
  This is the plain factorisation prod_{s != d}(t - s + alpha z) / C'(0), with the factor s = t equal to alpha z.
  Every coefficient of z^k (k >= 1) in any row factor is a sum of products of k numbers beta, so it has
  valuation >= k.  Hence work in (Z/2^K)[z]/(z^K): coefficients k < K are exact mod 2^K, coefficients k >= K
  have valuation >= K.  A row content computed < K is exact; a row whose K coefficients all vanish mod 2^K is
  flagged and recomputed with a larger K (Python big ints).
  The products prod_{s != t,d} are formed as prefix * suffix products (no inverse power series).
"""
import sys
import numpy as np

K64 = 64
U64 = np.uint64


def v2(n):
    n = abs(int(n))
    return (n & -n).bit_length() - 1 if n else 10 ** 9


def beta_mod(a, t, s, K):
    L = 2 ** a
    d = t - s
    v = v2(d)
    o = d >> v  # odd, signed (arithmetic shift keeps sign)
    assert o % 2 != 0 and (o << v) == d and v <= a
    return ((1 << (a + 1 - v)) * pow(o, -1, 1 << K)) % (1 << K)


def unit_ct(a, t, K):
    L = 2 ** a
    S = range(-L, L)
    num = 1
    for s in S:
        if s != t:
            num *= (t - s)
    den = 1
    for s in S:
        if s != 0:
            den *= (0 - s)
    e1, e2 = v2(num), v2(den)
    assert e1 == e2, "C'(t)/C'(0) not a unit"
    return ((num >> e1) * pow(den >> e2, -1, 1 << K)) % (1 << K)


def polymul_trunc_u64(A, B, K):
    """A, B: (n, K) uint64 -> (n, K) product mod (2^64, z^K)."""
    out = np.zeros_like(A)
    for j in range(K):
        out[:, j:] += A[:, j:j + 1] * B[:, :K - j]
    return out


def entry_table_u64(a, t, K=K64):
    """Q[d + L - 1] = W_{0,d}(t + alpha z) / c_t mod (2^64, z^K), for d in -(L-1)..L-1; and c_t mod 2^64."""
    assert K == 64
    L = 2 ** a
    S = [s for s in range(-L, L) if s != t]
    n = len(S)
    betas = np.array([beta_mod(a, t, s, 64) for s in S], dtype=U64)
    pre = np.zeros((n + 1, K), dtype=U64)
    pre[0, 0] = 1
    for i in range(n):
        pre[i + 1] = pre[i]
        pre[i + 1, 1:] += betas[i] * pre[i, :-1]
    suf = np.zeros((n + 1, K), dtype=U64)
    suf[n, 0] = 1
    for i in range(n - 1, -1, -1):
        suf[i] = suf[i + 1]
        suf[i, 1:] += betas[i] * suf[i + 1, :-1]
    U = pre[n].copy()
    idx = {s: i for i, s in enumerate(S)}
    ds = list(range(-(L - 1), L))
    Q = np.zeros((len(ds), K), dtype=U64)
    others = [d for d in ds if d != t]
    ii = np.array([idx[d] for d in others])
    prodx = polymul_trunc_u64(pre[ii], suf[ii + 1], K)  # prod_{s != t, d} (1 + beta_s z)
    bd = betas[ii][:, None]
    sh = np.zeros_like(prodx)
    sh[:, 1:] = prodx[:, :-1] * bd
    for k, d in enumerate(others):
        Q[d + L - 1] = sh[k]
    if t in ds:
        Q[t + L - 1] = U
    ct = unit_ct(a, t, 64)
    return Q, U64(ct)


def low_bit_val(arr, K):
    """min 2-adic valuation over last axis of uint64 array; K if all zero."""
    a_ = arr.astype(U64)
    low = a_ & (~a_ + U64(1))
    val = np.full(a_.shape, K, dtype=np.int64)
    nz = a_ != 0
    # exact bit position of an isolated bit
    lv = low[nz]
    pos = np.zeros(lv.shape, dtype=np.int64)
    for b in range(64):
        pos[(lv >> U64(b)) & U64(1) == U64(1)] = b
    val[nz] = pos
    return val.min(axis=-1)


def contents_bits(a, bits, t, return_rows=False):
    """bits: (n, L) array of 0/1. Returns total content per state (n,), flags (n,) number of capped rows."""
    L = 2 ** a
    Q, ct = entry_table_u64(a, t)
    bitsu = bits.astype(U64)
    n = bits.shape[0]
    tot = np.zeros(n, dtype=np.int64)
    capped = np.zeros(n, dtype=np.int64)
    rows = np.zeros((n, L), dtype=np.int64)
    one = np.zeros(K64, dtype=U64); one[0] = 1
    for x in range(L):
        Mx = Q[np.arange(L) - x + L - 1]  # (L, K) rows y = 0..L-1
        R = (bitsu @ Mx) * ct  # (n, K) mod 2^64
        f = np.where(bits[:, x:x + 1] == 1, R, one[None, :] - R)
        c = low_bit_val(f, K64)
        rows[:, x] = c
        capped += (c >= K64)
        tot += c
    if return_rows:
        return tot, capped, rows
    return tot, capped


def row_content_bigint(a, X, t, x, K):
    """Recompute one row with Python ints mod 2^K (used for flagged rows)."""
    L = 2 ** a; mod = 1 << K
    S = [s for s in range(-L, L) if s != t]
    betas = {s: beta_mod(a, t, s, K) for s in S}
    ct = unit_ct(a, t, K)
    acc = [0] * K
    for y in X:
        d = y - x
        p = [1] + [0] * (K - 1)
        for s in S:
            if s == d:
                continue
            b = betas[s]
            for k in range(K - 1, 0, -1):
                p[k] = (p[k] + b * p[k - 1]) % mod
        if d != t:
            p = [0] + [(betas[d] * c) % mod for c in p[:-1]]
        acc = [(u + w) % mod for u, w in zip(acc, p)]
    acc = [(ct * c) % mod for c in acc]
    if x not in X:
        acc = [(-c) % mod for c in acc]; acc[0] = (acc[0] + 1) % mod
    vals = [v2(c) for c in acc if c]
    return min(vals) if vals else K


def contents_set(a, X, ts, verbose=True):
    L = 2 ** a
    bits = np.zeros((1, L), dtype=np.int64)
    for y in X:
        bits[0, y] = 1
    out = {}
    for t in ts:
        tot, cap, rows = contents_bits(a, bits, t, return_rows=True)
        r = rows[0].copy()
        flagged = [x for x in range(L) if r[x] >= K64]
        for x in flagged:
            K = 128
            while True:
                c = row_content_bigint(a, set(X), t, x, K)
                if c < K:
                    break
                K *= 2
            r[x] = c
        out[t] = (int(r.sum()), flagged, r)
        if verbose:
            print(f"  t={t}: ell={int(r.sum())} flagged_rows={flagged} max_row={int(r.max())}", flush=True)
    return out
