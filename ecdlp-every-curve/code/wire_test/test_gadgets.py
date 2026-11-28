"""Sub-gadget check: every gadget, built at bit level, is contracted EXACTLY with its interface words
open.  The resulting sparse tensor must be exactly the 0/1 indicator of the intended relation over ALL
interface bit assignments (absent rows = tensor entry 0): no missing tuple, no extra tuple, every
count == 1 (parsimony).

Usage: python3 -I test_gadgets.py [p ...]     (default: 5 7)
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
from gadgets import (BTN2, add, less, is_zero, gated_eq, mul, add_mod, mul_mod, ModP, curve_eq,
                     valid_point, zero_test, point_add, dbits, pad, const_word)
from contract import contract_all, column_values
import ec


def table_dict(T, words):
    vals = column_values(T, words)
    out = {}
    for r in range(T.nrows()):
        key = tuple(int(v[r]) for v in vals)
        out[key] = out.get(key, 0) + int(T.cnt[r])
    return out


def check(name, N, words, expected):
    """expected: set of tuples of word values (the relation).  N already built (not finalized)."""
    t0 = time.time()
    N.finalize()
    keep = [e for w in words for e in w]
    T = contract_all(N, keep)
    got = table_dict(T, words)
    extra = {k: c for k, c in got.items() if k not in expected}
    missing = [k for k in expected if k not in got]
    multi = {k: c for k, c in got.items() if c != 1}
    ok = not extra and not missing and not multi
    st = N.stats()
    print(f'{"PASS" if ok else "FAIL"} {name:34s} |rel|={len(expected):6d} edges={st["edges"]:6d} '
          f'maxdeg={st["max_degree"]} peak={T.peak} {time.time() - t0:.1f}s', flush=True)
    if not ok:
        print('   extra', list(extra.items())[:5], 'missing', missing[:5], 'multi', list(multi.items())[:5])
    return ok


def run(p):
    d = dbits(p)
    ok = True
    D = range(1 << d)
    # Lemma 2
    N = BTN2(); a, b = N.word(d), N.word(d); z = add(N, a, b)
    ok &= check(f'L2 add d={d}', N, [a, b, z], {(x, y, x + y) for x in D for y in D})
    N = BTN2(); a, b = N.word(d), N.word(d); less(N, a, b)
    ok &= check(f'L2 less d={d}', N, [a, b], {(x, y) for x in D for y in D if x < y})
    N = BTN2(); a = N.word(d); is_zero(N, a)
    ok &= check(f'L2 zero d={d}', N, [a], {(0,)})
    N = BTN2(); sg = N.word(1); a, b = N.word(d), N.word(d); gated_eq(N, sg[0], a, b)
    ok &= check(f'L2 gated_eq d={d}', N, [sg, a, b],
                {(s, x, y) for s in (0, 1) for x in D for y in D if s == 0 or x == y})
    # multiplier (Theorem 3 stand-in)
    N = BTN2(); a, b = N.word(d), N.word(d); z = mul(N, a, b)
    ok &= check(f'schoolbook mul d={d}', N, [a, b, z], {(x, y, x * y) for x in D for y in D})
    N = BTN2(); a = N.word(d); z = mul(N, a, a)
    ok &= check(f'schoolbook square d={d}', N, [a, z], {(x, x * x) for x in D})
    # Lemma 8
    Q = range(p)
    N = BTN2(); x, y, z = N.word(d), N.word(d), N.word(d); add_mod(N, x, y, z, p)
    ok &= check(f'L8 add_mod p={p}', N, [x, y, z], {(u, v, (u + v) % p) for u in Q for v in Q})
    N = BTN2(); x, y, z = N.word(d), N.word(d), N.word(d); mul_mod(N, x, y, z, p)
    ok &= check(f'L8 mul_mod p={p}', N, [x, y, z], {(u, v, (u * v) % p) for u in Q for v in Q})
    N = BTN2(); x, z = N.word(d), N.word(d); mul_mod(N, x, x, z, p)
    ok &= check(f'L8 mul_mod square p={p}', N, [x, z], {(u, (u * u) % p) for u in Q})
    # Corollary 2 pieces
    M = ModP(BTN2(), p, d); a = M.W(); zt, omz = zero_test(M, a)
    ok &= check(f'C2 zero_test p={p}', M.N, [a, zt], {(u, int(u == 0)) for u in Q})
    curves = curves_for(p)
    for (aE, bE) in curves:
        pts = ec.points(p, aE, bE)
        M = ModP(BTN2(), p, d); x, y = M.W(), M.W(); curve_eq(M, x, y, aE, bE)
        ok &= check(f'C1 curve_eq p={p} a={aE} b={bE}', M.N, [x, y], {P for P in pts[1:]})
        M = ModP(BTN2(), p, d); P = (M.W(), M.W(), M.W()); valid_point(M, P, aE, bE)
        exp = {(1, 0, 0)} | {(0, X, Y) for (X, Y) in pts[1:]}
        ok &= check(f'C2 valid_point p={p} a={aE} b={bE}', M.N, list(P), exp)
        trip = lambda A: (1, 0, 0) if A is None else (0, A[0], A[1])
        exp = {trip(A) + trip(B) + trip(ec.add(A, B, p, aE)) for A in pts for B in pts}
        for mode in ('gated', 'product'):
            M = ModP(BTN2(), p, d)
            P1, P2, P3 = [(M.W(), M.W(), M.W()) for _ in range(3)]
            point_add(M, P1, P2, P3, aE, bE, mode=mode)
            ok &= check(f'C2 point_add[{mode}] p={p} a={aE} b={bE}', M.N, list(P1 + P2 + P3), exp)
    # Lemma 4.3 hash slot (enc by wires, Lemma 8 mul and add mod s, Lemma 2 comparison with tau)
    for s in [q for q in range(2 * p, 4 * p + 1) if ec.is_prime(q)][:2]:
        ds = dbits(s)
        for tau in sorted({1, max(1, s // 3), s}):
            N = BTN2()
            x, y0 = N.word(d), N.word(1)
            encw = pad(N, y0 + x, ds)
            al, be = N.word(ds), N.word(ds)
            t = N.word(ds); mul_mod(N, al, encw, t, s)
            h = N.word(ds); add_mod(N, t, be, h, s)
            less(N, h, const_word(N, tau, ds))
            exp = {(X, Y, A, B) for X in D for Y in (0, 1) for A in range(s) for B in range(s)
                   if 2 * X + Y < s and (A * (2 * X + Y) + B) % s < tau}
            ok &= check(f'L4.3 hash slot p={p} s={s} tau={tau}', N, [x, y0, al, be], exp)
    return ok


def curves_for(p):
    """One cyclic curve and one non-cyclic curve (if any) for the toy prime."""
    out, cyc, non = [], None, None
    for aE in range(p):
        for bE in range(p):
            if not ec.nonsingular(p, aE, bE):
                continue
            n1, n2 = ec.structure(p, aE, bE)
            if n1 == 1 and cyc is None and n2 > 4:
                cyc = (aE, bE)
            if n1 > 1 and non is None:
                non = (aE, bE)
    return [c for c in (cyc, non) if c]


if __name__ == '__main__':
    ps = [int(a) for a in sys.argv[1:]] or [5, 7]
    allok = True
    for p in ps:
        allok &= run(p)
    print('ALL PASS' if allok else 'SOME FAIL')
    sys.exit(0 if allok else 1)
