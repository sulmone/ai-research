"""Size of the built network N(S,R) (no contraction): edges, vertices, max degree vs m and b."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gadgets import build_decomposition, dbits
import ec
def first_curve(p):
    for b in range(1, p):
        if ec.nonsingular(p, 1, b): return 1, b
def sprime(p):
    return [q for q in range(2*p, 4*p+1) if ec.is_prime(q)][0]
print('p b(=d) m s edges vertices maxdeg edges/(m*b^2)')
for p in [5, 13, 31, 61, 127, 251]:
    a, b = first_curve(p); s = sprime(p)
    for m in ([2, 3, 4, 6] if p in (31,) else [2]):
        N, info = build_decomposition(p, a, b, m, s, s // 3, seed=[(1, 0)] * m, R=(1, 0, 0))
        st = N.stats(); d = info['d']
        print(p, d, m, s, st['edges'], st['vertices'], st['max_degree'], round(st['edges'] / (m * d * d), 1), flush=True)
