"""Exact level profiles at L = 16 from the exhaustive data of pinned_exhaustive.py (run it first, a = 4).
ell_X(t) is the 2-adic content of the fully pinned packet polynomial F_X(t + alpha z); ell_X(i) below is its
minimum over the nodes t of level v2(t) = i.  Prints and asserts the numbers used in the paper:
 (a) recovery maps that read only nodes of level < u':  max_X min_{i<u'} 2^i ell_X(i) = 79 (u'=1, states
     0x5555 and 0xaaaa) and 35 (u'=2,3,4, e.g. state 0x5747);
 (b) recovery maps that read any nodes:  max_X min_{i<=4} 2^i ell_X(i) = 35, attained by 0x5747 with level
     profile (35, 18, 17, 6, 9); 0x5555 has profile (79, 1, 2, 4, 8);
 (c) the half-and-half mixture of 0x5555 and 0xaaaa has least odd-node average content 79.5 = L(a+1) - 1/2,
     which dual_check.py shows no mixture of fully pinned packets exceeds.
Run (from out/): uv run --no-project --with numpy python -I ../level_profiles.py"""
import sys
import numpy as np

a, L = 4, 16
lev = np.load('pinned_levels_a4.npz')
lev = [lev[f'lev{i}'].astype(np.int64) for i in range(a + 1)]
z = np.load('pinned_centers_a4.npz')
C, V = list(z['centers']), z['cont'].astype(np.int64)
ok = True


def prof(x):
    return tuple(int(lev[i][x]) for i in range(a + 1))


for name in ('0x5555', '0xaaaa', '0x5747'):
    print(f'state {name}: level minima (i = 0..4) {prof(int(name, 16))}; content at t = -16: {int(V[int(name, 16), C.index(-16)])}')
want_a = {1: 79, 2: 35, 3: 35, 4: 35}
for u in range(1, a + 1):
    sc = np.min(np.stack([lev[i] * 2 ** i for i in range(u)]), axis=0)
    best = int(sc.max())
    print(f"(a) u'={u}: max_X min_(i<u') 2^i ell_X(i) = {best}; K = L^2/(u' * {best}) = {L * L}/{u * best}")
    ok &= best == want_a[u]
sc = np.min(np.stack([lev[i] * 2 ** i for i in range(a + 1)]), axis=0)
best = int(sc.max())
arg = [hex(int(s)) for s in np.flatnonzero(sc == best)]
print(f'(b) all levels: max_X min_(i<=4) 2^i ell_X(i) = {best}, attained by {len(arg)} states, e.g. {arg[:6]}')
ok &= best == 35 and '0x5747' in arg and prof(0x5747) == (35, 18, 17, 6, 9) and prof(0x5555) == (79, 1, 2, 4, 8)
odd = [j for j, t in enumerate(C) if t % 2]
mix = min((V[0x5555, j] + V[0xaaaa, j]) / 2 for j in odd)
print(f'(c) half 0x5555, half 0xaaaa: least odd-node average content {mix} (L(a+1) - 1/2 = {L * (a + 1) - 0.5})')
ok &= mix == L * (a + 1) - 0.5
print('CHECK level_profiles: ' + ('PASS' if ok else 'FAIL'))
sys.exit(0 if ok else 1)
