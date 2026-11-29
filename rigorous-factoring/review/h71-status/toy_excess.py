"""Record-excess test: subsample the public pool to a fraction of its size and measure
c = dim(Vbar/Wbar_*) (private directions not covered) and the (71) union-bound sum at
H = Wbar_*^perp, 2^c * (E 2^{dim W_* - dim W} - 1), with m0 = 5 * pool iid draws."""
import sys, importlib.util, random
spec = importlib.util.spec_from_file_location('toy', sys.argv[1]); toy = importlib.util.module_from_spec(spec)
sys.argv = [sys.argv[1], sys.argv[2]]; spec.loader.exec_module(toy)
rng = random.Random(7)
pub, priv, col = toy.run(250, 30, J=3, Bo=30, Ba=400, Br=1200, Pmax=3600, nprivate=400, raw=True)
def insert(b, v):
    while v:
        h = v.bit_length() - 1
        if h in b: v ^= b[h]
        else: b[h] = v; return True
    return False
cols = set()
for _, v in pub + [(0, w) for w in priv]:
    while v:
        b = v & -v; cols.add(b); v ^= b
print('pool', len(pub), 'private', len(priv), 'touched non-O columns', len(cols))
for frac in [0.10, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5, 0.7, 1.0]:
    sub = rng.sample(pub, int(frac * len(pub)))
    B = {}
    for _, v in sub: insert(B, v)
    r = len(B); c = 0
    for v in priv:
        if insert(B, v): c += 1
    acc = 0.0; miss = 0; T = 20
    for _ in range(T):
        Bw = {}
        for _ in range(5 * len(sub)): insert(Bw, sub[rng.randrange(len(sub))][1])
        d = r - len(Bw); acc += 2 ** d - 1; miss += d > 0
    print(f'records/cols={len(sub)/len(cols):.2f} rank_pub={r} c={c} '
          f'Pr(W!=W*)={miss/T:.2f} unionsum(H=W*perp)={(2**c)*acc/T:.3g}', flush=True)
