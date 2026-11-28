"""Barrier 3 (partial sums) Theorem 3 check: random d-regular multigraphs (configuration model, loops rejected) on N
vertices; second adjacency eigenvalue lambda_2; Cheeger's easy bound h >= (d - lambda_2)/2."""
import json, sys
import numpy as np
rng = np.random.default_rng(5)
out = []
for d in (8, 10):
    for N in (500, 2000, 4000):
        while True:
            stubs = np.repeat(np.arange(N), d)
            rng.shuffle(stubs)
            e = stubs.reshape(-1, 2)
            if np.all(e[:, 0] != e[:, 1]):
                break
        A = np.zeros((N, N))
        for u, v in e:
            A[u, v] += 1
            A[v, u] += 1
        ev = np.sort(np.linalg.eigvalsh(A))[::-1]
        rec = dict(d=d, N=N, edges=int(N * d // 2), lambda1=round(float(ev[0]), 3), lambda2=round(float(ev[1]), 3),
                   ramanujan_bound=round(2 * (d - 1) ** 0.5, 3), cheeger_h_lower=round((d - float(ev[1])) / 2, 3))
        print(json.dumps(rec), flush=True)
        out.append(rec)
json.dump(out, open(sys.argv[1], "w"), indent=1)
