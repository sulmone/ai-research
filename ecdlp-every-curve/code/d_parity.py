"""CHECK d (improvement 1, parity).  Run: uv run --no-project --with numpy --with cypari2 python3 -I d_parity.py
Source claims (NOT computed): proposal by reviewer Astra (idea 1): with L=(n)tau/s, L^m/n=1/4+o(1), n=|G|-1:
   mu >= (1-1/n) L^m/n,  E[X(X-1)] <= mu (L+1)^m/n,  Pr[X=1] >= E[X]-E[X(X-1)] >= 3/16-o(1).
Hash (Bochum v0.2 sec 3.2): enc(A)=2x+(y mod 2), prime s in [2p,4p] (we take the least prime >= 2p),
   H_i(z)=(alpha_i z+beta_i) mod s, alpha_i in F_s^*, beta_i in F_s, F_i={A != O : H_i(enc A) < tau}.
Computed here: for m=2,3, per curve, X(R) for every R in G over many uniform seeds.
Hand-checkable expected values: Lemma 9 gives Pr[A in F_i] = tau/s exactly, so E[X(R)] = N_R (tau/s)^m with
   N_R = #{(A_1..A_m) nonidentity, sum R}.  For m=2: N_R = n-1 for R != O (A_1 != O, A_1 != R), N_O = n (A_2=-A_1).
   The script asserts these.  Identity 1[X=1] >= X(2-X) holds pointwise (X=0,1,2,3 -> 0,1,0,-3).
Parity descent: code = (t_1..t_m), t_i=H_i(enc A_i) in [0,tau), w=ceil(log2 tau) bits per field.
"""
import sys, os, math, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from multiprocessing import Pool
from curve import Curve, select_curves, next_prime, verify_card_pari

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "out")
T_STAT = 30000      # seeds for statistics
T_DESC = 3000       # seeds (all targets) for the parity descent
NPROC = int(os.environ.get("NPROC", min(14, os.cpu_count() or 1)))  # results do not depend on NPROC (per-task seeds)


def tuple_counts(c, m):
    """N_R: number of m-tuples of nonidentity points with sum R (exact, by convolution)."""
    M = c.M
    cur = np.zeros(M, dtype=np.int64)
    cur[1:] = 1
    base = cur.copy()
    for _ in range(m - 1):
        nxt = np.zeros(M, dtype=np.int64)
        for i in range(M):
            if cur[i]:
                for j in range(1, M):
                    nxt[c.ADD[i, j]] += cur[i]
        cur = nxt
    return cur


def decomps(c, Fs, m):
    """dict R -> list of tuples (point indices) in F_1 x..x F_m with sum R."""
    out = {}
    for tup in itertools.product(*Fs):
        r = 0
        for a in tup:
            r = int(c.ADD[r, a])
        out.setdefault(r, []).append(tup)
    return out


def run(task):
    h, p, M, q, a, b, struct, two, m, seedno = task
    c = Curve(p, a, b)
    assert c.M == M
    rng = np.random.default_rng(1000 * seedno + m)
    s = next_prime(2 * p)
    n = M - 1
    Ltarget = (n / 4.0) ** (1.0 / m)
    tau = max(1, int(round(Ltarget * s / n)))
    rho = tau / s
    L = n * rho
    Nr = tuple_counts(c, m)
    mu_exact = Nr * rho ** m
    mu_lb = (1 - 1 / n) * L ** m / n
    ex2_bound_coef = (L + 1) ** m / n
    P = c.prime_order_generator(q, rng)
    sub = {0}
    for k in range(1, q):
        sub.add(c.mul(k, P))
    assert len(sub) == q
    inside = np.array([i in sub for i in range(M)])
    wbits = max(1, math.ceil(math.log2(tau))) if tau > 1 else 1
    pts_enc = np.array([0] + [c.enc(i) for i in range(1, M)])
    # accumulators per seed
    cls = {"in": inside, "out": ~inside}
    per = {k: dict(f1=[], x=[], x2=[], ident=[]) for k in cls}
    desc = dict(targets=0, odd=0, odd_valid=0, odd_unique=0, odd_multi=0, odd_multi_valid=0,
                even=0, even_rejected=0, even_multi=0, one_child_odd_viol=0, queries=0, bad=0)
    for t in range(T_STAT):
        al = rng.integers(1, s, size=m)
        be = rng.integers(0, s, size=m)
        Fs, Hs = [], []
        for i in range(m):
            H = (al[i] * pts_enc + be[i]) % s
            Hs.append(H)
            Fs.append([j for j in range(1, M) if H[j] < tau])
        D = decomps(c, Fs, m)
        X = np.zeros(M, dtype=np.int64)
        for r, lst in D.items():
            X[r] = len(lst)
        for k, mask in cls.items():
            if mask.any():
                xs = X[mask]
                per[k]["f1"].append(np.mean(xs == 1))
                per[k]["x"].append(np.mean(xs))
                per[k]["x2"].append(np.mean(xs * (xs - 1)))
                per[k]["ident"].append(np.mean(xs * (2 - xs)))  # E[X-X(X-1)] <= Pr[X=1] pointwise
        if t < T_DESC:
            for R in range(M):
                lst = D.get(R, [])
                desc["targets"] += 1
                codes = [sum(int(Hs[i][tup[i]]) << (wbits * (m - 1 - i)) for i in range(m)) for tup in lst]
                nb = wbits * m

                def oracle(prefix_val, plen):  # parity of #decomps whose code extends the prefix
                    desc["queries"] += 1
                    return sum(1 for cd in codes if (cd >> (nb - plen)) == prefix_val) & 1
                X_R = len(lst)
                if oracle(0, 0) == 0:
                    desc["even"] += 1
                    desc["even_rejected"] += 1  # root test rejects; descent not entered
                    if X_R >= 2:
                        desc["even_multi"] += 1
                    assert X_R % 2 == 0
                    continue
                desc["odd"] += 1
                desc["odd_unique" if X_R == 1 else "odd_multi"] += 1
                pre = 0
                for plen in range(nb):
                    o0 = oracle(pre << 1, plen + 1)
                    o1 = oracle((pre << 1) | 1, plen + 1)
                    if o0 + o1 != 1:
                        desc["one_child_odd_viol"] += 1
                    pre = (pre << 1) | (1 if o1 else 0)
                # decode code -> points by inverting hash; verify
                ts = [(pre >> (wbits * (m - 1 - i))) & ((1 << wbits) - 1) for i in range(m)]
                ok = True
                tup = []
                for i in range(m):
                    cand = [j for j in Fs[i] if Hs[i][j] == ts[i]]
                    if len(cand) != 1:
                        ok = False
                        break
                    tup.append(cand[0])
                if ok:
                    r = 0
                    for a_ in tup:
                        r = int(c.ADD[r, a_])
                    ok = (r == R) and all(tup[i] in Fs[i] for i in range(m))
                if ok:
                    desc["odd_valid"] += 1
                    if X_R >= 2:
                        desc["odd_multi_valid"] += 1
                else:
                    desc["bad"] += 1
    res = dict(h=h, p=p, a=a, b=b, M=M, q=q, struct=struct, m=m, s=s, tau=tau, wbits=wbits, L=L,
               Lm_over_n=L ** m / n, mu_lb=mu_lb, ex2coef=ex2_bound_coef,
               bound=mu_lb * (1 - ex2_bound_coef), desc=desc,
               Nr_check=(int(Nr[1]), int(Nr[0])), n=n, T=T_STAT)
    for k in cls:
        if not per[k]["f1"]:
            continue
        f1 = np.array(per[k]["f1"]); x = np.array(per[k]["x"]); x2 = np.array(per[k]["x2"])
        idn = np.array(per[k]["ident"])
        mk = cls[k]
        mu_cls = float(mu_exact[mk].mean())
        res[k] = dict(ntargets=int(mk.sum()), f1=f1.mean(), f1_se=f1.std(ddof=1) / math.sqrt(len(f1)),
                      EX=x.mean(), EX_se=x.std(ddof=1) / math.sqrt(len(x)),
                      EX2=x2.mean(), EX2_se=x2.std(ddof=1) / math.sqrt(len(x2)),
                      mu_exact=mu_cls, ex2_bound=mu_cls * ex2_bound_coef,
                      ident=idn.mean(), ident_ok=bool(f1.mean() >= idn.mean() - 1e-12))
    return res


def main():
    t0 = time.time()
    sel, rows = select_curves()
    os.makedirs(DATA, exist_ok=True)
    with open(os.path.join(DATA, "d_curves_all.tsv"), "w") as f:
        f.write("cofactor\tp\tM\tq\tn_curves_with_this_p_M\tfirst_(a,b)\n")
        for (h, p, M, q, nab, abl) in rows:
            f.write(f"{h}\t{p}\t{M}\t{q}\t{nab}\t{abl[0]}\n")
    tasks = []
    for k, (h, p, M, q, a, b, st, two, nab) in enumerate(sel):
        for m in (2, 3):
            tasks.append((h, p, M, q, a, b, st, two, m, k))
    pari_ok = [verify_card_pari(Curve(t[1], t[4], t[5])) for t in sel]
    print("PARI ellcard agrees with enumerated order on selected curves:", pari_ok)
    with Pool(NPROC) as pool:
        results = pool.map(run, tasks, chunksize=1)
    L = []
    npass = nfail = 0
    desc_tot = {}
    with open(os.path.join(DATA, "d_parity_table.tsv"), "w") as f:
        f.write("h\tp\ta\tb\tM\tq\tstruct\tm\ts\ttau\tL\tL^m/n\tclass\tntargets\temp_Pr[X=1]\tse\t"
                "finite_bound\t3/16\tPASS_vs_finite\tinfo_vs_3/16\tE[X]\tse\tmu_lb\tmu_exact\tE[X]>=mu_lb-3se\t"
                "E[X(X-1)]\tse\tbound_exact_mu\tE2<=bound+3se\tidentity_ok\n")
        for r in results:
            for k in ("in", "out"):
                if k not in r:
                    continue
                d = r[k]
                p1 = d["f1"] >= r["bound"] - 3 * d["f1_se"]
                p2 = d["EX"] >= r["mu_lb"] - 3 * d["EX_se"]
                p3 = d["EX2"] <= d["ex2_bound"] + 3 * d["EX2_se"]
                ok = p1 and p2 and p3 and d["ident_ok"]
                npass += ok
                nfail += (not ok)
                info = "above" if d["f1"] >= 3 / 16 else "below"
                f.write(f"{r['h']}\t{r['p']}\t{r['a']}\t{r['b']}\t{r['M']}\t{r['q']}\t{r['struct']}\t{r['m']}\t{r['s']}\t"
                        f"{r['tau']}\t{r['L']:.3f}\t{r['Lm_over_n']:.4f}\t{k}\t{d['ntargets']}\t{d['f1']:.4f}\t{d['f1_se']:.4f}\t"
                        f"{r['bound']:.4f}\t0.1875\t{'PASS' if p1 else 'FAIL'}\t{info}\t{d['EX']:.4f}\t{d['EX_se']:.4f}\t"
                        f"{r['mu_lb']:.4f}\t{d['mu_exact']:.4f}\t{p2}\t{d['EX2']:.4f}\t{d['EX2_se']:.4f}\t{d['ex2_bound']:.4f}\t{p3}\t{d['ident_ok']}\n")
                print(f"h={r['h']} p={r['p']} M={r['M']} {r['struct']:10s} m={r['m']} tau={r['tau']} L^m/n={r['Lm_over_n']:.3f} "
                      f"{k:3s} Pr[X=1]={d['f1']:.4f}+-{d['f1_se']:.4f} finite_bound={r['bound']:.4f} 3/16=0.1875({info}) "
                      f"E[X]={d['EX']:.3f}(>={r['mu_lb']:.3f}) E[X(X-1)]={d['EX2']:.3f}(<={d['ex2_bound']:.3f}) "
                      f"{'PASS' if ok else 'FAIL'}")
        for r in results:
            for kk, v in r["desc"].items():
                desc_tot[kk] = desc_tot.get(kk, 0) + v
    with open(os.path.join(DATA, "d_descent_table.tsv"), "w") as f:
        f.write("h\tp\tM\tm\ttau\tbits\t" + "\t".join(results[0]["desc"].keys()) + "\n")
        for r in results:
            f.write(f"{r['h']}\t{r['p']}\t{r['M']}\t{r['m']}\t{r['tau']}\t{r['wbits']*r['m']}\t" +
                    "\t".join(str(v) for v in r["desc"].values()) + "\n")
    # sanity of Nr
    nr_ok = all(r["Nr_check"] == (r["n"] - 1, r["n"]) for r in results if r["m"] == 2)
    print("N_R check for m=2 (n-1 for R!=O, n for R=O):", nr_ok)
    print("DESCENT totals:", desc_tot)
    desc_pass = (desc_tot["bad"] == 0 and desc_tot["one_child_odd_viol"] == 0
                 and desc_tot["odd_valid"] == desc_tot["odd"] and desc_tot["even_rejected"] == desc_tot["even"])
    print(f"CHECK d stats (principal: finite-size bound; E[X]; E[X(X-1)]; identity): {npass} PASS, {nfail} FAIL of {npass+nfail} (curve,m,class) rows")
    print(f"CHECK d descent: {'PASS' if desc_pass else 'FAIL'}  ({time.time()-t0:.0f}s)")
    allok = nfail == 0 and desc_pass and nr_ok and len(pari_ok) > 0 and all(pari_ok)
    print("CHECK d:", "PASS" if allok else "FAIL")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
