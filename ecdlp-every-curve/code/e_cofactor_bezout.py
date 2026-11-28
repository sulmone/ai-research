"""CHECK e (improvement 2, all cofactors).  Run: uv run --no-project --with numpy --with cypari2 python3 -I e_cofactor_bezout.py
SOURCE CLAIMS (proposal by reviewer Astra, idea 2; not computed): hash ALL ambient points, take a primitive integer left
null vector w of the incidence matrix (w^T A = 0), U=w.u, V=w.v give U P + V Q = O exactly; V is uniform mod M;
two independent relations give gcd(V1,V2,M)=1 with probability prod_{l|M}(1-l^-2) >= 6/pi^2; Bezout a V1+c V2=1 mod M
and d'=-(a U1 + c U2) mod M satisfy d'P = Q.  A dependency only mod ord(P) leaves ambient points uncancelled.
COMPUTED here (per curve of cofactor 1,4,8; G=E(F_p), M=|G|, P of prime order q (h>1) or generator (h=1)):
 * per relation: F = random set of f=min(12,M-1) nonidentity points (fresh per relation), m=3 slots (all slots use F),
   u,v uniform mod M, R=uP+vQ accepted iff R is a sum of 3 points of F, one ordered tuple chosen uniformly among all,
   row = integer incidence counts over the f columns; collect f+1 rows (> #columns); w from PARI matkerint of A^T
   (first basis vector, made primitive); verify U P + V Q = O.
 * trial = two relations; success iff gcd(V1,V2,M)=1; then Bezout and verify d'P=Q.
 * NEGATIVE control: same rows, w' = a RANDOM dependency mod n=ord(P) (random element of the kernel lattice of [A^T | nI],
   entries in [0,n)), not an integer dependency; count how often U'P+V'Q != O.  Derived (not in the sources): the
   combination lies in <P> and in ord(P)*G, so failure is possible only if <P> & ord(P)G != {O}.  That is FALSE for
   cofactor 1 and for P of prime order q coprime to M/q (so mode 'prime' must show 0 failures: the control is vacuous
   there), and TRUE e.g. for P of order M/2 in a cyclic group (mode 'bad', largest-order point with the property).
 * Worked example in Z/12 x Z/2 (see worked_example()): the text gives only the dependency (1,-1,-1,1), (U,V)=(2,2),(3,3),
   d=-1=5 mod 6.  The four rows and tags below are NOT in the text; they are my construction consistent with it.
Hand check of worked example: rows {A,B},{A,C},{B,D},{C,D}: row1-row2-row3+row4 = 0 -> w=(1,-1,-1,1);
   2P+2Q = 12P = O (ord P = 6), 3P+3Q = 18P = O; 2a+3c=1 mod 24 -> a=-1,c=1; d'=-(-2+3)=-1=23 mod 24, 23P=5P=Q.
"""
import sys, os, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from multiprocessing import Pool
from curve import Curve, select_curves, factor

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "out")
TRIALS = 5000
NPROC = int(os.environ.get("NPROC", min(14, os.cpu_count() or 1)))  # results do not depend on NPROC (per-task seeds)
_pari = None


def pari():
    global _pari
    if _pari is None:
        import cypari2
        _pari = cypari2.Pari()
    return _pari


def int_left_null(A):
    """primitive integer w with w^T A = 0 (A: rows x cols list of lists). Returns (w, kernel_dim)."""
    pr = pari()
    r, cc = len(A), len(A[0])
    flat = [A[i][j] for j in range(cc) for i in range(r)]  # A^T is cc x r, column-major listing of A^T = row-major of A
    # build A^T as cc x r matrix: entry (j,i)=A[i][j]
    mat = pr.matrix(cc, r, [A[i][j] for j in range(cc) for i in range(r)])
    ker = pr.matkerint(mat)
    k = int(pr.matsize(ker)[1])
    if k == 0:
        return None, 0
    col = [int(ker[i, 0]) for i in range(r)]
    g = math.gcd(*col)
    col = [x // g for x in col]
    return col, k


def random_dep_mod_n(A, n, rng):
    """a RANDOM w with w^T A = 0 mod n (not nec. an integer dependency): kernel lattice of [A^T | n I],
    random combination of its basis (coefficients in [0,n)), entries reduced to [0,n)."""
    pr = pari()
    r, cc = len(A), len(A[0])
    ent = []
    for j in range(cc):
        ent += [A[i][j] for i in range(r)] + [n if k == j else 0 for k in range(cc)]
    ker = pr.matkerint(pr.matrix(cc, r + cc, ent))
    k = int(pr.matsize(ker)[1])
    if k == 0:
        return None
    coef = [int(x) for x in rng.integers(0, n, size=k)]
    w = [sum(coef[t] * int(ker[i, t]) for t in range(k)) % n for i in range(r)]
    return w


def chi_z(counts, expect):
    chi = float(((counts - expect) ** 2 / expect).sum())
    k = len(counts) - 1
    z = ((chi / k) ** (1 / 3) - (1 - 2 / (9 * k))) / math.sqrt(2 / (9 * k))
    return chi, k, z


def cancel_possible(c, P):
    """Can a dependency mod ord(P) leave ambient points uncancelled?  The combination sum w'_i R_i lies in <P> and in
    ord(P)*G, so failure needs <P> & ord(P)G != {O}.  (Derived argument, checked empirically by the neg. control.)"""
    o = c.order(P)
    sub = {c.mul(k, P) for k in range(o)}
    oG = {c.mul(o, g) for g in range(c.M)}
    return len((sub & oG) - {0}) > 0


def neg_power_point(c):
    best = None
    for i in range(1, c.M):
        if cancel_possible(c, i):
            o = c.order(i)
            if o >= 5 and (best is None or o > best[0]):
                best = (o, i)
    return None if best is None else best[1]


def run(task):
    h, p, M, q, a, b, struct, two, seedno, mode = task
    c = Curve(p, a, b)
    rng = np.random.default_rng(777 + seedno)
    if mode == "prime":
        P = c.prime_order_generator(q, rng)
    else:   # 'bad': the largest-order point P with <P> & ord(P)G != {O} (a mod-ord dependency can fail here)
        P = neg_power_point(c)
        q = c.order(P)
    possible = cancel_possible(c, P)
    f = min(12, M - 1)
    mP = [c.mul(k, P) for k in range(M)]
    st = dict(trials=0, succ=0, rel=0, rel_bad=0, dprime_bad=0, kdim_gt1=0, neg_rel=0, neg_fail=0, neg_none=0,
              sing_fail=0)
    Vcount = np.zeros(M, dtype=np.int64)
    ell = sorted(factor(M))
    for t in range(TRIALS):
        d = int(rng.integers(1, q))
        Q = c.mul(d, P)
        mQ = [c.mul(k, Q) for k in range(M)]
        rels = []
        for rep in range(2):
            while True:   # fresh F; if F reaches too few targets (rare, h>1) redraw F after 3000 misses
                F = [int(x) for x in rng.choice(np.arange(1, M), size=f, replace=False)]
                col = {x: j for j, x in enumerate(F)}
                D = {}
                for t1 in F:
                    for t2 in F:
                        s12 = int(c.ADD[t1, t2])
                        for t3 in F:
                            D.setdefault(int(c.ADD[s12, t3]), []).append((t1, t2, t3))
                rows, us, vs = [], [], []
                miss = 0
                while len(rows) < f + 1 and miss < 3000:
                    u = int(rng.integers(0, M)); v = int(rng.integers(0, M))
                    R = int(c.ADD[mP[u], mQ[v]])
                    lst = D.get(R)
                    if not lst:
                        miss += 1
                        continue
                    miss = 0
                    tup = lst[int(rng.integers(len(lst)))]
                    row = [0] * f
                    for x in tup:
                        row[col[x]] += 1
                    rows.append(row); us.append(u); vs.append(v)
                if len(rows) == f + 1:
                    break
                st["f_redraw"] = st.get("f_redraw", 0) + 1
            w, kd = int_left_null(rows)
            st["rel"] += 1
            if kd > 1:
                st["kdim_gt1"] += 1
            U = sum(wi * ui for wi, ui in zip(w, us)); V = sum(wi * vi for wi, vi in zip(w, vs))
            if c.ADD[c.mul(U, P), c.mul(V, Q)] != 0:
                st["rel_bad"] += 1
            # negative control on the same rows
            wq = random_dep_mod_n(rows, q, rng)
            if wq is None:
                st["neg_none"] += 1
            else:
                Un = sum(wi * ui for wi, ui in zip(wq, us)); Vn = sum(wi * vi for wi, vi in zip(wq, vs))
                st["neg_rel"] += 1
                if c.ADD[c.mul(Un, P), c.mul(Vn, Q)] != 0:
                    st["neg_fail"] += 1
            rels.append((U, V))
            Vcount[V % M] += 1
        (U1, V1), (U2, V2) = rels
        st["trials"] += 1
        if math.gcd(math.gcd(V1, V2), M) == 1:
            st["succ"] += 1
            # Bezout a V1 + c V2 = 1 mod M: use extended gcd on (V1 mod M, V2 mod M) via brute force over coefficients
            g, x, y = ext_gcd(V1 % M, V2 % M)
            # g may be gcd(V1,V2) but need gcd with M too: solve a V1 + c V2 + e M = 1
            a_, c_ = bezout_mod(V1, V2, M)
            assert (a_ * V1 + c_ * V2) % M == 1
            dprime = (-(a_ * U1 + c_ * U2)) % M
            if c.mul(dprime, P) != Q:
                st["dprime_bad"] += 1
    prodv = 1.0
    for l in ell:
        prodv *= 1 - l ** -2
    chi, k, z = chi_z(Vcount.astype(float), Vcount.sum() / M)
    pz = {}
    for l in ell:
        cl = np.bincount(np.arange(M) % l, weights=Vcount, minlength=l)
        pz[l] = chi_z(cl, cl.sum() / l)[2] if l > 1 else 0.0
    return dict(possible=possible, mode=mode, ordP=q, h=h, p=p, a=a, b=b, M=M, q=q, struct=struct, f=f, st=st, prod=prodv, chi=chi, k=k, z=z, pz=pz,
                ndist=int(Vcount.sum()))


def ext_gcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = ext_gcd(b, a % b)
    return g, y, x - (a // b) * y


def bezout_mod(V1, V2, M):
    """a,c with a V1 + c V2 = 1 mod M (needs gcd(V1,V2,M)=1)."""
    g1, x1, y1 = ext_gcd(V1 % M, V2 % M)   # x1 V1 + y1 V2 = g1 = gcd(V1,V2) (mod-M reductions keep it valid mod M)
    # now need t with t*g1 = 1 mod M ; gcd(g1,M)=1 because gcd(V1,V2,M)=1
    g2, x2, _ = ext_gcd(g1 % M, M)
    assert g2 == 1
    return (x1 * x2) % M, (y1 * x2) % M


def worked_example():
    """Z/12 x Z/2, P=(2,0), Q=5P=(10,0), M=24.  Constructed rows (flagged: not given in Astra's text)."""
    add = lambda x, y: ((x[0] + y[0]) % 12, (x[1] + y[1]) % 2)
    mulg = lambda k, x: ((k * x[0]) % 12, (k * x[1]) % 2)
    P = (2, 0); Q = mulg(5, P)
    assert Q == (10, 0)
    A, B, C, D = (1, 1), (5, 1), (3, 1), (7, 1)       # all outside <P> = {(even,0)}
    inP = lambda x: x[1] == 0 and x[0] % 2 == 0
    assert not any(inP(x) for x in (A, B, C, D))
    rows_pts = [(A, B), (A, C), (B, D), (C, D)]
    A_ = [[1, 1, 0, 0], [1, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 1]]   # columns A,B,C,D
    Rs = [add(x, y) for x, y in rows_pts]
    assert all(inP(r) for r in Rs)
    w, kd = int_left_null(A_)
    if w[0] < 0:
        w = [-x for x in w]
    assert w == [1, -1, -1, 1] and kd == 1, (w, kd)
    r = [Rs[i][0] // 2 for i in range(4)]              # R_i = r_i P  -> r = (3,2,0,5)
    tags1 = [(4, 1), (2, 0), (0, 0), (0, 1)]           # (u_i,v_i); need u_i+5v_i = r_i mod 6
    tags2 = [(4, 1), (2, 0), (0, 0), (1, 2)]
    out = []
    for tg in (tags1, tags2):
        for i, (u, v) in enumerate(tg):
            assert add(mulg(u, P), mulg(v, Q)) == Rs[i], (i, u, v)
        U = sum(w[i] * tg[i][0] for i in range(4)); V = sum(w[i] * tg[i][1] for i in range(4))
        assert add(mulg(U, P), mulg(V, Q)) == (0, 0)
        out.append((U, V))
    assert out == [(2, 2), (3, 3)], out
    (U1, V1), (U2, V2) = out
    assert math.gcd(V1, 24) == 2 and math.gcd(V2, 24) == 3 and math.gcd(math.gcd(V1, V2), 24) == 1
    a_, c_ = bezout_mod(V1, V2, 24)
    dprime = (-(a_ * U1 + c_ * U2)) % 24
    assert mulg(dprime, P) == Q and dprime % 6 == 5
    # also naive 'ambient-uncancelled' demonstration: dependency mod 2 only on the same rows
    return dict(w=w, UV=out, a=a_, c=c_, dprime=dprime, d_mod6=dprime % 6)


def main():
    t0 = time.time()
    ex = worked_example()
    print("WORKED EXAMPLE (Z/12xZ/2, rows constructed by me, flagged): w=%s (U,V)=%s Bezout a=%d c=%d d'=%d (=%d mod 6) -> PASS"
          % (ex["w"], ex["UV"], ex["a"], ex["c"], ex["dprime"], ex["d_mod6"]))
    sel, _ = select_curves()
    tasks = []
    for k, (h, p, M, q, a, b, stc, two, nab) in enumerate(sel):
        tasks.append((h, p, M, q, a, b, stc, two, k, "prime"))
        if h > 1:
            if neg_power_point(Curve(p, a, b)) is not None:
                tasks.append((h, p, M, q, a, b, stc, two, k + 100, "bad"))
    with Pool(NPROC) as pool:
        res = pool.map(run, tasks, chunksize=1)
    allok = True
    with open(os.path.join(DATA, "e_bezout_table.tsv"), "w") as f:
        f.write("mode\tordP\th\tp\ta\tb\tM\tq\tstruct\tf_cols\ttrials\tsuccess\temp_rate\tse\texact_prod(1-l^-2)\t6/pi^2\tz_vs_exact\temp>=6/pi^2-3se\t"
                "relations\trel_UP+VQ!=O\tdprime_bad\tkernel_dim>1\tV_chi2\tdof\tV_z\tV_mod_ell_z\t"
                "neg_rels\tneg_UP+VQ!=O\tneg_fail_rate\n")
        for r in res:
            st = r["st"]
            n = st["trials"]; ph = st["succ"] / n
            se = math.sqrt(max(r["prod"] * (1 - r["prod"]), 1e-12) / n)
            z = (ph - r["prod"]) / se
            ge = ph >= 6 / math.pi ** 2 - 3 * se
            ok = (abs(z) < 4 and ge and st["rel_bad"] == 0 and st["dprime_bad"] == 0 and r["z"] < 4
                  and all(abs(v) < 4 for v in r["pz"].values()) and (not r["possible"] or st["neg_fail"] > 0)
                  and (r["possible"] or st["neg_fail"] == 0))
            allok &= ok
            nf = st["neg_fail"] / max(1, st["neg_rel"])
            pzs = ",".join(f"{l}:{v:.2f}" for l, v in r["pz"].items())
            f.write(f"{r['mode']}\t{r['ordP']}\t{r['h']}\t{r['p']}\t{r['a']}\t{r['b']}\t{r['M']}\t{r['q']}\t{r['struct']}\t{r['f']}\t{n}\t{st['succ']}\t{ph:.4f}\t{se:.4f}\t"
                    f"{r['prod']:.4f}\t0.6079\t{z:.2f}\t{ge}\t{st['rel']}\t{st['rel_bad']}\t{st['dprime_bad']}\t{st['kdim_gt1']}\t"
                    f"{r['chi']:.1f}\t{r['k']}\t{r['z']:.2f}\t{pzs}\t{st['neg_rel']}\t{st['neg_fail']}\t{nf:.4f}\n")
            print(f"{r['mode']:5s} ord(P)={r['ordP']} fail_possible={r['possible']} h={r['h']} p={r['p']} M={r['M']} {r['struct']:10s} succ={ph:.4f}+-{se:.4f} exact={r['prod']:.4f} (z={z:+.2f}) "
                  f">=6/pi^2:{ge} relations_bad={st['rel_bad']}/{st['rel']} d'P!=Q:{st['dprime_bad']} kdim>1:{st['kdim_gt1']} "
                  f"V_z(M)={r['z']:+.2f} neg-control fails={st['neg_fail']}/{st['neg_rel']}={nf:.3f} {'PASS' if ok else 'FAIL'}")
    print(f"CHECK e: {'PASS' if allok else 'FAIL'} ({time.time()-t0:.0f}s)")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
