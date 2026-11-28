"""CHECK f (improvement 5, free word).  Run: uv run --no-project --with numpy python3 -I f_free_word.py
Setting (reviewer Astra, ideas 1 and 3): y^2=x^3+2x+2 over F_17 (|E|=19), m=2, s=37, tau=4,
all ordered seed pairs ((a1,b1),(a2,b2)) in (F_37^* x F_37)^2 = 1332^2 = 1,774,224.
SOURCE CLAIMS (Astra, not computed here): unique decomposition of R=(5,1) for exactly 313,896 pairs;
   of R=O for 331,576 pairs; augmented count decodes correctly in all 313,896 unique cases (R=(5,1)).
Definitions used here: t_i = H_i(enc A_i) in [0,4); w=ceil(log2 tau)=2; code I = t_1*2^w + t_2 (0<=I<16);
   free word z <= I contributes I+1 assignments per decomposition, so C = sum over decomps (I+1).
   Unique decomposition => C-1 = I.  Decode (the note's specified decoder, Section 6): I' = (C-1) mod 16 and
   (t1,t2) = divmod(I', 4).  Earlier runs used a range-restricted variant that discards C-1 outside [0,16); both are
   reported (the variant's table keeps its old format, f_free_word_table.tsv; the specified decoder's table is
   f_free_word_modular_table.tsv).  An independent re-enumeration by a reviewer found that the specified decoder
   accepts 45,448 of the 361,552 multi-witness cases (all valid), e.g. seeds (1,2),(1,22), target (6,14), C=25.  Then
   A_i = the point with H_i(enc)=t_i (inverse hash: enc=(t-beta)/alpha mod s must be an enc of a real
   nonidentity curve point), then verify A_i in F_i and A_1+A_2=R.
Hand check: for each R != O the count X(R) summed over all 1332^2 pairs = 1332^2 * (n-1)*(tau/s)^2 averaged;
   E[X]=N_R (4/37)^2 with N_R = 17 (R!=O; n=18, N_R=n-1) and 18 (R=O) -- script checks sum X exactly:
   sum_{pairs} X = N_R * (1332 * 37^{-1}...)  i.e. each point is in F_i for exactly tau*(s-1)=144 of 1332 seeds,
   hence sum X = N_R * 144^2 (R!=O: 17*20736=352512; R=O: 18*20736=373248).  Asserted.
"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from curve import Curve

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "out")
s, tau, wbits = 37, 4, 2


def main():
    t0 = time.time()
    c = Curve(17, 2, 2)
    M = c.M
    assert M == 19
    enc = np.array([0] + [c.enc(i) for i in range(1, M)])
    seeds = [(al, be) for al in range(1, s) for be in range(s)]
    NS = len(seeds)
    assert NS * NS == 1774224
    al = np.array([x[0] for x in seeds]); be = np.array([x[1] for x in seeds])
    Hval = (al[:, None] * enc[None, 1:] + be[:, None]) % s       # NS x 18 hash values, columns = points 1..18
    inF = Hval < tau
    T = np.where(inF, Hval, 0)
    # inverse-hash tables: D[seed, t] = point index with H=t, or -1 (t in [0,tau))
    inv_al = np.array([pow(int(a), -1, s) for a in al])
    D = np.full((NS, tau), -1, dtype=np.int64)
    enc2pt = {int(enc[i]): i for i in range(1, M)}
    for t in range(tau):
        z = (inv_al * ((t - be) % s)) % s                  # enc value that hashes to t
        for k in range(NS):
            D[k, t] = enc2pt.get(int(z[k]), -1)            # -1 if z is not the encoding of a curve point
    # sanity: D agrees with forward hash
    chk = 0
    for k in range(0, NS, 97):
        for t in range(tau):
            j = D[k, t]
            if j >= 0:
                assert Hval[k, j - 1] == t
                chk += 1
    ADD = c.ADD
    targets = list(range(M))
    ptsR = c.points
    summary = []
    tot = dict(pairs=0, unique=0, uniq_codeok=0, uniq_decode_ok=0, uniq_decode_eq=0, multi=0, multi_pass=0,
               multi_fail=0, multi_accepted_invalid=0, zero=0, zero_decode_ok=0, accepted_invalid=0)
    lines = []
    modlines = []
    example_ok = []
    for R in targets:
        # columns A = 1..18 with B=R-A nonidentity; permuted column for slot 2
        cols1, cols2 = [], []
        for A in range(1, M):
            B = int(ADD[R, c.NEG[A]])
            if B != 0:
                cols1.append(A - 1)
                cols2.append(B - 1)
        F1 = inF[:, cols1].astype(np.int32); F2 = inF[:, cols2].astype(np.int32)
        T1 = T[:, cols1].astype(np.int32); T2 = T[:, cols2].astype(np.int32)
        X = F1 @ F2.T
        S1 = T1 @ F2.T            # sum over decomps of t1
        S2 = F1 @ T2.T            # sum over decomps of t2
        C = (1 << wbits) * S1 + S2 + X      # sum over decomps of (I+1), I = t1*4 + t2
        nR = M - 2 if R != 0 else M - 1
        assert int(X.sum()) == nR * (tau * (s - 1)) ** 2, (R, int(X.sum()))
        uniq = X == 1
        nu = int(uniq.sum())
        # unique: C-1 == I where I from the unique decomposition (S1,S2 are exactly t1,t2 then)
        I_true = (1 << wbits) * S1 + S2
        codeok = int((C[uniq] - 1 == I_true[uniq]).sum())
        # decode every pair
        Im = C - 1
        valid_range = (Im >= 0) & (Im < (1 << (2 * wbits)))
        t1 = np.where(valid_range, Im >> wbits, 0); t2 = np.where(valid_range, Im & ((1 << wbits) - 1), 0)
        rows1 = np.broadcast_to(np.arange(NS)[:, None], X.shape)
        rows2 = np.broadcast_to(np.arange(NS)[None, :], X.shape)
        A1 = D[rows1, t1]; A2 = D[rows2, t2]
        have = valid_range & (A1 >= 0) & (A2 >= 0)
        A1c = np.where(have, A1, 0); A2c = np.where(have, A2, 0)
        # verification: members of F_i (hash < tau automatically, but recheck with Hval) and sum = R
        h1 = Hval[rows1, np.maximum(A1c - 1, 0)]; h2 = Hval[rows2, np.maximum(A2c - 1, 0)]
        mem = (h1 < tau) & (h2 < tau) & (A1c > 0) & (A2c > 0)
        sumok = ADD[A1c, A2c] == R
        passed = have & mem & sumok
        # independent re-verification with affine arithmetic on a sample of accepted tuples
        ii, jj = np.nonzero(passed)
        step = max(1, len(ii) // 3000)
        for k in range(0, len(ii), step):
            P1, P2 = ptsR[A1c[ii[k], jj[k]]], ptsR[A2c[ii[k], jj[k]]]
            assert P1 is not None and P2 is not None and c.on_curve(P1) and c.on_curve(P2)
            assert c.add(P1, P2) == ptsR[R]
        # accepted-invalid cannot occur by construction; count independent of 'passed' definition:
        # a decoded tuple that is accepted must be a true decomposition: X>=1 for that pair
        acc_invalid = int((passed & (X == 0)).sum())
        uniq_dec = int((passed & uniq).sum())
        # equality with the true unique tuple: decoded t's equal the true t's
        eq = int((uniq & (t1 == S1) & (t2 == S2) & passed).sum())
        # the note's specified decoder: I' = (C-1) mod 2^(2w), no range test
        Imod = (C - 1) % (1 << (2 * wbits))
        u1 = Imod >> wbits; u2 = Imod & ((1 << wbits) - 1)
        B1 = D[rows1, u1]; B2 = D[rows2, u2]
        haveM = (B1 >= 0) & (B2 >= 0)
        B1c = np.where(haveM, B1, 0); B2c = np.where(haveM, B2, 0)
        g1 = Hval[rows1, np.maximum(B1c - 1, 0)]; g2 = Hval[rows2, np.maximum(B2c - 1, 0)]
        passM = haveM & (g1 < tau) & (g2 < tau) & (B1c > 0) & (B2c > 0) & (ADD[B1c, B2c] == R)
        iM, jM = np.nonzero(passM)
        stepM = max(1, len(iM) // 3000)
        for kq in range(0, len(iM), stepM):
            Q1, Q2 = ptsR[B1c[iM[kq], jM[kq]]], ptsR[B2c[iM[kq], jM[kq]]]
            assert Q1 is not None and Q2 is not None and c.on_curve(Q1) and c.on_curve(Q2)
            assert c.add(Q1, Q2) == ptsR[R]
        modrow = dict(R=R, pt=ptsR[R], uniq=nu, uniq_pass=int((passM & uniq).sum()),
                      uniq_eq=int((uniq & (u1 == S1) & (u2 == S2) & passM).sum()),
                      multi=int((X >= 2).sum()), multi_pass=int((passM & (X >= 2)).sum()),
                      zero=int((X == 0).sum()), zero_pass=int((passM & (X == 0)).sum()))
        modlines.append(modrow)
        if ptsR[R] == (6, 14):   # reviewer's worked example: seeds (1,2),(1,22), two witnesses, C = 25
            k1, k2 = seeds.index((1, 2)), seeds.index((1, 22))
            ex = (int(X[k1, k2]), int(C[k1, k2]), bool(passM[k1, k2]), ptsR[B1c[k1, k2]], ptsR[B2c[k1, k2]])
            print("reviewer example (6,14), seeds (1,2),(1,22): X, C, accepted, A1, A2 =", ex)
            example_ok.append(ex == (2, 25, True, (0, 6), (7, 11)))
        multi = X >= 2
        nm = int(multi.sum())
        mp = int((passed & multi).sum())
        zero = X == 0
        zpass = int((passed & zero).sum())
        row = dict(R=R, pt=ptsR[R], uniq=nu, codeok=codeok, dec=uniq_dec, eq=eq, multi=nm, multi_pass=mp,
                   multi_fail=nm - mp, zero=int(zero.sum()), zpass=zpass, acc_invalid=acc_invalid)
        lines.append(row)
        for kk, v in (("pairs", NS * NS), ("unique", nu), ("uniq_codeok", codeok), ("uniq_decode_ok", uniq_dec),
                      ("uniq_decode_eq", eq), ("multi", nm), ("multi_pass", mp), ("multi_fail", nm - mp),
                      ("zero", int(zero.sum())), ("zero_decode_ok", zpass),
                      ("accepted_invalid", acc_invalid)):
            tot[kk] += v
    with open(os.path.join(DATA, "f_free_word_table.tsv"), "w") as f:
        f.write("R_index\tR\tunique_pairs\tC-1==I\tdecode_ok_on_unique\tdecoded_equals_true\tmulti_pairs\tmulti_decode_passes\t"
                "multi_decode_fails(discarded)\tX0_pairs\tX0_accepted\taccepted_invalid\n")
        for r in lines:
            f.write(f"{r['R']}\t{r['pt']}\t{r['uniq']}\t{r['codeok']}\t{r['dec']}\t{r['eq']}\t{r['multi']}\t{r['multi_pass']}\t"
                    f"{r['multi_fail']}\t{r['zero']}\t{r['zpass']}\t{r['acc_invalid']}\n")
    with open(os.path.join(DATA, "f_free_word_modular_table.tsv"), "w") as f:
        f.write("R_index\tR\tunique_pairs\tunique_accepted\tunique_decoded_equals_true\tmulti_pairs\tmulti_accepted_valid\t"
                "X0_pairs\tX0_accepted\n")
        for r in modlines:
            f.write(f"{r['R']}\t{r['pt']}\t{r['uniq']}\t{r['uniq_pass']}\t{r['uniq_eq']}\t{r['multi']}\t{r['multi_pass']}\t"
                    f"{r['zero']}\t{r['zero_pass']}\n")
    mt = {k: sum(r[k] for r in modlines) for k in ("uniq", "uniq_pass", "uniq_eq", "multi", "multi_pass", "zero", "zero_pass")}
    byR = {r["pt"]: r for r in lines}
    r51, rO = byR[(5, 1)], byR[None]
    print(f"R=(5,1): unique pairs = {r51['uniq']}  (Astra: 313,896) -> {'MATCH' if r51['uniq']==313896 else 'MISMATCH'}")
    print(f"R=O    : unique pairs = {rO['uniq']}  (Astra: 331,576) -> {'MATCH' if rO['uniq']==331576 else 'MISMATCH'}")
    print(f"R=(5,1): C-1==I on {r51['codeok']}/{r51['uniq']}; decode verified on {r51['dec']}/{r51['uniq']}; decoded==true tuple {r51['eq']}")
    print(f"R=(5,1): X>=2 pairs {r51['multi']}: decoded tuple passes verification {r51['multi_pass']}, fails (discarded) {r51['multi_fail']}; X=0 pairs {r51['zero']}, accepted {r51['zpass']}")
    print(f"R=O    : X>=2 pairs {rO['multi']}: pass {rO['multi_pass']}, fail {rO['multi_fail']}; X=0 accepted {rO['zpass']}")
    print("ALL 19 targets totals (range-restricted variant, earlier runs):", tot)
    print("ALL 19 targets totals (specified decoder, (C-1) mod 16):", mt)
    print(f"specified decoder: unique cases decoded {mt['uniq_eq']}/{mt['uniq']}; multi-witness cases accepted "
          f"{mt['multi_pass']}/{mt['multi']} (all verified valid; reviewer's independent count: 45,448); X=0 accepted {mt['zero_pass']}")
    ok = (r51["uniq"] == 313896 and rO["uniq"] == 331576 and tot["uniq_codeok"] == tot["unique"]
          and tot["uniq_decode_ok"] == tot["unique"] and tot["uniq_decode_eq"] == tot["unique"]
          and tot["accepted_invalid"] == 0 and tot["zero_decode_ok"] == 0
          and mt["uniq_pass"] == mt["uniq"] and mt["uniq_eq"] == mt["uniq"] and mt["zero_pass"] == 0
          and mt["multi"] == 361552 and mt["multi_pass"] == 45448 and example_ok == [True])
    print(f"CHECK f: {'PASS' if ok else 'FAIL'}  ({time.time()-t0:.0f}s)")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
