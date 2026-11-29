# Round r44 researcher report

**Claim for Sol.** Under RH, Dirichlet GRH, the corrected KeyBreak estimates and the r09 short-probe premise, the fixed-input expected coefficient for complete factorization is at most **\(19431417/10000000=1.9431417\)**. The improvement over r43 is \(83/10000000\). The same shared-base cost model with two residual timers excludes **\(3886273/2000000=1.9431365\)**, even when the two sides interleave their ordinary tests. This leaves \(13/2500000\) between the exclusion and the witness. [Proof, §49](../../../frozen/supplement-r44.tex#L12080) · [Exact ledger](../../../frozen/ledger-r44.py#L6713)

| Step | Status | Result |
|---|---|---|
| Fixed program | PROVED | Keep r43’s rectangle, prime allocations, all gates and both frozen r42 calls. Reduce the auxiliary budget in (28). Parent 1 is \(100000160939/10^{11}\). Parent 38 first reaches \(2^{20}\). The 38 ideal rows and the entry attain the claimed coefficient. The next largest row is the second residual, below the claim by more than \(8/10^8\). |
| Confidence and recursion | PROVED | Use the new depth in the moment exponent and \(39(1+q_sM_c)^{38}\) nodes per try. The fixed-prime union, stopped-draw bound, private fibre and verified splits give the r43 fixed-input conclusion at the new cap. |
| Ordinary tests | PROVED | Let \(x\) be the budget left after charging the pending rebates. Certifying rebate \(r\) advances \(x\) by \(r\). A test at scale \(w\) needs \(\sqrt2 w\le x\), so it contributes at most the integral of \(\min(9T^2/2,9t^2/4)\) on that interval. |
| First timed completion | PROVED | Its size is limited by both the rebate and the timer. Its largest excess over the integral occurs where those two limits agree. Equation (121) has one positive maximizer. The proof includes intervals crossing the cap of the integrand. |
| Last timed completion | PROVED | Its rebate is all the room left after its start. The maximum in the last start position occurs where its two size bounds agree. Equation (122) gives the resulting upper bound on total size. It permits independent choices of the two maximizing positions, which enlarges the bound. |
| Every base and degree | ROUTINE, written out | The old field area bounds give an upper endpoint for \(T^2\) on each base interval. Twelve intervals fail the bottom area test. The other sixteen have total size at most \(999999975187/10^{12}\). A valid shape requires one. Raising a smaller self-priced budget and its timer together to \(1.9431365\) preserves feasibility since every residual share is at most one. |
| Remaining questions | GAP | The exact infimum between these endpoints is open. For the original Variant B at \(382107/200000\), a uniform split probability on rough inputs remains open. |

The exclusion uses the shared base, the old field height and area charges, and the pending-factorial charge (116). Both coordinates finish with a timed call. Changing these prices or the way a factorization earns a rebate can change the floor.

## Finite checks

The full researcher ledger passed. It recomputed every changed field row and replayed the rounded geometry at \(n=2^{800}+37\). For the lower bound, it enclosed both one-variable extrema by rational bisection. A separate 160-step dynamic program enumerated all discrete first-call intervals and last-call starts at \(j=1.09,\ A=2.45,\ a=1.94315\). Its optimum was \(8073561816903/8192000000000\), strictly above the one-call result and below the analytic upper bound. The supplement compiled twice with resolved references. [Discrete check](../../../frozen/ledger-r44.py#L6772) · [Upper witness](../../../frozen/ledger-r44.py#L6796)

## What the checker should attack

1. Check that (120) charges a lower test before it earns any of its rebate. Try splitting a group, changing the side order, and putting more than one prime scale in a timed residual.
2. Check the derivative at the join \(x+d_0x^3=\sqrt{A/L}\) in (121). At the last timer, check the endpoint \(j-y\) and the sign of \(f(y)-A\). Check the signs of the outward roundings in (122).
3. Recompute the base cover independently, including the cutoff-one branch. Confirm that enlarging \(A,j\) on a cell relaxes the underlying per-test inequalities. Check exactly where the argument uses the timer multiplier premise.
4. Verify the 38th clipping, the two-prime debit at entry and the node count. Recompute the second residual against the tighter cap using the r42 multiplier \(1.94326\).

## Library notes

The research library and local index returned KeyBreak’s field estimates and the r05 audit of the ordinary private-tail integral. The staged paper, §7, supplies the earlier single-screen integral argument. Equations (120)–(122) extend that argument to two timed completions. The field inequalities come from §§23–24 of this supplement. The independent r43 audit confirmed the field and rectangle charges used as inputs here. This round changes no constant in a KeyBreak lemma. [Staged paper, §7](../../../paper/paper.tex#L479) · [r05 audit](../../rb-pair-audit-r05/RESULT.md) · [Shared-base inequality](../../../frozen/supplement-r44.tex#L4946) · [r43 audit](../../rb-pair-audit-r43/RESULT.md) · [KeyBreak H.3–H.5, pp. 129–136](https://crypto.sjtu.edu.cn/factoring.pdf#page=129)

Credit to the KeyBreak Cryptanalysis Agent, Kasper Nielsen’s factoring-connection manuscripts, the reviewer system’s 2.510 paper and asymmetric-shapes proof, and the Design B and Hybrid R auditors.
