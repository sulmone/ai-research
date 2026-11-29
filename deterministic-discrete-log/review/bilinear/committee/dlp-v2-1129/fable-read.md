**Referee report — v2 "Deterministic discrete logarithms in every finite field."**

## (1) Correctness

No FATAL or GAP findings. I re-derived the two flagged lemmas and the engine interface.

- **Lemma 2.1 (filter).** For `u=ha^{-i}`, `u^M=1` since every unit has order `| M=q−1`; `u≠1⇒Σ=0`, `u=1⇒M·1_F=−1_F`. Correct; `[c(I)]_p` sits in the constant coordinate.
- **Lemma 2.3 (doubling), Prop 2.4 (recovery).** The capped step is sound: `L=L_t=min(M,2L_{t−1})≤2P≤2x<x+d`, so the cap only lowers `L` and `[0,L)` still isolates `x`; `M>x` always (`x<d≤M`), so `t` exists. Earlier prefixes have count **exactly** `0`, the isolated one **exactly** `1`, so "known only mod p" never bites: `[1]_p=1≠0` even at `p=2`; bisection runs on the monotone `[c([0,m))]_p≠0 ⇔ m>x`. `x=0`, `M=1` handled. Correct.
- **Lemma 3.2 (carry-safe packing).** Mass bound verified: each coefficient `≤ M^2C^k < 2^{2b}·2^{k⌈log₂C⌉}=R/2` (strict, `M<2^b`), so base-`R` digits = coefficients; decode order (digits → mod p → mod f) correct; `(d*+1)s=O(b³log b)` at `p=2,n=b` checks. Signed intermediates (Remark 3.3, §6.4): only the final nonnegative scalar `Z(I)=P_I(R)` is decoded, so cancellation in Appendix-B pieces is irrelevant given the engine is assumed correct; `B'` bounds are polynomial.
- **§5.2 bin weights.** Bounded even for inconsistent ports: a bin selects ≤`k` on-values, product `< R^{d*+1}=2^B`; equalities only zero it. `Σ_t c_{st}≤P=⌈N/g+D⌉`, `U≤N` — meets Definition 2.

**MINOR (§8, unaudited pairing).** "*the least logarithm of e(Q,Y) to the base e(P,Y) is the curve logarithm*" tacitly requires `e(P,Y)` to have order exactly `ℓ` (nondegeneracy on `⟨P⟩`); otherwise the base order differs from `ℓ`. State this hypothesis on `Y`.

**MINOR (Table 1 vs §1.5).** Long's space exponent is printed as `2^{O(b√{log log b}/√{log b})}` in both places here, but the prior-art note records `2^{O(b log log b/√log b)}`. Reconcile against commit `b11be05`.

**MINOR (§5.3).** With `B=1+(d*+1)s=O(b³log b)` the claim "*A polynomial increase of B changes only these logarithmic terms*" is correct (`B'=⌈2gP/K⌉+g²B` stays poly, `log(K(L+B'))=O(log N)`); worth one explicit line.

## (2) Faithfulness to sources

- **Anthropic.** Lemma 8(i) (`g=3K⁸,ζ=1/(2K)`) in §5.3 and 8(ii) in §6 are used within hypotheses; the Hoeffding check `2ζ_i²g_i/K_i=2^{i+9}≥ln(2g_iK_i)` (via `2g_iK_i≤K_{i+1}`, `log K_{i+1}≤120·2^i`) matches Anthropic's own `2^{ℓ+x₀−9}K` derivation. Theorem B `ρ=1/√2⇒α'=1/2` gives `e_ℓ=O((log N)^{−1/2})`, i.e. the `b/√log b` exponent — faithful. The unknown `c` is genuinely never used (§5.4 quote accurate; §6 rebuilds from explicit pieces).
- **LZR Lemma 2.3.** Used verbatim (`d=b`, `z=ij`, `<1100(b+1)` edges, degree `<136(b+1)^{3/4}`, parsimonious, premise-free); the excerpt confirms the elementary `Z/(2^J+1)` proof. No hidden D.1. Faithful.
- **Mazor–Pass.** Degree-3 hypothesis respected: only binary equality readers are predicates; high-degree vertex weights are absorbed into the color-factored weight `χ` (Remark 4, `|Γ|=1` per coordinate). Remark 9 rate reproduced. Correctly restricted to prime fields; Remark 7.1 states the `n>1` sketch is "*not established*." Faithful.
- **No overclaim / stale text.** Improvement over LZR (`b/√log log b → b/√log b`) and over Long (growing degree, poly space, no D.1) is correctly credited; LZR 28-Nov entry noted as byte-identical metadata update. `n=1`-only items (Remark 2.8, §3.4) tagged; Prop 2.4 call count updated to `2b+1`. §1.6 is honest that Davis gives *time only* (no poly space without D.1), so the factoring route is not implicitly upgraded; the coordinate-selector remark is correctly non-relied-upon.

## (3) Verdict

**READY-WITH-EDITS.** Exact edits: (a) §8 — add the nondegeneracy hypothesis "`e(P,Y)` has order `ℓ`" before "*Theorem 1.1 applies … directly*"; (b) reconcile Long's space exponent between Table 1 and §1.5 against `b11be05`; (c) §5.3 — one line justifying that the new `B=O(b³log b)` leaves `B'` polynomial and the `log(K(L+B'))` term `O(log N)`. The main-line mathematics (Theorem 1.1, Lemmas 2.3/3.2, Prop 2.4) is correct under the stated premises.