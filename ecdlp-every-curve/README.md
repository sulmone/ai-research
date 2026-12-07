# `ecdlp-every-curve` (Section 7) — Palomar Registry Submission (v1.3)

This repository packages the standalone Lean 4.35.0 formalization of the engine-free
finite abelian group theory in **Section 7** of
*Discrete logarithms on every elliptic curve over F_p (p > 3), conditional on counting-engine hypotheses*
(Diana Sulmone, with autonomous research, formalization, and verification support from Jarvis;
[`sulmone/ai-research` `ecdlp-every-curve`](https://github.com/sulmone/ai-research/tree/main/ecdlp-every-curve),
Zenodo concept DOI [`10.5281/zenodo.24670213`](https://doi.org/10.5281/zenodo.24670213))
for mechanical verification and registration on the Palomar Registry.

## Formalized Results & Comparator Boundary

- **Challenge surface:** [`Challenge.lean`](Challenge.lean) (`Challenge`, namespace `Section7.Challenge`) imports only `Mathlib` and defines the minimal blocked factor-base model (`IsHalf`, `IsTuple`, `tval`, `tΛ`, `sumset`, `Sys41`, `Sys42`) needed to state all 17 theorems.
- **Solution surface:** [`Solution.lean`](Solution.lean) (`Solution`) discharges all 17 Challenge statements unconditionally via [`Section7/GroupTheory.lean`](Section7/GroupTheory.lean).
- **Comparator configuration:** [`comparator.json`](comparator.json) checks all 17 declarations (all for an additive abelian group `G`, with `G` finite whenever `|G| = Fintype.card G` appears, `r = addOrderOf P`, and cofactor `c = |G| / r`):

### Plain-Language Statement of the 17 Comparator-Checked Declarations

1. **Direct-summand and integer-lift equivalences (`summand_iff`, `isCompl_iff_isComplement'`, `labels_lift`):**
   - `summand_iff`: For any `P ∈ G` of positive finite order `r = ord(P) > 0`, there exists an additive homomorphism `φ : G → ZMod r` with `φ(P) = 1` if and only if `⟨P⟩` has a subgroup-lattice complement `K` (`IsCompl ⟨P⟩ K`).
   - `isCompl_iff_isComplement'`: In any additive abelian group `G`, lattice complementarity `IsCompl H K` is equivalent to internal direct-sum complementarity `H.IsComplement' K` (every `g ∈ G` decomposes uniquely as `h + k` with `h ∈ H, k ∈ K`).
   - `labels_lift`: For any `n ≠ 0`, homomorphism `ψ : G → ZMod n`, generators `A : Fin N → G`, and nonnegative integer counts `cnt : Fin N → ℕ`, lifting `ψ(A_j)` to `{0, ..., n - 1}` and reducing `∑_j cnt_j · (ψ(A_j)).val` modulo `n` equals `ψ(∑_j cnt_j • A_j)`.

2. **Proposition 7.2 — an anchored solution always exists (`prop_7_2`, `prop_7_2_system`):**
   - `prop_7_2`: For every finite abelian group `G` and every `P ∈ G`, there exists a homomorphism `ψ : G → ZMod |G|` with `ψ(P) = |G| / ord(P)` (the cofactor `c` modulo `|G|`).
   - `prop_7_2_system`: For the same `ψ`, for every `N ∈ ℕ` and every generator family `A : Fin N → G`, setting `Λ(cnt) := ∑_j cnt_j · ψ(A_j) ∈ ZMod |G|` gives: (i) `Λ(cnt) = ψ(∑_j cnt_j • A_j)` for all count vectors `cnt : Fin N → ℕ`; (ii) every `P`-shift relation `val(cntY) = val(cntX) + P` satisfies `Λ(cntY) = Λ(cntX) + c (mod |G|)` (system `(4.2')`); (iii) every anchor relation `val(cntU) = A_j` satisfies `ψ(A_j) = Λ(cntU)`; and (iv) every `P`-anchor `val(cntU) = P` satisfies `Λ(cntU) = c (mod |G|)` (system `(4.1')`).

3. **Proposition 7.3 — every anchored solution decodes `t mod r` (`prop_7_3`, `prop_7_3_decode`):**
   - `prop_7_3`: For any abelian group `G`, index type `T`, modulus `M ∈ ℕ`, surjective map `val : T → G`, label map `Λ : T → ZMod M`, element `P ∈ G`, and shift constant `c ∈ ZMod M`: if `Λ(Y) = Λ(X) + c` whenever `val(Y) = val(X) + P` and there is an anchor `U ∈ T` with `val(U) = P` and `Λ(U) = c`, then for every `t ∈ ℕ` and every `X ∈ T` with `val(X) = t • P`, `Λ(X) = t · c` in `ZMod M`.
   - `prop_7_3_decode`: Under the same hypotheses with `M > 0` and integer factorization `c_N · r = M` (`c = (c_N : ZMod M)`), the canonical representative `(Λ X).val ∈ {0, ..., M - 1}` equals `c_N · (t % r)`, so `c_N ∣ (Λ X).val` and `(Λ X).val / c_N = t % r`.

4. **Theorem 7.5 — unmodified Stage II feasibility iff `⟨P⟩` is a direct summand (`thm_7_5_core`, `thm_7_5_only_if_abstract`, `thm_7_5`):**
   - `thm_7_5_core`: In a finite abelian group `G`, if a dense subset `D ⊆ G` satisfies `|D| ≥ (7/8)|G|`, `h, f : G → ZMod r` satisfy `f(a + b) = h(a) + h(b)` for all `a, b ∈ D`, and `f(g + P) = f(g) + 1` for all `g ∈ G`, then there exists a homomorphism `φ : G → ZMod r` with `φ(P) = 1` such that `φ(t) = h(a + t) - h(a)` whenever `a, a + t ∈ D`.
   - `thm_7_5_only_if_abstract`: Specializing `thm_7_5_core` to modulus `r = ord(P)` implies that `⟨P⟩` has a direct-sum complement `K` in `G`.
   - `thm_7_5`: For a finite abelian group `G`, elements `P, Q ∈ G`, blocked factor base `F : Fin m → Finset G` whose half-sumset `D = F_1 + ⋯ + F_m` satisfies `|D| ≥ (7/8)|G|`, and anchor tuples `UP, UQ, U i a` evaluating to `P, Q, a` respectively, the unmodified Stage II congruence system `Sys41` + `Sys42` over `ZMod (ord P)` (with `y_P = 1` and shift `+1`) has a solution `(y, yP, yQ)` if and only if `⟨P⟩` is a direct summand of `G` (`∃ K, IsCompl ⟨P⟩ K`).

5. **Corollary 7.6 — coprime cofactor implies direct summand, plus four concrete instances (`cor_7_6` and 6 instance theorems):**
   - `cor_7_6`: In any finite abelian group `G`, if `gcd(|G| / ord(P), ord(P)) = 1`, then `⟨P⟩` is a direct summand of `G`.
   - `klein_not_coprime` & `klein_summand`: In `ZMod 2 × ZMod 2` at `P = (1, 0)`, cofactor `c = 2` and order `r = 2` are not coprime, yet `⟨(1, 0)⟩` is still a direct summand (showing coprimality is sufficient but not necessary).
   - `z4_not_summand`: In `ZMod 4`, `⟨2⟩` is not a direct summand.
   - `z4z2_not_summand` & `z4z2_modulus4`: In `ZMod 4 × ZMod 2`, `⟨(2, 0)⟩` is not a direct summand (so modulus `r = 2` fails), yet modulus `4` admits a homomorphism `ψ : ZMod 4 × ZMod 2 → ZMod 4` with `ψ(2, 0) = 2` (illustrating the anchored modulus-`|G|` / modulus-4 repair).
   - `z4z2_summand'`: In `ZMod 4 × ZMod 2`, `⟨(0, 1)⟩` is a direct summand even though `c = 4` and `r = 2` share the prime `2`.

All proof modules compile with `-DautoImplicit=false -DwarningAsError=true` and depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]` (with `prop_7_3` and `prop_7_3_decode` using only `[propext, Quot.sound]`), with zero `sorry` outside `Challenge.lean`, zero custom axioms, and zero `native_decide`.

## Scope & Honest Disclosure

- **Formalized in this branch (unconditional, no counting engine):** Propositions 7.2–7.3, Theorem 7.5 (abstract density-`7/8` core and both directions on the blocked factor-base Stage II system), Corollary 7.6's general coprime-cofactor implication, and Corollary 7.6's four listed finite-group instances (`C₂ × C₂`, `Z/4`, `Z/4 × Z/2` at `(2, 0)` with modulus-4 repair, and `Z/4 × Z/2` at `(0, 1)`).
- **Not formalized in this branch:** The paper's conditional subexponential running-time theorems (**Theorems 3.1 and 7.1**), all counting-engine hypotheses (OpenAI Theorem D.1, parity form `(H-par)`, Anthropic `(E)`), ePrint 2026/3020 Stage I/II reductions and Lemma 7.4 filter/precision, the general `Z/r²` family and general exponent-`e` repair remark of Corollary 7.6, and the wire-level gadget tests (`code/wire_test/`). Other standalone finite algebraic cores of the paper live in the sibling folder `grh-lean-consequences/` (`GrhConsequences/Eprint3020/`) of `sulmone/ai-research`.
- **Recorded proof/statement differences from manuscript prose:** `cor_7_6` reduces Proposition 7.2's `ψ` mod `r` and multiplies by `c⁻¹` rather than arguing via Sylow subgroups; `prop_7_2` extends characters into `UnitAddCircle` (`ℝ/ℤ`, same `M`-torsion as `ℚ/ℤ`); `prop_7_2_system` holds for all count vectors rather than only tuple count vectors; `thm_7_5` allows the anchor tuples of `(4.1)` to ignore the blocks (`tuple_cover` supplies block-respecting choices).

## Building & Checking Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

## Licensing & Attribution

Released under the **Apache License, Version 2.0** (see [`LICENSE`](../LICENSE) and [`NOTICE`](../NOTICE)). Metadata is recorded in [`formalization.yaml`](formalization.yaml).
