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
- **Comparator configuration:** [`comparator.json`](comparator.json) checks all 17 declarations:
  - Direct-summand and integer-lift equivalences: `summand_iff`, `isCompl_iff_isComplement'`, `labels_lift`
  - **Proposition 7.2** (anchored solution always exists): `prop_7_2`, `prop_7_2_system`
  - **Proposition 7.3** (every anchored solution decodes `t mod r`): `prop_7_3`, `prop_7_3_decode`
  - **Theorem 7.5** (unmodified Stage II feasibility iff `⟨P⟩` is a direct summand, under `|F₁ + ⋯ + Fₘ| ≥ (7/8)|G|`): `thm_7_5_core`, `thm_7_5_only_if_abstract`, `thm_7_5`
  - **Corollary 7.6** (coprime cofactor implies direct summand) and its four concrete instances: `cor_7_6`, `klein_not_coprime`, `klein_summand`, `z4_not_summand`, `z4z2_not_summand`, `z4z2_modulus4`, `z4z2_summand'`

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

Released under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). Metadata is recorded in [`formalization.yaml`](formalization.yaml).
