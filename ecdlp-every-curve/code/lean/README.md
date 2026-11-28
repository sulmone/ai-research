# Lean proofs of Section 7 (engine-free group theory)

This folder is a small Lake project. It proves in Lean 4 the engine-free group theory of the note's
Section 7: Propositions 7.2 and 7.3, Theorem 7.5 (both directions, as an abstract core and on the
note's factor-base system), Corollary 7.6 (the general implication) and its listed examples.
It was added in version 1.3.

- Source: `Section7/GroupTheory.lean` (one file, namespace `Section7`). `Axioms.lean` prints the
  axioms of all 30 theorems. Nothing here uses an engine hypothesis.
- Pins: Lean `v4.35.0` (`lean-toolchain`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
  (`lakefile.toml`, `lake-manifest.json`).
- The source has no `sorry`, `admit`, `axiom` or `native_decide`. Every theorem depends only on
  `propext`, `Classical.choice` and `Quot.sound`; three use only `propext` and `Quot.sound`
  (recorded in `axioms.txt`).

## Build

```sh
bash code/lean/build.sh
```

The script deletes `.lake`, lets Lake clone Mathlib at the pinned commit, downloads Mathlib's
prebuilt files with `lake exe cache get` (several GB on the first run), builds the library and runs
`lake env lean Axioms.lean`. It exits 0 only if the build succeeds, no forbidden token occurs, every
axiom line lists only the three standard axioms, and the report equals `axioms.txt`. With the
Mathlib cache present, the whole run takes about a minute; the proofs compile in about 5 s. The
build prints one Lake advisory warning (Mathlib "is designed for use with the module system");
it does not affect the proofs. This is not part of `code/run_all.sh`, because the first run downloads
Mathlib (see `../../CHECKS.md`).

## Conventions

`G` is a finite additive commutative group (`[AddCommGroup G] [Fintype G]`), `M = Fintype.card G`,
`r = addOrderOf P` and `c = M / r` (natural-number division; `r ∣ M`). Labels and Λ live in
`ZMod n`. The note lifts labels to `{0,…,n-1}` and takes Λ in ℤ "mod n"; `labels_lift` shows that
both readings agree. "⟨P⟩ is a direct summand" means `∃ K : AddSubgroup G, IsCompl (zmultiples P) K`.
This is equivalent to `∃ φ : G →+ ZMod r, φ P = 1` (`summand_iff`) and to Mathlib's
`AddSubgroup.IsComplement'`, the internal direct sum (`isCompl_iff_isComplement'`).

## Lean names and the note's statements

| Lean name | Note statement | Difference from the note |
|---|---|---|
| `summand_iff` (with `isCompl_ker_of_hom`, `hom_of_isCompl`) | the meaning of "direct summand" in Thm 7.5 and Cor 7.6 | none; `summand_iff'` takes the order as a number `r` with `addOrderOf P = r` |
| `isCompl_iff_isComplement'` | "direct summand" = internal direct sum | none |
| `prop_7_2` | Prop 7.2: there is ψ : G → Z/M with ψ(P) = c | none. The proof follows the note: the character P ↦ 1/r extends from ⟨P⟩ into ℝ/ℤ, which is divisible and so injective (`Module.Baer.of_divisible`); its values lie in the M-torsion, which is `ZMod M`. The note uses ℚ/ℤ; ℝ/ℤ has the same M-torsion. |
| `labels_of_hom`, `labels_lift` | "Λ_{y*}(X) ≡ ψ(val X)" for y*_j = ψ(A_j) | `labels_of_hom` holds for **every** count vector, not only tuple count vectors (stronger). `labels_lift` states the integer-lift compatibility for labels y_j = ψ(A_j), the case Prop 7.2 needs. |
| `prop_7_2_system` | Prop 7.2: y* satisfies every (4.1′) and (4.2′) | (4.1′) and (4.2′) are stated over all count vectors. Cuts are linear consequences of (4.2′) and are not stated separately. |
| `prop_7_3_welldef` | Prop 7.3, proof: f(g) = Λ_y(X) is well defined | abstract tuple type `T` with `val` onto `G` |
| `prop_7_3` | Prop 7.3: Λ_y(X) ≡ t·c whenever val X = tP | abstract setting: `T`, surjective `val` (coverage is a hypothesis, as in the note), the shift hypothesis (4.2′), an anchor `U` with `val U = P` and `Λ U = c` (this is (4.1′) for U(N₀+1)); `c : ZMod M` arbitrary; t ranges over ℕ (an integer t reduces to t mod r) |
| `prop_7_3_decode` | Prop 7.3: ȳ ≡ tc, so c ∣ ȳ and ȳ/c ≡ t (mod r) | `c : ℕ` with `c·r = M`, `0 < M`; ȳ is `(Λ X).val` for a tuple `X` of value t•P; the result is the exact equation ȳ = c·(t mod r). The Q-coordinate is the case X = U(Q). |
| `card_translate`, `three_translates` | Thm 7.5, proof: three translates of a set of density ≥ 7/8 meet | `D : Finset G`, `7·|G| ≤ 8·|D|` |
| `thm_7_5_core` | Thm 7.5 "only if", the δ argument: δ is well defined and additive, δ(P) = 1 | abstract: any `D` with `7·|G| ≤ 8·|D|`, `f, h : G → ZMod r` with f(a+b) = h a + h b on D×D and f(g+P) = f g + 1; any modulus r. Also gives δ(t) = h(a+t) − h(a). |
| `thm_7_5_only_if_abstract` | … hence ⟨P⟩ is a direct summand | `r = addOrderOf P` |
| `sumset_cover`, `tuple_cover` | "\|D\| > \|G\|/2, so D + D = G, so every element is the value of a tuple" | hypothesis `7·|G| ≤ 8·|D|`, as in Thm 7.5 (not mere density > 1/2) |
| `thm_7_5_only_if` | Thm 7.5 "only if" on the note's system | blocked model below; uses only (4.2) |
| `thm_7_5` | **Thm 7.5**: (4.1) + (4.2) with modulus r and right-hand side 1 is feasible ⇔ ⟨P⟩ is a direct summand | blocked model below; hypothesis `7·|G| ≤ 8·|F_1+⋯+F_m|`. The anchor tuples U are data with the right value but are not required to respect the blocks, so the Lean statement is slightly more general than the note's; `tuple_cover` supplies block-respecting choices, so no assumption is added. |
| `cor_7_6_hom`, `cor_7_6` | Cor 7.6: gcd(c, r) = 1 ⇒ ⟨P⟩ is a direct summand | same statement, proved in general. **Different proof:** reduce the ψ of Prop 7.2 mod r and multiply by c⁻¹ in `ZMod r`; the note argues with the Sylow part. |
| `klein_order`, `klein_card`, `klein_not_coprime`, `klein_summand` | Cor 7.6: in C₂×C₂ with P = (1,0), c = r = 2 are not coprime, yet ⟨P⟩ splits | one instance only (P = (1,0); φ = `fst`) |
| `z4_order`, `z4_no_hom`, `z4_not_summand` | Cor 7.6: Z/4 with P = 2 is not a summand | the instance r = 2 of the family Z/r² only; no general Z/r² declaration |
| `z4z2_order`, `z4z2_not_summand`, `z4z2_modulus4` | Cor 7.6: Z/4×Z/2 with P = (2,0) is not a summand, but modulus 4 with right-hand side 2 has a solution (projection to the first factor) | instance; the general "exponent e with right-hand side e/r" repair is not formalized |
| `z4z2_order'`, `z4z2_summand'` | toy case: Z/4×Z/2 with P = (0,1) is a summand although c = 4 and r = 2 share a prime | instance |

**Scope of Corollary 7.6 in Lean.** The implication gcd(c, r) = 1 ⇒ summand is proved in general.
The counterexamples and the non-summand examples are proved as the listed instances only.

### The blocked model of the note's system (used by `thm_7_5`)

- Blocks `F : Fin m → Finset G`. A factor-base coordinate is a pair `(i, a)` with `a ∈ F i`, and its
  label is `y i a`. The note's coordinate list A_1,…,A_{N₀} is the disjoint union of the blocks. The
  note does not require the F_i to be disjoint as sets: a point in two blocks has two coordinates,
  and `y : Fin m → G → ZMod r` models exactly this.
- A half-tuple is `H : Fin m → G` with `H i ∈ F i` (`IsHalf`); a tuple is a pair of half-tuples
  (`IsTuple`). `tval X = ∑ i, (X.1 i + X.2 i)` and `tΛ y X = ∑ i, (y i (X.1 i) + y i (X.2 i))`, the
  count-vector sum Σ_j cnt(X)_j y_j written per block; `tΛ_eq`: Λ is additive over the two halves.
- `sumset F = F_1 + ⋯ + F_m`.
- (4.2) = `Sys42`: for all tuples X, Y with `tval Y = tval X + P`, `tΛ y Y = tΛ y X + 1` in `ZMod r`.
- (4.1) = `Sys41`: `y_P = 1`, `y_P = Λ(U(P))`, `y_Q = Λ(U(Q))` and `y i a = Λ(U(i,a))` for every
  `a ∈ F i`, where `UP`, `UQ`, `U i a` are the fixed tuples U(j) with values P, Q and a. The labels
  of the P and Q coordinates are separate unknowns `yP`, `yQ`. This is our reading of [LZR]'s (4.1);
  the note quotes only (4.1′). The "only if" direction does not use (4.1).
- Feasible means `∃ y yP yQ, Sys41 … ∧ Sys42 …`.

## What the formalization adds to the note's proofs

- Prop 7.3 needs only a surjective `val`, (4.2′) and the anchor.
- In Thm 7.5 "only if", h needs no separate well-definedness step: fixed half-tuple
  representatives H_a with sum a suffice, because Λ is constant on the fibres of val. The note's
  step with H₀ is correct but not needed.
- Thm 7.5 "only if" holds for every modulus r (`thm_7_5_core`); only the passage to a complement
  uses r = ord P.
- The density 7/8 is used only through "three translates meet" and "D + D = G". (Any density above
  2/3 would serve the proof; this is a remark about the proof, not a Lean statement.)

## Provenance

The file was written by a Claude agent in an internal job of 2026-11-27 and
checked by the Lean kernel. A committee reviewer (GPT-6.2 Astra) checked that the statements are
faithful to the note; its narrowing of the Corollary 7.6 claims and of the cover lemmas is applied
in the table above.
