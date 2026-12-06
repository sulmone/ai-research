-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana Sulmone.
Released under Apache-2.0 license.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

/-!
# Palomar Challenge Surface (`deterministic-discrete-log`, Version 3)

Standalone challenge statements for the unconditional end-to-end theorems of
*Deterministic discrete logarithms in every finite field in time
`2^{O(b / \sqrt{\log b})}` and polynomial space*
(`https://hexagonmath.org/2612.00587`, Zenodo DOI `10.5281/zenodo.24670213`).

This module imports only `Mathlib` and defines the elementary binary input/output
codecs, the canonical least discrete logarithm `dlp` (and its prime-field
specialization `dlpPrime`), and the TM2 stack-cell space predicate `FitsCells`
needed to state Theorem 1.1 (`unconditional_theorem_1_1_time_space`) and
Corollary 1.2 (`corollary_prime_fields`).

## Input, Output, and Machine Model

- **Machine model:** Mathlib's deterministic multi-stack Turing machine
  `Turing.TM2ComputableAux Bool Bool`, whose underlying `Turing.FinTM2` has
  finitely many stacks `K`, finitely many instruction labels `Λ`, finitely many
  internal states `σ`, binary input alphabet `tm.Γ tm.k₀ ≃ Bool`, and binary
  output alphabet `tm.Γ tm.k₁ ≃ Bool`. Because `FinTM2` does not automatically
  constrain the alphabets of auxiliary stacks, both theorems explicitly require
  `∀ k, Finite (machine.tm.Γ k)` so every stack cell carries `O(1)` bits.
- **Time:** `Turing.TM2OutputsInTime machine.tm inp (some out) t` witnesses that
  starting from `initList machine.tm inp`, the machine halts cleanly in at most
  `t` TM2 steps with `out` on the output stack and all other stacks empty.
- **Space:** `FitsCells machine x s` states that in every configuration `cfg`
  reachable from `initList machine.tm (x.map machine.inputAlphabet.invFun)` along
  `machine.tm.step`, the total number of cells across all stacks
  `∑ k, (cfg.stk k).length` is at most `s`.
- **Canonical input encoding (`encodeInstance`):** Given a prime `p`, an
  irreducible polynomial `f : Polynomial (ZMod p)` of degree `n = f.natDegree ≥ 1`,
  and field elements `a, h : AdjoinRoot f`:
  1. `f` is normalized to its monic associate `f * C f.leadingCoeff⁻¹` (having the
     exact same quotient field and discrete logarithms; degree `n`, leading
     coefficient `1`).
  2. Each of the `n` lower coefficients of the monic associate, and each of the
     `n` coordinates of `a` and `h` in the standard power basis `1, α, …, α^{n-1}`
     (`α = AdjoinRoot.root f`), is taken as its least nonnegative residue in
     `{0, …, p - 1}` and encoded as a fixed-width `w = Nat.size p` little-endian
     bitstring (`toWord w`).
  3. Using the self-delimiting prefix frame `frame u = 1^{|u|} 0 u`, the input
     bitstring is `frame (Nat.bits p) ++ frame (f_coeffs) ++ frame (a_coords) ++ h_coords`.
     With `b = Nat.clog 2 (p ^ n)`, the encoded input length is `O(b)` bits
     (specifically at most `12 b + 5`, since `n * Nat.size p ≤ 2 b`).
- **Canonical output encoding (`answerBits`):**
  - If `h ∉ ⟨a⟩` (including whenever `h = 0`), `dlp a h = none`, encoded as `[false]`.
  - If `h ∈ ⟨a⟩`, `dlp a h = some x` where `x ∈ ℕ` is the **least** nonnegative
    integer with `a ^ x = h`, encoded as `true :: Nat.bits x` (leading `true` tag
    followed by the standard little-endian binary representation of `x`, with
    `Nat.bits 0 = []`).
-/

namespace DLP.Challenge

open Turing

/-! ## Elementary binary encoding primitives -/

/-- The `ℓ`-bit little-endian binary word of `y`. -/
def toWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | ℓ + 1, y => decide (y % 2 = 1) :: toWord ℓ (y / 2)

/-- Self-delimiting frame: unary length (`1` repeated `w.length` times),
a `false` delimiter, and the payload `w`. -/
def frame (w : List Bool) : List Bool :=
  List.replicate w.length true ++ false :: w

/-- Concatenation of fixed-width `width`-bit little-endian binary words. -/
def encodeCoords (width : ℕ) (xs : List ℕ) : List Bool :=
  xs.flatMap (toWord width)

/-- Canonical monic associate `f * C f.leadingCoeff⁻¹` of `f : Polynomial (ZMod p)`. -/
noncomputable def monicModulus (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) :
    Polynomial (ZMod p) :=
  letI : Fact p.Prime := ⟨hp⟩
  f * Polynomial.C f.leadingCoeff⁻¹

/-- Least-residue coordinates in `{0, …, p - 1}` of `a : AdjoinRoot f` in the power
basis `1, α, …, α^{n - 1}` (`n = f.natDegree`). -/
noncomputable def coordinates (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p))
    (hf : Irreducible f) (a : AdjoinRoot f) : List ℕ :=
  letI : Fact p.Prime := ⟨hp⟩
  let B := AdjoinRoot.powerBasisAux hf.ne_zero
  List.ofFn fun j => (B.repr a j).val

/-- Canonical binary encoding of a finite-field discrete-logarithm instance
`(p, f, a, h)` over `𝔽_p[T]/(f)`. -/
noncomputable def encodeInstance (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p))
    (hf : Irreducible f) (a h : AdjoinRoot f) : List Bool :=
  letI : Fact p.Prime := ⟨hp⟩
  let w := Nat.size p
  let fCoeffs := (List.range f.natDegree).map fun j => ((monicModulus p hp f).coeff j).val
  let aCoords := coordinates p hp f hf a
  let hCoords := coordinates p hp f hf h
  frame (Nat.bits p) ++
    (frame (encodeCoords w fCoeffs) ++
      (frame (encodeCoords w aCoords) ++ encodeCoords w hCoords))

/-- Direct binary encoding of a prime-field discrete-logarithm instance `(p, a, h)`
over `ZMod p` (identifying `𝔽_p` with `𝔽_p[T]/(T)`, whose monic modulus has single
lower coefficient `0` and whose power-basis coordinates are `[a.val]` and `[h.val]`). -/
def encodePrimeInstance (p : ℕ) (a h : ZMod p) : List Bool :=
  let w := Nat.size p
  frame (Nat.bits p) ++
    (frame (encodeCoords w [0]) ++
      (frame (encodeCoords w [a.val]) ++ encodeCoords w [h.val]))

/-! ## Canonical least discrete logarithm and output codec -/

/-- The cyclic submonoid `⟨a⟩ = {a ^ x | x : ℕ}` in `AdjoinRoot f`. For `a ≠ 0`
in a finite field, membership in `cyclicSub a` coincides with membership in the
cyclic subgroup of `(AdjoinRoot f)ˣ` generated by `a`. -/
noncomputable def cyclicSub {p : ℕ} {f : Polynomial (ZMod p)} (a : AdjoinRoot f) :
    Submonoid (AdjoinRoot f) :=
  Submonoid.powers a

open scoped Classical in
/-- Canonical least discrete logarithm in `AdjoinRoot f`: `none` when `h ∉ ⟨a⟩`
(in particular when `h = 0` and `a ≠ 0`), and `some x` for the least `x : ℕ`
satisfying `a ^ x = h` when `h ∈ ⟨a⟩`. -/
noncomputable def dlp {p : ℕ} {f : Polynomial (ZMod p)} (a h : AdjoinRoot f) : Option ℕ :=
  if hh : h ∈ cyclicSub a then some (Nat.find ((Submonoid.mem_powers_iff h a).mp hh)) else none

open scoped Classical in
/-- Canonical least discrete logarithm in the prime field `ZMod p`: `none` when
`h ∉ ⟨a⟩` (including `h = 0` for `a ≠ 0`), and `some x` for the least `x : ℕ`
satisfying `a ^ x = h` when `h ∈ ⟨a⟩`. -/
noncomputable def dlpPrime {p : ℕ} (a h : ZMod p) : Option ℕ :=
  if hh : h ∈ Submonoid.powers a then
    some (Nat.find ((Submonoid.mem_powers_iff h a).mp hh))
  else none

/-- Binary encoding of the discrete-logarithm answer: `[false]` for `none`, and
`true :: Nat.bits x` (little-endian) for `some x`. -/
def answerBits : Option ℕ → List Bool :=
  fun o => o.elim [false] (fun n => true :: Nat.bits n)

/-! ## Total stack-cell space predicate -/

/-- Every configuration reachable by `N.tm` from the encoded binary input `x`
uses at most `s` total stack cells summed over all stacks of `N.tm`. -/
def FitsCells (N : TM2ComputableAux Bool Bool) (x : List Bool) (s : ℕ) : Prop :=
  letI := N.tm.kFin
  ∀ cfg : N.tm.Cfg,
    StateTransition.Reaches N.tm.step (initList N.tm (x.map N.inputAlphabet.invFun)) cfg →
      (∑ k : N.tm.K, (cfg.stk k).length) ≤ s

/-! ## Challenge theorem statements -/

/-- **Paper Theorem 1.1 (`thm:main`), unconditional: deterministic discrete logarithms
in every explicitly presented finite field in time `2^{O(b / √(log₂ b))}` and
polynomial space.**

There exist a **single** uniform deterministic multi-stack Turing machine
`machine : TM2ComputableAux Bool Bool`, a real constant `C > 0`, and natural-number
constants `c, d : ℕ` (all completely independent of the characteristic `p`, degree `n`,
modulus `f`, base `a`, and target `h`) such that:

1. **Finite alphabets:** every stack `k : machine.tm.K` has a finite alphabet
   `Finite (machine.tm.Γ k)`.
2. **Universal scope over all finite fields:** for **every** prime `p : ℕ` (`p.Prime`),
   **every** irreducible polynomial `f : Polynomial (ZMod p)` (not required to be
   monic; `encodeInstance` normalizes `f` to its monic associate, and `n = f.natDegree ≥ 1`
   may grow arbitrarily with `b`, including characteristic `p = 2`), **every** nonzero
   base `a : AdjoinRoot f` (`a ≠ 0`), and **every** target `h : AdjoinRoot f` (both
   `h = 0` and `h ≠ 0`, both `h ∈ ⟨a⟩` and `h ∉ ⟨a⟩`), setting
   `x := encodeInstance p hp f hf a h` and `b := Nat.clog 2 (p ^ f.natDegree)`
   (note `b ≥ 1` always, and `b = 1` iff `p = 2` and `f.natDegree = 1`):
   - **Polynomial total stack space (all `b ≥ 1`):** `FitsCells machine x (c * b ^ d)` —
     every reachable configuration uses at most `c * b ^ d` total stack cells.
   - **Correctness and halting (all `b ≥ 1`):** there exists `t : ℕ` such that
     `machine.tm` halts on `x` in at most `t` steps outputting `answerBits (dlp a h)`
     (i.e. `[false]` iff `h ∉ ⟨a⟩`, and `true :: Nat.bits x₀` for the least `x₀ : ℕ`
     with `a ^ x₀ = h` iff `h ∈ ⟨a⟩`).
   - **Subexponential time bound (`b ≥ 2`):** whenever `2 ≤ b` (equivalently
     `p ^ f.natDegree ≥ 3`), `(t : ℝ) ≤ 2 ^ (C * (b / √(log₂ b)))`. (At `b = 1`, where
     `log₂ 1 = 0`, the machine still halts cleanly with the exact output and at most
     `c` stack cells; since only finitely many inputs have `q = 2`, their halting time
     is bounded by a constant.) -/
theorem unconditional_theorem_1_1_time_space :
    ∃ (machine : TM2ComputableAux Bool Bool) (C : ℝ) (c d : ℕ), 0 < C ∧
      (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (a h : AdjoinRoot f), a ≠ 0 →
        let x := encodeInstance p hp f hf a h
        let b := Nat.clog 2 (p ^ f.natDegree)
        FitsCells machine x (c * b ^ d) ∧
        ∃ t : ℕ,
          Nonempty (TM2OutputsInTime machine.tm (x.map machine.inputAlphabet.invFun)
            (some ((answerBits (dlp a h)).map machine.outputAlphabet.invFun)) t) ∧
          (2 ≤ b → (t : ℝ) ≤ (2 : ℝ) ^ (C * ((b : ℝ) / Real.sqrt (Real.logb 2 b)))) := by
  sorry

/-- **Paper Corollary 1.2 (`cor:prime`), unconditional: deterministic discrete logarithms
in every prime field `𝔽_p = ZMod p` in time `2^{O(b / √(log₂ b))}` and polynomial space.**

Specialization of `unconditional_theorem_1_1_time_space` to degree-1 prime fields
`𝔽_p ≅ 𝔽_p[T]/(T)`. There exist a single uniform deterministic finite-alphabet Turing
machine `machine : TM2ComputableAux Bool Bool`, a real constant `C > 0`, and natural
constants `c, d : ℕ` such that for **every** prime `p : ℕ`, **every** nonzero base
`a : ZMod p` (`a ≠ 0`), and **every** target `h : ZMod p` (including `h = 0` and
nonmembers `h ∉ ⟨a⟩`), setting `x := encodePrimeInstance p a h` and
`b := Nat.clog 2 p`:
- **Polynomial space (all primes `p`):** `FitsCells machine x (c * b ^ d)` across all
  reachable configurations (including `p = 2`, where `b = 1`).
- **Exact least discrete logarithm / nonmembership (all primes `p`):** `machine.tm`
  halts on `x` in some `t : ℕ` steps outputting `answerBits (dlpPrime a h)`.
- **Subexponential time bound (all odd primes `p ≥ 3`, i.e. `b ≥ 2`):**
  `(t : ℝ) ≤ 2 ^ (C * (b / √(log₂ b)))`. -/
theorem corollary_prime_fields :
    ∃ (machine : TM2ComputableAux Bool Bool) (C : ℝ) (c d : ℕ), 0 < C ∧
      (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ (p : ℕ), p.Prime →
        ∀ (a h : ZMod p), a ≠ 0 →
        let x := encodePrimeInstance p a h
        let b := Nat.clog 2 p
        FitsCells machine x (c * b ^ d) ∧
        ∃ t : ℕ,
          Nonempty (TM2OutputsInTime machine.tm (x.map machine.inputAlphabet.invFun)
            (some ((answerBits (dlpPrime a h)).map machine.outputAlphabet.invFun)) t) ∧
          (2 ≤ b → (t : ℝ) ≤ (2 : ℝ) ^ (C * ((b : ℝ) / Real.sqrt (Real.logb 2 b)))) := by
  sorry

end DLP.Challenge
