/- SPDX-License-Identifier: Apache-2.0 AND MIT -/
/- OneNorm statement/interface adapted from Adam Brown's CompleteFactorisation20261216,
   Copyright (c) 2026 Adam Brown (MIT; see LICENSE-MIT); unconditional closure proof
   licensed under Apache-2.0 (see ../LICENSE and ../NOTICE). -/
import FinalComposition

noncomputable section

open BitTape PaperTheorem MeasureTheory Filter
open scoped ENNReal
namespace OneNorm

variable {A Q : Type}

/-- Input and output are the two Boolean ports. The other indices are work tapes. -/
def initial (q : Q) (N : ℕ) : State (Bool ⊕ A) Cell Q :=
  ⟨q, fun i => match i with
    | .inl false => load (bits (BitXHeap.encode N.size N))
    | .inl true => load []
    | .inr _ => load [], 0⟩

/-- The first halt occurs exactly at transition count t. -/
def first (M : Machine (Bool ⊕ A) Cell Q) (q : Q) (N : ℕ) (w : Stream) (t : ℕ) : Prop :=
  M.stop ((M.next w)^[t] (initial q N)).control = true ∧
    ∀ u < t, M.stop ((M.next w)^[u] (initial q N)).control = false

/-- The input is restored, the output decodes to the complete list of prime
factors and the work tapes are blank. No ordering of the list is required. -/
def answer (N : ℕ) (y : State (Bool ⊕ A) Cell Q) : Prop :=
  ∃ ps : List ℕ, ps.prod = N ∧ (∀ q ∈ ps, Nat.Prime q) ∧
    y.tapes (.inl false) = load (bits (BitXHeap.encode N.size N)) ∧
    y.tapes (.inl true) = load (bits (BitZOutput.write ps)) ∧
    (∀ a, y.tapes (.inr a) = load []) ∧
    BitZOutput.decode (BitZOutput.write ps) = some ps

/-- One finite machine works for every binary integer above one. Every halt
is correct and each fixed input halts almost surely. The two time clauses
determine elapsed time on every stream, including infinite runs. The same
machine attains the all-input, eventual and composite-input upper bounds. -/
theorem completeFactorisation :
    ∃ (A Q : Type) (q : Q) (M : Machine (Bool ⊕ A) Cell Q) (T : ℕ → Stream → ℝ≥0∞),
    let mean := fun N => ∫ w, (T N w).toReal ∂BitZFair.law
    let ratio := fun N => Real.log (max 1 (mean N)) / scale N
    let C := ((92 + 26 * Real.sqrt 13) / 27 : ℝ) ^ (1/3 : ℝ)
    Finite (Bool ⊕ A) ∧ Finite (Option Cell) ∧ Finite Q ∧
    (∀ N : ℕ, 1 < N →
      Measurable (T N) ∧
      (∫⁻ w, T N w ∂BitZFair.law) < ∞ ∧
      Integrable (fun w => (T N w).toReal) BitZFair.law ∧
      1 ≤ mean N ∧
      (∀ w t, first M q N w t → T N w = t ∧
        answer N ((M.next w)^[t] (initial q N))) ∧
      (∀ w, (¬ ∃ t, first M q N w t) → T N w = ∞) ∧
      (∀ᵐ w ∂BitZFair.law, ∃ t, first M q N w t ∧
        answer N ((M.next w)^[t] (initial q N)))) ∧
    limsup ratio atTop ≤ C ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, mean N ≤ Real.exp ((C + ε) * scale N)) ∧
    compositeAtTop.NeBot ∧ limsup ratio compositeAtTop ≤ C := by
  change UnconditionalChallenge.CoppersmithGoal
  exact completeFactorisation_coppersmith_unconditional

end OneNorm
