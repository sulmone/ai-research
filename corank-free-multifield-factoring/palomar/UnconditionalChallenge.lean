/- SPDX-License-Identifier: MIT -/
/- Statement adapted from Adam Brown's CompleteFactorisation20261216 (commit 1579061e78f399910ec944f75ad725a1e97ef60c),
   Copyright (c) 2026 Adam Brown; see LICENSE-MIT and ../NOTICE for full MIT license terms. -/
module

public import BitTapeRecord
public import BitTapePhysical
public import BitZOutput
public import BitZFair
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
import all BitTapeRecord
import all BitTapePhysical
import all BitZOutput
import all BitZFair

@[expose] public section

/-! The standalone factorisation statement at the Coppersmith coefficient.
The tape and probability definitions are shared with the staged challenge. -/

noncomputable section
namespace UnconditionalChallenge

open BitTape MeasureTheory Filter
open scoped ENNReal

/-- The logarithmic scale in the subexponential bound. -/
def scale (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ (1/3 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (2/3 : ℝ)

/-- Composite numbers tending to infinity. -/
def compositeAtTop : Filter ℕ :=
  atTop ⊓ Filter.principal {N : ℕ | 1 < N ∧ ¬Nat.Prime N}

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

def CoppersmithGoal : Prop :=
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
    compositeAtTop.NeBot ∧ limsup ratio compositeAtTop ≤ C

end UnconditionalChallenge
