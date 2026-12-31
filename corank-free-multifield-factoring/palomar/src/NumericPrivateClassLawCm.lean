/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateDrawCm
public import ReachedPrintedClassBudget
import all ReachedPrintedClassBudget

@[expose] public section

/-! Apply the bounded class-draw retention law at the exact physical
array horizon, allowing the reached public draws between slots. -/
noncomputable section
namespace NumericPrivateClassLawCm

open Filter BitTape KalaiClassLaw KalaiOuterAcceptance AdaptiveClassDraw
open FairStoppedSuffix FairStoppedSuffix.Reader
open BoundedClassVector ClassSamplerPrecision

theorem retention (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3 ≤ scale N →
      ∀ (raw : ℕ) (tree : Plan (Reduced N) (raw+1)),
        ∃ B : ℕ, ∀ m, B ≤ m →
          (3/4 : ℝ) * ideal tree ≤
            uniform m (fun w => score (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N) tree w).1) := by
  filter_upwards [RoughAdaptiveClassTransfer.original rh grh] with N bound
  intro odd large raw tree
  have precision := precisionBits_ok (scale N) (raw+1)
  obtain ⟨B, law⟩ := bound odd large (precisionBits (scale N) (raw+1)) (raw+1)
    precision.1 (Nat.succ_pos raw) precision.2 tree
  refine ⟨B, fun m hm => ?_⟩
  have payment := ReachedPrintedClassBudget.retention (scale N) (raw+1) (Nat.succ_pos raw)
  exact (mul_le_mul_of_nonneg_right payment (AdaptiveClassDraw.nonneg tree)).trans (law m hm)

end NumericPrivateClassLawCm

#print axioms NumericPrivateClassLawCm.retention
