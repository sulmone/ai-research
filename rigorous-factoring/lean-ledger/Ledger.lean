import Ledger.Guards

namespace Ledger

-- Fin m uses i=0,...,m-1; the supplement uses h=i+1.
inductive Row
  | screen (i : Fin m)
  | other (j : OtherRow)

noncomputable def realCharge : Row → ℝ
  | .screen i => (privateScreen (i.val+1) : ℝ)
  | .other .recognitionFar => (quota + farPoint : ℚ) + (internalPrice : ℝ)*Real.sqrt farRadicand
  | .other .recognitionTop => (quota + topPoint : ℚ) + (τ : ℝ)*Real.sqrt topRadicand
  | .other row => (charge row : ℝ)

theorem real_other_lt (j : OtherRow) : realCharge (.other j) < budget := by
  have bound : (charge j : ℝ) < budget := by exact_mod_cast other_lt j
  suffices h : realCharge (.other j) ≤ (charge j : ℝ) from h.trans_lt bound
  cases j <;> first | exact realRecognition.1 | exact realRecognition.2 | rfl

theorem screen_real_eq (i : Fin m) : realCharge (.screen i) = (budget : ℝ) := by
  change (↑(privateScreen (i.val+1)) : ℝ) = ↑budget
  exact_mod_cast screen_eq (i.val+1) i.isLt

/-- All claims concern the fixed fine grid and its prescribed leading charges. -/
structure Certificate : Prop where
  leastDegree : ∀ n, IsLeast {d | degreeOK n d} (degree n)
  normalization : (∑ j ∈ Finset.range m, (3*w (j+1)^2/2)*mass (j+1)) = 1
  remainingMass : ∀ i : Fin m, tailMass (i.val+1) = ∑ j ∈ Finset.Icc (i.val+1) m, mass j
  positiveMargins : ∀ p ∈ margins, 0 < p.2
  bands : ∀ i : Fin m, BandGeometry i.val
  rounded : ∀ base e, 0 < e → RoundedStep base e
  privateScale : ∀ i : ℕ, Real.sqrt (↑(2*z i/(3*κ)) : ℝ) = (w i : ℝ)
  bandLog : Real.log ((1/f : ℚ) : ℝ) < 1
  shortProbeRange : ∀ t : ℕ, 1 ≤ t → 20*(t : ℝ)^3 < ((probeBits t : ℝ)-1)*Real.log 2
  means : meanAfterQuota = 2*ξ ∧ meanAfterQuota-κ*rate = ξ
  drawGap : budget-shapeDraws = τ*step
  rationalBounds : ∀ j, charge j < 21546302153/10^10
  screenEquality : ∀ i : Fin m, privateScreen (i.val+1) = 21546302153/10^10
  nextTwo : rawNear < shapeDraws ∧ ∀ j, j ≠ .rawNear → j ≠ .shapeDraws → charge j < rawNear
  maximum : IsGreatest (Set.range realCharge) (21546302153/10^10)
  binding : ∀ row, realCharge row = (budget : ℝ) ↔ ∃ i, row = Row.screen i

theorem fineLedger : Certificate := by
  refine ⟨degree_spec, normalized, fun i => tail_eq_sum _ i.isLt, margins_pos,
    fun i => bandGeometry _ i.isLt, roundedStep, privateRadical, bandLog, probeRange, meanIdentities,
    draw_gap, other_lt, fun i => screen_eq _ i.isLt, ?_, ?_, ?_⟩
  · constructor
    · decide +kernel
    · intro j
      cases j <;> decide +kernel
  · rw [show (21546302153/10^10 : ℝ) = (budget : ℝ) by norm_num [budget]]
    constructor
    · let first : Fin m := ⟨0, by decide +kernel⟩
      exact ⟨.screen first, screen_real_eq first⟩
    · rintro _ ⟨row, rfl⟩
      cases row with
      | screen i => exact (screen_real_eq i).le
      | other j => exact (real_other_lt j).le
  · intro row
    cases row with
    | screen i => exact ⟨fun _ => ⟨i, rfl⟩, fun _ => screen_real_eq i⟩
    | other j =>
      constructor
      · intro h
        exact ((real_other_lt j).ne h).elim
      · rintro ⟨i, h⟩
        cases h

end Ledger
