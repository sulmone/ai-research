/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedAddressBudgetCm

@[expose] public section

/-! Bound the normalized first moment of the actual rational population
on the rare-address set. The proof uses its counted second moment. -/
noncomputable section
namespace MainMarkedRareAddressCm

open Real FifthIncoming FifthChildRationalGrid
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem masked (q M : ℕ) [NeZero q] (R : ℕ→ℕ→ZMod q→ℝ) (bad : ℕ→ℕ→ZMod q→Prop)
    {m η P : ℝ} (m0 : 0 < m) (η0 : 0 < η) (η1 : η≤1) (P1 : 1≤P)
    (mass : markedMean q M (fun Q r s=>if bad Q r s then (1:ℝ) else 0)≤19*η)
    (square : markedMean q M (fun Q r s=>(R Q r s)^2)≤11*m^2) :
    markedMean q M (fun Q r s=>if bad Q r s then 1+P*(R Q r s/m) else 0)≤34*P*sqrt η := by
  let a := sqrt η
  have a0 : 0 < a := sqrt_pos.mpr η0
  have aa : a^2=η := sq_sqrt η0.le
  have a1 : a≤1 := (sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using η1⟩)
  have ηa : η≤a := by nlinarith only [aa,mul_nonneg a0.le (sub_nonneg.mpr a1)]
  have P0 : 0≤P := zero_le_one.trans P1
  let flag := fun Q r s=>if bad Q r s then (1:ℝ) else 0
  let normalized := fun Q r s=>(R Q r s)^2
  have comparison := markedMono q M
    (fun Q r s=>if bad Q r s then 1+P*(R Q r s/m) else 0)
    (fun Q r s=>(1+P/(2*a))*flag Q r s+(P*a/(2*m^2))*normalized Q r s)
    (fun Q _ r _ s _ => by
      have w : 0≤P*a/(2*m^2) := by positivity
      by_cases h : bad Q r s
      · rw [ite_eq_left h]
        simp only [flag,h,ite_true,mul_one,normalized]
        have t : R Q r s/m≤1/(2*a)+a/2*(R Q r s/m)^2 := by
          have hs := sq_nonneg (a*(R Q r s/m)-1)
          apply (le_of_mul_le_mul_right _ (show 0<2*a by positivity))
          have eq : (1/(2*a)+a/2*(R Q r s/m)^2)*(2*a)=1+(a*(R Q r s/m))^2 := by
            field_simp [a0.ne']
          rw [eq]
          nlinarith only [hs]
        have ht := mul_le_mul_of_nonneg_left t P0
        have eq : P*(1/(2*a)+a/2*(R Q r s/m)^2) =
            P/(2*a)+(P*a/(2*m^2))*(R Q r s)^2 := by
          field_simp [m0.ne',a0.ne']
        rw [eq] at ht
        linarith only [ht]
      · simp only [flag,normalized,h,ite_false,mul_zero,zero_add]
        exact mul_nonneg w (sq_nonneg _))
  rw [markedAdd,markedScale,markedScale] at comparison
  have c0 : 0≤1+P/(2*a) := by positivity
  have d0 : 0≤P*a/(2*m^2) := by positivity
  refine comparison.trans ((add_le_add (mul_le_mul_of_nonneg_left mass c0)
    (mul_le_mul_of_nonneg_left square d0)).trans ?_)
  have eq : (1+P/(2*a))*(19*η)+(P*a/(2*m^2))*(11*m^2)=19*η+15*P*a := by
    rw [←aa]
    field_simp [a0.ne',m0.ne']
    ring
  rw [eq]
  have h := mul_le_mul_of_nonneg_right P1 a0.le
  linarith only [ηa,h]

end MainMarkedRareAddressCm

#print axioms MainMarkedRareAddressCm.masked
