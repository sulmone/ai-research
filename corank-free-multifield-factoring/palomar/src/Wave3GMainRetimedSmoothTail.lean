/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedPopulationDebit
public import Wave3GTerminalLaw
import all Wave3GTerminalLaw
import all MainRoutedOwnTail

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedSmoothTail

open Filter Real Finset FifthOwnFieldCount FifthOwnRationalPopulation
open Wave3GMainRetimedIncidence (ordinaryPoints)
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree)
open scoped Classical Topology BigOperators

open private smallTail from MainRoutedOwnTail
open private degreeFits from Wave3GTerminalLaw

set_option maxHeartbeats 4100000
set_option maxRecDepth 16000

def count (n y b M V p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) : ℝ :=
  ∑ v∈points y M V p Q r,ScalarPopulations.ordinary b (fieldValue n Q r f v x)

theorem completed_count (n y b M V p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    DyadicSearchLaw.completed (count n y b M V p Q r f) xs =
      ((ordinaryPoints n y b M V p Q r f xs).card:ℝ) := by
  unfold DyadicSearchLaw.completed ordinaryPoints
  by_cases h : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · rw [ite_eq_left h,ite_eq_left h]
    unfold count ScalarPopulations.ordinary
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
  · simp only [ite_eq_right h,card_empty,Nat.cast_zero]

def centre (N n y b M V p Q r : ℕ) (B : ℚ) (f : FieldIncidences.Form (n+2)) : ℝ :=
  DyadicCoefficientDraw.tape (sigma N B) N.size (n+2)
    (fun xs=>((ordinaryPoints n y b M V p Q r f xs).card:ℝ))

theorem centre_exact (N n y b M V p Q r : ℕ) (B : ℚ) (f : FieldIncidences.Form (n+2)) :
    centre N n y b M V p Q r B f =
      finiteMean (sigma N B) N.size (n+2) (count n y b M V p Q r f) := by
  unfold centre finiteMean
  exact congrArg _ (funext (fun xs => (completed_count n y b M V p Q r f xs).symm))

/-- Transfer a checked score/proxy/residual comparison for one literal
retimed address to the ordinary count on its completed dyadic tape.
This accounts for exhaustion and keeps coefficient sampling unchanged. -/
theorem concentration :
    ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) (n y b M V p Q r : ℕ),
      n+2=degree N → ∀ _big : 64 ≤ N.size, ∀ f : FieldIncidences.Form (n+2),
      let E := finiteMean (sigma N B) N.size (n+2)
      let m := centre N n y b M V p Q r B f
      ∀ (S η : ℝ),0 < S → ∀ (U R W : (Fin (n+2)→ℤ)→ℝ),
        (∀ x,count n y b M V p Q r f x=U x+R x) →
        (∀ x,0 ≤ W x) →
        (∀ x,|U x-S| ≤ S/64+W x) →
        E (fun x => (R x)^2) ≤ 3*η*S^2 → E W ≤ η*S →
        2*exp (-((N.size:ℝ)^10)) ≤ η → 3*η ≤ 1/512 → η ≤ 1/32 →
        (7/8:ℝ)*S ≤ m ∧ m ≤ (35/32:ℝ)*S ∧
        DyadicCoefficientDraw.tape (sigma N B) N.size (n+2) (fun xs=>
          if m/2 < |((ordinaryPoints n y b M V p Q r f xs).card:ℝ)-m| then 1 else 0) ≤ 201*η := by
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [degreeFits dp du] with N fit
  intro B n y b M V p Q r deg big f E m S η pos U R W decomp W0 compare square exception tape small1 small2
  have dim : n+2 ≤ N.size := deg.trans_le fit
  obtain ⟨lo,hi,tail⟩ := smallTail big (sigma_pos B big) dim S η pos
    (count n y b M V p Q r f) U R W decomp W0 compare square exception tape small1 small2
  have em : m=E (count n y b M V p Q r f) := centre_exact N n y b M V p Q r B f
  refine ⟨em.symm ▸ lo,em.symm ▸ hi,?_⟩
  unfold twoSidedProbability at tail
  change DyadicCoefficientDraw.tape (sigma N B) N.size (n+2)
    (fun xs => if E (count n y b M V p Q r f)/2 < 
      |DyadicSearchLaw.completed (count n y b M V p Q r f) xs-E (count n y b M V p Q r f)|
      then 1 else 0) ≤ 201*η at tail
  simp_rw [←em,completed_count] at tail
  exact tail

end Wave3GMainRetimedSmoothTail

#print axioms Wave3GMainRetimedSmoothTail.centre_exact
#print axioms Wave3GMainRetimedSmoothTail.concentration
