import Ledger
namespace Schedule
open Ledger

theorem normalized {s : ℕ} {step mass last t : Q}
    (h : 3*(step^2*mass*squares s+t^2*last)/2 = 1) :
    (∑ i ∈ Finset.range s, 3*((i+1:ℕ):Q)^2*step^2*mass/2) + 3*t^2*last/2 = 1 := by
  calc
    _ = (∑ i ∈ Finset.range s, ((i:Q)+1)^2)*(3*step^2*mass/2)+3*t^2*last/2 := by
      rw [Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    _ = 1 := by rw [squares_sum]; linarith

theorem recognition (base scale rad hi : Q) (scalePos : 0 ≤ scale)
    (ep : 0 ≤ hi ∧ rad ≤ hi^2) :
    (base:ℝ)+scale*Real.sqrt rad ≤ ((base+scale*hi:Q):ℝ) := by
  have root : Real.sqrt (rad:ℝ) ≤ (hi:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by exact_mod_cast ep.1, by exact_mod_cast ep.2⟩
  push_cast
  gcongr

theorem timer (base rate mu hi : Q) (good : 0 ≤ rate ∧ 0 ≤ hi ∧ mu ≤ hi^3)
    (y : ℝ) (hy : y^3 = (mu:ℝ)) : (base:ℝ)+rate*y ≤ ((base+rate*hi:Q):ℝ) := by
  have bound : y ≤ (hi:ℝ) := by
    apply (Odd.strictMono_pow (show Odd 3 by decide)).le_iff_le.mp
    rw [hy]; exact_mod_cast good.2.2
  push_cast
  gcongr
  exact_mod_cast good.1

theorem bands (m trim z h x i : Q) (hm : 1 ≤ m) (hi : 1 ≤ i) (him : i ≤ m)
    (ht : trim = 1-1/(2*m)) (hp : 0 < trim) (hz : 0 < z)
    (hw : h < trim*z) (hc : x < trim*z) (hcw : x < h)
    (area : z < 2*h) (top : z < 1) :
    let f := (i/m)^2
    z*((i-1)/m)^2 < trim*z*f ∧ h*f < trim*z*f ∧ x*f < h*f ∧
      x*f < trim*z*f ∧ trim*z*f < z*f ∧ z*f < 2*h*f ∧ z*f < 1 := by
  dsimp
  have mpos : 0 < m := by linarith
  have ipos : 0 < i := by linarith
  have fpos : 0 < (i/m)^2 := by positivity
  have sep := sibling_gap m i hm hi him
  rw [← ht] at sep
  have h₁ : (i-1)^2 < trim*i^2 := by linarith
  have h₂ : trim < 1 := by
    rw [ht]
    exact sub_lt_self _ (by positivity)
  have fmax : (i/m)^2 ≤ 1 := by
    have hdiv : i/m ≤ 1 := (div_le_one mpos).2 him
    nlinarith [mul_nonneg (sub_nonneg.mpr hdiv) (show 0 ≤ 1+i/m by positivity)]
  refine ⟨?_, mul_lt_mul_of_pos_right hw fpos, mul_lt_mul_of_pos_right hcw fpos,
    mul_lt_mul_of_pos_right hc fpos, ?_, mul_lt_mul_of_pos_right area fpos, ?_⟩
  · have h₃ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₁ hz) (show 0 < 1/m^2 by positivity)
    convert h₃ using 1 <;> ring
  · exact mul_lt_mul_of_pos_right (by nlinarith [mul_pos (sub_pos.mpr h₂) hz]) fpos
  · exact (mul_le_of_le_one_right hz.le fmax).trans_lt top

#print axioms normalized
#print axioms recognition
#print axioms timer
#print axioms bands
end Schedule
