/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorCofactor

@[expose] public section

namespace Wave3GContentStripping

/-- The mandatory content is charged only to the determinant quotient.
After stripping it, the intercept is coprime to the physical stride. -/
theorem content {a h d : ℤ} (step : h*d≠0) (unit : IsCoprime a h) :
    let g := Int.gcd a (h*d)
    0<g ∧ (g:ℤ)∣d ∧ IsCoprime (a/(g:ℤ)) (h*d/(g:ℤ)) := by
  intro g
  have aDiv : (g:ℤ)∣a := Int.gcd_dvd_left _ _
  have hDiv : (g:ℤ)∣h*d := Int.gcd_dvd_right _ _
  have gp : 0<g := Nat.pos_of_ne_zero fun k => by
    rw [k,Nat.cast_zero] at hDiv
    exact step (zero_dvd_iff.mp hDiv)
  obtain ⟨s,t,bez⟩ := unit
  have z : d=s*(a*d)+t*(h*d) := by linear_combination -d*bez
  have detDiv : (g:ℤ)∣d := by
    rw [z]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left aDiv _) _)
      (dvd_mul_of_dvd_right hDiv _)
  exact ⟨gp,detDiv,Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd gp)⟩

/-- The stripped integer is a smooth witness exactly when its
unstripped absolute cofactor is smooth, provided the mandatory factor
is smooth. -/
theorem smooth_iff {cut g : ℕ} {value : ℤ} (dvd : (g:ℤ)∣value)
    (small : SmoothIntervals.smooth cut g) :
    SmoothIntervals.smooth cut value.natAbs ↔ SmoothIntervals.smooth cut (value/(g:ℤ)).natAbs := by
  have scaled := congrArg Int.natAbs (Int.ediv_mul_cancel dvd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at scaled
  unfold SmoothIntervals.smooth at small ⊢
  rw [Nat.mem_smoothNumbers'] at small
  rw [←scaled,Nat.mem_smoothNumbers',Nat.mem_smoothNumbers']
  constructor
  · intro v p pr pd
    exact v p pr (dvd_mul_of_dvd_left pd _)
  · intro v p pr pd
    obtain p1|p2 := pr.dvd_mul.mp pd
    · exact v p pr p1
    · exact small p pr p2

end Wave3GContentStripping

#print axioms Wave3GContentStripping.content
#print axioms Wave3GContentStripping.smooth_iff
