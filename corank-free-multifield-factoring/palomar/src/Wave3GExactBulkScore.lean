/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GContentStripping
public import PhysicalPointTest
import all PhysicalPointTest

@[expose] public section

noncomputable section
namespace Wave3GExactBulkScore

open PhysicalPointTest
open scoped Classical

theorem div_abs (q : ℕ) (qp : 0<q) (x : ℤ) (dvd : (q:ℤ)∣x) :
    (x/(q:ℤ)).natAbs=x.natAbs/q := by
  have c := congrArg Int.natAbs (Int.ediv_mul_cancel dvd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at c
  rw [←c,Nat.mul_div_cancel _ qp]

/-- The ordinary score used for the exact ancestor concentration
detects the algorithm's activated hit on the original bulk norm. -/
theorem hit {q e g : ℕ} (qp : 0<q) (x : ℤ) (dvd : (q:ℤ)∣x)
    (content : (g:ℤ)∣x/(q:ℤ)) (small : SmoothIntervals.smooth (2^e) g) :
    ScalarPopulations.hit (2^e) q x.natAbs ↔
      0<(test (.ordinary (e:=e))).read (x/(q:ℤ)/(g:ℤ)).natAbs := by
  have mark : q∣x.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr dvd)
  rw [ScalarPopulations.hit,and_iff_right mark,←div_abs q qp x dvd,
    Wave3GContentStripping.smooth_iff content small]
  let n := (x/(q:ℤ)/(g:ℤ)).natAbs
  change SmoothIntervals.smooth (2^e) n ↔ 0<(if SmoothIntervals.smooth (2^e) n then (1:ℝ) else 0)
  by_cases h : SmoothIntervals.smooth (2^e) n <;> simp [h]

theorem unit {e : ℕ} (n : ℕ) :
    0≤(test (.ordinary (e:=e))).read n ∧ (test (.ordinary (e:=e))).read n≤1 :=
  (test (.ordinary (e:=e))).unit n

end Wave3GExactBulkScore

#print axioms Wave3GExactBulkScore.hit
