/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedSmoothTail

@[expose] public section

noncomputable section
namespace Wave3GMainFloorResidentTail

open Filter Real Finset FiniteExpectation
open scoped Classical Topology

/-- A fixed resident population has at least half its reference
outside the paid residual-square and scalar-exception tails. -/
theorem tail {Ω : Type*} (P : Law Ω) (Z U R W : Ω→ℝ) (m ε : ℝ)
    (mp : 0 < m) (_ε0 : 0 ≤ ε)
    (decomp : ∀x∈P.support,Z x=U x+R x)
    (price : ∀x∈P.support,(63/64:ℝ)*m-W x ≤ U x)
    (W0 : ∀x∈P.support,0 ≤ W x)
    (signed : P.mean (fun x=>(R x)^2) ≤ ε*m^2)
    (exception : P.mean W ≤ ε*m) :
    P.prob (fun x=>Z x < m/2) ≤ 72*ε := by
  have small (x : Ω) (hx : x∈P.support)
      (r : (R x)^2 ≤ m^2/64) (w : W x ≤ m/8) : m/2 ≤ Z x := by
    have a : |R x| ≤ m/8 := by
      apply abs_le_of_sq_le_sq _ (by linarith only [mp])
      nlinarith only [r]
    linarith only [decomp x hx,price x hx,w,(abs_le.mp a).1,mp]
  let r := fun x=>64/m^2*(R x)^2
  let w := fun x=>8/m*W x
  have dominate (x : Ω) (hx : x∈P.support) :
      (if Z x < m/2 then (1:ℝ) else 0) ≤ r x+w x := by
    have r0 : 0 ≤ r x := mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    have w0 : 0 ≤ w x := mul_nonneg (div_nonneg (by norm_num) mp.le) (W0 x hx)
    by_cases bad : Z x < m/2
    · rw [ite_eq_left bad]
      by_cases large : m^2/64<(R x)^2
      · have p : 1 ≤ r x := by
          unfold r
          rw [div_mul_eq_mul_div]
          apply (le_div_iff₀ (sq_pos_of_pos mp)).mpr
          linarith only [large]
        linarith only [p,w0]
      · have largeW : m/8 < W x := lt_of_not_ge (fun t=>bad.not_ge (small x hx (le_of_not_gt large) t))
        have p : 1 ≤ w x := by
          unfold w
          rw [div_mul_eq_mul_div]
          apply (le_div_iff₀ mp).mpr
          linarith only [largeW]
        linarith only [p,r0]
    · rw [ite_eq_right bad]
      exact add_nonneg r0 w0
  change P.mean (fun x=>if Z x < m/2 then (1:ℝ) else 0) ≤ _
  have h := P.mono dominate
  change _ ≤ P.mean (fun x=>r x+w x) at h
  rw [P.mean_add] at h
  unfold r w at h
  rw [P.mean_scale,P.mean_scale] at h
  have first := mul_le_mul_of_nonneg_left signed (show 0 ≤ 64/m^2 from div_nonneg (by norm_num) (sq_nonneg _))
  have second := mul_le_mul_of_nonneg_left exception (show 0 ≤ 8/m from div_nonneg (by norm_num) mp.le)
  have a : (64/m^2)*(ε*m^2)=64*ε := by field_simp [mp.ne']
  have b : (8/m)*(ε*m)=8*ε := by field_simp [mp.ne']
  rw [a] at first
  rw [b] at second
  linarith only [h,first,second]

end Wave3GMainFloorResidentTail

#print axioms Wave3GMainFloorResidentTail.tail
