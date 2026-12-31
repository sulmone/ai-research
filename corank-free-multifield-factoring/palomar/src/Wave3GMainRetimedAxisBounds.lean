/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedAxisShape
public import Wave3GMainRoutedCrop

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedAxisBounds

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open OriginalUniformSignedScales (levelY)
open TenScreenSchedule (delta_10)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Topology

set_option maxHeartbeats 3700000
set_option maxRecDepth 15500

/-- Every native pair-grid endpoint and every parent divisor inherits
the actual routed smooth lower bound. The entire retained crop costs
less than the already proved negative logarithmic allowance. -/
theorem bounds (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ (e e' : ℕ) (X logV : ℝ),
      let d : ℝ := ActualFieldDegree.degree delta_10 N
      let Y := levelY e'
      2 ≤ X → H N ≤ 2*Y → logV ≤ workScale N → workScale N/300 ≤ logV →
      (7/10:ℝ)*logV ≤ Y → Y ≤ logV →
      (d-1)*(logV-log 2) ≤ log X → log X ≤ (d-1)*logV+4*workScale N →
      (∀ p : ℕ,0 < p → p ≤ 2^e → log (p:ℝ) ≤ workScale N) →
      AxisBounds N e e' X := by
  filter_upwards [Wave3GMainRoutedDensity.density_cropped rh,
    workTop.eventually_ge_atTop 1,scaleTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0] with N density W1 rp Hp
  intro e e' X logV d Y X2 yL vU vL yv vy radL radU parent
  let y : ℝ := ((2^e':ℕ):ℝ)
  have yp : 0 < y := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have y1 : 1 ≤ y := Nat.one_le_cast.mpr (Nat.one_le_pow _ _ (by decide))
  have xp : 0 < X := (by norm_num : (0:ℝ) < 2).trans_le X2
  have A : (log y:ℝ) ≤ workScale N := vy.trans vU
  have Yp : 0 < Y := by linarith only [yL,Hp]
  have cropAt (x p : ℕ) (pp : 0 < p) (ph : p ≤ 2^e)
      (near : X/(2*y^256) ≤ (x:ℝ)) (far : (x:ℝ) ≤ X) :
      0 < x ∧ p ≤ x ∧ rootScale N ≤ 10*FixedContentBand.index e' x p ∧
        FixedContentBand.index e' x p ≤ 3*rootScale N ∧
        exp (-(966/1000:ℝ)*H N) ≤ FixedContentBand.dens e' x p := by
    have ppos : (0:ℝ) < p := Nat.cast_pos.mpr pp
    have pp1 : (1:ℝ) ≤ p := Nat.one_le_cast.mpr pp
    have pCrop : X/(2*y^256*(p:ℝ)) ≤ (x:ℝ)/p := by
      rw [←div_div]
      exact div_le_div_of_nonneg_right near ppos.le
    have pFar : (x:ℝ)/p ≤ X := (div_le_self (Nat.cast_nonneg _) pp1).trans far
    obtain ⟨p0,lower,upper⟩ := Wave3GMainRoutedCrop.bounds W1 xp yp ppos A (parent p pp ph)
      pCrop pFar radL radU
    have y0 : 0 ≤ workScale N := by linarith only [W1]
    obtain ⟨uL,uU,_,bound,_,_⟩ := density e' ((x:ℝ)/p) logV 1 p0 zero_lt_one
      yL vU vL yv vy lower upper (by simpa only [log_one] using (show 0 ≤ 2*workScale N by positivity))
    change rootScale N/10 ≤ FixedContentBand.index e' x p at uL
    change FixedContentBand.index e' x p ≤ 3*rootScale N at uU
    have positive : 0 < x := Nat.cast_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ ppos).mp p0)
    have sq : 0 < log ((x:ℝ)/p) := by
      simpa only [zero_mul] using (lt_div_iff₀ Yp).mp
        ((div_pos rp (by norm_num : (0:ℝ) < 10)).trans_le uL)
    have above : (1:ℝ) < (x:ℝ)/p := (log_pos_iff p0.le).mp sq
    have pLe : p ≤ x := Nat.cast_le.mp ((one_le_div ppos).mp above.le)
    have h : exp (-(966/1000:ℝ)*H N) ≤ exp (-(42/100:ℝ)*H N) :=
      exp_le_exp.mpr (by linarith only [Hp])
    change exp (-(42/100:ℝ)*H N) ≤ FixedContentBand.dens e' x p at bound
    exact ⟨positive,pLe,by linarith only [uL],uU,h.trans bound⟩
  have floorNear : X/(2*y^256) ≤ (⌊X⌋₊:ℕ) := by
    have h := Nat.lt_floor_add_one X
    have half : X/2 ≤ (⌊X⌋₊:ℕ) := by linarith only [X2,h]
    have pow := one_le_pow₀ y1 (n:=256)
    exact (div_le_div_of_nonneg_left xp.le (by norm_num : (0:ℝ) < 2)
      (by linarith only [pow] : (2:ℝ) ≤ 2*y^256)).trans half
  have floorFar := Nat.floor_le xp.le
  constructor
  · intro p pp ph
    have h := cropAt ⌊X⌋₊ p pp ph floorNear floorFar
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  · intro z p pp ph near far
    have near' := near
    rw [show (256:ℝ)=((256:ℕ):ℝ) by norm_num,Real.rpow_natCast] at near'
    exact cropAt z p pp ph near' far

end Wave3GMainRetimedAxisBounds

#print axioms Wave3GMainRetimedAxisBounds.bounds
