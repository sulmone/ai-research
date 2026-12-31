/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedNearLaw

@[expose] public section

noncomputable section
namespace Wave3GProjectedSingleLaw

open Real Filter Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open GaussianSlice GaussianFibres GaussianPair PhysicalCentralRows PhysicalPointTest
open scoped Classical Topology
set_option maxHeartbeats 2200000

/-- The diagonal uses its intrinsic projected stride and ordinary
smooth test on the actual one-site Gaussian progression. -/
theorem positive (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (h e : ℕ) (T center : ℝ) (a : ℤ),
      0<h → h≤N → 0<T → h.Coprime a.natAbs →
      let R := (N.size:ℝ)
      let X := 8*R^11*T
      let Y := levelY e
      let d := ref (.ordinary (e:=e)) ⌊X⌋₊ h
      13≤⌊X⌋₊ → (1/2:ℝ)*H N≤Y → 2*Y≤workScale N → exp (-H N)≤d →
      rootScale N≤10*FixedContentBand.index e ⌊X⌋₊ 1 →
      FixedContentBand.index e ⌊X⌋₊ 1≤3*rootScale N →
      |center|≤X/2 → (workScale N+rootScale N*Y)/10≤15*log X-33*log (h:ℝ) →
      thetaError (T/h)≤1/2 →
      FibreWeights.mean (GaussianContent.w a h T center)
        (fun i => (test (.ordinary (e:=e))).read (GaussianContent.value a h i).natAbs)≤
          (D N)^(300007:ℝ)*d := by
  filter_upwards [Wave3GProjectedNearRows.row rh grh,Wave3GProjectedNearLaw.coefficient_price,
    AuxiliaryActualRootLaw.wide 1 zero_lt_one,timeTop.eventually_ge_atTop 1,
    InputDegreeScale.sizeTop.eventually_ge_atTop 128,geometry]
    with N rows coefficient noise H1 large geo
  intro h e T center a hp hn Tp unit R X Y d Xlarge Ylo Yhi dL uLo uHi cCap spectral flat
  let o : Request e := .ordinary
  let P := (D N)^(300000:ℝ)
  let B := (2*R+3)*(5*P+1)
  let Z : Mesh := ⟨T,h,a,Tp,Nat.cast_pos.mpr hp,flat⟩
  let f (i : ℤ) := (test o).read (GaussianContent.value a h i).natAbs
  have R0 : 0≤R := Nat.cast_nonneg _
  have P0 : 0≤P := rpow_nonneg (zero_le_one.trans geo.1) _
  have B0 : 0≤B := by dsimp only [B];positivity
  have d0 : 0≤d := (exp_pos _).le.trans dL
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) (zero_le_one.trans H1)).trans Ylo
  have ZW : Z.width=1*T := (one_mul _).symm
  have ZT : Z.step=((h*1:ℕ):ℝ) := by simp [Z]
  have cReserve : |center|≤X/2+R*T := cCap.trans (le_add_of_nonneg_right (mul_nonneg R0 Tp.le))
  have spectral' : (workScale N+rootScale N*Y)/10≤15*log X-33*log (((h*1:ℕ):ℝ)/1) := by
    simpa only [Nat.mul_one,div_one] using spectral
  have row := rows h 1 e T 1 1 center a Z hp hn (by decide) (Nat.one_le_of_lt (hp.trans_le hn))
    Tp zero_lt_one le_rfl le_rfl unit ZW ZT rfl Xlarge Ylo Yhi dL uLo uHi
    (by simpa using mul_nonneg (by norm_num : (0:ℝ)≤10) Y0)
    (by simpa using mul_nonneg (by norm_num : (0:ℝ)≤32) Y0) cReserve spectral'
  have row' : ∑i∈Z.central center R,f i≤Z.scale*(B*d) := by
    simpa only [f,o,B,FifthSourcePositiveRows.allowance,Nat.mul_one,physical,GaussianContent.value] using row
  have estimate := Z.testBound center R (B*d) R0 f (fun i => ((test o).unit _).1)
    (fun i => ((test o).unit _).2) row'
  have den := (Z.bounds center).2.1
  have wet := Z.scale_pos
  have mass : 0<∑'i,Z.w center i := (half_pos wet).trans_le den
  have R128 : 128≤R := Nat.cast_le.mpr large
  have HR : H N≤R := by
    have h : H N≤sqrt R := by simpa only [one_mul] using noise
    have r1 : 1≤R := by linarith only [R128]
    exact h.trans (sqrt_le_iff.mpr ⟨R0,le_self_pow₀ r1 (by decide : (2:ℕ)≠0)⟩)
  have tailPay : 4*tail R≤exp (-H N) := by
    rw [←exp_log (by norm_num : (0:ℝ)<4),GaussianSlice.tail,←exp_add]
    apply exp_le_exp.mpr
    have a := mul_le_mul_of_nonneg_right R128 R0
    have pi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg R)
    nlinarith only [a,pi,HR,R0,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have param : 2*(B+1)≤(D N)^(300007:ℝ) := by
    have r : 0≤2*(B+1) := by linarith only [B0]
    have Dp := zero_lt_one.trans_le geo.1
    apply (pow_le_pow_iff_left₀ r (rpow_nonneg Dp.le _) (by decide : (2:ℕ)≠0)).mp
    calc
      _ = 4*(B+1)^2 := by ring
      _ ≤ (D N)^(600014:ℝ) := coefficient
      _ = _ := by rw [←rpow_natCast,←rpow_mul Dp.le];congr 1;norm_num
  change (∑'i,Z.w center i*f i)/(∑'i,Z.w center i)≤_
  apply (div_le_iff₀ mass).mpr
  have small : B*d+4*tail R≤(B+1)*d := by
    have h := tailPay.trans dL
    nlinarith only [h]
  have w := (mul_le_mul_of_nonneg_right param d0)
  calc
    _ ≤ Z.scale*(B*d+4*tail R) := estimate
    _ ≤ Z.scale*((B+1)*d) := mul_le_mul_of_nonneg_left small wet.le
    _ = (2*(B+1)*d)*(Z.scale/2) := by ring
    _ ≤ ((D N)^(300007:ℝ)*d)*(Z.scale/2) := mul_le_mul_of_nonneg_right w (half_pos wet).le
    _ ≤ _ := mul_le_mul_of_nonneg_left den (mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) d0)

end Wave3GProjectedSingleLaw

#print axioms Wave3GProjectedSingleLaw.positive
