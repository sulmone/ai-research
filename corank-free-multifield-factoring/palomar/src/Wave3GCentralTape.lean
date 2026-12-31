/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorMass
public import AuxiliaryActualRootLaw
import all AuxiliaryActualRootLaw

@[expose] public section

noncomputable section
namespace Wave3GCentralTape

open Real Filter CoefficientFibres GaussianFibres IntegerInputScales
open RootLikelihood (total)
open scoped Classical Topology
set_option maxHeartbeats 1900000
set_option maxRecDepth 11000

/-- The actual coefficient norm outside the central fibre guard. -/
def bad {d : ℕ} (j σ : ℕ) (c : Fin d→ℤ) : ℝ :=
  if (σ:ℝ)*(j:ℝ)^2<‖coefficientVector c‖ then 1 else 0

theorem unit {d : ℕ} (j σ : ℕ) (c : Fin d→ℤ) : |bad j σ c|≤1 := by
  unfold bad
  split <;> norm_num

/-- The raw coefficient box loses only the true Gaussian norm tail.
Compare with double width prior to applying the finite-tape estimate. -/
theorem ideal {d : ℕ} (j σ : ℕ) (jbig : 64≤j) (σp : 0<σ) (dsmall : d≤j) :
    FibreWeights.mean (CoefficientLaw.raw (σ:ℝ)) (bad (d:=d) j σ)≤exp (-(j:ℝ)^4) := by
  let J := (j:ℝ)
  let s := (σ:ℝ)
  let w := CoefficientLaw.raw (k:=d) s
  let v := CoefficientLaw.raw (k:=d) (2*s)
  let K := exp (-(Real.pi*J^4/2))
  have sp : 0<s := Nat.cast_pos.mpr σp
  have s1 : 1≤s := Nat.one_le_cast.mpr σp
  have sg : 1≤2*s := by linarith only [s1]
  have J64 : 64≤J := Nat.cast_le.mpr jbig
  have J0 : 0≤J := by linarith only [J64]
  have J1 : 1≤J := by linarith only [J64]
  have wSum := CoefficientLaw.summable (k:=d) s1
  have vSum := CoefficientLaw.summable (k:=d) sg
  have w0 (c : Fin d→ℤ) : 0≤w c := (exp_pos _).le
  have term (c : Fin d→ℤ) : w c*bad j σ c≤K*v c := by
    unfold bad
    split
    next h =>
      rw [mul_one]
      unfold w v K CoefficientLaw.raw gaussian
      rw [←exp_add,exp_le_exp]
      have h1 : J^2≤‖coefficientVector c‖/s := (le_div_iff₀ sp).mpr (by
        change s*J^2<‖coefficientVector c‖ at h
        exact (mul_comm s (J^2)) ▸ h.le)
      have pow := pow_le_pow_left₀ (sq_nonneg J) h1 2
      have eq : ‖coefficientVector c‖/(2*s)=(‖coefficientVector c‖/s)/2 := by ring
      rw [eq]
      have q := mul_le_mul_of_nonneg_left pow pi_pos.le
      have z := mul_nonneg pi_pos.le (sq_nonneg (‖coefficientVector c‖/s))
      nlinarith only [q,z]
    next miss =>
      rw [mul_zero]
      exact mul_nonneg (exp_pos _).le (exp_pos _).le
  have den : 0<∑'c,w c :=
    FibreWeights.positive wSum w0 (j:=fun _ => 0) (exp_pos _)
  have obs := (CoefficientLaw.boundedMul wSum w0 _ (unit j σ)).tsum_le_tsum term (vSum.mul_left K)
  rw [tsum_mul_left] at obs
  have Total : (∑'c,v c)≤(12:ℝ)^d*(∑'c,w c) := by
    dsimp only [w,v]
    rw [Wave3GAncestorMass.total_product sg,Wave3GAncestorMass.total_product s1,←mul_pow]
    have lo := (BoundedGaussian.coarseTotal s1).1
    have hi := (BoundedGaussian.coarseTotal sg).2
    have cap : RootLikelihood.total (2*s)≤12*RootLikelihood.total s := by
      linarith only [lo,hi]
    have z : 0≤RootLikelihood.total (2*s) := (by positivity : 0≤(2*s)/3).trans (BoundedGaussian.coarseTotal sg).1
    exact pow_le_pow_left₀ z cap _
  have norm : K*(12:ℝ)^d≤exp (-J^4) := by
    rw [←exp_log (show (0:ℝ)<12 by norm_num),←exp_nat_mul]
    dsimp only [K]
    rw [←exp_add,exp_le_exp]
    have high : (d:ℝ)≤J := Nat.cast_le.mpr dsmall
    have big := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤64) J64 3
    have q := mul_le_mul_of_nonneg_right big J0
    have pi := mul_le_mul_of_nonneg_right pi_gt_three.le (pow_nonneg J0 4)
    have l12 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)
    have p := mul_le_mul l12 high (Nat.cast_nonneg d) (by norm_num : (0:ℝ)≤12-1)
    nlinarith only [q,pi,p,J0]
  unfold FibreWeights.mean
  apply (div_le_iff₀ den).mpr
  calc
    _ ≤ K*∑'c,v c := obs
    _ ≤ K*((12:ℝ)^d*(∑'c,w c)) := mul_le_mul_of_nonneg_left Total (exp_pos _).le
    _ = (K*(12:ℝ)^d)*(∑'c,w c) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right norm den.le

/-- The complete finite coefficient tape outside the central guard
has negligible mass compared with every scheduled source floor. -/
theorem finite : ∀ᶠ N : ℕ in atTop,∀{d σ : ℕ},0<σ → d≤N.size →
    DyadicCoefficientDraw.tape σ N.size d
      (DyadicSearchLaw.completed (bad (d:=d) N.size σ))≤exp (-(100*H N)) := by
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 128,
    AuxiliaryActualRootLaw.wide 1 zero_lt_one] with N large wide
  intro d σ σp dim
  let J := (N.size:ℝ)
  have J128 : 128≤J := Nat.cast_le.mpr large
  have J1 : 1≤J := by linarith only [J128]
  have J0 : 0≤J := zero_le_one.trans J1
  have HJ : H N≤J := by
    have z : H N≤sqrt J := by simpa only [one_mul] using wide
    exact z.trans (sqrt_le_iff.mpr ⟨J0,le_self_pow₀ J1 (by decide : (2:ℕ)≠0)⟩)
  have n := (by decide : 64≤128).trans large
  have approx := DyadicSearchLaw.originalSigned N.size σ d n σp dim (bad N.size σ) (unit _ _)
  have ideal := ideal N.size σ n σp dim
  have front := (abs_le.mp approx).2
  have q : J^4≤J^10 := pow_le_pow_right₀ J1 (by decide)
  have t : 3*exp (-J^4)≤exp (-(100*H N)) := by
    rw [←exp_log (by norm_num : (0:ℝ)<3),←exp_add,exp_le_exp]
    have b := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤128) J128 3
    have c := mul_le_mul_of_nonneg_right b J0
    nlinarith only [HJ,c,J128,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have ty : exp (-J^10)≤exp (-J^4) := exp_le_exp.mpr (neg_le_neg q)
  change _≤exp (-(100*H N))
  linarith only [front,ideal,t,ty]

end Wave3GCentralTape

#print axioms Wave3GCentralTape.ideal
#print axioms Wave3GCentralTape.finite
