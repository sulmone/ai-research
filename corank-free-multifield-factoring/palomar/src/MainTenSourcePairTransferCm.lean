/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedUnmarkedPair
public import Wave3GMainRetimedNearPair
public import Wave3GMainRetimedFarPair
import all Wave3GTerminalLaw

@[expose] public section

/-! Pay the ideal pair tails directly on the retimed unmarked
coefficient tape, including its completed sampler convention. -/
noncomputable section
namespace MainTenSourcePairTransferCm

open Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open Wave3GPrivateTenMainInputs (sigma degree)
open Wave3GMainRetimedPairKernel (MarkedPlane)
open BinaryCoefficientLaw CoefficientCellLaw CoefficientPhaseLattice
open PhysicalPointTest
open scoped Classical Topology
open private degreeFits from Wave3GTerminalLaw

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 7300000

theorem price :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n Q r V : ℕ}, n+2=degree N →
    ∀ (_big : 64≤N.size) (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
      (P : MarkedPlane N B (q:=1) (Q:=Q) (r:=r) V f v w)
      (F G : ℕ→ℝ) (_F1 : ∀ m,|F m|≤1) (_G1 : ∀ m,|G m|≤1)
      (d d' bound : ℝ),exp (-H N)≤d → exp (-H N)≤d' →
      |FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (target (n:=n) P.geom)
        (allowed P.geom n P.root) (tests P.geom n P.root P.input F G)|≤bound →
      |FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
        (fun x=>F (FifthOwnFieldCount.fieldValue n Q r f v x)*G (FifthOwnFieldCount.fieldValue n Q r f w x))|≤
        bound+d*d'*(D N)^(-8*IntegerInputScales.B N) := by
  have dp : 0 < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [degreeFits dp du,OriginalSignedRootTape.precisionRate 1
    (by norm_num),IntegerInputScales.geometry] with N dims cost geo
  intro B n Q r V dg big f v w P F G F1 G1 d d' bound dl dl' ideal
  let a := FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
    (fun x=>F (FifthOwnFieldCount.fieldValue n Q r f v x)*G (FifthOwnFieldCount.fieldValue n Q r f w x))
  let b := FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (target (n:=n) P.geom)
    (allowed P.geom n P.root) (tests P.geom n P.root P.input F G)
  have diff : |a-b|≤2*exp (-((N.size:ℝ)^10)) :=
    Wave3GMainRetimedUnmarkedPair.finite big (dg.trans_le dims) f P F G F1 G1
  have paid := cost 1 (by decide) (Nat.pow_pos (by decide)) (exp (-H N)) (by simp)
  have growth := mul_le_mul dl dl' (exp_pos _).le ((exp_pos _).le.trans dl)
  have debt : 2*exp (-((N.size:ℝ)^10))≤d*d'*(D N)^(-8*IntegerInputScales.B N) := by
    have r := rpow_nonneg (zero_le_one.trans geo.1) (-8*IntegerInputScales.B N)
    have small : 2*exp (-((N.size:ℝ)^10))≤16*((1:ℕ):ℝ)*exp (-((N.size:ℝ)^10)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le
    exact small.trans (paid.trans (mul_le_mul_of_nonneg_right (by simpa only [pow_two] using growth) r))
  calc
    _ = |(a-b)+b| := by rw [sub_add_cancel]
    _ ≤ |a-b|+|b| := abs_add_le _ _
    _ ≤ _ := (add_le_add (diff.trans debt) ideal).trans_eq (add_comm _ _)

end MainTenSourcePairTransferCm

#print axioms MainTenSourcePairTransferCm.price
