/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideReferenceFloorCm

@[expose] public section

/-! The shared inverse budget pays the actual wide rational
population and its raw rank volume at the reference-sum scale. -/
noncomputable section
namespace RetimedWideVolumeQuotaCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (timeTop)
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest
open RetimedWideGeometryCm (degreeRate rationalLoss rationalCap)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open scoped Classical Topology BigOperators

set_option maxRecDepth 20500
set_option maxHeartbeats 7300000

theorem field (rh : RiemannHypothesis) {β : ℚ} {W Yc dc K η : ℝ}
    (lo : (95/100:ℝ)≤β) (geom : Window β W Yc) (cutDegree : 0<dc)
    (cap : 0≤K) (ηp : 0<η)
    (room : numerator β W/(3*Yc)+rationalLoss β+4*η≤β) :
    ∀ᶠ N : ℕ in atTop, ∀ q p Q r : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let e := bits dc Yc N
      let inverse := LatePrivateCutoffs.units β N
      0<q → 0<p → log (q:ℝ)≤K*H N → Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q,
      let S := AuxiliaryTaggedPoints.points q p y M V Q r s
      let m := AuxiliaryTaggedPopulation.reference q p y M V
      let volume := (V:ℝ)^2/((p:ℝ)*q)
      let μ := ∑ v∈S,ref (.ordinary (e:=e))
        ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs
      volume*exp (-((rationalLoss β+η)*H N))≤ m → m/2≤S.card →
      0<μ ∧ (S.card:ℝ)≤(inverse:ℝ)*μ ∧ 4*volume≤(inverse:ℝ)*μ := by
  let α := numerator β W/(3*Yc)
  have βp : 0<(β:ℝ) := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have loss0 : 0≤rationalLoss β := by unfold rationalLoss rationalCap degreeRate; positivity
  filter_upwards [RetimedWideReferenceFloorCm.point rh lo geom cutDegree cap ηp,
    (LatePrivateCutoffs.units_limit βp).eventually (Ioi_mem_nhds (sub_lt_self (β:ℝ) ηp)),
    timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log 8/η)] with
    N reference lower Hpos large
  intro q p Q r d M V y e inverse qp pp qcap hQ hr s S m volume μ volLow half
  have up : 0<(inverse:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vinv : exp (((β:ℝ)-η)*H N)≤(inverse:ℝ) :=
    (exp_le_exp.mpr ((lt_div_iff₀ Hpos).mp lower).le).trans_eq (exp_log up)
  have Vpos : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have volPos : 0<volume := div_pos (sq_pos_of_pos Vpos) (mul_pos (Nat.cast_pos.mpr pp) (Nat.cast_pos.mpr qp))
  let L := exp (-((α+η)*H N))
  have Lpos : 0<L := exp_pos _
  have sumBound : (S.card:ℝ)*L≤μ := by
    have f := sum_le_sum (s:=S) (fun v hv => reference q p y Q r qp pp qcap hQ hr s v hv)
    rwa [sum_const,nsmul_eq_mul] at f
  have sizePos : 0<(S.card:ℝ) :=
    (half_pos ((mul_pos volPos (exp_pos _)).trans_le volLow)).trans_le half
  have product : exp ((((β:ℝ)-η)-(α+η))*H N)≤(inverse:ℝ)*L := by
    rw [show (((β:ℝ)-η)-(α+η))*H N=((β:ℝ)-η)*H N + -((α+η)*H N) by ring,exp_add]
    exact mul_le_mul_of_nonneg_right vinv Lpos.le
  have payRational : 1≤(inverse:ℝ)*L :=
    (one_le_exp (mul_nonneg (by dsimp only [α] at room ⊢; linarith only [room,loss0,ηp]) Hpos.le)).trans product
  have enough : 8≤exp (η*H N) := (log_le_iff_le_exp (by norm_num : (0:ℝ)<8)).mp
    (by have g := (div_le_iff₀ ηp).mp large; linarith only [g,mul_comm η (H N)])
  have payVolume : 8≤exp (-((rationalLoss β+η)*H N))*((inverse:ℝ)*L) := by
    have h := mul_le_mul_of_nonneg_left product (exp_pos (-((rationalLoss β+η)*H N))).le
    rw [←exp_add] at h
    exact enough.trans ((exp_le_exp.mpr (by
      have c : η≤((β:ℝ)-η)-(α+η)-(rationalLoss β+η) := by
        dsimp only [α] at room ⊢
        linarith only [room]
      have b := mul_le_mul_of_nonneg_right c Hpos.le
      linarith only [b])).trans h)
  have paySum := mul_le_mul_of_nonneg_left sumBound up.le
  have enoughVolume := (div_le_div_of_nonneg_right volLow (by norm_num : (0:ℝ)≤2)).trans half
  refine ⟨(mul_pos sizePos Lpos).trans_le sumBound,?_,?_⟩
  · exact (le_mul_of_one_le_right sizePos.le payRational).trans
      ((by ring : (S.card:ℝ)*((inverse:ℝ)*L)=(inverse:ℝ)*((S.card:ℝ)*L)).le.trans paySum)
  · have cost := mul_le_mul_of_nonneg_right enoughVolume (mul_nonneg up.le Lpos.le)
    have charge := mul_le_mul_of_nonneg_left payVolume (half_pos volPos).le
    exact (show 4*volume≤_ by
      calc
        _ = (volume/2)*8 := by ring
        _ ≤ _ := charge
        _ = (volume*exp (-((rationalLoss β+η)*H N))/2)*((inverse:ℝ)*L) := by ring
        _ ≤ _ := cost
        _ = (inverse:ℝ)*((S.card:ℝ)*L) := by ring).trans paySum

end RetimedWideVolumeQuotaCm

#print axioms RetimedWideVolumeQuotaCm.field
