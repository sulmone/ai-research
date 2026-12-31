/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideGridProbabilityCm
public import RetimedWideCarrierCm
public import RetimedWideOrdinaryGeometryCm
public import Link1AcceptedClosure
public import Batteries.Tactic.OpenPrivate
import all RetimedWideCarrierCm

@[expose] public section

/-! Source and internal rational environments at their reached
retimed endpoints, including numeric reference floors and grid debt. -/
noncomputable section
namespace RetimedWideRationalCertificatesCm

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales
open AuxiliaryTaggedPopulation (reference)
open RetimedWideGeometryCm
open RetimedWideOrdinaryGeometryCm (numerator)
open Stage2RelaxedCarrier (relaxed_reference_floor)
open private loss_bound from RetimedWideCarrierCm
open scoped Topology

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

theorem source (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β ε : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (eps : 0<ε) (epsHi : ε≤1/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, 0<p → p≤alphabet (83/100) sourceCap N →
      let d := degreeRate β
      let W := sourceWidth β ε
      let Yc := sourceChild β ε
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let m := reference 1 p y M V
      exp ((1/2:ℝ)*H N)≤ m ∧
      exp ((numerator β W/(3*Yc)+(Yc+ε)+2*(ε/8))*H N)≤ m ∧
      AuxiliaryOriginalMoment.avg 1 M (AuxiliaryActualRationalLaw.failures 1 p y M V)≤
        16*exp (-((1/2:ℝ)*H N)) ∧
      AuxiliaryOriginalMoment.avg 1 M (RetimedWideGridProbabilityCm.bad (q:=1) p y (mesh N) M V)≤
        exp (-(1/8:ℝ)*H N) := by
  let d := degreeRate β
  let W := sourceWidth β ε
  let Yc := sourceChild β ε
  let η := ε/8
  have dp := (bounds lo hi eps.le epsHi).1
  have geom := RetimedWideOrdinaryGeometryCm.source lo hi eps.le epsHi
  have wp := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le geom.wide
  have ηp : 0<η := by unfold η; positivity
  have price := (loss_bound lo).trans_lt (show (1/4:ℝ)<1/2 by norm_num)
  have rational := relaxed_reference_floor rh (d:=d) (W:=W) (dA:=d) (A:=rationalCap)
    (dP:=83/100) (P:=sourceCap) (dQ:=d) (Q:=1/2) (Z:=sourceCap+η) (ε:=η)
    dp wp dp (by norm_num [rationalCap]) (by norm_num) (by norm_num [sourceCap]) dp
    (by norm_num) ηp price
  filter_upwards [rational,timeTop.eventually_gt_atTop 0,
    (alphabetScale (83/100) sourceCap (by norm_num) (by norm_num [sourceCap])).eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ ηp)),
    RetimedWideCarrierCm.source rh (Link1AcceptedClosure.production_character_grh grh) lo hi eps.le epsHi,
    RetimedWideGridProbabilityCm.grid rh (Link1AcceptedClosure.production_character_grh grh)
      lo hi wp (by norm_num : (0:ℝ)<83/100) (by norm_num [sourceCap] : 0<sourceCap)] with
      N rational Hpos size carrier grid
  intro p pp pcap d' W' Yc' M V y m
  have pLog := (log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr pcap)).trans
    ((div_lt_iff₀ Hpos).mp size).le
  have raw := rational 1 p pp pcap (Or.inl rfl) (by simpa only [Nat.cast_one,log_one,zero_add,add_zero] using pLog)
  have base : 1/d/(3*rationalCap)=rationalLoss β := by
    dsimp only [d,rationalLoss]
    rw [div_div]
    congr 1
    ring
  rw [base] at raw
  have price : numerator β W/(3*Yc)+(Yc+ε)+2*η≤2*W-(sourceCap+η)-rationalLoss β-η := by
    have closed := source_paid lo hi eps.le epsHi
    dsimp only [numerator,d,W,Yc,η,sourceWidth] at closed ⊢
    linarith only [closed,eps]
  have strong := (exp_le_exp.mpr (mul_le_mul_of_nonneg_right price Hpos.le)).trans raw
  have αp : 0≤numerator β W/(3*Yc) := by
    have yp : 0<Yc := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le geom.cutoff
    unfold numerator
    exact div_nonneg (add_nonneg (one_div_nonneg.mpr dp.le) (mul_nonneg dp.le wp.le)) (by positivity)
  have low : (1/2:ℝ)≤numerator β W/(3*Yc)+(Yc+ε)+2*η := by
    have a := lo.trans geom.cutoff
    dsimp only [η]
    linarith only [αp,a,eps]
  have half := (exp_le_exp.mpr (mul_le_mul_of_nonneg_right low Hpos.le)).trans strong
  exact ⟨half,strong,carrier p pp pcap,
    grid 1 p (by infer_instance) pp (Nat.coprime_one_right _) pcap
      (Nat.pow_pos (by decide)) (Or.inl rfl) half⟩

theorem internal (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β : ℚ} {ε P : ℝ} (lo : (95/100:ℝ)≤β) (hi : (β:ℝ)≤24/25)
    (eps : 0<ε) (epsHi : ε≤1/10000) (parent : (β:ℝ)≤P) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ pr : q.Prime,
      LatePrivateCutoffs.units β N<q → q≤alphabet (degreeRate β) P N →
      let _ : NeZero q := ⟨pr.ne_zero⟩
      let d := degreeRate β
      let W := innerWidth β ε P
      let Yc := child β ε P
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let m := reference q 1 y M V
      2<q ∧ log (q:ℝ)≤(P+ε/8)*H N ∧
      exp ((1/2:ℝ)*H N)≤ m ∧
      exp ((numerator β W/(3*Yc)+ε+2*(ε/8))*H N)≤ m ∧
      AuxiliaryOriginalMoment.avg q M (AuxiliaryActualRationalLaw.failures q 1 y M V)≤
        16*exp (-((1/2:ℝ)*H N)) ∧
      AuxiliaryOriginalMoment.avg q M (RetimedWideGridProbabilityCm.bad (q:=q) 1 y (mesh N) M V)≤
        exp (-(1/8:ℝ)*H N) := by
  let d := degreeRate β
  let W := innerWidth β ε P
  let Yc := child β ε P
  let η := ε/8
  have bp : 0<(β:ℝ) := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have Pp := bp.trans_le parent
  have dp := (bounds lo hi eps.le epsHi).1
  have wp := bp.trans_le (RetimedWideOrdinaryGeometryCm.inner lo hi eps.le epsHi parent).wide
  have ηp : 0<η := by unfold η; positivity
  have price := (loss_bound lo).trans_lt (show (1/4:ℝ)<9/10 by norm_num)
  have rational := relaxed_reference_floor rh (d:=d) (W:=W) (dA:=d) (A:=rationalCap)
    (dP:=d) (P:=β) (dQ:=d) (Q:=9/10) (Z:=P+η) (ε:=η)
    dp wp dp (by norm_num [rationalCap]) dp bp dp (by norm_num) ηp price
  filter_upwards [rational,
    (alphabetScale d P dp Pp).eventually (Iio_mem_nhds (lt_add_of_pos_right _ ηp)),
    (alphabetScale d (9/10) dp (by norm_num)).eventually (Iio_mem_nhds (show (9/10:ℝ)<93/100 by norm_num)),
    (LatePrivateCutoffs.units_limit bp).eventually (Ioi_mem_nhds (show (93/100:ℝ)<β by linarith only [lo])),
    timeTop.eventually_ge_atTop 10,RetimedWideCarrierCm.internal rh (Link1AcceptedClosure.production_character_grh grh) lo eps.le parent,
    RetimedWideGridProbabilityCm.grid rh (Link1AcceptedClosure.production_character_grh grh)
      lo hi wp dp Pp] with N rational cap last units Hbig carrier grid
  intro q prime lower upper _nonzero d' W' Yc' M V y m
  let _ : NeZero q := ⟨prime.ne_zero⟩
  have Hpos : 0<H N := (by norm_num : (0:ℝ)<10).trans_le Hbig
  have logBound := (log_le_log (Nat.cast_pos.mpr prime.pos) (Nat.cast_le.mpr upper)).trans
    ((div_lt_iff₀ Hpos).mp cap).le
  have unitLog := (lt_div_iff₀ Hpos).mp units
  have unitPos : 0<(LatePrivateCutoffs.units β N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qLog := unitLog.trans (log_lt_log unitPos (Nat.cast_lt.mpr lower))
  have qLarge : 2<q := by
    have b : log (2:ℝ)<log (q:ℝ) := by
      linarith only [qLog,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (log_lt_log_iff (by norm_num : (0:ℝ)<2) (Nat.cast_pos.mpr prime.pos)).mp b
  have cutoff : alphabet d (9/10) N≤LatePrivateCutoffs.units β N := by
    have a0 : 0<(alphabet d (9/10) N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact Nat.cast_le.mp ((log_lt_log_iff a0 unitPos).mp
      (((div_lt_iff₀ Hpos).mp last).trans unitLog)).le
  have raw := rational q 1 (by decide) (Nat.pow_pos (by decide))
    (Or.inr ⟨prime,cutoff.trans lower.le⟩)
    (by simpa only [Nat.cast_one,log_one,add_zero,zero_add] using logBound)
  have base : 1/d/(3*rationalCap)=rationalLoss β := by
    dsimp only [d,rationalLoss]
    rw [div_div]
    congr 1
    ring
  rw [base] at raw
  have price : numerator β W/(3*Yc)+ε+2*η≤2*W-(P+η)-rationalLoss β-η := by
    have closed := inner_paid lo hi eps.le epsHi (P:=P)
    dsimp only [numerator,d,W,Yc,η,innerWidth] at closed ⊢
    linarith only [closed,eps]
  have strong := (exp_le_exp.mpr (mul_le_mul_of_nonneg_right price Hpos.le)).trans raw
  have low : (1/2:ℝ)≤2*W-(P+η)-rationalLoss β-η := by
    dsimp only [W,innerWidth,η]
    have loss : rationalLoss (β:ℝ)≤1/4 := base ▸ loss_bound lo
    linarith only [lo,eps,loss]
  have half := (exp_le_exp.mpr (mul_le_mul_of_nonneg_right low Hpos.le)).trans raw
  have qlo : (1/2:ℝ)*H N≤log (q:ℝ) := by linarith only [qLog,Hpos]
  exact ⟨qLarge,logBound,half,strong,carrier q prime lower upper,
    grid q 1 (by infer_instance) (by decide) (Nat.coprime_one_left _)
      (Nat.pow_pos (by decide)) upper (Or.inr ⟨prime,qlo⟩) half⟩

end RetimedWideRationalCertificatesCm

#print axioms RetimedWideRationalCertificatesCm.source
#print axioms RetimedWideRationalCertificatesCm.internal
