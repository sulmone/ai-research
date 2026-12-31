/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideVolumeQuotaCm
public import WideRelativeCarrierPriceCm
public import RetimedWideRationalCertificatesCm
public import Batteries.Tactic.OpenPrivate
import all RetimedWideCarrierCm

@[expose] public section

/-! Numeric report quotas at the exact retimed source and internal
cutoffs, on the actual rational population passing the lower test. -/
noncomputable section
namespace RetimedWideReachedVolumeQuotaCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (timeTop)
open AuxiliaryPrintedScales PhysicalPointTest
open RetimedWideGeometryCm
open RetimedWideOrdinaryGeometryCm (numerator)
open private loss_bound from RetimedWideCarrierCm
open scoped Classical Topology BigOperators

set_option maxRecDepth 23000
set_option maxHeartbeats 6900000

def Paid (N q p dN : ℕ) (d W : ℝ) (e : ℕ) : Prop :=
  let M := height d N
  let V := alphabet d W N
  let y := alphabet d rationalCap N
  ∀ Q∈fieldPrimes M,∀ r∈offsets M,∀ s : ZMod q,
  let S := AuxiliaryTaggedPoints.points q p y M V Q r s
  let μ := ∑ v∈S,ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊
    (FifthSourceUnit.step Q r v).natAbs
  AuxiliaryTaggedPopulation.reference q p y M V/2≤S.card →
  0<μ ∧ (S.card:ℝ)≤(dN:ℝ)*μ ∧ 4*((V:ℝ)^2/((p:ℝ)*q))≤(dN:ℝ)*μ

theorem source (rh : RiemannHypothesis) {β : ℚ} {ε dc : ℝ}
    (lo : (95/100:ℝ)≤β) (hi : (β:ℝ)≤24/25) (eps : 0<ε) (epsHi : ε≤1/10000)
    (cutDegree : 0<dc) :
    ∀ᶠ N : ℕ in atTop,∀ p : ℕ,0<p → p≤alphabet (83/100) sourceCap N →
      Paid N 1 p (LatePrivateCutoffs.units β N) (degreeRate β) (sourceWidth β ε)
        (bits dc (sourceChild β ε) N) := by
  let d := degreeRate β
  let W := sourceWidth β ε
  let η := ε/8
  have ηp : 0<η := by unfold η; positivity
  have dp := (bounds lo hi eps.le epsHi).1
  have geom := RetimedWideOrdinaryGeometryCm.source lo hi eps.le epsHi
  have wp := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le geom.wide
  have charge : numerator β W/(3*sourceChild β ε)+rationalLoss β+4*η≤β := by
    have h := source_paid lo hi eps.le epsHi
    dsimp only [W,numerator,η]
    linarith only [h,eps]
  have low : 1/d/(3*rationalCap)+η/2<1/2 := by
    dsimp only [η]
    have l := loss_bound lo
    change 1/d/(3*rationalCap)≤1/4 at l
    linarith only [l,epsHi]
  have rel := WideRelativeCarrierPriceCm.reference_price rh (d:=d) (W:=W) (dA:=d) (A:=rationalCap)
    (dP:=83/100) (P:=sourceCap) (dQ:=d) (Q:=1/2)
    dp wp dp (by norm_num [rationalCap]) (by norm_num) (by norm_num [sourceCap]) dp (by norm_num) ηp low
  filter_upwards [rel,RetimedWideVolumeQuotaCm.field (K:=0) rh lo geom cutDegree le_rfl ηp charge] with
    N rel bill
  intro p pp top Q hQ r hr s S μ many
  have exact := rel 1 p pp top (Or.inl rfl)
  have id : 1/d/(3*rationalCap)=rationalLoss β := by
    dsimp only [d,rationalLoss]
    rw [div_div]
    congr 1
    ring
  rw [id] at exact
  exact bill 1 p Q r (by decide) pp (by simp) hQ hr s exact many

theorem internal (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β : ℚ} {ε P dc : ℝ} (lo : (95/100:ℝ)≤β) (hi : (β:ℝ)≤24/25)
    (eps : 0<ε) (epsHi : ε≤1/10000) (parent : (β:ℝ)≤P) (cutDegree : 0<dc) :
    ∀ᶠ N : ℕ in atTop,∀ q : ℕ,q.Prime → LatePrivateCutoffs.units β N<q →
      q≤alphabet (degreeRate β) P N →
      Paid N q 1 (LatePrivateCutoffs.units β N) (degreeRate β) (innerWidth β ε P)
        (bits dc (child β ε P) N) := by
  let d := degreeRate β
  let W := innerWidth β ε P
  let η := ε/8
  have ηp : 0<η := by unfold η; positivity
  have bp : 0<(β:ℝ) := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have Pp := bp.trans_le parent
  have dp := (bounds lo hi eps.le epsHi).1
  have geom := RetimedWideOrdinaryGeometryCm.inner lo hi eps.le epsHi parent
  have wp := bp.trans_le geom.wide
  have charge : numerator β W/(3*child β ε P)+rationalLoss β+4*η≤β := by
    have h := inner_paid lo hi eps.le epsHi (P:=P)
    dsimp only [W,numerator,η]
    linarith only [h,eps]
  have low : 1/d/(3*rationalCap)+η/2<9/10 := by
    dsimp only [η]
    have l := loss_bound lo
    change 1/d/(3*rationalCap)≤1/4 at l
    linarith only [l,epsHi]
  have rel := WideRelativeCarrierPriceCm.reference_price rh (d:=d) (W:=W) (dA:=d) (A:=rationalCap)
    (dP:=d) (P:=P) (dQ:=d) (Q:=9/10)
    dp wp dp (by norm_num [rationalCap]) dp Pp dp (by norm_num) ηp low
  filter_upwards [rel,RetimedWideVolumeQuotaCm.field (K:=P+η) rh lo geom cutDegree
    (add_nonneg Pp.le ηp.le) ηp charge,RetimedWideRationalCertificatesCm.internal rh grh lo hi eps epsHi parent,
    (alphabetScale d (9/10) dp (by norm_num)).eventually (Iio_mem_nhds (show (9/10:ℝ)<93/100 by norm_num)),
    (LatePrivateCutoffs.units_limit bp).eventually (Ioi_mem_nhds (show (93/100:ℝ)<β by linarith only [lo])),
    timeTop.eventually_gt_atTop 0] with N rel bill frame last units Hpos
  intro q prime above top Q hQ r hr s S μ many
  have cut : alphabet d (9/10) N≤LatePrivateCutoffs.units β N := by
    have a0 : 0<(alphabet d (9/10) N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have u0 : 0<(LatePrivateCutoffs.units β N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact Nat.cast_le.mp ((log_lt_log_iff a0 u0).mp
      (((div_lt_iff₀ Hpos).mp last).trans ((lt_div_iff₀ Hpos).mp units))).le
  have exact := rel q 1 (by decide) (Nat.pow_pos (by decide)) (Or.inr ⟨prime,cut.trans above.le⟩)
  have id : 1/d/(3*rationalCap)=rationalLoss β := by
    dsimp only [d,rationalLoss]
    rw [div_div]
    congr 1
    ring
  rw [id] at exact
  exact bill q 1 Q r prime.pos (by decide) (frame q prime above top).2.1 hQ hr s exact many

end RetimedWideReachedVolumeQuotaCm

#print axioms RetimedWideReachedVolumeQuotaCm.source
#print axioms RetimedWideReachedVolumeQuotaCm.internal
