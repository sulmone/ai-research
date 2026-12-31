/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCarrierAlgebraicBillCm
public import WideDirectReportGeometryCm
public import Batteries.Tactic.OpenPrivate
import all BandScreenCm

@[expose] public section

/-! Both Narrow report modes have Rate 0 when their actual base and
screen cutoffs lie below the original stock cutoff. -/
noncomputable section
namespace NarrowBandScreenRateCm

open Filter BitTape BitXCode BitYBackend
open BitYFeasible (Small)
open TreeIO (width)
open LateInternalGatePrices (genus elliptic)
open GuardedCantorRecognition (cutoffBits)
open FifthOwnRationalPopulation (rationalCutoff)
open BandScreenCm (Request)
open FifthPrintedGateWiring (Report)
open private prepare commit from BandScreenCm

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 6100000

variable {X : ℕ → Type}

theorem elliptic_le_genus (q : ℕ) : elliptic q ≤ genus q := by
  let b := cutoffBits q
  have lower : b ≤ SmallPart.ceilDiv (1001*b) 1000 := by
    unfold SmallPart.ceilDiv
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
    omega
  have first : SmallPart.ceilDiv (7071*b) 10000 ≤ b := by
    unfold SmallPart.ceilDiv
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)).mpr
    omega
  have second : SmallPart.ceilDiv (500021213*b) 707100000 ≤ b := by
    unfold SmallPart.ceilDiv
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 707100000)).mpr
    omega
  unfold elliptic genus
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.add_le_add first second).trans (Nat.add_le_add_left lower b)

theorem overhead_rate (p q : T) (old req reply new : ∀ N,X N→T)
    (active ask : ∀ N,X N→Bool) (prepareCost commitCost screenCost : Cost X) {a : ℝ}
    (oldWidth : Rate 0 (fun N x=>width (old N x))) (reqWidth : Rate 0 (fun N x=>width (req N x)))
    (replyWidth : Rate 0 (fun N x=>width (reply N x))) (newWidth : Rate 0 (fun N x=>width (new N x)))
    (prepared : Rate 0 prepareCost) (committed : Rate 0 commitCost) (screened : Rate a screenCost) :
    Rate a (fun N x=>Suspend.roundFee p q (old N x) (req N x) (reply N x) (new N x)
      (ask N x) (active N x) (prepareCost N x) (commitCost N x) (screenCost N x)) := by
  let basis (s : Sigma X) := width (old s.1 s.2)+width (req s.1 s.2)+width (reply s.1 s.2)+
    width (new s.1 s.2)+prepareCost s.1 s.2+commitCost s.1 s.2
  have area : Rate 0 (fun N x=>basis ⟨N,x⟩) := ((((oldWidth.add reqWidth).add replyWidth).add newWidth).add prepared).add committed
  have small : Small basis (fun s=>Suspend.overhead p q (old s.1 s.2) (req s.1 s.2) (reply s.1 s.2) (new s.1 s.2)
    (ask s.1 s.2) (active s.1 s.2) (prepareCost s.1 s.2) (commitCost s.1 s.2)) := by
    apply Suspend.overhead_small p q <;> apply Small.scale.mono <;> intro s <;> dsimp only [basis] <;> omega
  obtain ⟨exponent,fits⟩ := small
  have overhead : Rate 0 (fun N x=>Suspend.overhead p q (old N x) (req N x) (reply N x) (new N x)
    (ask N x) (active N x) (prepareCost N x) (commitCost N x)) :=
    ((area.add (Rate.c 2)).pow exponent).mono (Eventually.of_forall fun N x=>fits ⟨N,x⟩)
  apply ((overhead.widen screened.sign).add screened).mono
  exact Eventually.of_forall fun N x=>by unfold Suspend.roundFee Suspend.overhead; omega

theorem rate (r : ∀ N,X N→Request) (report : ∀ N,X N→Report) (modulus : ∀ N x,(r N x).N=N)
    (baseBits : Rate 0 (fun N x=>(r N x).base.size)) (cutoffBits : Rate 0 (fun N x=>(r N x).cutoff.size))
    (normBits : Rate 0 (fun N x=>(r N x).cofactor.size))
    (input : Rate 0 (fun N x=>width (r N x).input))
    (output : Rate 0 (fun N x=>width (ScreenReport.output (report N x))))
    (result : Rate 0 (fun N x=>width (BandScreenCm.result (r N x) (report N x))))
    (stock : ∀ᶠ N : ℕ in atTop,∀ x,(r N x).base ≤ rationalCutoff N ∧ (r N x).cutoff ≤ rationalCutoff N) :
    Rate 0 (fun N x=>BandScreenCm.price (r N x) (report N x)) := by
  let c := Rate.c (X:=X)
  have stockRate : Rate (X:=X) 0 (fun N _=>genus (rationalCutoff N)) := by
    have h := MainTenQuotaNumeralsCm.rational_rate
    exact ⟨h.sign,fun δ positive=>(h.bound δ positive).mono fun N ready _=>ready ()⟩
  have gate : Rate 0 (fun N x=>BitYSource.reportScale (r N x).fast (r N x).base (r N x).cutoff) := by
    apply (stockRate.add stockRate).mono
    filter_upwards [stock] with N fit
    intro x
    unfold BitYSource.reportScale
    have cfg := WideDirectReportGeometryCm.genus_mono (fit x).1
    have cut := WideDirectReportGeometryCm.genus_mono (fit x).2
    split
    · exact Nat.add_le_add cfg ((elliptic_le_genus _).trans cut)
    · exact cut.trans (Nat.le_add_right _ _)
  have numeric := ((((Rate.bits.add baseBits).add cutoffBits).add normBits).add (c 2)).pow ScreenReport.exponent
  have reportCost : Rate 0 (fun N x=>ScreenReport.cost ScreenReport.exponent (r N x).fast (r N x).N
      (r N x).base (r N x).cutoff (r N x).cofactor) := by
    simpa only [ScreenReport.cost,BitYSource.reportWidth,modulus] using numeric.right (gate.add (c 1))
  have commitCost : Rate 0 (fun N x=>BitYFlagAccept.limit (3*(r N x).N.size+1)+40) := by
    simpa only [modulus] using (BitYFlagAccept.report_rate X).add (c 40)
  exact overhead_rate prepare commit (fun N x=>(r N x).input) (fun N x=>(r N x).input)
    (fun N x=>ScreenReport.output (report N x)) (fun N x=>BandScreenCm.result (r N x) (report N x))
    (fun _ _=>false) (fun _ _=>true) (fun _ _=>4) _ _ input input output result (c 4) commitCost reportCost

end NarrowBandScreenRateCm

#print axioms NarrowBandScreenRateCm.elliptic_le_genus
#print axioms NarrowBandScreenRateCm.overhead_rate
#print axioms NarrowBandScreenRateCm.rate
