/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalReachedMainSurveyWidthCm
public import MainResidentFloorHybridRateCm
public import MainHybridRunCm
public import MainHybridSignedLedgerCm

@[expose] public section

/-! Extract the actual reached Main reply width from its recursive
work witness. The returned size has its own rate independent of the
controller's internal work tape. -/

noncomputable section
namespace CofinalMainCallbackOutputRateCm

open BitTape BitXCode BitTape.Private
open TreeIO (width)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input)
open BitTape.Private.Entry (Served Setting)
open BitTape.Private.Source (Work outTree output output_mono output_ge frame_width_result finished_width private_output)
open BitYBackend (Cost Rate)
open RetimedMainCallbackCm (Plan)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (engine fixed)
open CappedPrivateDescendantWalkCm (Trace)
open CappedPrivateDescendantSlotCm (Row)
open BitDirectPrivateSlots (Trial)

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7600000

theorem work_width {N W P F h n : ℕ} {D key : T} {B : Draw.Block Pair.Port}
    {src : Input (Outcome N Word)} (program : Work D B N W P F h key src n) :
    ∀ {coins tail : List Bool} {o : Outcome N Word},
      src coins=some (o,tail) → width (outTree o)≤output N P h := by
  induction program with
  | fail _=>
    intro coins tail o hit
    change some (.failed,coins)=some (o,tail) at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    have small : width (outTree (.failed : Outcome N Word))≤5 := by
      have h0 : outTree (.failed : Outcome N Word) = outTree (.failed : Outcome 0 Word) := rfl
      rw [h0]
      decide
    have enough := output_ge (N:=N) (P:=P) (h:=0)
    omega
  | empty _=>
    intro coins tail o hit
    change some (.row [],coins)=some (o,tail) at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    have small : width (outTree (.row [] : Outcome N Word))≤5 := by
      have h0 : outTree (.row [] : Outcome N Word) = outTree (.row [] : Outcome 0 Word) := rfl
      rw [h0]
      decide
    have enough := output_ge (N:=N) (P:=P) (h:=0)
    omega
  | extend _ height _ ih=>
    intro coins tail o hit
    exact (ih hit).trans (output_mono height)
  | @serve h i j k R A U key ctx mode r once room core law next ih=>
    intro coins tail o hit
    have enough := output_ge (N:=N) (P:=P) (h:=h+1)
    apply frame_width_result _ (by omega) hit
    intro bits rest z read
    obtain ⟨p,used,remaining,cut,finished,labels,fits,ran⟩ := law read
    exact finished_width room (fun q s prime small _ _ _ h=>ih q s prime small h) labels fits finished

def returnedRoom (N U : ℕ) := output N (desk N U) (fuel N)

theorem served {N k S U W top : ℕ} {c : Plan N} {a : Setting k N} {cost : ℕ→ℕ→ℕ}
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size+1≤W) (outputFits : returnedRoom N U≤W)
    (budget : top+fixed W (fuel N)≤BitReachedDescentCharge.perLaunchBudget N) :
    Served engine a.key N (returnedRoom N U) (MainHybridReaderCm.source c a) := by
  have exec := MainHybridSignedLedgerCm.served ready paid inputFits outputFits budget
  intro p prime small coins tail o hit
  obtain ⟨used,cut,_,run⟩ := exec p prime small hit
  exact ⟨used,cut,work_width (MainHybridRunCm.root_work ready paid prime small) hit,run⟩

theorem observed_again {N lo hi Q r C W W' : ℕ} {field ctx : T} {src : Trial N}
    {index : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (native : Trace field ctx lo hi Q r C W src index rows receipts coins tail work) :
    ∃ charged,Trace field ctx lo hi Q r C W' src index rows receipts coins tail charged := by
  induction native with
  | done=>exact ⟨0,.done _ _⟩
  | next fit hit later ih=>
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.next fit hit rest⟩

theorem rate {X : ℕ→Type} {u : Cost X} (span : Rate 0 u) :
    Rate 0 (fun N x=>returnedRoom N (u N x)) := by
  let entry := Setting.form MainSettledSettingCm.accessor
  have width : Rate 0 (fun N x=>Trial.Auxiliary.space
      (Trial.Auxiliary.exponent entry ScreenReport.exponent) N (u N x)) :=
    ((((Rate.bits.add span).add (.c 2)).pow _).add span).add (.c 200)
  exact private_output width

end CofinalMainCallbackOutputRateCm

#print axioms CofinalMainCallbackOutputRateCm.work_width
#print axioms CofinalMainCallbackOutputRateCm.served
#print axioms CofinalMainCallbackOutputRateCm.rate
