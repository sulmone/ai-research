/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHistoryTwoPassCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm

@[expose] public section

/-! Separate the actual callback work from the local open, close and
travel costs of the original reentered Narrow band trace. -/
noncomputable section
namespace NarrowOddReentryCostCm

open BitTape Filter BitYBackend
open TreeIO (tape)
open CorrectedRuntimeBandQueueCm (Job readFee rolledFee)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandTargetWindowFramesCm (suffix)

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 7000000

def lapFee (j : Job) (front new : List Public) (size demands : List Cell) :=
  NarrowHistoryRollCm.fee j front new size demands 0+2

theorem split {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {firstKeys laterKeys provenance endKeys endProgress : List Cell} {bad endBad : Bool}
    {jobs : List Job} {past front pastEnd frontEnd : List Public}
    {fair : Stream} {coins : List Bool} {work : ℕ}
    (trace : NarrowHistoryRollCm.Trace (NarrowOddHistoryCallbackCm.fixed true) seed c s is firstKeys
      jobs past front laterKeys provenance bad pastEnd frontEnd endKeys endProgress endBad fair coins work) :
    ∃ bills : List (ℕ×ℕ),bills.length=jobs.length ∧ work=(bills.map Prod.fst).sum+(bills.map Prod.snd).sum := by
  induction trace with
  | done => exact ⟨[],rfl,rfl⟩
  | @step j js past front new pastEnd frontEnd laterKeys extraKeys provenance size demands endKeys endProgress
      bad endBad report head rest work later fair scan cover following ih =>
    obtain ⟨bills,len,total⟩ := ih
    refine ⟨(work,lapFee j front new size demands)::bills,by simp only [List.length_cons,len],?_⟩
    simp only [List.map_cons,List.sum_cons]
    unfold lapFee NarrowHistoryRollCm.fee
    omega

theorem rate {X : ℕ → Type} {a : ℝ} (j : ∀ N,X N→Job) (old new : ∀ N,X N→List Public)
    (width demands : ∀ N,X N→List Cell)
    (oldSize : Rate a (fun N x=>(stream (old N x)).length))
    (newSize : Rate a (fun N x=>(stream (new N x)).length))
    (ctx : Rate a (fun N x=>(tape (j N x).context).length))
    (band : Rate a (fun N x=>(tape (j N x).band.tree.right).length))
    (address : Rate a (fun N x=>(width N x).length))
    (requests : Rate a (fun N x=>(demands N x).length)) :
    Rate a (fun N x=>lapFee (j N x) (old N x) (new N x) (width N x) (demands N x)) := by
  let c := Rate.c (X:=X)
  have journals := ((c 2).left oldSize).add ((c 4).left newSize)
  have job := ((c 3).left ctx).add ((c 3).left band)
  have charge := (((journals.add job).add address).add requests).add ((c 64).widen oldSize.sign)
  apply charge.mono
  exact Eventually.of_forall fun N x=>by
    unfold lapFee NarrowHistoryRollCm.fee readFee rolledFee BandProgressTapesCm.fee suffix
    simp only [List.length_reverse,TreeIO.tape_len]
    omega

end NarrowOddReentryCostCm

#print axioms NarrowOddReentryCostCm.split
#print axioms NarrowOddReentryCostCm.rate
