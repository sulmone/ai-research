/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryBandTargetsCm
import all HistoryDemandEmitCm
import all CorrectedBandTargetQueueCm

@[expose] public section

/-! Run the paired target callback on the exact queue generated from
Main and the whole reached public history. Preserve the original
history and latch a failure from any later target. -/
noncomputable section
namespace HistoryPairedAcceptCm

open BitTape BitXCode BitTape.Packing
open HistoryDemandLiveInputCm (Live Port)
open HistoryDemandEmitCm (surveyState)
open HistoryBandTargetsCm (withQueue)
open PairedBandTargetQueueCm (Tag frames)
open LaterBandTargetLatchCm (latch missed)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)

set_option maxRecDepth 31000
set_option maxHeartbeats 3800000

abbrev Target := PairedBandTargetQueueCm.Port

def pairLink : Link Target Port where
  toSlot
    | .inl i => HistoryBandTargetsCm.queueLink.toSlot (.inr (.inl i))
    | .inr (.inl ()) => some (.inl (.inr .spare))
    | .inr (.inr (.inl ())) => some (.inl PrivateSeededPairedBandsCm.laterKeyPort)
    | .inr (.inr (.inr ())) => some (.inl PrivateSeededPairedBandsCm.failurePort)
  fromSlot
    | .inl (.inr .spare) => some (.inr (.inl ()))
    | .inl (.inr .laterKeys) => some (.inr (.inr (.inl ())))
    | .inl (.inr .failure) => some (.inr (.inr (.inr ())))
    | .inl (.inl (.inr (.inl (.inr (.inl (.inr (.inl i))))))) => some (.inl i)
    | _ => none
  forward := by rintro (_|(_|(_|_))) p h <;> cases h <;> rfl
  backward := by
    rintro (((_ | ((_ | ((_ | (_|_)) | _)) | _)) | e) | _) i h
    · cases h
    · cases h
    · cases h
    · cases h
      rfl
    · cases h
    · cases h
    · cases h
    · cases e <;> cases h <;> rfl
    · cases h

def withPair (old : Store Port Cell) (t : Store Target Cell) : Store Port Cell :=
  fun p => (pairLink.fromSlot p).elim (old p) t

theorem same_pair (m : Store Port Cell) (r : Store Target Cell) (p : Target) :
    pairLink.get (withPair m r) p = r p := by
  rcases p with (_|(_|(_|_))) <;> rfl

def block := HistoryBandTargetsCm.block.draw.seq
  (pairLink.drawSub (PairedBandTargetQueueCm.block true))

theorem accepted (band : Store Live Cell)
    (c : Store BandDemandTargetMountCm.Cascade Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (w : CompactSourceTemplateCm.Window) (requests : List (List ℕ))
    (certs : List Cell) (bad : Bool) (readyFee : ℕ)
    {fair : Stream} {new : List Public} {report : List Bool} {tags : List Tag} {coins : List Bool} {work : ℕ}
    (trace : PairedBandTargetQueueCm.Trace s is fair (windows w (keys requests)) [] new report tags coins work)
    (spare : band (.inr .spare) = [])
    (earlier : band PrivateSeededPairedBandsCm.laterKeyPort = certs)
    (failure : band PrivateSeededPairedBandsCm.failurePort = latch bad)
    (before : Store Port Cell)
    (prepared :
      let q := BandDemandTargetMountCm.bank c
        (CorrectedBandTargetQueueCm.input s is (windows w (keys requests)) []) (suffix w) [] []
      HistoryBandTargetsCm.block.Exec before (withQueue (surveyState band [] []) q) readyFee) :
    let q := BandDemandTargetMountCm.bank c
      (CorrectedBandTargetQueueCm.input s is (windows w (keys requests)) []) (suffix w) [] []
    let t := PairedBandTargetQueueCm.bank (CorrectedBandTargetQueueCm.input s is [] (stream new).reverse)
      [] ((frames tags).reverse++certs) (latch (bad || missed report))
    Draw.Covers fair 0 coins ∧
      block.Exec before (withPair (withQueue (surveyState band [] []) q) t) coins
        (readyFee+1+(work+2*report.length+1)) := by
  intro q t
  obtain ⟨count, covered, stage⟩ := PairedBandTargetQueueCm.reached s is true bad trace certs
  simp only [Bool.true_and] at stage
  have step := pairLink.drawRun stage (m:=withQueue (surveyState band [] []) q)
    (s:=withPair (withQueue (surveyState band [] []) q) t)
    (by
      rintro (r|(_|(_|_)))
      · exact (HistoryBandTargetsCm.same_queue (surveyState band [] []) q (.inr (.inl r))).symm
      · exact spare.symm
      · exact earlier.symm
      · exact failure.symm)
    (fun p => (same_pair _ _ p).symm) (by intro p h; simp [withPair, h])
  refine ⟨covered, ?_⟩
  rw [count]
  simpa only [block, List.nil_append] using prepared.draw.seq step

end HistoryPairedAcceptCm

#print axioms HistoryPairedAcceptCm.accepted
