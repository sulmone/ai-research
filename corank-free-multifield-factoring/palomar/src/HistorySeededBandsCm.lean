/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryBandRuntimeCm
import all HistoryDemandEmitCm
import all CorrectedRuntimeBandQueueCm
import all CappedPrivateFirstBandCm
import all CompactSourceTemplateCm

public section

/-! Start at the reached capped Main seed, then switch only the later
bands to deferred demand from the original Main and public history. -/
noncomputable section
namespace HistorySeededBandsCm

open BitTape BitXCode BitTape.Packing
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedRuntimeBandQueueCm (Job)
open BandTargetWindowFramesCm (windows)
open BandDemandTargetMountCm (keys)
open PrivateSeededRuntimeBandCm (seeds demandStamp)
open HistoryDemandLiveInputCm (Live Port)
open LaterBandTargetLatchCm (latch missed)
open PairedBandTargetQueueCm (Tag frames)
open HistoryDemandSurveyCm (mainFrame)

set_option maxRecDepth 31000
set_option maxHeartbeats 4200000

private def bandLink : Link Live Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i p h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

def block := (bandLink.drawSub PrivateSeededPairedBandsCm.first).seq HistoryBandRuntimeCm.block

theorem reached {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (main : List (Record N)) (prov : List Cell)
    (mainRead : seed CappedPrivateDescendantBatchCm.descendantPort =
      (batch (mainFrame j.lower j.upper) main).reverse)
    {w : Stream} {frontier history final : List Public} {report laterReport : List Bool}
    {firstTags laterTags : List Tag} {firstCoins tailCoins : List Bool}
    {packets : List Cell} {firstWork laterWork : ℕ}
    (first : PairedBandTargetQueueCm.Trace s is w (windows j.band (keys (seeds j main)))
      [] frontier report firstTags firstCoins firstWork)
    (later : HistoryBandRuntimeCm.Trace s is main j.lower j.upper (Fair.drop firstCoins.length w)
      js [] frontier history final packets laterReport laterTags tailCoins laterWork) :
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper main
    let start := HistoryBandRuntimeCm.state place c s is (j::js) [] [] [] [] prov false
    let done := HistoryBandRuntimeCm.state place c s is [] history final (frames firstTags).reverse
      (frames laterTags).reverse (packets.reverse++(demandStamp j main).reverse++prov) (missed laterReport)
    Draw.Covers w 0 (firstCoins++tailCoins) ∧
      block.Exec start done (firstCoins++tailCoins)
        (PrivateSeededPairedBandsCm.firstFee j main frontier firstWork+1+(laterWork+1)) ∧
      (done (.inl PrivateSeededPairedBandsCm.failurePort) = [] ↔ ∀ b ∈ laterReport, b=true) := by
  intro place start done
  obtain ⟨firstCovered, firstRun⟩ := PrivateSeededPairedBandsCm.first_reached seed c s is j js main [] prov [] [] first
  let middle := HistoryBandRuntimeCm.state place c s is js [] frontier (frames firstTags).reverse []
    ((demandStamp j main).reverse++prov) false
  simp only [List.append_nil] at firstRun
  have entered := bandLink.drawRun firstRun (m:=start) (s:=middle)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|((_|_)|u)) h; cases h; rfl; rfl; cases u; rfl)
  obtain ⟨afterCovered, afterRun⟩ := HistoryBandRuntimeCm.reached place c s is main j.lower j.upper
    mainRead later (frames firstTags).reverse [] ((demandStamp j main).reverse++prov) false
  have covered : Draw.Covers w 0 (firstCoins++tailCoins) := Draw.covers_append.mpr
    ⟨firstCovered, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp afterCovered⟩
  refine ⟨covered, ?_, LaterBandTargetLatchCm.clear_iff laterReport⟩
  simpa only [block, middle, done, List.append_assoc, List.append_nil, Bool.false_or] using entered.seq afterRun

end HistorySeededBandsCm

#print axioms HistorySeededBandsCm.reached
