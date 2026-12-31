/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripRankRejectCm
public import NarrowGroupedStripClipCm

@[expose] public section

/-! Project the actual rank decisions into both the executable
transcript and the typed accepted rational reports. Padded and
malformed ranks preserve the physical empty result. -/
noncomputable section
namespace NarrowGroupedStripRationalTranscriptCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open BandCandidateCm (splitJobs metadata)
open NarrowCarrierRankWalkCm (Transcript header packet remaining lapBound fuel)
open NarrowGroupedStripRationalSoundCm (CertifiedPaid job)
open NarrowGroupedStripRankReplayCm (answer rankPrice)

set_option maxRecDepth 34000
set_option maxHeartbeats 6600000

inductive Step {N : ℕ} (entry ctx : T) (bulk : Bool) (R : Request N) (field limit i fuel cap : ℕ) :
    Option (T×T)→List Bool→ℕ→Prop
  | padding (width : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=false) :
      Step entry ctx bulk R field limit i fuel cap none []
        (NarrowGroupedStripRankRejectCm.rankPrice R ctx field i fuel cap
          (DeterministicBandCandidateCm.price entry ctx bulk R i field limit+1+1))
  | invalid (width : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=true)
      (bad : (job R bulk i).valid=false) :
      Step entry ctx bulk R field limit i fuel cap none []
        (NarrowGroupedStripRankRejectCm.rankPrice R ctx field i fuel cap
          (NarrowGroupedStripRankRejectCm.malformedPrice entry ctx R bulk field i limit))
  | report (rat : Report) (accepted : Bool) {bits : List Bool} {cost : ℕ}
      (width : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=true)
      (valid : (job R bulk i).valid=true)
      (receipt : BandScreenCm.result (job R bulk i).quotient rat=BandCandidateArchiveCm.reply accepted rat)
      (ran : BandParentCm.block.Exec (state (splitJobs bulk R (R.job i).v).left true)
        (state (BandCandidateArchiveCm.reply accepted rat) false) bits cost) :
      Step entry ctx bulk R field limit i fuel cap (answer bulk field R i accepted rat) bits
        (rankPrice entry ctx bulk field R i limit fuel cap accepted rat cost)

theorem Step.reached {N : ℕ} {entry ctx : T} {bulk : Bool} {R : Request N} {field limit i fuel cap : ℕ}
    {ans : Option (T×T)} {bits : List Bool} {paid : ℕ}
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (step : Step entry ctx bulk R field limit i fuel cap ans bits paid) :
    let req := Trial.request (.pair (num field) ctx) R
    (NarrowCarrierRankWalkCm.scanRank entry bulk).Exec (state (header req i (fuel+1) cap) true)
      (state (packet req i fuel cap ans) true) bits paid := by
  cases step with
  | padding width got => exact NarrowGroupedStripRankRejectCm.padding bulk ready width got
  | invalid width got bad => exact NarrowGroupedStripRankRejectCm.malformed bulk ready width got bad
  | report rat accepted width got valid receipt ran => exact NarrowGroupedStripRankReplayCm.ranked bulk ready width got ran

inductive Scan {N : ℕ} (entry ctx : T) (bulk : Bool) (R : Request N) (field limit fare : ℕ) :
    ℕ→ℕ→List (Option (T×T))→List Bool→Prop
  | done (i cap : ℕ) : Scan entry ctx bulk R field limit fare i cap [] []
  | next {i cap paid : ℕ} {a : Option (T×T)} {rest : List (Option (T×T))} {first last : List Bool}
      (screen : Step entry ctx bulk R field limit i rest.length cap a first paid)
      (bill : lapBound (Trial.request (.pair (num field) ctx) R) i rest.length cap paid a≤fare)
      (tail : Scan entry ctx bulk R field limit fare (i+1) (remaining a cap) rest last) :
      Scan entry ctx bulk R field limit fare i cap (a::rest) (first++last)

theorem Scan.project {N : ℕ} {entry ctx : T} {bulk : Bool} {R : Request N} {field limit fare i cap : ℕ}
    {ans : List (Option (T×T))} {bits : List Bool}
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (scan : Scan entry ctx bulk R field limit fare i cap ans bits) :
    Transcript entry (Trial.request (.pair (num field) ctx) R) bulk fare i cap ans bits ∧
      CertifiedPaid R bulk field i ans := by
  induction scan with
  | done => exact ⟨.done _ _,.done _⟩
  | @next i cap paid a rest first last screen bill tail ih =>
    refine ⟨.step (Step.reached ready screen) bill ih.1,?_⟩
    cases screen with
    | padding _ _ => exact .miss ih.2
    | invalid _ _ _ => exact .miss ih.2
    | report rat accepted width got valid receipt ran =>
      cases accepted with
      | false => exact .miss ih.2
      | true => exact .hit rat width got valid receipt ih.2

end NarrowGroupedStripRationalTranscriptCm

#print axioms NarrowGroupedStripRationalTranscriptCm.Scan.project
