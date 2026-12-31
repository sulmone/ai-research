/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryActualBandCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm
import all HistoryDemandEmitCm

public section

/-! Reuse the mixed history callback across the ordered runtime
schedule. Each band consumes precisely its reached fair prefix. -/
noncomputable section
namespace HistoryBandRuntimeCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job input)
open BandTargetWindowFramesCm (windows)
open BandDemandTargetMountCm (keys)
open HistoryDemandEmitCm (surveyState)
open HistoryOpenedBandCm (metadata requests)
open HistoryDemandLiveInputCm (Port)
open LaterBandTargetLatchCm (latch missed missed_append)
open PairedBandTargetQueueCm (Tag frames frames_append)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open private live from CorrectedRuntimeBandQueueCm

set_option maxRecDepth 34000
set_option maxHeartbeats 5400000

private def active : Port := .inl (.inl (.inr live))
def block := HistoryBandRollCm.lap.again active

@[expose] def demandTag {N : ℕ} (j : Job) (main : List (Record N)) (past front : List Public) :=
  let hdr := metadata j main past front
  let req := requests j main past front
  BandProgressTapesCm.tagged (tape (num hdr.u)) (Emit.stream hdr.u req 0)

structure Ready {N : ℕ} (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (main : List (Record N)) (firstLo firstHi : ℕ) (w : Stream) (j : Job)
    (past front new : List Public) (report : List Bool) (tags : List Tag) (coins : List Bool) (work M : ℕ) : Prop where
  ctx : width (BandLowerDependenciesCm.bounds j.lower j.upper) ≤ M
  count : (main.length+(past++front).length).size ≤ M
  privateRows : ∀ r ∈ main, width (mainFrame firstLo firstHi r) ≤ M ∧
    Survey.wr (mainKeys j.lower j.upper r) ≤ M ∧ mainFee j.lower j.upper r ≤ M
  archiveRows : ∀ r ∈ past++front, width (CorrectedPublicLowerDemandCm.frame r) ≤ M ∧
    Survey.wr (CorrectedPublicLowerDemandCm.labels j.lower j.upper r) ≤ M ∧
    CorrectedPublicLowerDemandCm.quote j.lower j.upper r ≤ M
  ran : PairedBandTargetQueueCm.Trace s is w (windows j.band (keys (requests j main past front)))
    [] new report tags coins work

inductive Trace {N : ℕ} (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (main : List (Record N)) (firstLo firstHi : ℕ) :
    Stream → List Job → List Public → List Public → List Public → List Public → List Cell → List Bool →
      List Tag → List Bool → ℕ → Prop
  | done (fair : Stream) (past front : List Public) :
      Trace s is main firstLo firstHi fair [] past front past front [] [] [] [] 0
  | next {fair j js past front middle history final packet report rest paired certs coins tail work later M}
      (one : Ready s is main firstLo firstHi fair j past front middle report paired coins work M)
      (following : Trace s is main firstLo firstHi (Fair.drop coins.length fair) js (past++front) middle history final
        packet rest certs tail later) :
      Trace s is main firstLo firstHi fair (j::js) past front history final
        (demandTag j main past front ++ packet) (report++rest) (paired++certs) (coins++tail)
        (HistoryActualBandCm.fee j firstLo firstHi M main past front middle report work+2+later)

@[expose] def state (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (js : List Job)
    (past front : List Public) (firstCerts laterCerts provenance : List Cell) (bad : Bool) :=
  surveyState (HistoryBandRollCm.retained seed (input c s is js (stream front).reverse (stream past).reverse provenance)
    firstCerts laterCerts bad) [] []

theorem reached {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (main : List (Record N)) (firstLo firstHi : ℕ)
    (mainRead : seed CappedPrivateFirstBandCm.ledger = (batch (mainFrame firstLo firstHi) main).reverse)
    {fair js past front history final packets report certs coins work}
    (trace : Trace s is main firstLo firstHi fair js past front history final packets report certs coins work)
    (firstKeys laterKeys provenance : List Cell) (bad : Bool) :
    Draw.Covers fair 0 coins ∧ block.Exec
      (state seed c s is js past front firstKeys laterKeys provenance bad)
      (state seed c s is [] history final firstKeys ((frames certs).reverse++laterKeys)
        (packets.reverse++provenance) (bad || missed report))
      coins (work+1) := by
  suffices result : Draw.Covers fair 0 coins ∧ HistoryBandRollCm.lap.Travel active
      (state seed c s is js past front firstKeys laterKeys provenance bad)
      (state seed c s is [] history final firstKeys ((frames certs).reverse++laterKeys)
        (packets.reverse++provenance) (bad || missed report)) coins work by
    exact ⟨result.1,result.2.exit rfl⟩
  induction trace generalizing laterKeys provenance bad with
  | done w past front =>
    simp only [frames, PrivateCompletionDictionaryCm.frames, PrivateCompletionDictionaryCm.records,
      List.map_nil, batch, List.flatMap_nil, List.reverse_nil, List.nil_append, missed,
      Bool.or_false]
    exact ⟨trivial, Draw.Runs.refl _ _⟩
  | @next w j js past front middle history final packet report rest paired certs coins tail work later M
      one following ih =>
    obtain ⟨guard, job⟩ := HistoryActualBandCm.ran seed c s is j js main past front firstKeys laterKeys provenance
      bad firstLo firstHi M one.ran mainRead one.ctx one.count one.privateRows one.archiveRows
    have live : state seed c s is (j::js) past front firstKeys laterKeys provenance bad active ≠ [] := by
      change [Cell.mark] ≠ []
      simp
    have a := job.travel live
    have b := ih ((frames paired).reverse++laterKeys) ((demandTag j main past front).reverse++provenance)
      (bad || missed report)
    have combined : Draw.Covers w 0 (coins++tail) := Draw.covers_append.mpr
      ⟨guard, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp b.1⟩
    refine ⟨combined, ?_⟩
    simpa only [frames_append, missed_append, Bool.or_assoc, List.reverse_append, List.append_assoc, state, demandTag]
      using a.trans b.2

end HistoryBandRuntimeCm

#print axioms HistoryBandRuntimeCm.reached
