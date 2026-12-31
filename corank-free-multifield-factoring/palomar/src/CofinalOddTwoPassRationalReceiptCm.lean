/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOddLiveRationalOrderCm
public import NarrowOddHistoryTwoPassCm
import all NarrowOddHistoryCallbackCm
import all PairedSubstitutionPeelCm
import all CorrectedBandTargetQueueCm
import all CorrectedRuntimeBandQueueCm
import all HistoryDemandEmitCm
import all PrivateSeededPairedBandsCm
import all RuntimeBandJobFramesCm
import all HistoryDemandLiveInputCm

@[expose] public section

/-! Retain the descending band closure and exact archive chronology
through the actual first handoff and later Narrow history roll. -/
noncomputable section
namespace CofinalOddTwoPassRationalReceiptCm

open BitTape BitXCode BitTape.Packing
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedRuntimeBandQueueCm (Job)
open PairedBandOrdinalCm (archiveAt)
open ReachedNarrowMultiRuleFramesCm (Multi certificates)
open CofinalOddLiveRationalOrderCm (Band History)
open HistoryDemandEmitCm (surveyState)
open NarrowHistoryRollCm (state fee)
open LaterBandTargetLatchCm (latch missed)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 9300000
set_option synthInstance.maxSize 172000

abbrev Seed := CappedPrivateFirstBandCm.Port

def views (rs : List Multi) := (rs.flatMap Multi.archives).map some

private theorem views_append (a b : List Multi) : views (a++b)=views a++views b := by
  simp only [views,List.flatMap_append,List.map_append]

private theorem certificates_append (a b : List Multi) :
    certificates (a++b)=certificates a++certificates b := by
  simp only [certificates,PrivateCompletionDictionaryCm.frames,batch,List.map_append,List.flatMap_append]

inductive Later {N : ℕ} (main : List (Record N)) (base : ℕ)
    (seed : Store Seed Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (firstKeys : List Cell) :
    ℕ → List Job → List Public → List Public → List Cell → List Cell → Bool →
      List Public → List Public → List Cell → List Cell → Bool → Stream →
      List Bool → ℕ → List Multi → Prop
  | done (past front : List Public) (keys provenance : List Cell) (bad : Bool) (w : Stream) :
      Later main base seed c s is firstKeys base [] past front keys provenance bad
        past front keys provenance bad w [] 0 []
  | step {j : Job} {js : List Job} {past front new pastEnd frontEnd : List Public}
      {keys provenance size demands endKeys endProgress : List Cell} {bad endBad : Bool}
      {report coins tail : List Bool} {work later : ℕ} {w : Stream} {first rest : List Multi}
      (descending : j.lower ≤ j.upper)
      (native : Band main j (past++front) new first)
      (scan : (NarrowOddHistoryCallbackCm.fixed true).Exec
        (surveyState (HistoryOpenedBandCm.state seed c s is j js past front firstKeys keys provenance bad) [] [])
        (surveyState (HistoryBandRollCm.returned seed c s is j js past front new firstKeys
          ((certificates first).reverse++keys) provenance size demands (bad || missed report)) [] []) coins work)
      (fair : Draw.Covers w 0 coins)
      (following : Later main base seed c s is firstKeys j.lower js (past++front) new
        ((certificates first).reverse++keys) ((BandProgressTapesCm.tagged size demands).reverse++provenance)
        (bad || missed report) pastEnd frontEnd endKeys endProgress endBad (Fair.drop coins.length w) tail later rest) :
      Later main base seed c s is firstKeys j.upper (j::js) past front keys provenance bad
        pastEnd frontEnd endKeys endProgress endBad w (coins++tail) (fee j front new size demands work+2+later)
        (first++rest)

namespace Later

variable {N base high : ℕ} {main : List (Record N)} {seed : Store Seed Cell}
  {c : Store AnchorBandBody.Tape Cell} {s : Store FreshSetupEntryCm.Tape Cell}
  {is : List ℕ} {firstKeys keys provenance endKeys endProgress : List Cell} {bad endBad : Bool}
  {jobs : List Job} {past front pastEnd frontEnd : List Public} {w : Stream} {coins : List Bool}
  {work : ℕ} {ms : List Multi}

theorem trace (run : Later main base seed c s is firstKeys high jobs past front keys provenance bad
    pastEnd frontEnd endKeys endProgress endBad w coins work ms) :
    NarrowHistoryRollCm.Trace (NarrowOddHistoryCallbackCm.fixed true) seed c s is firstKeys
      jobs past front keys provenance bad pastEnd frontEnd endKeys endProgress endBad w coins work := by
  induction run with
  | done => exact .done _ _ _ _ _ _
  | step descending native scan fair following ih => exact .step scan fair ih

theorem history (run : Later main base seed c s is firstKeys high jobs past front keys provenance bad
    pastEnd frontEnd endKeys endProgress endBad w coins work ms) :
    History main base high (past++front) ms := by
  induction run with
  | done => exact .done _
  | step descending native scan fair following ih => exact .next descending native ih

theorem ordered_views (run : Later main base seed c s is firstKeys high jobs past front keys provenance bad
    pastEnd frontEnd endKeys endProgress endBad w coins work ms) :
    (pastEnd++frontEnd).map archiveAt=(past++front).map archiveAt++views ms ∧
      endKeys=(certificates ms).reverse++keys := by
  induction run with
  | done => simp [views,certificates,PrivateCompletionDictionaryCm.frames,batch]
  | step descending native scan fair following ih =>
    constructor
    · rw [ih.1,List.map_append,native.archives,views_append,List.append_assoc]; rfl
    · rw [ih.2,certificates_append,List.reverse_append,List.append_assoc]

end Later

structure Finished {N : ℕ} (main : List (Record N)) (base high : ℕ)
    (first later : List Multi) (out : Store NarrowOddHistoryTwoPassCm.Tape Cell) : Prop where
  coverage : History main base high [] (first++later)
  chronology : ∃ past front : List Public,
    (past++front).map archiveAt=views (first++later) ∧
    out (.inl (.inl HistoryDemandLiveInputCm.oldLedger))=(CorrectedArchiveLedgerAppendCm.stream past).reverse ∧
    out (.inl (.inl HistoryDemandLiveInputCm.liveLedger))=(CorrectedArchiveLedgerAppendCm.stream front).reverse
  firstLog : out NarrowFirstResultHandoffCm.firstAt=(certificates first).reverse
  laterLog : out NarrowHistoryTwoPassCm.laterAt=(certificates later).reverse

theorem reached {N base : ℕ} (main : List (Record N))
    (seed : Store Seed Cell) (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (jobs : List Job) (firstFront pastEnd frontEnd : List Public)
    (provenance size demands endKeys endProgress : List Cell) (firstBad endBad : Bool)
    (fair : Stream) (first later : List Multi) {front back : List Bool} {early late : ℕ}
    (descending : j.lower ≤ j.upper)
    (begin : Band main j [] firstFront first)
    (head : (NarrowOddHistoryCallbackCm.fixed true).Exec
      (surveyState (HistoryOpenedBandCm.state seed c s is j jobs [] [] [] [] provenance false) [] [])
      (surveyState (HistoryBandRollCm.returned seed c s is j jobs [] [] firstFront
        [] (certificates first).reverse provenance size demands firstBad) [] []) front early)
    (aFair : Draw.Covers fair 0 front)
    (tail : Later main base seed c s is (certificates first).reverse j.lower jobs [] firstFront []
      ((BandProgressTapesCm.tagged size demands).reverse++provenance) false
      pastEnd frontEnd endKeys endProgress endBad (Fair.drop front.length fair) back late later) :
    let initial := surveyState (HistoryOpenedBandCm.state seed c s is j jobs [] [] [] [] provenance false) [] []
    let finale := NarrowFirstResultHandoffCm.bank
      (state seed c s is [] pastEnd frontEnd (certificates first).reverse endKeys endProgress endBad) (latch firstBad)
    ∃ paid,NarrowOddHistoryTwoPassCm.block.Exec (NarrowFirstResultHandoffCm.bank initial [])
      finale (front++back) paid ∧ Draw.Covers fair 0 (front++back) ∧
      Finished main base j.upper first later finale := by
  intro initial finale
  let progress := (BandProgressTapesCm.tagged size demands).reverse++provenance
  let opened := state seed c s is jobs [] firstFront [] (certificates first).reverse progress firstBad
  let rolled := state seed c s is [] pastEnd frontEnd (certificates first).reverse endKeys endProgress endBad
  obtain ⟨earlyWork,started⟩ := NarrowOddHistoryTwoPassCm.first_rolled seed c s is j jobs [] [] firstFront
    [] (certificates first).reverse provenance size demands false firstBad head
  have handoff : NarrowFirstResultHandoffCm.ready opened =
      state seed c s is jobs [] firstFront (certificates first).reverse [] progress false := by
    funext i
    rcases i with ((_|e)|p)
    · rfl
    · cases e <;> rfl
    · rcases p with (p|⟨⟩) <;> rfl
  have finish := NarrowOddHistoryTwoPassCm.later_reached tail.trace
  have continued : NarrowOddHistoryTwoPassCm.later.Exec
      (NarrowFirstResultHandoffCm.ready opened) rolled back (late+1) := by
    rw [handoff]
    exact finish.1
  have firstRun : NarrowOddHistoryTwoPassCm.first.Exec initial opened front earlyWork := started
  obtain ⟨paid,done,continuedFair⟩ := NarrowOddHistoryTwoPassCm.reached firstRun aFair
    (show opened (.inl PrivateSeededPairedBandsCm.firstKeyPort)=[] from rfl) continued finish.2
  obtain ⟨archive,keys⟩ := tail.ordered_views
  change (pastEnd++frontEnd).map archiveAt=([]++firstFront).map archiveAt++views later at archive
  rw [List.nil_append,begin.archives] at archive
  change (pastEnd++frontEnd).map archiveAt=views first++views later at archive
  rw [←views_append] at archive
  rw [List.append_nil] at keys
  have chronology : History main base j.upper [] (first++later) := .next descending begin tail.history
  exact ⟨paid,done,continuedFair,chronology,⟨pastEnd,frontEnd,archive,rfl,rfl⟩,rfl,keys⟩

end CofinalOddTwoPassRationalReceiptCm

#print axioms CofinalOddTwoPassRationalReceiptCm.Later.trace
#print axioms CofinalOddTwoPassRationalReceiptCm.Later.history
#print axioms CofinalOddTwoPassRationalReceiptCm.reached
