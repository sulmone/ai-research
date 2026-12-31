/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNarrowOrdinalParityCm
public import NarrowHistoryTwoPassCm
public import ReachedBandEndpointsCm
import all HistoryDemandEmitCm
import all CorrectedRuntimeBandQueueCm
import all HistoryBandRollCm
import all HistoryDemandLiveInputCm

@[expose] public section

/-! Carry one public-archive and certificate order through the exact
first frontier closure and every later native history lap. -/
noncomputable section
namespace CofinalNarrowHistoryOrdinalCm

open BitTape BitXCode BitTape.Packing
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job)
open CofinalNativeCommitOrdinalCm (archives)
open ReachedNarrowPairRuleFramesCm (Pair certificates)
open PairedBandOrdinalCm (archiveAt)
open HistoryOpenedBandCm (state)
open NarrowHistoryRollCm (fee)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9600000
set_option synthInstance.maxSize 174000

theorem certificates_append (first later : List Pair) : certificates (first++later)=certificates first++certificates later := by
  simp [certificates,PrivateCompletionDictionaryCm.frames,batch,List.flatMap_append]

theorem archives_append (first later : List Pair) : archives (first++later)=archives first++archives later := by
  simp [archives,List.flatMap_append]

structure Batch (new : List Public) (extraKeys : List Cell) (pairs : List Pair) : Prop where
  archive : new.map archiveAt=archives pairs
  keys : extraKeys=(certificates pairs).reverse

/-- Choose the public row witness from the same deterministic native
commit, without interpreting a second draw or reordering the records. -/
theorem batch_actual (s : Store FreshSetupEntryCm.Tape Cell) (items : List NarrowSourceRepliesCm.Item) (targets : List ℕ)
    (valid : ∀ t∈items,t.good)
    (evidence : ∀ t∈items,∀ bulk∈t.bulk.toList,Nonempty (NarrowTargetBandCommitCm.Evidence s t.source.archive bulk))
    (new extraKeys : List Cell) {report : List Bool} {work : ℕ}
    (ran : NarrowBandCommitQueueCm.Trace s (ReachedNarrowCRTCommitRulesCm.replies items targets)
      [] new [] extraKeys report work) :
    ∃ history pairs, new=(stream history).reverse ∧ Batch history extraKeys pairs ∧
      ∃ selected : List (ReachedNarrowCRTCommitRulesCm.Selected items),
        pairs=selected.map ReachedNarrowCRTCommitRulesCm.Selected.archives ∧
        (selected.map ReachedNarrowCRTCommitRulesCm.Selected.target).Sublist targets := by
  have original : NarrowBandCommitQueueCm.Trace s (ReachedNarrowCRTCommitRulesCm.replies items targets)
      (stream []).reverse new [] extraKeys report work := ran
  obtain ⟨found,history,published,logged,exact,order⟩ :=
    CofinalNativeCommitOrdinalCm.actual s items targets valid evidence [] [] new extraKeys original
  refine ⟨history,found.map ReachedNarrowCRTCommitRulesCm.Selected.archives,published,⟨?_,?_⟩,found,rfl,order⟩
  · simpa only [List.map_nil,List.nil_append] using exact
  · simpa only [List.append_nil] using logged

/-- Each constructor is the actual callback of one open later band. Its
additional receipt relates that callback's reverse log to its exact
chronological public rows. -/
inductive Later (search : Draw.Block HistoryDemandLiveInputCm.Port) (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (firstKeys : List Cell) :
    List Job → List Public → List Public → List Cell → List Cell → Bool →
    List Public → List Public → List Cell → List Cell → Bool → Stream → List Bool → ℕ → List Pair → Prop
  | done (past front : List Public) (keys provenance : List Cell) (bad : Bool) (w : Stream) :
    Later search seed c s is firstKeys [] past front keys provenance bad past front keys provenance bad w [] 0 []
  | step {j : Job} {js : List Job} {past front new pastEnd frontEnd : List Public}
      {keys extraKeys provenance size demands endKeys endProgress : List Cell}
      {bad endBad : Bool} {report : List Bool} {coins tail : List Bool} {work later : ℕ} {w : Stream}
      {one rest : List Pair}
      (scan : search.Exec
        (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front firstKeys keys provenance bad) [] [])
        (HistoryDemandEmitCm.surveyState (HistoryBandRollCm.returned seed c s is j js past front new firstKeys
           (extraKeys++keys) provenance size demands (bad || LaterBandTargetLatchCm.missed report)) [] []) coins work)
      (fair : Draw.Covers w 0 coins)
      (native : Batch new extraKeys one)
      (following : Later search seed c s is firstKeys js (past++front) new (extraKeys++keys)
        ((BandProgressTapesCm.tagged size demands).reverse++provenance) (bad || LaterBandTargetLatchCm.missed report)
        pastEnd frontEnd endKeys endProgress endBad (Fair.drop coins.length w) tail later rest) :
      Later search seed c s is firstKeys (j::js) past front keys provenance bad pastEnd frontEnd endKeys endProgress endBad w
        (coins++tail) (fee j front new size demands work+2+later) (one++rest)

namespace Later

variable {search : Draw.Block HistoryDemandLiveInputCm.Port} {seed : Store CappedPrivateFirstBandCm.Port Cell}
  {c : Store AnchorBandBody.Tape Cell} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
  {firstKeys keys provenance endKeys endProgress : List Cell} {bad endBad : Bool}
  {jobs : List Job} {past front pastEnd frontEnd : List Public} {w : Stream} {coins : List Bool} {work : ℕ}
  {pairs : List Pair}

theorem trace (run : Later search seed c s is firstKeys jobs past front keys provenance bad
    pastEnd frontEnd endKeys endProgress endBad w coins work pairs) :
    NarrowHistoryRollCm.Trace search seed c s is firstKeys jobs past front keys provenance bad
      pastEnd frontEnd endKeys endProgress endBad w coins work := by
  induction run with
  | done => exact .done _ _ _ _ _ _
  | step scan fair native tail ih => exact .step scan fair ih

theorem ordinals (run : Later search seed c s is firstKeys jobs past front keys provenance bad
    pastEnd frontEnd endKeys endProgress endBad w coins work pairs) :
    (pastEnd++frontEnd).map archiveAt=(past++front).map archiveAt++archives pairs ∧
      endKeys=(certificates pairs).reverse++keys := by
  induction run with
  | done => simp [archives,certificates,PrivateCompletionDictionaryCm.frames,batch]
  | @step j js past front new pastEnd frontEnd keys extraKeys provenance size demands endKeys endProgress
      bad endBad report coins tail work later w one rest scan fair native following ih =>
    constructor
    · rw [ih.1,List.map_append,native.archive,archives_append,List.append_assoc]
    · rw [ih.2,native.keys,certificates_append,List.reverse_append,List.append_assoc]

theorem after_first (first : List Pair) (front : List Public) (initial : Batch front firstKeys first)
    (run : Later search seed c s is firstKeys jobs [] front [] provenance false
      pastEnd frontEnd endKeys endProgress endBad w coins work pairs) :
    (pastEnd++frontEnd).map archiveAt=archives (first++pairs) ∧
      firstKeys=(certificates first).reverse ∧ endKeys=(certificates pairs).reverse := by
  obtain ⟨views,codes⟩ := ordinals run
  rw [List.nil_append,initial.archive,←archives_append] at views
  rw [List.append_nil] at codes
  exact ⟨views,initial.keys,codes⟩

end Later

theorem final_ports (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (past front : List Public)
    (firstKeys laterKeys firstMiss provenance : List Cell) (bad : Bool) :
    let closed := NarrowFirstResultHandoffCm.bank (NarrowHistoryRollCm.state seed c s is [] past front firstKeys laterKeys provenance bad) firstMiss
    closed NarrowFirstResultHandoffCm.firstAt=firstKeys ∧
      closed NarrowHistoryTwoPassCm.laterAt=laterKeys ∧
      closed (.inl (.inl HistoryDemandLiveInputCm.oldLedger))=(stream past).reverse ∧
      closed (.inl (.inl HistoryDemandLiveInputCm.liveLedger))=(stream front).reverse :=
  by exact ⟨rfl,rfl,rfl,rfl⟩

/-- The real two-pass draw produces the same archive order and rule
log. The first pass clears the active controls before the later loop
consumes its fair suffix. -/
theorem fixed (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (jobs : List Job) (firstFront pastEnd frontEnd : List Public)
    (firstKeys provenance size demands endKeys endProgress : List Cell)
    (firstBad endBad : Bool) (w : Stream)
    (firstPairs laterPairs : List Pair) {front back : List Bool} {early late : ℕ}
    (first : NarrowHistoryProducerCm.callback.Exec
      (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j jobs [] []
        [] [] provenance false) [] [])
      (HistoryDemandEmitCm.surveyState (HistoryBandRollCm.returned seed c s is j jobs [] [] firstFront
        [] firstKeys provenance size demands firstBad) [] []) front early)
    (firstFair : Draw.Covers w 0 front)
    (initial : Batch firstFront firstKeys firstPairs)
    (later : Later NarrowHistoryProducerCm.callback seed c s is firstKeys jobs [] firstFront []
      ((BandProgressTapesCm.tagged size demands).reverse++provenance) false
      pastEnd frontEnd endKeys endProgress endBad (Fair.drop front.length w) back late laterPairs) :
    let m := HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j jobs [] []
      [] [] provenance false) [] []
    let final := NarrowFirstResultHandoffCm.bank
      (NarrowHistoryRollCm.state seed c s is [] pastEnd frontEnd firstKeys endKeys endProgress endBad)
      (LaterBandTargetLatchCm.latch firstBad)
    ∃ paid, (NarrowHistoryTwoPassCm.block
        (NarrowHistoryProducerCm.callback.seq HistoryBandRollCm.closeBlock.draw)
        NarrowHistoryProducerCm.roll).Exec (NarrowFirstResultHandoffCm.bank m [])
      final (front++back) paid ∧ Draw.Covers w 0 (front++back) ∧
      (pastEnd++frontEnd).map archiveAt=archives (firstPairs++laterPairs) ∧
      final NarrowFirstResultHandoffCm.firstAt=(certificates firstPairs).reverse ∧
      final NarrowHistoryTwoPassCm.laterAt=(certificates laterPairs).reverse := by
  intro m final
  let progress := (BandProgressTapesCm.tagged size demands).reverse++provenance
  let opened := NarrowHistoryRollCm.state seed c s is jobs [] firstFront [] firstKeys progress firstBad
  let rolled := NarrowHistoryRollCm.state seed c s is [] pastEnd frontEnd firstKeys endKeys endProgress endBad
  have close := HistoryBandRollCm.closed seed c s is j jobs [] [] firstFront
    [] firstKeys provenance size demands firstBad
  obtain ⟨work, started⟩ : ∃ w, (NarrowHistoryProducerCm.callback.seq HistoryBandRollCm.closeBlock.draw).Exec
      m opened front w :=
    ⟨_, by
      have h := first.seq close.draw
      simpa only [m, opened, progress, NarrowHistoryRollCm.state, List.append_nil] using h⟩
  have ready : NarrowFirstResultHandoffCm.ready opened =
      NarrowHistoryRollCm.state seed c s is jobs [] firstFront firstKeys [] progress false := by
    funext i
    rcases i with ((_|e)|b)
    · rfl
    · cases e <;> rfl
    · cases b <;> rfl
  have finish := NarrowHistoryRollCm.reached later.trace
  have finishExact : NarrowHistoryProducerCm.roll.Exec
      (NarrowFirstResultHandoffCm.ready opened) rolled back (late+1) := by
    rw [ready]
    exact finish.1
  have startExact : (NarrowHistoryProducerCm.callback.seq HistoryBandRollCm.closeBlock.draw).Exec
      m opened front work := started
  obtain ⟨paid,ran,fair⟩ := NarrowHistoryTwoPassCm.reached startExact firstFair
    (show opened (.inl PrivateSeededPairedBandsCm.firstKeyPort)=[] from rfl)
    finishExact finish.2
  obtain ⟨order,one,two⟩ := later.after_first firstPairs firstFront initial
  have ports := final_ports seed c s is pastEnd frontEnd firstKeys endKeys
    (LaterBandTargetLatchCm.latch firstBad) endProgress endBad
  exact ⟨paid,ran,fair,order,ports.1.trans one,ports.2.1.trans two⟩

end CofinalNarrowHistoryOrdinalCm

#print axioms CofinalNarrowHistoryOrdinalCm.batch_actual
#print axioms CofinalNarrowHistoryOrdinalCm.Later.after_first
#print axioms CofinalNarrowHistoryOrdinalCm.final_ports

#print axioms CofinalNarrowHistoryOrdinalCm.fixed
