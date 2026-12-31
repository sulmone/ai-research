/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateHistoryExtractionCm
public import CofinalPrivateHistoryTraceCm
public import CofinalPrivateEarlyPreludeCm
import all PrivateStationMountCm
import all PlannedPrivateEntryCm
import all PrivateAcquisitionCm

@[expose] public section

/-! Produce a reached private receipt on the literal Compact source for
both outcomes of an accepted history-aware numerical plan word. -/
noncomputable section
namespace CofinalPrivateHistoryReceiptCm

open BitTape BitXCode
open FairStoppedSuffix (Reader)
open KalaiClassLaw (Reduced)
open PrivateArrayQuotaMountCm (Query raw)
open ScheduledPrivateTraceCm (Visit)
open NumericFullPrivateTraceCm (Trace)
open CofinalPrivateHistoryPlanCm (History empty)
open NumericPrivateExtractionCm (Fixed inputBits)
open CofinalPrivateEarlyPreludeCm (preludeBank privateBank compactAt)

set_option maxRecDepth 34000
set_option maxHeartbeats 6500000

def source (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ) : Store Compact.Stack Cell :=
  Compact.source q.N
    (BitYBatch.pack (EnumeratedScheduleCm.index (PlannedPrivateEntryCm.plan q knobs probe rest) padding) limit)
    cutoff

theorem completed (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed) (I : Reduced q.N) (vs : List (Visit I))
    (amount : vs.length = raw q) (fixed : Fixed vs)
    {bits afterShared afterPrivate : List Bool}
    (margin : BitXUncut.margin q.N ≤ afterShared.length)
    (shared : NumericPrivateDrawCm.cursor rh grh (raw q) q.N bits = (some I, afterShared))
    (trace : Trace rh grh (raw q) I PrivatePlanInputCm.caps vs afterShared afterPrivate) :
    let packed := source q knobs probe rest padding limit cutoff
    ∃ used work, bits = used ++ afterPrivate ∧
      PlannedPrivateEntryCm.block.Exec (OriginalScheduledPrivateCm.blank packed)
        (CofinalPrivateHistoryTraceCm.result q knobs probe rest packed I (empty.after vs)) used work := by
  intro packed
  let history := empty.after vs
  let ctx := PrivatePlanInputCm.context (raw q)
  obtain ⟨used,_,split,collected⟩ := CofinalPrivateHistoryTraceCm.collect q (raw q) rh grh odd installed
    ctx (PrivatePlanInputCm.correct_key _) PrivatePlanInputCm.caps I vs amount fixed margin shared trace
  obtain ⟨_,entered⟩ := CofinalPrivateHistoryTraceCm.acquired q knobs probe rest packed rfl I history collected
  let target := NumericPrivateEntryCm.start q knobs probe rest packed
  let selected := PlannedPrivateEntryCm.plan q knobs probe rest
  obtain ⟨_,decoded⟩ := PlannedPrivateEntryCm.prepare_exec q.N selected padding limit cutoff target
    (fun _ => rfl) rfl rfl rfl
  exact ⟨used,_,split,by
    simpa only [PlannedPrivateEntryCm.block,target,OriginalScheduledPrivateCm.starts_blank,List.nil_append] using
      decoded.draw.seq entered⟩

inductive Reached (stage : Draw.Block PrivateThenSetupCm.Setup)
    (q : Query) (knobs probe rest : T) (packed : Store Compact.Stack Cell)
    (finish : Reduced q.N → History → Reader Bool) (bits tail : List Bool) : Prop
  | completed (I : Reduced q.N) (vs : List (Visit I)) (used publicBits : List Bool) (work : ℕ)
      (split : bits = used ++ publicBits)
      (entry : PlannedPrivateEntryCm.block.Exec (OriginalScheduledPrivateCm.blank packed)
        (CofinalPrivateHistoryTraceCm.result q knobs probe rest packed I (empty.after vs)) used work)
      (read : (finish I (empty.after vs)).read publicBits = some (true,tail))
  | factor (d : ℕ) (safe : BitXHeap.Safe q.N d) (used : List Bool) (work : ℕ)
      (out : Store CofinalGroupedAndWideCm.Tape Cell)
      (split : bits = used ++ tail)
      (prelude : (CofinalGroupedAndWideCm.block stage).Exec
        (preludeBank (privateBank (OriginalScheduledPrivateCm.blank packed))) out used work)
      (off : CofinalGroupedAndWideCm.admitted (peek out) = false)
      (returns : ∀ i, out (compactAt i) = Compact.output q.N (some d) i)

theorem of_word (stage : Draw.Block PrivateThenSetupCm.Setup)
    (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (large : 4 ≤ q.N) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed)
    (finish : Reduced q.N → History → Reader Bool) {bits : List Bool}
    (room : inputBits rh grh q.N (raw q) ≤ bits.length)
    (won : (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh (raw q) q.N)
      (CofinalPrivateHistoryPlanCm.plan rh grh q.N (raw q) finish) bits).1 = true) :
    let tail := (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh (raw q) q.N)
      (CofinalPrivateHistoryPlanCm.plan rh grh q.N (raw q) finish) bits).2
    Reached stage q knobs probe rest (source q knobs probe rest padding limit cutoff) finish bits tail := by
  intro tail
  obtain ⟨I,afterShared,shared,margin,what⟩ := CofinalPrivateHistoryExtractionCm.accepted_word rh grh large finish room won
  cases what with
  | completed vs afterPrivate amount fixed trace read =>
    obtain ⟨used,work,split,entry⟩ := completed q knobs probe rest padding limit cutoff
      rh grh odd installed I vs amount fixed margin shared trace
    exact .completed I vs used afterPrivate work split entry read
  | factor vs beforeFactor amount fixed trace J d drawn hit safe finalMargin =>
    obtain ⟨used,work,split,prelude,off,returns⟩ := CofinalPrivateEarlyPreludeCm.reached stage
      q knobs probe rest padding limit cutoff rh grh odd installed I J vs amount fixed d hit safe
      margin shared trace finalMargin drawn
    exact .factor d safe used work _ split prelude off returns

end CofinalPrivateHistoryReceiptCm

#print axioms CofinalPrivateHistoryReceiptCm.completed
#print axioms CofinalPrivateHistoryReceiptCm.of_word
