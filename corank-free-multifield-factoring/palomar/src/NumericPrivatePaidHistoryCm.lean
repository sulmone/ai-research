/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePaidEntryCm
public import NumericPrivatePaidAcquisitionCm
public import NumericPrivatePaidFactorCm
public import Batteries.Tactic.OpenPrivate
import all PrivateAcquisitionCm

@[expose] public section

/-! Deliver exact physical witnesses for both private history outcomes on
the literal packed source, with the complete reached screen charges. -/
noncomputable section
namespace NumericPrivatePaidHistoryCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open CofinalPrivateHistoryPlanCm (empty)
open PrivateArrayQuotaMountCm (Query raw)
open NumericPrivateExtractionCm (Fixed)
open NumericFullPrivateTraceCm (Trace)
open NumericPrivatePaidTraceCm (ScreenPaid amount)
open ScheduledPrivateTraceCm (Visit)
open MainPrivateScreenScan (zeroCounts)
open private calcFrames from PrivateAcquisitionCm

set_option maxRecDepth 35000
set_option maxHeartbeats 7200000

abbrev caps := PrivatePlanInputCm.caps
def context (q : Query) := PrivatePlanInputCm.context (raw q)

def model (q : Query) (I : Reduced q.N) := PrivateSharedBootCm.model (context q) caps I

def acquisitionPrice (q : Query) (I : Reduced q.N) (collect : ℕ) : ℕ :=
  NumericPrivatePaidAcquisitionCm.sharedPrice q.N (raw q) (context q) caps I + 1 +
    (NumericPrivatePaidAcquisitionCm.framePrice (model q I) q + 1 + collect + 2)

def completedPrice (q : Query) (knobs probe rest : T) (padding limit : ℕ)
    (I : Reduced q.N) (vs : List (Visit I)) (bill : List (Visit I × ℕ)) : ℕ :=
  NumericPrivatePaidEntryCm.price q knobs probe rest padding limit
    (acquisitionPrice q I (amount (raw q) (context q) caps bill + 1))
    (NumericPrivateArchiveBillCm.price q (empty.after vs).rows + 2)

theorem completed (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed) (I : Reduced q.N) (vs : List (Visit I))
    (length : vs.length = raw q) (fixed : Fixed vs)
    {bits afterShared afterPrivate : List Bool}
    (margin : BitXUncut.margin q.N ≤ afterShared.length)
    (shared : NumericPrivateDrawCm.cursor rh grh (raw q) q.N bits = (some I,afterShared))
    (trace : Trace rh grh (raw q) I caps vs afterShared afterPrivate) :
    let source := CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff
    ∃ (used : List Bool) (bill : List (Visit I × ℕ)), bits = used ++ afterPrivate ∧
      bill.map Prod.fst = vs ∧ (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) ∧
      PlannedPrivateEntryCm.block.Exec (OriginalScheduledPrivateCm.blank source)
        (CofinalPrivateHistoryTraceCm.result q knobs probe rest source I (empty.after vs)) used
        (completedPrice q knobs probe rest padding limit I vs bill) := by
  intro source
  let ctx := context q
  obtain ⟨first,split,drawn⟩ := NumericPrivatePaidAcquisitionCm.shared_draw rh grh odd ctx caps margin shared
  obtain ⟨later,bill,suffix,order,paid,collected⟩ := NumericPrivatePaidTraceCm.accepted rh grh odd installed
    ctx (PrivatePlanInputCm.correct_key _) trace empty
  rw [calcFrames q ctx caps I vs length fixed] at collected
  have acquired := NumericPrivatePaidAcquisitionCm.resumed q (raw q) ctx caps I drawn _ rfl collected
  have capped := NumericPrivatePaidEntryCm.completed_cut q knobs probe rest source I (empty.after vs)
  have ran := NumericPrivatePaidEntryCm.literal q knobs probe rest padding limit cutoff acquired _ capped
  exact ⟨first ++ later,bill,by rw [split,suffix,List.append_assoc],order,paid,
    by simpa only [completedPrice,acquisitionPrice,model,ctx] using ran⟩

def pendingFrames (q : Query) (I : Reduced q.N) (seen : ℕ) : List Cell :=
  PrivateBootArrayCm.framesFor (model q I) (raw q - (seen+1))

def earlyCollectorPrice (q : Query) (I J : Reduced q.N) (d : ℕ) (vs : List (Visit I))
    (bill : List (Visit I × ℕ)) : ℕ :=
  amount (raw q) (context q) caps bill +
    NumericPrivatePaidFactorCm.factorWork (raw q) (context q) I J caps 0 0 zeroCounts
      (empty.after vs).last d (pendingFrames q I vs.length).length + 1

def earlyPrice (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (I J : Reduced q.N) (d : ℕ) (vs : List (Visit I)) (bill : List (Visit I × ℕ)) : ℕ :=
  let k := NumericPrivatePlanBillCm.Decode.packedIndex (PlannedPrivateEntryCm.plan q knobs probe rest) padding limit
  let entry := NumericPrivatePaidEntryCm.price q knobs probe rest padding limit
    (acquisitionPrice q I (earlyCollectorPrice q I J d vs bill)) 3
  let publish := ScheduledPrivateDivisorReturnCm.price q.N (Compact.bin k) (Compact.bin cutoff) []
    (NumericPrivateEarlyFactorCm.model q I) d
  ((entry+1+(publish+2+2))+1+(1+2))+1+(1+2)

theorem factor (stage : Draw.Block PrivateThenSetupCm.Setup)
    (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed) (I J : Reduced q.N) (vs : List (Visit I))
    (length : vs.length < raw q) (fixed : Fixed vs) (d : ℕ)
    (hit : BitTape.Private.Endpoint.result I J = .factor d) (safe : BitXHeap.Safe q.N d)
    {bits afterShared beforeFactor tail : List Bool}
    (margin : BitXUncut.margin q.N ≤ afterShared.length)
    (shared : NumericPrivateDrawCm.cursor rh grh (raw q) q.N bits = (some I,afterShared))
    (trace : Trace rh grh (raw q) I caps vs afterShared beforeFactor)
    (lastMargin : BitXUncut.margin q.N ≤ tail.length)
    (last : NumericPrivateDrawCm.cursor rh grh (raw q) q.N beforeFactor = (some J,tail)) :
    let source := CofinalPrivateHistoryReceiptCm.source q knobs probe rest padding limit cutoff
    ∃ (used : List Bool) (bill : List (Visit I × ℕ)) (out : Store CofinalGroupedAndWideCm.Tape Cell),
      bits = used ++ tail ∧ bill.map Prod.fst = vs ∧ (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) ∧
      (CofinalGroupedAndWideCm.block stage).Exec
        (CofinalPrivateEarlyPreludeCm.preludeBank
          (CofinalPrivateEarlyPreludeCm.privateBank (OriginalScheduledPrivateCm.blank source)))
        out used (earlyPrice q knobs probe rest padding limit cutoff I J d vs bill) ∧
      CofinalGroupedAndWideCm.admitted (peek out) = false ∧
      ∀ i, out (CofinalPrivateEarlyPreludeCm.compactAt i) = Compact.output q.N (some d) i := by
  intro source
  let ctx := context q
  let restFrames := pendingFrames q I vs.length
  have frames : PrivateBootArrayCm.framesFor (model q I) (raw q) =
      ScheduledPrivateTraceCm.jobs ctx caps vs ++
        (ScheduledPrivateTraceCm.rawFrame (ScheduledPrivateTraceCm.rawTree I ctx caps 0 0 zeroCounts) ++ restFrames) :=
    ScheduledPrivateConstantFramesCm.factor_frames ctx caps zeroCounts vs (raw q) fixed length
  have eligible : zeroCounts.rows < caps.rows := by decide
  obtain ⟨first,split,drawn⟩ := NumericPrivatePaidAcquisitionCm.shared_draw rh grh odd ctx caps margin shared
  obtain ⟨later,bill,suffix,order,paid,collected⟩ := NumericPrivatePaidFactorCm.reached rh grh odd installed
    ctx (PrivatePlanInputCm.correct_key _) trace empty J 0 0 zeroCounts eligible d hit restFrames lastMargin last
  rw [← frames] at collected
  have acquired := NumericPrivatePaidAcquisitionCm.resumed q (raw q) ctx caps I drawn _ rfl collected
  have historyRows : (empty.after vs).rows = NumericFullPrivateTraceCm.rows vs := by
    rw [CofinalPrivateHistoryPlanCm.after_rows]
    exact List.nil_append _
  rw [historyRows] at acquired
  have cut := NumericPrivatePaidEntryCm.early_cut q knobs probe rest source I d (NumericFullPrivateTraceCm.rows vs)
  have ran := NumericPrivatePaidEntryCm.literal q knobs probe rest padding limit cutoff acquired _ cut
  let k := NumericPrivatePlanBillCm.Decode.packedIndex (PlannedPrivateEntryCm.plan q knobs probe rest) padding limit
  obtain ⟨entry,output⟩ := CofinalPrivateEarlyPreludeCm.private_stop stage q knobs probe rest I d safe
    (NumericFullPrivateTraceCm.rows vs) k cutoff ran
  obtain ⟨prelude,off,returns⟩ := CofinalPrivateEarlyPreludeCm.wide_stop stage entry output
  exact ⟨first ++ later,bill,_,by rw [split,suffix,List.append_assoc],order,paid,
    by simpa only [earlyPrice,acquisitionPrice,earlyCollectorPrice,ctx,restFrames,model,k,source,CofinalPrivateHistoryReceiptCm.source,NumericPrivatePlanBillCm.Decode.packedIndex] using prelude,off,returns⟩

end NumericPrivatePaidHistoryCm

#print axioms NumericPrivatePaidHistoryCm.completed
#print axioms NumericPrivatePaidHistoryCm.factor
