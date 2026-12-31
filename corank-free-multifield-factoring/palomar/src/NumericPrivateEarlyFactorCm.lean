/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OriginalScheduledPrivateCm
public import PrivateEarlyDispatchCm
public import Batteries.Tactic.OpenPrivate
import all NumericPrivateEntryCm
import all PlannedPrivateEntryCm
import all ScheduledPrivateFactorCm

@[expose] public section

/-! Preserve and publish the factor found on the actual numerical private
archive. The early branch keeps the fair suffix and skips the archive cap. -/
noncomputable section
namespace NumericPrivateEarlyFactorCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open PrivateArrayQuotaMountCm (Query raw)
open ScheduledPrivateTraceCm (Visit)
open NumericFullPrivateTraceCm (Trace rows)
open MainPrivateScreenScan (zeroCounts)
open private station acquire cap idle from NumericPrivateEntryCm

set_option maxRecDepth 33000
set_option maxHeartbeats 5600000

abbrev Tape := NumericPrivateEntryCm.Tape

def state (q : Query) (knobs probe rest : T) (I : Reduced q.N) (d : ℕ)
    (kept : List TenScreenPrivateParityCm.Row) (publicState : Store Compact.Stack Cell) : Store Tape Cell :=
  NumericPrivateEntryCm.bank (PrivateStationMountCm.bank
    (PrivatePlanMountCm.bank
      (NumericFullPrivateAcquisitionCm.found q (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps I d kept)
      (Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)) [] [] []))
    publicState) (fun _ => [])

theorem selected (q : Query) (knobs probe rest : T) (I : Reduced q.N) (d : ℕ)
    (kept : List TenScreenPrivateParityCm.Row) (publicState : Store Compact.Stack Cell) :
    PrivateEarlyDispatchCm.found (peek (state q knobs probe rest I d kept publicState)) = true := by rfl

theorem entry (q : Query) (knobs probe rest : T) (I : Reduced q.N) (d : ℕ)
    (kept : List TenScreenPrivateParityCm.Row) (publicState : Store Compact.Stack Cell)
    (original : publicState .x = Compact.bin q.N) {coins : List Bool} {work : ℕ}
    (collected : NumericFullPrivateAcquisitionCm.block.Exec
      (NumericFullPrivateAcquisitionCm.start q (raw q) (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps)
      (NumericFullPrivateAcquisitionCm.found q (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps I d kept)
      coins work) :
    ∃ fee, NumericPrivateEntryCm.block.Exec (NumericPrivateEntryCm.start q knobs probe rest publicState)
      (state q knobs probe rest I d kept publicState) coins fee := by
  let initial := NumericPrivatePlanMountCm.literal q knobs probe rest
  let prepared := NumericPrivateEntryCm.bank (PrivateStationMountCm.bank initial publicState) (fun _ => [])
  let out := state q knobs probe rest I d kept publicState
  obtain ⟨_, initialized⟩ := PrivateStationFromPortsCm.install q.N initial publicState original rfl rfl rfl rfl
  have boot := station.subrun initialized (m := NumericPrivateEntryCm.start q knobs probe rest publicState)
    (s := prepared) (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  obtain ⟨_, actual⟩ := NumericPrivatePlanMountCm.reached q knobs probe rest collected
  have slot := acquire.drawRun actual (m := prepared) (s := out)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  have stop : NumericPrivateEntryCm.completed (peek out) = false := rfl
  have stand : idle.Exec out out [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have stopCap := Draw.Block.choose_no (P := (cap.subcall PrivateArchiveCapMountCm.block).draw)
    (cond := NumericPrivateEntryCm.completed) stop stand
  exact ⟨_, by simpa only [NumericPrivateEntryCm.block,List.nil_append,List.append_nil] using
    (boot.draw.seq slot).seq stopCap⟩

theorem planned (q : Query) (knobs probe rest : T) (padding limit cutoff : ℕ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed)
    (I J : Reduced q.N) (vs : List (Visit I))
    (room : vs.length < raw q)
    (fixed : ∀ v ∈ vs, v.remaining = 0 ∧ v.launched = 0 ∧ v.counts = zeroCounts)
    (d : ℕ) (hit : BitTape.Private.Endpoint.result I J = .factor d)
    {bits afterShared beforeFactor tail : List Bool}
    (margin : BitXUncut.margin q.N ≤ afterShared.length)
    (sample : NumericPrivateDrawCm.cursor rh grh (raw q) q.N bits = (some I, afterShared))
    (trace : Trace rh grh (raw q) I PrivatePlanInputCm.caps vs afterShared beforeFactor)
    (lastMargin : BitXUncut.margin q.N ≤ tail.length)
    (lastDraw : NumericPrivateDrawCm.cursor rh grh (raw q) q.N beforeFactor = (some J, tail)) :
    let plan := PlannedPrivateEntryCm.plan q knobs probe rest
    let source := Compact.source q.N (BitYBatch.pack (EnumeratedScheduleCm.index plan padding) limit) cutoff
    ∃ used work, bits = used ++ tail ∧ PlannedPrivateEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank source) (state q knobs probe rest I d (rows vs) source) used work := by
  intro plan source
  let ctx := PrivatePlanInputCm.context (raw q)
  have eligible : zeroCounts.rows < PrivatePlanInputCm.caps.rows := by decide
  obtain ⟨used,_,split,collected⟩ := NumericFullPrivateAcquisitionCm.raw_factor q (raw q) rh grh odd installed
    ctx (PrivatePlanInputCm.correct_key _) PrivatePlanInputCm.caps I J vs room fixed eligible d hit
    margin sample trace lastMargin lastDraw
  obtain ⟨_,entered⟩ := entry q knobs probe rest I d (rows vs) source rfl collected
  let target := NumericPrivateEntryCm.start q knobs probe rest source
  obtain ⟨_,decoded⟩ := PlannedPrivateEntryCm.prepare_exec q.N plan padding limit cutoff target
    (fun _ => rfl) rfl rfl rfl
  have actual := decoded.draw.seq entered
  exact ⟨used,_,split,by
    simpa only [PlannedPrivateEntryCm.block,target,OriginalScheduledPrivateCm.starts_blank,List.nil_append] using actual⟩

def model (q : Query) (I : Reduced q.N) : T :=
  PrivateSharedBootCm.model (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps I

theorem publish (next : Draw.Block Tape) (q : Query) (knobs probe rest : T)
    (I : Reduced q.N) (d : ℕ) (good : BitXHeap.Safe q.N d)
    (kept : List TenScreenPrivateParityCm.Row) (j f clock : List Cell) :
    (PrivateEarlyDispatchCm.finish next).Exec
      (state q knobs probe rest I d kept (Compact.setup (Compact.bin q.N) j f clock [] []))
      (state q knobs probe rest I d kept (Compact.output q.N (some d))) []
      (ScheduledPrivateDivisorReturnCm.price q.N j f clock (model q I) d + 2) := by
  have actual := ScheduledPrivateDivisorReturnCm.exec q.N d j f clock (model q I) good.2.1 kept []
    (TreeIO.tape (num q.N))
  exact PrivateEarlyDispatchCm.early next (selected q knobs probe rest I d kept _) actual
    (by
      rintro (_ | (_ | b))
      · rfl
      · rfl
      · cases b <;> rfl)
    (by
      rintro (_ | (_ | b))
      · rfl
      · rfl
      · cases b <;> rfl) (by
      rintro ((_ | i) | _) unavailable
      · rfl
      · cases unavailable
      · rfl)

end NumericPrivateEarlyFactorCm

#print axioms NumericPrivateEarlyFactorCm.entry
#print axioms NumericPrivateEarlyFactorCm.planned
#print axioms NumericPrivateEarlyFactorCm.publish
