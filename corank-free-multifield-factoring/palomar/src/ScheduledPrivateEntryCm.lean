/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OriginalScheduledPrivateCm
public import ScheduledNativeClockCm
import all PrivateStationMountCm
import all PlannedPrivateEntryCm
import all ScheduledPrivateTraceCm

@[expose] public section

/-! Keep the original private plan decoder and collector. Its public
Compact input uses the generated cutoff carried by the live clock. -/
noncomputable section
namespace ScheduledPrivateEntryCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query)
open PlannedPrivateEntryCm (Tape block clearSaved plan savedPlan)

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3900000

def index (q : Query) (knobs probe rest : T) (padding : ℕ) :=
  EnumeratedScheduleCm.index (plan q knobs probe rest) padding

def numericStart (q : Query) (knobs probe rest : T) (padding : ℕ) : Store Tape Cell :=
  NumericPrivateEntryCm.start q knobs probe rest (ScheduledNativeClockCm.source q.N (index q knobs probe rest padding))

def start (q : Query) (knobs probe rest : T) (padding : ℕ) : Store Tape Cell :=
  clearSaved (numericStart q knobs probe rest padding)

theorem original (q : Query) (knobs probe rest : T) (padding : ℕ) :
    start q knobs probe rest padding =
      OriginalScheduledPrivateCm.blank (ScheduledNativeClockCm.source q.N (index q knobs probe rest padding)) :=
  OriginalScheduledPrivateCm.starts_blank q knobs probe rest _

theorem reached (q : Query) (knobs probe rest : T) (padding : ℕ)
    {out : Store Tape Cell} {coins : List Bool} {work : ℕ}
    (actual : NumericPrivateEntryCm.block.Exec (numericStart q knobs probe rest padding) out coins work) :
    ∃ paid, block.Exec (start q knobs probe rest padding) out coins paid := by
  let p := plan q knobs probe rest
  let k := index q knobs probe rest padding
  let fuel := ScheduledNativeClockCm.cutoff k q.N
  let target := numericStart q knobs probe rest padding
  have saved : target savedPlan=TreeIO.tape (EnumeratedScheduleCm.packet q.N p) := rfl
  obtain ⟨paid,decoded⟩ := PlannedPrivateEntryCm.prepare_exec q.N p padding fuel fuel
    target (fun _ => rfl) saved rfl rfl
  exact ⟨paid+1+work,by simpa only [PlannedPrivateEntryCm.block,start,List.nil_append] using decoded.draw.seq actual⟩

end ScheduledPrivateEntryCm

#print axioms ScheduledPrivateEntryCm.original
#print axioms ScheduledPrivateEntryCm.reached
