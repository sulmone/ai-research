/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateOversampleEntryCm
public import ScheduledPrivateEntryCm
import all PrivateStationMountCm

@[expose] public section

/-! Use the existing scheduled plan decoder and clock to enter the
numeric private oversample block. -/
noncomputable section
namespace ScheduledPrivateOversampleEntryCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query)
open PlannedPrivateEntryCm (Tape clearSaved plan savedPlan)
open ScheduledPrivateEntryCm (index numericStart)

set_option autoImplicit false
set_option maxRecDepth 29500
set_option maxHeartbeats 5200000

abbrev start := ScheduledPrivateEntryCm.start

def block : Draw.Block Tape :=
  PlannedPrivateEntryCm.prepare.draw.seq NumericPrivateOversampleEntryCm.block

theorem original (q : Query) (knobs probe rest : T) (padding : ℕ) :
    start q knobs probe rest padding =
      OriginalScheduledPrivateCm.blank
        (ScheduledNativeClockCm.source q.N (index q knobs probe rest padding)) :=
  ScheduledPrivateEntryCm.original q knobs probe rest padding

theorem reached (q : Query) (knobs probe rest : T) (padding : ℕ)
    {out : Store Tape Cell} {coins : List Bool} {work : ℕ}
    (actual : NumericPrivateOversampleEntryCm.block.Exec
      (numericStart q knobs probe rest padding) out coins work) :
    ∃ decoded, block.Exec (start q knobs probe rest padding) out coins (decoded+1+work) := by
  let p := plan q knobs probe rest
  let k := index q knobs probe rest padding
  let fuel := ScheduledNativeClockCm.cutoff k q.N
  let target := numericStart q knobs probe rest padding
  have saved : target savedPlan=TreeIO.tape (EnumeratedScheduleCm.packet q.N p) := rfl
  obtain ⟨paid,received⟩ := PlannedPrivateEntryCm.prepare_exec q.N p padding fuel fuel
    target (fun _=>rfl) saved rfl rfl
  exact ⟨paid,by
    simpa only [block,start,ScheduledPrivateEntryCm.start,List.nil_append] using received.draw.seq actual⟩

end ScheduledPrivateOversampleEntryCm

#print axioms ScheduledPrivateOversampleEntryCm.original
#print axioms ScheduledPrivateOversampleEntryCm.reached
