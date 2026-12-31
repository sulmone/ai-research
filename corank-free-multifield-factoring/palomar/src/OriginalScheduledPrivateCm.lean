/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PlannedPrivateEntryCm
public import Batteries.Tactic.OpenPrivate
import all ScheduledPrivateTraceCm
import all PrivateStationMountCm

@[expose] public section

/-! The scheduled private controller starts with only the Compact input.
Its bootstrap writes the fixed modulus and all ten windows itself. -/
noncomputable section
namespace OriginalScheduledPrivateCm

open BitTape BitXCode
open PlannedPrivateEntryCm (Tape)
open PrivateArrayQuotaMountCm (Query)
open private modulus schedule slot scratch localTapes from ScheduledPrivateTraceCm
open scoped Classical

set_option maxRecDepth 28000
set_option maxHeartbeats 4800000

def blank (publicState : Store Compact.Stack Cell) : Store Tape Cell
  | .inl (.inr i) => publicState i
  | _ => []

theorem starts_blank (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell) :
    PlannedPrivateEntryCm.clearSaved (NumericPrivateEntryCm.start q knobs probe rest publicState) =
      blank publicState := by
  funext i
  have zero : Compact.bin 0 = [] :=
    List.length_eq_zero_iff.mp ((Compact.bin_len 0).trans (by decide))
  rcases i with (((a | kept) | common) | extra)
  all_goals
    try rcases a with ((array | number) | (shared | (((((pair | calendar) | tag) | archive) | fixed))))
  all_goals
    try first
    | cases array
    | cases number
    | cases shared
    | cases pair
    | cases calendar
    | cases tag
    | cases archive
    | cases fixed
    | cases kept
  all_goals
    simp [PlannedPrivateEntryCm.clearSaved, NumericPrivateEntryCm.start, NumericPrivateEntryCm.bank,
      PrivateStationMountCm.bank, PrivateStationMountCm.clearInput, PrivateStationMountCm.modulusPort,
      PrivateStationMountCm.schedulePort, PrivateStationMountCm.slotPort, PrivateStationMountCm.flagPort,
      PrivateStationMountCm.localPort, modulus, schedule, slot, NumericPrivatePlanMountCm.literal,
      PrivatePlanMountCm.bank, PrivatePlanMountCm.pre, PrivateAcquisitionCm.bank, PrivateBootPreparationCm.bank,
      PrivateBootArrayCm.bank, PrivateAcquisitionCm.startTrace, ScheduledPrivateTraceCm.bank,
      ScheduledPrivateTraceCm.station, localTapes, ScheduledChronologicalPrivateCm.bank,
      TenScreenScheduledSlotCm.bank, TenScreenLiveSlotCm.bank, scratch, Pair.setup,
      ChronologicalPrivateSlotCm.privateStream, blank]
  all_goals exact zero

theorem original (q : Query) (knobs probe rest : T) (padding : ℕ) :
    PlannedPrivateEntryCm.start q knobs probe rest padding =
      blank (BoundedBatchCm.input q.N (EnumeratedScheduleCm.index
        (PlannedPrivateEntryCm.plan q knobs probe rest) padding)) :=
  starts_blank q knobs probe rest _

end OriginalScheduledPrivateCm

#print axioms OriginalScheduledPrivateCm.original
