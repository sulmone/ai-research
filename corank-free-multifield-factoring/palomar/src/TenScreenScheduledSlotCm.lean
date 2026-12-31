/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenNumericCm
public import TenScreenLiveSlotCm

public section

/-! The live private class slot obtains its actual centered schedule
from the binary modulus rather than a precomputed window list. -/
noncomputable section
namespace TenScreenScheduledSlotCm

open BitTape
open BitXCode (T num)
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (scan)
open TreeIO (state tape)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1950000

abbrev Tape := TenScreenLiveSlotCm.Tape ⊕ Pair.Port

@[expose] def bank (live : Store TenScreenLiveSlotCm.Tape Cell) (localState : Store Pair.Port Cell) :
    Store Tape Cell := Sum.elim live localState

private def numericLink : Link Pair.Port Tape where
  toSlot
    | .x => some (.inl (.inr false))
    | i => some (.inr i)
  fromSlot
    | .inl (.inr false) => some .x
    | .inr .x => none
    | .inr i => some i
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((i | b) | i) j h
    · cases h
    · cases b <;> cases h
      rfl
    · cases i <;> cases h <;> rfl

private def liveLink : Link TenScreenLiveSlotCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (i | j) k h
    · cases h; rfl
    · cases h

private def scratch : Store Pair.Port Cell := Pair.setup [] [] [] [.bit true]

private def numerical (N : ℕ) (live : Store TenScreenLiveSlotCm.Tape Cell) :
    Store TenScreenLiveSlotCm.Tape Cell
  | .inr false => tape (num N)
  | i => live i

def block : Draw.Block Tape :=
  (numericLink.subcall TenScreenNumericCm.block).draw.seq (liveLink.drawSub TenScreenLiveSlotCm.block)

def input {N : ℕ} (ctx : T) (I : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) : Store Tape Cell :=
  bank (numerical N (TenScreenLiveSlotCm.boot ctx I caps h b counts (TenScreenNumericCm.window N))) scratch

def output {N : ℕ} (slotResult : T) : Store Tape Cell :=
  bank (TenScreenLiveSlotCm.bank (state slotResult false) (tape (TenScreenNumericCm.schedule N)) [])
    scratch

private theorem install (N : ℕ) (live : Store TenScreenLiveSlotCm.Tape Cell)
    (mounted : live (.inr false) = tape (TenScreenNumericCm.schedule N)) :
    (numericLink.subcall TenScreenNumericCm.block).Exec (bank (numerical N live) scratch)
      (bank live scratch) (TenScreenNumericCm.price N) := by
  apply numericLink.subrun (TenScreenNumericCm.run N)
  · intro i; cases i <;> rfl
  · intro i
    cases i <;> first | rfl | exact mounted.symm
  · rintro ((i | b) | i) h
    · rfl
    · cases b <;> first | rfl | cases h
    · cases i <;> rfl

variable {N k : ℕ}

/-- Compute the schedule, execute the reached class draw, and scan its
actual accepted row on the remaining fair suffix. -/
theorem run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (row : PrivateChronological.Row N) (accepted : BitTape.Private.Endpoint.result I J = .accepted row)
    (positive : 0 < row.endpoint.a) (fits : row.endpoint.a ≤ N)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    {result : Option (State row.endpoint.a)}
    (screens : scan rh grh N (List.ofFn (TenScreenNumericCm.window N)) (initial row.endpoint.a positive)
      middle = some (result, tail)) :
    ∃ used work, coins = used ++ tail ∧ block.Exec (input ctx I caps h b counts)
      (output (N := N) (TenScreenPrivateSlotCm.output row result)) used
      (TenScreenNumericCm.price N + 1 + work) := by
  let plan := TenScreenNumericCm.window N
  let live := TenScreenLiveSlotCm.boot ctx I caps h b counts plan
  obtain ⟨used, work, exactSuffix, slot⟩ := TenScreenLiveSlotCm.run rh grh odd installed ctx key
    I J caps h b counts eligible row accepted positive fits plan margin sample screens
  have schedule := install N live rfl
  have reached := liveLink.drawRun slot (m := bank live scratch)
    (s := output (N := N) (TenScreenPrivateSlotCm.output row result))
    (by intro i; rfl) (by intro i; rfl)
    (by
      rintro (i | j) h
      · cases h
      · rfl)
  have combined := schedule.draw.seq reached
  rw [List.nil_append] at combined
  exact ⟨used, work, exactSuffix, combined⟩

end TenScreenScheduledSlotCm

#print axioms TenScreenScheduledSlotCm.run
