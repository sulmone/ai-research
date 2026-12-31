/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PlannedPrivateEntryCm
public import ScheduledPrivateDivisorReturnCm

public section

/-! Read the real private outcome before starting later work. A reached
divisor or an exhausted array returns through the same Compact ports. -/
noncomputable section
namespace PrivateEarlyDispatchCm

open BitTape BitXCode

abbrev Tape := NumericPrivateEntryCm.Tape
abbrev Collector := ScheduledPrivateTraceCm.Tape

set_option maxRecDepth 30000
set_option maxHeartbeats 5300000

@[expose] def publicAt (i : Compact.Stack) : Tape := .inl (.inr i)
@[expose] def slotAt (i : Collector) : Tape := .inl (.inl (.inl (.inr (.inr i))))

@[expose] def factorLink : Link ScheduledPrivateDivisorReturnCm.Tape Tape where
  toSlot | .inl i => some (publicAt i) | .inr j => some (slotAt j)
  fromSlot
    | .inl (.inr i) => some (.inl i)
    | .inl (.inl (.inl (.inr (.inr j)))) => some (.inr j)
    | _ => none
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by
    rintro ((((a | (b | c)) | d) | i) | j) t h <;> cases h <;> rfl

@[expose] def found (v : View Tape Cell) := v (.inl (.inl PrivateStationMountCm.slotPort)) == some (.bit false)

@[expose] def keep : Tape → Bool
  | .inl (.inr .x) => true
  | .inl (.inr _) => false
  | _ => true

private def stamp (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl (.inr .flag) => .push (.bit false)
  | _ => .stay

def reject := (Sweep.program keep).seq (Order.Control.one stamp)

@[expose] def rejectBank (m : Store Tape Cell) : Store Tape Cell
  | .inl (.inr .x) => m (publicAt .x)
  | .inl (.inr .flag) => [.bit false]
  | .inl (.inr _) => []
  | i => m i

def finish (next : Draw.Block Tape) :=
  Draw.Block.choose found (factorLink.subcall ScheduledPrivateDivisorReturnCm.block).draw
    (Draw.Block.choose NumericPrivateEntryCm.completed next reject.draw)

def block (next : Draw.Block Tape) := PlannedPrivateEntryCm.block.seq (finish next)

theorem reject_exec (m : Store Tape Cell) (room : ℕ)
    (fits : ∀ i, keep i = false → (m i).length ≤ room) :
    reject.Exec m (rejectBank m) (room + 1 + 1 + 1) := by
  let clear := Sweep.retain keep m
  have erased := Sweep.exec keep m room fits
  have published := Order.Control.exec stamp clear (rejectBank m) (by
    rintro ((_ | i) | _)
    · rfl
    · cases i <;> rfl
    · rfl)
  exact erased.seq published

theorem rejected_output (m : Store Tape Cell) (N : ℕ) (saved : m (publicAt .x) = Compact.bin N) :
    ∀ i, rejectBank m (publicAt i) = Compact.output N none i := by
  intro i
  cases i <;> first | rfl | exact saved

theorem continued (next : Draw.Block Tape) {m out : Store Tape Cell} {coins : List Bool} {work : ℕ}
    (ordinary : found (peek m) = false) (success : NumericPrivateEntryCm.completed (peek m) = true)
    (run : next.Exec m out coins work) : (finish next).Exec m out coins (work + 2 + 2) := by
  exact Draw.Block.choose_no (cond := found) ordinary
    (Draw.Block.choose_yes (cond := NumericPrivateEntryCm.completed) success run)

theorem exhausted (next : Draw.Block Tape) (m : Store Tape Cell) (room : ℕ)
    (ordinary : found (peek m) = false) (failed : NumericPrivateEntryCm.completed (peek m) = false)
    (fits : ∀ i, keep i = false → (m i).length ≤ room) :
    (finish next).Exec m (rejectBank m) [] (room + 1 + 1 + 1 + 2 + 2) := by
  exact Draw.Block.choose_no (cond := found) ordinary
    (Draw.Block.choose_no (cond := NumericPrivateEntryCm.completed) failed (reject_exec m room fits).draw)

theorem early (next : Draw.Block Tape) {m out : Store Tape Cell}
    {before after : Store ScheduledPrivateDivisorReturnCm.Tape Cell} {work : ℕ}
    (selected : found (peek m) = true)
    (run : ScheduledPrivateDivisorReturnCm.block.Exec before after work)
    (input : ∀ i, before i = factorLink.get m i)
    (output : ∀ i, after i = factorLink.get out i)
    (unchanged : ∀ i, factorLink.fromSlot i = none → m i = out i) :
    (finish next).Exec m out [] (work + 2) :=
  Draw.Block.choose_yes (cond := found) selected (factorLink.subrun run input output unchanged).draw

end PrivateEarlyDispatchCm

#print axioms PrivateEarlyDispatchCm.continued
#print axioms PrivateEarlyDispatchCm.exhausted
#print axioms PrivateEarlyDispatchCm.early
