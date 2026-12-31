/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenScheduledSlotCm
public import ChronologicalPrivateSlotCm
public import Batteries.Tactic.OpenPrivate
import all TenScreenScheduledSlotCm

public section

/-! Run the mounted centered windows and record the reached private
row in chronological sparse order. -/
noncomputable section
namespace ScheduledChronologicalPrivateCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (scan)
open private numericLink scratch install from TenScreenScheduledSlotCm

abbrev Tape := TenScreenScheduledSlotCm.Tape ⊕ Unit

@[expose] def bank (m : Store TenScreenScheduledSlotCm.Tape Cell) (ledger : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr _ => ledger

private def scheduler : Link TenScreenScheduledSlotCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def collector : Link ChronologicalPrivateSlotCm.Tape Tape where
  toSlot | .inl i => some (.inl (.inl i)) | .inr u => some (.inr u)
  fromSlot | .inl (.inl i) => some (.inl i) | .inr u => some (.inr u) | _ => none
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by rintro ((_ | _) | _) j h <;> cases h <;> rfl

def block :=
  (scheduler.subcall (numericLink.subcall TenScreenNumericCm.block)).draw.seq
    (collector.drawSub ChronologicalPrivateSlotCm.block)

variable {N k : ℕ}

@[expose] def initialBank (ctx : T) (I : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts)
    (rs : List TenScreenPrivateParityCm.Row) : Store Tape Cell :=
  bank (TenScreenScheduledSlotCm.input ctx I caps h b counts) (ChronologicalPrivateSlotCm.privateStream rs).reverse

def returnBank (N : ℕ) (rs : List TenScreenPrivateParityCm.Row) : Store Tape Cell :=
  let reached := ChronologicalPrivateSlotCm.committed (TenScreenNumericCm.window N) rs
  bank (TenScreenScheduledSlotCm.bank (fun i => reached (.inl i)) scratch) (reached (.inr ()))

theorem accept (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (endpoint : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    (s : State r.endpoint.a)
    (report : scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
      (initial r.endpoint.a positive) middle = some (some s, tail))
    (d : ℕ) (columnFit : ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ d)
    (rs : List TenScreenPrivateParityCm.Row) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (initialBank ctx I caps h b counts rs)
        (returnBank N (rs ++ [TenScreenLiveParityCm.row r s])) used
        (TenScreenNumericCm.price N + 1 + work) := by
  let windows := TenScreenNumericCm.window N
  let live := TenScreenLiveSlotCm.boot ctx I caps h b counts windows
  let ledger := (ChronologicalPrivateSlotCm.privateStream rs).reverse
  let scheduled := bank (TenScreenScheduledSlotCm.bank live scratch) ledger
  have ready := scheduler.subrun (install N live rfl)
    (m := initialBank ctx I caps h b counts rs) (s := scheduled)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) x <;> first | rfl | cases x)
  obtain ⟨used, work, split, actual⟩ := ChronologicalPrivateSlotCm.accept rh grh odd installed ctx key
    I J caps h b counts eligible r endpoint positive fits windows margin sample s report d columnFit rs
  have wrote := collector.drawRun actual (m := scheduled)
    (s := returnBank N (rs ++ [TenScreenLiveParityCm.row r s]))
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by rintro ((_ | _) | _) x <;> first | rfl | cases x)
  exact ⟨used, work, split, by simpa only [block, List.nil_append] using ready.draw.seq wrote⟩

end ScheduledChronologicalPrivateCm

#print axioms ScheduledChronologicalPrivateCm.accept
