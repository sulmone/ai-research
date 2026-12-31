module

public import ScheduledChronologicalPrivateCm
public import Batteries.Tactic.OpenPrivate
import all ScheduledChronologicalPrivateCm
public import ChronologicalPrivateSlotCm
import all ChronologicalPrivateSlotCm
public import TenScreenScheduledSlotCm
import all TenScreenScheduledSlotCm

public section

/-! Preserve the numerical raw slot when one accepted class has no
retained screen row. The following slot starts on its actual suffix. -/
noncomputable section
namespace ScheduledPrivateReceiptCm

open BitTape BitXCode BitTape.Packing
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (Window windowsTree scan)

set_option maxRecDepth 26000
set_option maxHeartbeats 3300000

variable {N k : ℕ}

namespace Single
open private slotLink retained appended halt from ChronologicalPrivateSlotCm
open private scheduler collector from ScheduledChronologicalPrivateCm
open private scratch install from TenScreenScheduledSlotCm

@[expose] def skipped (windows : Fin 10 → Window) (rs : List TenScreenPrivateParityCm.Row) : Store ChronologicalPrivateSlotCm.Tape Cell :=
  ChronologicalPrivateSlotCm.output windows .nil false rs

def skippedScheduled (N : ℕ) (rs : List TenScreenPrivateParityCm.Row) : Store ScheduledChronologicalPrivateCm.Tape Cell :=
  let s := skipped (TenScreenNumericCm.window N) rs
  ScheduledChronologicalPrivateCm.bank (TenScreenScheduledSlotCm.bank (fun i => s (.inl i)) scratch) (s (.inr ()))

theorem skip_mounted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (endpoint : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N) (windows : Fin 10 → Window)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    (report : scan rh grh N (List.ofFn windows) (initial r.endpoint.a positive) middle = some (none, tail))
    (rs : List TenScreenPrivateParityCm.Row) :
    ∃ used work, coins = used ++ tail ∧ ChronologicalPrivateSlotCm.block.Exec
      (ChronologicalPrivateSlotCm.bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows)
        (ChronologicalPrivateSlotCm.privateStream rs).reverse)
      (skipped windows rs) used work := by
  obtain ⟨used, work, suffix, reached⟩ := TenScreenLiveParityCm.accepted rh grh odd installed ctx key
    I J caps h b counts eligible r endpoint positive fits windows margin sample report 0 (by simp)
  let start := ChronologicalPrivateSlotCm.bank (TenScreenLiveSlotCm.boot ctx I caps h b counts windows)
    (ChronologicalPrivateSlotCm.privateStream rs).reverse
  let stop := skipped windows rs
  have live := slotLink.drawRun reached (m := start) (s := stop)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) x <;> first | rfl | cases x)
  have stay : halt.Exec stop stop [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have skip := Draw.Block.choose_no (P := appended) (cond := retained) (m := stop) rfl stay
  exact ⟨used, _, suffix, by simpa only [ChronologicalPrivateSlotCm.block, List.append_nil] using live.seq skip⟩

/-- The numeric schedule runs before the actual class draw; an accepted
class with an exhausted smoothness screen preserves the private ledger. -/
theorem skip (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (endpoint : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    (report : scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
      (initial r.endpoint.a positive) middle = some (none, tail))
    (rs : List TenScreenPrivateParityCm.Row) :
    ∃ used work, coins = used ++ tail ∧ ScheduledChronologicalPrivateCm.block.Exec
      (ScheduledChronologicalPrivateCm.initialBank ctx I caps h b counts rs)
      (skippedScheduled N rs) used (TenScreenNumericCm.price N+1+work) := by
  let windows := TenScreenNumericCm.window N
  let live := TenScreenLiveSlotCm.boot ctx I caps h b counts windows
  let ledger := (ChronologicalPrivateSlotCm.privateStream rs).reverse
  let scheduled := ScheduledChronologicalPrivateCm.bank (TenScreenScheduledSlotCm.bank live scratch) ledger
  have ready := scheduler.subrun (install N live rfl)
    (m := ScheduledChronologicalPrivateCm.initialBank ctx I caps h b counts rs) (s := scheduled)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) x <;> first | rfl | cases x)
  obtain ⟨used,work,suffix,actual⟩ := skip_mounted rh grh odd installed ctx key I J caps h b counts eligible
    r endpoint positive fits windows margin sample report rs
  have passed := collector.drawRun actual (m := scheduled) (s := skippedScheduled N rs)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by rintro ((_ | _) | _) x <;> first | rfl | cases x)
  exact ⟨used,work,suffix,by simpa only [ScheduledChronologicalPrivateCm.block,List.nil_append] using ready.draw.seq passed⟩

end Single

end ScheduledPrivateReceiptCm

#print axioms ScheduledPrivateReceiptCm.Single.skip_mounted
#print axioms ScheduledPrivateReceiptCm.Single.skip
