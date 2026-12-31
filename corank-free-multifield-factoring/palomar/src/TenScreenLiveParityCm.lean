/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenLiveSlotCm
public import TenScreenPrivateParityCm
public import Batteries.Tactic.OpenPrivate
import all TenScreenLiveSlotCm

public section

/-! Keep the original chronological row and emit the marked sparse row
on the successful report branch of the actual private class draw. -/
noncomputable section
namespace TenScreenLiveParityCm

open BitTape BitXCode
open TenScreenLiveSlotCm (Tape bank boot)
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (Window windowsTree scan)
open BitTape.Private.Capture.Slot (accept model classify)
open private pairLink flagCode flag_run attach attach_run retain slotFlag from TenScreenLiveSlotCm

set_option maxHeartbeats 3300000
set_option maxRecDepth 24000

private def active (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl .second => .push (.bit true)
  | _ => .stay

private def present (v : View Tape Cell) : Bool := decide (v (.inl .x) = some (.bit false))

private def parity := (Order.Control.one active).seq (pairLink.subcall TenScreenPrivateParityCm.block)

private def fromScreen := Draw.Block.choose present parity.draw retain

private def screened : Draw.Block Tape :=
  (attach.draw.seq (pairLink.drawSub TenScreenPrivateSlotCm.block)).seq fromScreen

def block : Draw.Block Tape :=
  ((pairLink.drawSub classify).seq (pairLink.subcall (TreeIO.body flagCode)).draw).seq
    (Draw.Block.choose slotFlag screened retain)

variable {N k : ℕ}

@[expose] def row (r : PrivateChronological.Row N) (s : State r.endpoint.a) : TenScreenPrivateParityCm.Row :=
  ⟨BitYPrivate.rowTree r, s.factors⟩

private theorem parity_run (r : PrivateChronological.Row N) (s : State r.endpoint.a)
    (schedule : T) (d : ℕ)
    (fits : ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ d) :
    ∃ work, fromScreen.Exec
      (bank (TreeIO.state (TenScreenPrivateSlotCm.output r (some s)) false) (TreeIO.tape schedule) [])
      (bank (TreeIO.state (TenScreenPrivateParityCm.result (row r s)) true) (TreeIO.tape schedule) []) [] work := by
  let p := row r s
  let start := bank (TreeIO.state (TenScreenPrivateParityCm.input p) false) (TreeIO.tape schedule) []
  let ready := bank (TreeIO.state (TenScreenPrivateParityCm.input p) true) (TreeIO.tape schedule) []
  let done := bank (TreeIO.state (TenScreenPrivateParityCm.result p) true) (TreeIO.tape schedule) []
  have toggle := Order.Control.exec active start ready (by
    rintro (i | b)
    · cases i <;> rfl
    · cases b <;> rfl)
  have emitted := pairLink.subrun (TenScreenPrivateParityCm.run p d fits) (m := ready) (s := done)
    (fun _ => rfl) (fun _ => rfl) (by rintro (i | b) z; cases z; cases b <;> rfl)
  have seen : present (peek start) = true := rfl
  exact ⟨_, Draw.Block.choose_yes (D := retain) (cond := present) seen (toggle.seq emitted).draw⟩

private theorem screen_empty (r : PrivateChronological.Row N) (schedule : T) :
    fromScreen.Exec
      (bank (TreeIO.state (TenScreenPrivateSlotCm.output r none) false) (TreeIO.tape schedule) [])
      (bank (TreeIO.state (TenScreenPrivateSlotCm.output r none) false) (TreeIO.tape schedule) []) [] (0 + 1 + 2) := by
  let stop := bank (TreeIO.state (TenScreenPrivateSlotCm.output r none) false) (TreeIO.tape schedule) []
  have empty : present (peek stop) = false := rfl
  exact Draw.Block.choose_no (P := parity.draw) (cond := present) empty
    ((Sweep.exec (fun _ : Tape => true) stop 0 (by simp)).draw)

theorem accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (r : PrivateChronological.Row N) (result : BitTape.Private.Endpoint.result I J = .accepted r)
    (positive : 0 < r.endpoint.a) (fits : r.endpoint.a ≤ N) (windows : Fin 10 → Window)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    {response : Option (State r.endpoint.a)}
    (report : scan rh grh N (List.ofFn windows) (initial r.endpoint.a positive) middle = some (response, tail))
    (d : ℕ) (columnFit : ∀ s, response = some s →
      ∀ e ∈ TenScreenPrivateParityCm.entries s.factors, e.1.code.size ≤ d) :
    let data := response.elim T.nil (fun s => TenScreenPrivateParityCm.result (row r s))
    ∃ used work, coins = used ++ tail ∧
      block.Exec (boot ctx I caps h b counts windows)
        (bank (TreeIO.state data response.isSome) (TreeIO.tape (windowsTree (List.ofFn windows))) []) used work := by
  intro data
  let schedule := windowsTree (List.ofFn windows)
  let old := model N ctx (.ofAccepted I) caps (h + 1) b counts
  let success := accept old r
  obtain ⟨first, used, sampled⟩ := BitTape.Private.Capture.Slot.class_exec rh grh odd installed ctx key
    I J caps h b counts eligible margin sample
  rw [result] at sampled
  obtain ⟨second, _, remaining, scanned⟩ := TenScreenPrivateSlotCm.run rh grh ctx (.ofAccepted I)
    caps (h + 1) b counts r positive fits windows report
  have picked := pairLink.drawRun sampled (m := boot ctx I caps h b counts windows)
    (s := bank (TreeIO.state success true) (TreeIO.tape schedule) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have screening := pairLink.drawRun scanned
    (m := bank (TreeIO.state (.pair success schedule) true) (TreeIO.tape schedule) [])
    (s := bank (TreeIO.state (TenScreenPrivateSlotCm.output r response) false) (TreeIO.tape schedule) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have flag := pairLink.subrun (TreeIO.one (flag_run old (BitYPrivate.rowTree r) true))
    (m := bank (TreeIO.state success true) (TreeIO.tape schedule) [])
    (s := bank (TreeIO.state success true) (TreeIO.tape schedule) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have writer : ∃ work, fromScreen.Exec
      (bank (TreeIO.state (TenScreenPrivateSlotCm.output r response) false) (TreeIO.tape schedule) [])
      (bank (TreeIO.state data response.isSome) (TreeIO.tape schedule) []) [] work := by
    cases response with
    | none => exact ⟨_, screen_empty r schedule⟩
    | some s => exact parity_run r s schedule d (columnFit s rfl)
  obtain ⟨_, wrote⟩ := writer
  have mounted := ((attach_run success schedule).draw.seq screening).seq wrote
  rw [List.nil_append, List.append_nil] at mounted
  have choose := Draw.Block.choose_yes (D := retain) (cond := slotFlag) rfl mounted
  have all := (picked.seq flag.draw).seq choose
  rw [List.append_nil] at all
  exact ⟨first ++ second, _, by rw [used, remaining, List.append_assoc], all⟩

end TenScreenLiveParityCm

#print axioms TenScreenLiveParityCm.accepted
