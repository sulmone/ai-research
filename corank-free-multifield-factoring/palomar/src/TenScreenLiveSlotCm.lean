/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenPrivateSlotCm
public import BitTapePrivateCaptureSlotRun
public import BitTapePackWire
public import BitTapeChoice
import all BitTapePrivateCaptureSlotRun
import all BitTapePackWire
import all BitTapeChoice

public section

/-! A reached Brown class draw hands its accepted row directly to the
ten-screen controller. The resident window list is copied and paired
on tape, and the composite reports continue on the actual fair suffix. -/
noncomputable section
namespace TenScreenLiveSlotCm

open BitTape
open BitXCode (T num)
open BitYCost (Within)
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open ConfigurablePrivateScreensCm (Window windowsTree scan)
open BitTape.Private.Capture.Slot (accept model classify)

set_option autoImplicit false
set_option maxRecDepth 24000

abbrev Tape := Pair.Port ⊕ Bool

@[expose] def bank (pair : Store Pair.Port Cell) (schedule scratch : List Cell) : Store Tape Cell
  | .inl i => pair i
  | .inr false => schedule
  | .inr true => scratch

private def pairLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (i | b) j h
    · cases h; rfl
    · cases h

private def catLink : Link Packing.Once.Port Tape where
  toSlot | .x => some (.inl .x) | .out => some (.inr true)
  fromSlot | .inl .x => some .x | .inr true => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i | b) j h
    · cases i <;> cases h
      rfl
    · cases b <;> cases h
      rfl

private def prefixPair (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl .x => .push (.bit false)
  | _ => .stay

private def attach : Block Tape :=
  (((Block.copy (.inr false) (.inr true) (by decide)).seq (catLink.subcall Packing.Wire.Cat.block)).seq
    (Block.move (.inr true) (.inl .x) (by decide))).seq (Order.Control.one prefixPair)

private def attachPrice (row schedule : T) : ℕ :=
  3 * TreeIO.width schedule + 4 + 1 + (2 * TreeIO.width row + 2) + 1 +
    (4 * (TreeIO.width row + TreeIO.width schedule) + 7) + 1 + 1

private theorem attach_run (row schedule : T) :
    attach.Exec (bank (TreeIO.state row true) (TreeIO.tape schedule) [])
      (bank (TreeIO.state (.pair row schedule) true) (TreeIO.tape schedule) [])
      (attachPrice row schedule) := by
  let w := TreeIO.tape schedule
  let x := TreeIO.tape row
  let copied := bank (TreeIO.state row true) w w
  let joined := bank (Pair.setup [] [] [] [.bit true]) w (x ++ w)
  let move := bank (Pair.setup (x ++ w) [] [] [.bit true]) w []
  have c : (Block.copy (.inr false) (.inr true) (by decide)).Exec
      (bank (TreeIO.state row true) w []) copied (3 * w.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (i | b) h
      · rfl
      · cases b <;> first | rfl | exact (h rfl).elim)
  have a := catLink.subrun (Packing.Wire.Cat.exec x w) (m := copied) (s := joined)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (i | b) h
      · cases i <;> first | rfl | cases h
      · cases b <;> first | rfl | cases h)
  have m : (Block.move (.inr true) (.inl .x) (by decide)).Exec joined move
      (4 * (x ++ w).length + 7) :=
    Block.move_exec _ _ _ rfl rfl rfl rfl (by
      rintro (i | b) src dst
      · cases i <;> first | rfl | exact (dst rfl).elim
      · cases b <;> first | rfl | exact (src rfl).elim)
  have head : TreeIO.tape (.pair row schedule) = .bit false :: x ++ w := by
    simp [x, w, TreeIO.tape, TreeIO.word, bits]
  have pair := Order.Control.exec prefixPair move
    (bank (TreeIO.state (.pair row schedule) true) w [])
    (by
      rintro (i | b)
      · cases i <;> first | rfl | exact head.symm
      · cases b <;> rfl)
  have step := ((c.seq a).seq m).seq pair
  simpa only [attach, attachPrice, List.length_append, x, w, TreeIO.tape_len] using step

private def flagBody : T :=
  .mk .arg (.branch T.arg.fst.snd.snd (.literal (.bit false)) (.literal (.bit true)))

private def flagCode : T := .pair flagBody .nil

private theorem flag_run (old payload : T) (tag : Bool) :
    BitYCost.Call flagCode
      (BitTape.Private.Capture.Slot.closed old (.tag (if tag then 3 else 2)) payload)
      (.pair (BitTape.Private.Capture.Slot.closed old (.tag (if tag then 3 else 2)) payload) (.bit tag)) 20 := by
  apply BitYCost.Call.body
  cases tag
  · exact (BitYCost.Within.arg.mk (Within.arg.left.right.right.no Within.literal)).mono (by decide)
  · exact (BitYCost.Within.arg.mk (Within.arg.left.right.right.yes Within.literal)).mono (by decide)

private def slotFlag (v : View Tape Cell) : Bool := (v (.inl .second)).isSome

private def screen : Draw.Block Tape :=
  attach.draw.seq (pairLink.drawSub TenScreenPrivateSlotCm.block)

private def retain : Draw.Block Tape := (Sweep.program (fun _ : Tape => true)).draw

def block : Draw.Block Tape :=
  ((pairLink.drawSub classify).seq (pairLink.subcall (TreeIO.body flagCode)).draw).seq
    (Draw.Block.choose slotFlag screen retain)

variable {N k : ℕ}

@[expose] def boot (ctx : T) (I : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts)
    (windows : Fin 10 → Window) : Store Tape Cell :=
  bank (TreeIO.state (model N ctx (.ofAccepted I) caps (h + 1) b counts) true)
    (TreeIO.tape (windowsTree (List.ofFn windows))) []

/-- After a genuine accepted class endpoint, the tape keeps the same
private row and hands the unread class-draw suffix to the ten screens. -/
theorem run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (row : PrivateChronological.Row N) (accepted : BitTape.Private.Endpoint.result I J = .accepted row)
    (positive : 0 < row.endpoint.a) (fits : row.endpoint.a ≤ N) (windows : Fin 10 → Window)
    {coins middle tail : List Bool} (margin : BitXUncut.margin N ≤ middle.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, middle))
    {result : Option (State row.endpoint.a)}
    (screens : scan rh grh N (List.ofFn windows) (initial row.endpoint.a positive) middle =
      some (result, tail)) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (boot ctx I caps h b counts windows)
        (bank (TreeIO.state (TenScreenPrivateSlotCm.output row result) false)
          (TreeIO.tape (windowsTree (List.ofFn windows))) []) used work := by
  let schedule := windowsTree (List.ofFn windows)
  let acceptedRow := accept (model N ctx (.ofAccepted I) caps (h + 1) b counts) row
  obtain ⟨first, used, sampled⟩ := BitTape.Private.Capture.Slot.class_exec rh grh odd installed ctx key
    I J caps h b counts eligible margin sample
  rw [accepted] at sampled
  obtain ⟨second, _, remaining, screened⟩ := TenScreenPrivateSlotCm.run rh grh ctx (.ofAccepted I)
    caps (h + 1) b counts row positive fits windows screens
  have picked := pairLink.drawRun sampled (m := boot ctx I caps h b counts windows)
    (s := bank (TreeIO.state acceptedRow true) (TreeIO.tape schedule) [])
    (by intro i; rfl) (by intro i; rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have scan := pairLink.drawRun screened
    (m := bank (TreeIO.state (.pair acceptedRow schedule) true) (TreeIO.tape schedule) [])
    (s := bank (TreeIO.state (TenScreenPrivateSlotCm.output row result) false) (TreeIO.tape schedule) [])
    (by intro i; rfl) (by intro i; rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have flag := pairLink.subrun (TreeIO.one (flag_run
    (model N ctx (.ofAccepted I) caps (h + 1) b counts) (BitYPrivate.rowTree row) true))
    (m := bank (TreeIO.state acceptedRow true) (TreeIO.tape schedule) [])
    (s := bank (TreeIO.state acceptedRow true) (TreeIO.tape schedule) [])
    (by intro i; rfl) (by intro i; rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have mounted := (attach_run acceptedRow schedule).draw.seq scan
  rw [List.nil_append] at mounted
  have choice := Draw.Block.choose_yes (D := retain) (cond := slotFlag) rfl mounted
  have assembled := (picked.seq flag.draw).seq choice
  rw [List.append_nil] at assembled
  exact ⟨first ++ second, _, by rw [used, remaining, List.append_assoc], assembled⟩

/-- A class-draw divisor reply remains on the result tape and consumes
no screen randomness. -/
theorem early_factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx = num k)
    (I J : Reduced N) (caps : Caps) (h b : ℕ) (counts : Counts) (eligible : counts.rows < caps.rows)
    (d : ℕ) (factor : BitTape.Private.Endpoint.result I J = .factor d)
    (windows : Fin 10 → Window) {coins tail : List Bool} (margin : BitXUncut.margin N ≤ tail.length)
    (sample : BitTape.Private.DrawCode.cursor rh grh k N coins = (some J, tail)) :
    let old := model N ctx (.ofAccepted I) caps (h + 1) b counts
    let found := BitTape.Private.Capture.Slot.discovered old d
    ∃ used work, coins = used ++ tail ∧ block.Exec (boot ctx I caps h b counts windows)
      (bank (TreeIO.state found false) (TreeIO.tape (windowsTree (List.ofFn windows))) []) used work := by
  intro old found
  let schedule := windowsTree (List.ofFn windows)
  let final := bank (TreeIO.state found false) (TreeIO.tape schedule) []
  obtain ⟨used, split, sampled⟩ := BitTape.Private.Capture.Slot.class_exec rh grh odd installed ctx key
    I J caps h b counts eligible margin sample
  rw [factor] at sampled
  have picked := pairLink.drawRun sampled (m := boot ctx I caps h b counts windows)
    (s := bank (TreeIO.state found true) (TreeIO.tape schedule) [])
    (by intro i; rfl) (by intro i; rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have flag := pairLink.subrun (TreeIO.one (flag_run old (num d) false))
    (m := bank (TreeIO.state found true) (TreeIO.tape schedule) []) (s := final)
    (by intro i; rfl) (by intro i; rfl) (by rintro (i | j) z; cases z; cases j <;> rfl)
  have skip := (Sweep.exec (fun _ : Tape => true) final 0 (by simp)).draw
  have choice := Draw.Block.choose_no (P := screen) (cond := slotFlag) rfl skip
  have assembled := (picked.seq flag.draw).seq choice
  rw [List.append_nil, List.append_nil] at assembled
  exact ⟨used, _, split, assembled⟩

end TenScreenLiveSlotCm

#print axioms TenScreenLiveSlotCm.run
#print axioms TenScreenLiveSlotCm.early_factor
