/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AddressPoolCm

public section

/-! Reload the original address reader before each auxiliary field.
Each round draws one address and one coefficient packet from the unread
stream, then appends the actual row archive for that slot. -/
noncomputable section
namespace FreshAuxPoolCm

open BitTape BitTape.Packing
open BitTape.Packing.Wire

set_option maxHeartbeats 3300000
set_option maxRecDepth 26000

abbrev Slot := LiveSharedPoolCm.Tape
abbrev Tape := Slot ⊕ (Bool ⊕ Bool)

@[expose] def header : Tape := .inr (.inl false)
@[expose] def seed : Tape := .inr (.inl true)
@[expose] def counter : Tape := .inr (.inr false)
@[expose] def ledger : Tape := .inr (.inr true)
@[expose] def archive : Slot := .inr (some true)

@[expose] def bank (m : Store Slot Cell) (h config : List Cell) (n : ℕ) (rows : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr (.inl false) => h
  | .inr (.inl true) => config
  | .inr (.inr false) => Arena.tally n
  | .inr (.inr true) => rows

@[expose] def idle (h config : List Cell) (n : ℕ) (rows : List Cell) := bank (fun _ => []) h config n rows

@[expose] def active (h config : List Cell) : Store Slot Cell
  | .inl i => Pair.setup h [] [] [.bit true] i
  | .inr none => Arena.tally 1
  | .inr (some false) => config
  | .inr (some true) => []

private def slotLink : Link Slot Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def archiveLink : Link Once.Port Tape where
  toSlot | .x => some (.inl archive) | .out => some ledger
  fromSlot | .inl (.inr (some true)) => some .x | .inr (.inr true) => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | (_ | i)) | (_ | j)) a h
    · cases h
    · cases h
    · cases i <;> cases h; rfl
    · cases h
    · cases j <;> cases h; rfl

private def moveHeader := Block.copy header (.inl (.inl .x)) (by nofun)
private def moveSeed := Block.copy seed (.inl (.inr (some false))) (by nofun)

private def arm (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl (.inl .second) => .push (.bit true)
  | .inl (.inr none) => .push .mark
  | _ => .stay

private def advance (_ : View Tape Cell) : Tape → Cmd Cell
  | .inr (.inr false) => .pop
  | _ => .stay

private def keep : Tape → Bool
  | .inl _ => false
  | .inr _ => true

def load := (moveHeader.seq moveSeed).seq (Order.Control.one arm)
def save := ((archiveLink.subcall Cat.block).seq (Sweep.program keep)).seq (Order.Control.one advance)
def round := (load.draw.seq (slotLink.drawSub AddressPoolCm.block)).seq save.draw
def block := round.again counter

@[expose] def loadFee (h config : List Cell) := 3*h.length + 4 + 1 + (3*config.length + 4) + 1 + 1
@[expose] def saveFee (entry : List Cell) (room : ℕ) := 2*entry.length + 2 + 1 + (room + 1) + 1 + 1

theorem loaded (h config : List Cell) (n : ℕ) (rows : List Cell) :
    load.Exec (idle h config n rows) (bank (active h config) h config n rows) (loadFee h config) := by
  let first := bank (fun i => if i = .inl .x then h else []) h config n rows
  let second := bank (fun i => if i = .inl .x then h else if i = .inr (some false) then config else [])
    h config n rows
  have hDone : moveHeader.Exec (idle h config n rows) first (3*h.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro ((p | _) | (b | b)) no
      · cases p <;> first | rfl | exact (no rfl).elim
      · rfl
      · cases b <;> rfl
      · cases b <;> rfl)
  have sDone : moveSeed.Exec first second (3*config.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro ((_ | (_ | side)) | (b | b)) no
      · rfl
      · rfl
      · cases side <;> first | rfl | exact (no rfl).elim
      · cases b <;> rfl
      · cases b <;> rfl)
  have marks : (Order.Control.one arm).Exec second (bank (active h config) h config n rows) 1 := by
    apply Order.Control.exec
    rintro ((p | (_ | side)) | (b | b))
    · cases p <;> rfl
    · rfl
    · cases side <;> rfl
    · cases b <;> rfl
    · cases b <;> rfl
  exact (hDone.seq sDone).seq marks

@[expose] def emptied (m : Store Slot Cell) : Store Slot Cell
  | .inr (some true) => []
  | i => m i

theorem saved (h config : List Cell) (n room : ℕ) (rows : List Cell)
    (m : Store Slot Cell) (space : ∀ i, (m i).length ≤ room) :
    save.Exec (bank m h config (n+1) rows)
      (idle h config n (m archive ++ rows)) (saveFee (m archive) room) := by
  let after := bank (emptied m) h config (n+1) (m archive ++ rows)
  let cleared := idle h config (n+1) (m archive ++ rows)
  have append := archiveLink.subrun (Cat.exec (m archive) rows)
    (m := bank m h config (n+1) rows) (s := after)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by
      rintro ((_ | (_ | a)) | (b | c)) no
      · rfl
      · rfl
      · cases a <;> first | rfl | cases no
      · cases b <;> rfl
      · cases c <;> first | rfl | cases no)
  have wipe := Sweep.exec keep after room (by
    rintro (i | _) h
    · rcases i with (_ | (_ | a))
      · exact space _
      · exact space _
      · cases a
        · exact space _
        · exact Nat.zero_le _
    · cases h)
  have retain : Sweep.retain keep after = cleared := by
    funext i
    rcases i with (_ | (b | b))
    · rfl
    · cases b <;> rfl
    · cases b <;> rfl
  rw [retain] at wipe
  have popped : (Order.Control.one advance).Exec cleared (idle h config n (m archive ++ rows)) 1 := by
    apply Order.Control.exec
    rintro (_ | (b | b))
    · rfl
    · cases b <;> rfl
    · cases b <;> rfl
  exact (append.seq wipe).seq popped

theorem once (h config : List Cell) (n room : ℕ) (rows : List Cell)
    {m : Store Slot Cell} {coins : List Bool} {price : ℕ}
    (reached : AddressPoolCm.block.Exec (active h config) m coins price)
    (space : ∀ i, (m i).length ≤ room) :
    round.Exec (idle h config (n+1) rows) (idle h config n (m archive ++ rows)) coins
      (loadFee h config + 1 + price + 1 + saveFee (m archive) room) := by
  have address := slotLink.drawRun reached
    (m := bank (active h config) h config (n+1) rows) (s := bank m h config (n+1) rows)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (b | b)) h
      · cases h
      · cases b <;> rfl
      · cases b <;> rfl)
  simpa only [round, List.nil_append, List.append_nil] using
    (((loaded h config (n+1) rows).draw.seq address).seq (saved h config n room rows m space).draw)

inductive Trace (h config : List Cell) :
    ℕ → List Cell → List Cell → Stream → List Bool → ℕ → Prop
  | stop (rows : List Cell) (w : Stream) : Trace h config 0 rows rows w [] 0
  | step {n room : ℕ} {rows final : List Cell} {m : Store Slot Cell} {w : Stream}
      {first rest : List Bool} {price tail : ℕ}
      (reached : AddressPoolCm.block.Exec (active h config) m first price)
      (space : ∀ i, (m i).length ≤ room)
      (covers : Draw.Covers w 0 first)
      (remaining : Trace h config n (m archive ++ rows) final (Fair.drop first.length w) rest tail) :
      Trace h config (n+1) rows final w (first ++ rest)
        ((loadFee h config + 1 + price + 1 + saveFee (m archive) room + 2) + tail)

theorem traveled {h config : List Cell} {n : ℕ} {rows final : List Cell} {w : Stream}
    {used : List Bool} {work : ℕ} (steps : Trace h config n rows final w used work) :
    round.Travel counter (idle h config n rows) (idle h config 0 final) used work ∧
      Draw.Covers w 0 used := by
  induction steps with
  | stop => exact ⟨Draw.Runs.refl _ _, by simp [Draw.Covers]⟩
  | @step n room rows final m w first rest price tail reached space covers remaining ih =>
    have live : idle h config (n+1) rows counter ≠ [] := by
      simp [idle, bank, counter, Arena.tally]
    have hop := (once h config n room rows reached space).travel (i := counter) live
    have fresh : Draw.Covers w (0+first.length) rest := by
      simpa only [Nat.add_zero, Nat.zero_add] using ((Fair.covers_drop _ _ _ _).mp ih.2)
    exact ⟨hop.trans ih.1, Draw.covers_append.mpr ⟨covers, fresh⟩⟩

theorem run {h config : List Cell} {n : ℕ} {rows final : List Cell} {w : Stream}
    {used : List Bool} {work : ℕ} (steps : Trace h config n rows final w used work) :
    block.Exec (idle h config n rows) (idle h config 0 final) used (work+1) ∧ Draw.Covers w 0 used := by
  obtain ⟨walk, covers⟩ := traveled steps
  exact ⟨walk.exit rfl, covers⟩

/-- The fresh round enables the same physical address reader used in
the single-slot setup proof. -/
theorem active_address (N M n : ℕ) (u : BitXCode.T) :
    active (TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N M) []))
      (TreeIO.tape (AddressPoolCm.seed N n u)) =
      AddressPoolCm.bank (ScanReader.waiting (FreshAddressTapeCm.header N M) [])
        (AddressPoolCm.seed N n u) 1 [] := by
  funext i
  rcases i with (p | (_ | side))
  · cases p <;> rfl
  · rfl
  · cases side <;> rfl

end FreshAuxPoolCm

#print axioms FreshAuxPoolCm.once
#print axioms FreshAuxPoolCm.run
