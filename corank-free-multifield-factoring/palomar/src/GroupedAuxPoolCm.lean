/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAuxPoolCm
public import ExpandedRadixRecoveryCm
public import Batteries.Tactic.OpenPrivate
import all FreshAuxPoolCm

public section

/-! Reload one fresh address per group. Within a group the original
address pool uses that address for all its coefficient draws. -/
noncomputable section
namespace GroupedAuxPoolCm

open BitTape
open FreshAuxPoolCm (Slot active archive bank idle counter)
open ExpandedRadixRecoveryCm (injection)
open private moveHeader moveSeed slotLink from FreshAuxPoolCm

set_option maxRecDepth 27500
set_option maxHeartbeats 4600000

abbrev Tape := FreshAuxPoolCm.Tape ⊕ Unit

@[expose] def groupSize : Tape := .inr ()
@[expose] def groupsLeft : Tape := .inl counter
private def slotsLeft : Tape := .inl (.inl (.inr none))

@[expose] def store (m : Store FreshAuxPoolCm.Tape Cell) (size : ℕ) : Store Tape Cell :=
  Sum.elim m (fun _=>Arena.tally size)

private def pool := injection (J:=Tape) Sum.inl (fun _ _ h => Sum.inl.inj h)

private def copyCount := Block.copy groupSize slotsLeft (by nofun)
private def armRule (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl (.inl (.inl .second)) => .push (.bit true)
  | _ => .stay

def load := (((pool.subcall moveHeader).seq (pool.subcall moveSeed)).seq copyCount).seq
  (Order.Control.one armRule)

def round := (load.draw.seq (pool.drawSub (slotLink.drawSub AddressPoolCm.block))).seq
  (pool.subcall FreshAuxPoolCm.save).draw

def block := round.again groupsLeft

@[expose] def activated (h config : List Cell) (size : ℕ) : Store Slot Cell
  | .inr none => Arena.tally size
  | i => active h config i

@[expose] def loadFee (h config : List Cell) (size : ℕ) :=
  FreshAuxPoolCm.loadFee h config+3*size+5

theorem loaded (h config : List Cell) (groups size : ℕ) (rows : List Cell) :
    load.Exec (store (idle h config groups rows) size)
      (store (bank (activated h config size) h config groups rows) size) (loadFee h config size) := by
  let a := bank (fun i=>if i = .inl .x then h else []) h config groups rows
  let b := bank (fun i=>if i = .inl .x then h else if i = .inr (some false) then config else [])
    h config groups rows
  let c := bank (fun i=>if i = .inr none then Arena.tally size
    else if i = .inl .x then h else if i = .inr (some false) then config else [])
    h config groups rows
  have original : moveHeader.Exec (idle h config groups rows) a (3*h.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro ((p | _) | (q | r)) no
      · cases p <;> first | rfl | exact (no rfl).elim
      · rfl
      · cases q <;> rfl
      · cases r <;> rfl)
  have seeded : moveSeed.Exec a b (3*config.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro ((_ | (_ | p)) | (q | r)) no
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (no rfl).elim
      · cases q <;> rfl
      · cases r <;> rfl)
  have first := pool.subrun original (m:=store (idle h config groups rows) size) (s:=store a size)
    (fun _=>rfl) (fun _=>rfl) (by rintro (i|_) h; cases (h.symm.trans (pool.forward i (.inl i) rfl)); rfl)
  have second := pool.subrun seeded (m:=store a size) (s:=store b size)
    (fun _=>rfl) (fun _=>rfl) (by rintro (i|_) h; cases (h.symm.trans (pool.forward i (.inl i) rfl)); rfl)
  have count := Block.copy_exec groupSize slotsLeft (by nofun) (m:=store b size) (s:=store c size)
    rfl rfl rfl (by
      rintro (((_ | (_ | side)) | (a | b)) | _) no
      · rfl
      · exact (no rfl).elim
      · cases side <;> rfl
      · cases a <;> rfl
      · cases b <;> rfl
      · rfl)
  have enabled : (Order.Control.one armRule).Exec (store c size)
      (store (bank (activated h config size) h config groups rows) size) 1 := by
    apply Order.Control.exec
    rintro (((p | (_ | side)) | (a | b)) | _)
    · cases p <;> rfl
    · rfl
    · cases side <;> rfl
    · cases a <;> rfl
    · cases b <;> rfl
    · rfl
  exact (((first.seq second).seq count).seq enabled).mono (by
    simp [loadFee, FreshAuxPoolCm.loadFee,store,groupSize,Arena.tally]
    omega)

theorem addressed (N M n size : ℕ) (u : BitXCode.T) :
    activated (TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N M) []))
      (TreeIO.tape (AddressPoolCm.seed N n u)) size =
      AddressPoolCm.bank (ScanReader.waiting (FreshAddressTapeCm.header N M) [])
        (AddressPoolCm.seed N n u) size [] := by
  funext i
  rcases i with (p|(_|b))
  · cases p <;> rfl
  · rfl
  · cases b <;> rfl

theorem once (h config : List Cell) (groups size room : ℕ) (rows : List Cell)
    {out : Store Slot Cell} {coins : List Bool} {price : ℕ}
    (drew : AddressPoolCm.block.Exec (activated h config size) out coins price)
    (fits : ∀ i, (out i).length≤room) :
    round.Exec (store (idle h config (groups+1) rows) size)
      (store (idle h config groups (out archive++rows)) size) coins
      (loadFee h config size+1+price+1+FreshAuxPoolCm.saveFee (out archive) room) := by
  let mid := bank out h config (groups+1) rows
  have mounted := slotLink.drawRun drew
    (m:=bank (activated h config size) h config (groups+1) rows) (s:=mid)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(b|b)) no
      · cases no
      · cases b <;> rfl
      · cases b <;> rfl)
  have live := pool.drawRun mounted
    (m:=store (bank (activated h config size) h config (groups+1) rows) size) (s:=store mid size)
    (fun _=>rfl) (fun _=>rfl) (by rintro (i|_) h; cases (h.symm.trans (pool.forward i (.inl i) rfl)); rfl)
  have saved := pool.subrun (FreshAuxPoolCm.saved h config groups room rows out fits)
    (m:=store mid size) (s:=store (idle h config groups (out archive++rows)) size)
    (fun _=>rfl) (fun _=>rfl) (by rintro (i|_) h; cases (h.symm.trans (pool.forward i (.inl i) rfl)); rfl)
  simpa only [round,List.nil_append,List.append_nil] using
    ((loaded h config (groups+1) size rows).draw.seq live).seq saved.draw

inductive Trace (h config : List Cell) (size : ℕ) :
    ℕ → List Cell → List Cell → Stream → List Bool → ℕ → Prop
  | stop (rows : List Cell) (w : Stream) : Trace h config size 0 rows rows w [] 0
  | step {groups room : ℕ} {rows final : List Cell} {out : Store Slot Cell} {w : Stream}
      {first rest : List Bool} {price later : ℕ}
      (drew : AddressPoolCm.block.Exec (activated h config size) out first price)
      (fits : ∀ i, (out i).length≤room) (fair : Draw.Covers w 0 first)
      (next : Trace h config size groups (out archive++rows) final (Fair.drop first.length w) rest later) :
      Trace h config size (groups+1) rows final w (first++rest)
        (loadFee h config size+1+price+1+FreshAuxPoolCm.saveFee (out archive) room+2+later)

theorem reached {h config : List Cell} {size groups : ℕ} {rows final : List Cell} {w : Stream}
    {coins : List Bool} {work : ℕ} (trace : Trace h config size groups rows final w coins work) :
    block.Exec (store (idle h config groups rows) size) (store (idle h config 0 final) size) coins (work+1) ∧
      Draw.Covers w 0 coins := by
  have walked : round.Travel groupsLeft (store (idle h config groups rows) size) (store (idle h config 0 final) size)
      coins work ∧ Draw.Covers w 0 coins := by
    induction trace with
    | stop => exact ⟨Draw.Runs.refl _ _,by simp [Draw.Covers]⟩
    | @step groups room rows final out w first rest price later drew fits fair next ih =>
      have nonempty : store (idle h config (groups+1) rows) size groupsLeft ≠ [] := by
        simp [store,idle,bank,groupsLeft,counter,Arena.tally]
      have hop := (once h config groups size room rows drew fits).travel (i:=groupsLeft) nonempty
      have suffix : Draw.Covers w (0+first.length) rest := by
        simpa only [Nat.zero_add,Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp ih.2
      exact ⟨hop.trans ih.1,Draw.covers_append.mpr ⟨fair,suffix⟩⟩
  exact ⟨walked.1.exit rfl,walked.2⟩

end GroupedAuxPoolCm

#print axioms GroupedAuxPoolCm.reached
