/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EnumeratedScheduleCm
public import Batteries.Tactic.OpenPrivate
public import FreshSetupBootCm
import all FreshSetupBootCm

public section

/-! Compute the new address geometry from the decoded index and save
the same numerical plan for the remaining stages. -/
noncomputable section
namespace EnumeratedFreshNumericCm

open BitTape BitTape.Compact BitXCode BitYCost
open FreshSetupBootCm (Knobs configured)
open private numericLink from FreshSetupBootCm

abbrev Tape := Compact.Stack ⊕ Unit

@[expose] def bank (m : Store Compact.Stack Cell) (plan : List Cell) : Store Tape Cell :=
  Sum.elim m (fun _ => plan)

private def compact : Link Compact.Stack Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

@[expose] def plan (K : Knobs) (rest : T) := T.pair K.tail rest

private def projectCode : T := .pair (.mk (.mk T.arg.fst T.arg.snd.fst) (.literal (.bit true))) .nil

private def project := numericLink.subcall (TreeIO.body projectCode)

private def numeric := numericLink.subcall Stage3NumericMountCm.block

private def copied := Block.copy (Sum.inl Compact.Stack.d : Tape) (.inr ()) (by decide)

def block := (((compact.subcall EnumeratedScheduleCm.block).seq copied).seq (compact.subcall project)).seq
  (compact.subcall numeric)

private theorem project_exec (N j f : ℕ) (K : Knobs) (rest : T) :
    project.Exec (configured N j f (EnumeratedScheduleCm.packet N (plan K rest)))
      (configured N j f (K.input N))
      (TreeIO.bill projectCode (EnumeratedScheduleCm.packet N (plan K rest)) (K.input N) true 15) := by
  have call : Call projectCode (EnumeratedScheduleCm.packet N (plan K rest))
      (.pair (K.input N) (.bit true)) 15 := by
    apply Call.body
    exact ((Within.arg.left.mk Within.arg.right.left).mk Within.literal).mono (by decide)
  apply numericLink.subrun (TreeIO.one call)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> first | rfl | cases h

set_option maxRecDepth 28000 in
set_option maxHeartbeats 2400000 in
private theorem resume (N : ℕ) (pos : 0 < N) (K : Knobs) (rest : T) (j cutoff started : ℕ)
    (decoded : EnumeratedScheduleCm.block.Exec (source N j cutoff)
      (configured N j cutoff (EnumeratedScheduleCm.packet N (plan K rest))) started) :
    let p := plan K rest
    let saved := TreeIO.tape (EnumeratedScheduleCm.packet N p)
    ∃ work, block.Exec (bank (source N j cutoff) [])
      (bank (configured N j cutoff (Stage3NumericMountCm.plan (K.query N pos))) saved) work := by
  intro p saved
  let reported := configured N j cutoff (EnumeratedScheduleCm.packet N p)
  let selected := configured N j cutoff (K.input N)
  let made := configured N j cutoff (Stage3NumericMountCm.plan (K.query N pos))
  have start := compact.subrun decoded (m := bank (source N j cutoff) []) (s := bank reported [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have keep : copied.Exec (bank reported []) (bank reported saved) (3 * saved.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by rintro (_ | u) h; rfl; cases u; exact (h rfl).elim)
  have dispatch := compact.subrun (project_exec N j cutoff K rest)
    (m := bank reported saved) (s := bank selected saved)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have calibrated := numericLink.subrun (Stage3NumericMountCm.exec (K.query N pos))
    (m := selected) (s := made)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have installed := compact.subrun calibrated (m := bank selected saved) (s := bank made saved)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ⟨_, ((start.seq keep).seq dispatch).seq installed⟩

theorem exec (N : ℕ) (pos : 0 < N) (K : Knobs) (rest : T) (padding limit cutoff : ℕ) :
    let p := plan K rest
    let j := BitYBatch.pack (EnumeratedScheduleCm.index p padding) limit
    let saved := TreeIO.tape (EnumeratedScheduleCm.packet N p)
    ∃ work, block.Exec (bank (source N j cutoff) [])
      (bank (configured N j cutoff (Stage3NumericMountCm.plan (K.query N pos))) saved) work := by
  obtain ⟨_, decoded⟩ := EnumeratedScheduleCm.exec N (plan K rest) padding limit cutoff
  exact resume N pos K rest _ cutoff _ decoded

end EnumeratedFreshNumericCm

#print axioms EnumeratedFreshNumericCm.exec
