/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ChronologicalRecoveryCm

public section

/-! Reverse the reached public ledger onto the actual Survey input.
The chronological private prefix joins it in the next stage. -/
noncomputable section
namespace PublicLedgerRecoveryCm

open BitTape BitTape.Packing
open scoped Classical

abbrev Local := ChronologicalRecoveryCm.Tape
abbrev Tape := Local ⊕ Unit

@[expose] def forwardAt : ChronologicalSparseCm.Base := .inl (.inl (.inl (some .forward)))
@[expose] def publicPort : Local := .inl (.inr (.inl (.inl (.inl forwardAt))))

@[expose] def bank (m : Store Local Cell) (records : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr _ => records

@[expose] def orient (m : Store Local Cell) (data : List Cell) : Store Local Cell :=
  fun i => if i = publicPort then data ++ m i else m i

@[expose] def transfer : Link Bool Tape where
  toSlot | false => some (.inr ()) | true => some (.inl publicPort)
  fromSlot | .inr () => some false | .inl i => if i = publicPort then some true else none
  forward := by intro i j h; cases i <;> cases h <;> simp
  backward := by
    rintro (i | u) j h
    · by_cases eq : i = publicPort
      · subst i
        simp at h
        subst j
        rfl
      · simp [eq] at h
    · cases u
      cases h
      rfl

private def recover : Link Local Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

def block := (transfer.subcall PrivateRowChronologyCm.flush).draw.seq
  (recover.drawSub ChronologicalRecoveryCm.block)

theorem prepare (m : Store Local Cell) (records : List Cell) :
    (transfer.subcall PrivateRowChronologyCm.flush).Exec (bank m records.reverse)
      (bank (orient m records) []) (records.length + 1) := by
  apply transfer.subrun (PrivateRowChronologyCm.flush_exec records (m publicPort))
  · intro i
    cases i <;> rfl
  · intro i
    cases i
    · rfl
    · simp [Link.get, transfer, bank, orient]
      rfl
  · rintro (i | u) h
    · by_cases eq : i = publicPort
      · subst i
        simp [transfer] at h
      · simp [bank, orient, eq]
    · cases u
      cases h

theorem run {m out : Store Local Cell} (records : List Cell)
    {coins : List Bool} {work : ℕ}
    (factored : ChronologicalRecoveryCm.block.Exec (orient m records) out coins work) :
    block.Exec (bank m records.reverse) (bank out []) coins (records.length + 1 + 1 + work) := by
  have later := recover.drawRun factored (m := bank (orient m records) []) (s := bank out [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  simpa only [block, List.nil_append] using (prepare m records).draw.seq later

end PublicLedgerRecoveryCm

#print axioms PublicLedgerRecoveryCm.run
