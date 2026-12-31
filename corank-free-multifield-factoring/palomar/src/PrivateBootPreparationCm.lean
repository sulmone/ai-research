/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateBootArrayCm
public import TreeNumericPortCm

public section

/-! Generate the chronological proposal frames at the exact numerical
horizon computed from the scheduled rational rates. -/
noncomputable section
namespace PrivateBootPreparationCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query)
open PrivateBootArrayCm (Port)

abbrev Tape := Port ⊕ Pair.Port

@[expose] def bank (array : Store Port Cell) (number : Store Pair.Port Cell) : Store Tape Cell :=
  Sum.elim array number

private def quota : Link Pair.Port Tape where
  toSlot i := some (.inr i)
  fromSlot | .inr i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def arrayLink : Link Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def decode : Link Pair.Port Tape where
  toSlot | .first => some (.inl .raw) | i => some (.inr i)
  fromSlot | .inl .raw => some .first | .inr .first => none | .inr i => some i | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i | j) k h
    · cases i <;> cases h
      rfl
    · cases j <;> cases h <;> rfl

def block :=
  (((quota.subcall (TreeIO.body PrivateArrayQuotaMountCm.program)).seq (Block.clear (.inr .second))).seq
    (decode.subcall (TreeNumericPortCm.block true))).seq (arrayLink.subcall PrivateBootArrayCm.block)

@[expose] def start (boot : T) (q : Query) :=
  bank (PrivateBootArrayCm.bank (TreeIO.tape boot) [] [] [] [])
    (TreeIO.state (PrivateArrayQuotaMountCm.input q) true)

@[expose] def finish (boot : T) (q : Query) :=
  bank (PrivateBootArrayCm.bank (TreeIO.tape boot) (Compact.bin (PrivateArrayQuotaMountCm.raw q)) [] []
    (PrivateBootArrayCm.framesFor boot (PrivateArrayQuotaMountCm.raw q)))
    (TreeIO.state (PrivateArrayQuotaMountCm.output q) false)

theorem exec (boot : T) (q : Query) : ∃ work, block.Exec (start boot q) (finish boot q) work := by
  let raw := PrivateArrayQuotaMountCm.raw q
  let data := PrivateArrayQuotaMountCm.output q
  let zero := PrivateBootArrayCm.bank (TreeIO.tape boot) [] [] [] []
  let withCount := PrivateBootArrayCm.bank (TreeIO.tape boot) (Compact.bin raw) [] [] []
  let staged := bank zero (TreeIO.state data true)
  let cleared := bank zero (TreeIO.state data false)
  let ready := bank withCount (TreeIO.state data false)
  have a := quota.subrun (PrivateArrayQuotaMountCm.exec q)
    (m := start boot q) (s := staged)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have b : (Block.clear (.inr .second)).Exec staged cleared 3 := by
    exact Block.clear_exec (a := [.bit true]) _ rfl rfl (by
      rintro (_ | i) h
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim)
  have c := decode.subrun (TreeNumericPortCm.exec true data raw ⟨_, rfl⟩)
    (m := cleared) (s := ready)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (i | j) h
      · cases i <;> first | rfl | cases h
      · rfl)
  have d := arrayLink.subrun (PrivateBootArrayCm.exec boot raw [])
    (m := ready) (s := finish boot q)
    (by intro i; rfl) (by intro i; simp only [List.append_nil]; rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ⟨_, ((a.seq b).seq c).seq d⟩

end PrivateBootPreparationCm

#print axioms PrivateBootPreparationCm.exec
