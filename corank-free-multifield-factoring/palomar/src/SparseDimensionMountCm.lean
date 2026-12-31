/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedPrefixSolveCm
public import TreeNumericPortCm

public section

/-! The reached survey and dense dictionary supply the solver
dimensions. Convert their tapes to the literal solver input. -/
noncomputable section
namespace SparseDimensionMountCm

open BitTape BitTape.PreHit.Main
open BitTape.Packing BitXCode
open scoped Classical

abbrev Base := CorrectedPrefixSolveCm.Tape
abbrev Tape := Base ⊕ Fin 3

@[expose] def bank (base : Store Base Cell) (widthBin : List Cell) : Store Tape Cell
  | .inl i => base i
  | .inr i => if i = 2 then widthBin else []

@[expose] def survey : Base := .inl (.inl (.inr ()))
@[expose] def header : Base := .inl (.inl (.inl none))
@[expose] def count : Base := .inl (.inl (.inl (some .count)))

@[expose] def control (i : Pipeline.Extra) : Base := .inl (.inr (.inr i))

private def rowPort : Pair.Port → Tape
  | .x => .inl survey
  | .arg => .inr 0
  | .first => .inl (control .key)
  | .second => .inr 1

private def widthPort : Pair.Port → Tape
  | .x => .inl header
  | .arg => .inr 0
  | .first => .inr 2
  | .second => .inr 1

private def columnPort : Bool → Tape
  | false => .inl count
  | true => .inl (control .n)

private def tallyPort : Bool → Tape
  | false => .inr 2
  | true => .inl (control .w)

private def link {I : Type} (f : I → Tape) (injective : Function.Injective f) : Link I Tape where
  toSlot i := some (f i)
  fromSlot t := if h : ∃ i, f i = t then some (Classical.choose h) else none
  forward := by
    intro i t h
    cases h
    have found : ∃ j, f j = f i := ⟨i, rfl⟩
    rw [dite_eq_left found, Option.some.injEq]
    exact injective (Classical.choose_spec found)
  backward := by
    intro t i h
    by_cases found : ∃ j, f j = t
    · rw [dite_eq_left found] at h
      exact congrArg some (Option.some.inj h ▸ Classical.choose_spec found)
    · simp [found] at h

private theorem untouched {I : Type} (f : I → Tape) (hi : Function.Injective f)
    {t : Tape} (absent : (link f hi).fromSlot t = none) (i : I) : f i ≠ t := by
  intro eq
  have found : ∃ j, f j = t := ⟨i, eq⟩
  simp [link, found] at absent

private def rowLink := link rowPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def widthLink := link widthPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def columnLink := link columnPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def tallyLink := link tallyPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def extractRows := rowLink.subcall (TreeNumericPortCm.block true)
private def extractWidth := widthLink.subcall (TreeNumericPortCm.block false)
private def expandCols := columnLink.subcall Expand.block
private def expandWidth := tallyLink.subcall Expand.block

def block := (((extractRows.seq extractWidth).seq expandCols).seq expandWidth)

@[expose] def archive (a : Survey.Before.Info) (cols : ℕ) (forward backward : List Cell) :
    Store CorrectedPrivateSurveyCm.Tape Cell :=
  CorrectedPrivateSurveyCm.bank (TreeIO.tape a.h)
    (MaterializedRecordEncoder.bank (TreeIO.tape (num a.u)) forward backward (Compact.bin cols))

@[expose] def stage (a : Survey.Before.Info) (cols retained : ℕ) (forward backward : List Cell)
    (m n w : ℕ) (widthBin : List Cell) : Store Tape Cell :=
  bank (CorrectedPrefixSolveCm.bank (archive a cols forward backward)
    (Mark.raw m n w 0 []) (Compact.bin retained) []) widthBin

@[expose] def readerPrice (first : Bool) (x : T) (n : ℕ) :=
  Pair.cost (TreeIO.token x) 0
    (BitZGate.fuel (TreeNumericPortCm.code first) (TreeIO.token x) 0 (TreeNumericPortCm.visits x)) n 0

@[expose] def price (a : Survey.Before.Info) (cols : ℕ) :=
  readerPrice true a.h a.i + 1 + readerPrice false (num a.u) a.u +
    1 + Expand.price cols.size cols + 1 + Expand.price a.u.size a.u

set_option maxRecDepth 34000 in
set_option maxHeartbeats 4400000 in
theorem exec (a : Survey.Before.Info) (cols retained : ℕ) (forward backward : List Cell) :
    let ready := stage a cols retained forward backward
    block.Exec (ready 0 0 0 []) (ready a.i cols a.u (Compact.bin a.u)) (price a cols) := by
  intro ready
  have row := rowLink.subrun (TreeNumericPortCm.exec true a.h a.i ⟨_, rfl⟩)
    (m := ready 0 0 0 []) (s := ready a.i 0 0 [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((_ | trial) | seed) | _) absent
      · rfl
      · rcases trial with (_ | j)
        · rfl
        · cases j <;> first | rfl | exact (untouched _ _ absent .first rfl).elim
      · cases seed <;> rfl
      · rfl)
  have field := widthLink.subrun (TreeNumericPortCm.exec false (num a.u) a.u rfl)
    (m := ready a.i 0 0 []) (s := ready a.i 0 0 (Compact.bin a.u))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_ | i) absent
      · rfl
      · by_cases h : i = 2
        · subst i
          exact (untouched _ _ absent .first rfl).elim
        · simp [ready, stage, bank, h])
  have c := columnLink.subrun (Expand.exec (Nat.lt_size_self cols))
    (m := ready a.i 0 0 (Compact.bin a.u)) (s := ready a.i cols 0 (Compact.bin a.u))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((_ | trial) | seed) | _) absent
      · rfl
      · rcases trial with (_ | j)
        · rfl
        · cases j <;> first | rfl | exact (untouched _ _ absent true rfl).elim
      · cases seed <;> rfl
      · rfl)
  have w := tallyLink.subrun (Expand.exec (Nat.lt_size_self a.u))
    (m := ready a.i cols 0 (Compact.bin a.u)) (s := ready a.i cols a.u (Compact.bin a.u))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((_ | trial) | seed) | _) absent
      · rfl
      · rcases trial with (_ | j)
        · rfl
        · cases j <;> first | rfl | exact (untouched _ _ absent true rfl).elim
      · cases seed <;> rfl
      · rfl)
  exact ((row.seq field).seq c).seq w

end SparseDimensionMountCm

#print axioms SparseDimensionMountCm.exec
