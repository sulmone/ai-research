/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedArchiveLedgerAppendCm
public import CorrectedPublicLowerDemandCm

public section

/-! Read a copy of the reverse public ledger directly into a
chronological list tree. Keep every complete frame and its metadata. -/
noncomputable section
namespace ReversePublicFrontierTreeCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width word)
open CorrectedPrivateSurveyCm (Public)
open CorrectedPublicLowerDemandCm (frame)

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

@[expose] def rows (xs : List Public) : T := xs.foldr (fun x tail => .pair (frame x) tail) .nil

@[expose] def bank (src out : List Cell) : Store Bool Cell
  | false => src
  | true => out

inductive PC where
  | start | next | body | done
  deriving DecidableEq

@[expose] instance : Fintype PC := ⟨{.start, .next, .body, .done}, by intro i; cases i <;> simp⟩

@[expose] def rule : Rule Bool Cell PC
  | .start, _ => (.next, fun i => if i then .push (.bit true) else .stay)
  | .next, v =>
    match v false with
    | some .last => (.body, fun i => if i then .stay else .pop)
    | _ => (.done, fun _ => .stay)
  | .body, v =>
    match v false with
    | some (.bit b) => (.body, fun i => if i then .push (.bit b) else .pop)
    | _ => (.next, fun i => if i then .push (.bit false) else .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem stopped : Stopped rule .done := fun _ => rfl

def block := (Sweep.identity Bool).call rule .start .done stopped

private def reversed (xs : List Public) : List Cell :=
  xs.flatMap fun r => (Packing.segment (frame r)).reverse

private theorem cells (bs : List Bool) (tail out : List Cell) :
    Runs rule .body (bank (bits bs ++ tail) out) .body
      (bank tail (bits bs.reverse ++ out)) bs.length := by
  induction bs generalizing out with
  | nil => exact .refl _ _
  | cons b bs ih =>
    have a : Runs rule .body (bank (.bit b :: (bits bs ++ tail)) out) .body
        (bank (bits bs ++ tail) (.bit b :: out)) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa only [bits, List.map_cons, List.cons_append, List.reverse_cons, List.map_append, List.map_nil,
      List.nil_append, List.append_assoc, List.singleton_append, List.length_cons, Nat.add_comm] using
      a.trans (ih (.bit b :: out))

private theorem copied_row (r : Public) (xs done : List Public) :
    Runs rule .next (bank (reversed (r :: xs)) (tape (rows done))) .next
      (bank (reversed xs) (tape (rows (r :: done)))) (width (frame r) + 2) := by
  let bs := word (frame r)
  let tail := reversed xs
  let accum := tape (rows done)
  have encoded : reversed (r :: xs) = .last :: (bits bs.reverse ++ tail) := by
    simp [reversed, Packing.segment, tape, bits, bs, tail, List.reverse_append, List.map_reverse]
  have start : Runs rule .next (bank (reversed (r :: xs)) accum) .body
      (bank (bits bs.reverse ++ tail) accum) 1 := by
    rw [encoded]
    exact .one rfl (by intro i; cases i <;> rfl)
  have copied := cells bs.reverse tail accum
  rw [List.reverse_reverse, List.length_reverse] at copied
  have delimited : Runs rule .body (bank tail (bits bs ++ accum)) .next
      (bank tail (.bit false :: (bits bs ++ accum))) 1 := by
    have next : tail.head? = if xs.isEmpty then none else some .last := by
      cases xs <;> simp [tail, reversed, Packing.segment, List.reverse_append]
    have instruction : rule .body (peek (bank tail (bits bs ++ accum))) =
        (.next, fun i : Bool => if i then Cmd.push (Cell.bit false) else Cmd.stay) := by
      change (match tail.head? with
        | some (.bit b) => (PC.body, fun i : Bool => if i then Cmd.push (Cell.bit b) else Cmd.pop)
        | _ => (PC.next, fun i : Bool => if i then Cmd.push (Cell.bit false) else Cmd.stay)) = _
      rw [next]
      cases xs <;> rfl
    exact .one (congrArg Prod.fst instruction) (by rw [instruction]; intro i; cases i <;> rfl)
  have after : tape (rows (r :: done)) = .bit false :: (bits bs ++ accum) := by
    simp [rows, bs, accum, tape, word, bits]
  rw [after]
  exact ((start.trans copied).trans delimited).mono (by change _ ≤ bs.length + 2; omega)

@[expose] def rowsFee (xs : List Public) := (xs.map fun r => width (frame r) + 2).sum

private theorem collect (xs done : List Public) :
    Runs rule .next (bank (reversed xs) (tape (rows done))) .next
      (bank [] (tape (rows (xs.reverse ++ done)))) (rowsFee xs) := by
  induction xs generalizing done with
  | nil => exact .refl _ _
  | cons r xs ih =>
    have a := copied_row r xs done
    have b := ih (r :: done)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, rowsFee,
      List.map_cons, List.sum_cons] using a.trans b

@[expose] def fee (xs : List Public) := 1 + rowsFee xs.reverse + 1

theorem run (xs : List Public) :
    block.Exec (bank (CorrectedArchiveLedgerAppendCm.stream xs).reverse []) (bank [] (tape (rows xs))) (fee xs) := by
  have same : (CorrectedArchiveLedgerAppendCm.stream xs).reverse = reversed xs.reverse := by
    simp [CorrectedArchiveLedgerAppendCm.stream, reversed, CorrectedPublicLowerDemandCm.frame, batch,
      List.flatMap_map, List.reverse_flatMap, Function.comp_def]
  have a : Runs rule .start (bank (CorrectedArchiveLedgerAppendCm.stream xs).reverse []) .next
      (bank (reversed xs.reverse) (tape (rows []))) 1 := by
    rw [same]
    exact .one rfl (by intro i; cases i <;> rfl)
  have b := collect xs.reverse []
  rw [List.reverse_reverse, List.append_nil] at b
  have c : Runs rule .next (bank [] (tape (rows xs))) .done (bank [] (tape (rows xs))) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  exact (Sweep.identity Bool).invoke stopped ((a.trans b).trans c)
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)

end ReversePublicFrontierTreeCm

#print axioms ReversePublicFrontierTreeCm.run
