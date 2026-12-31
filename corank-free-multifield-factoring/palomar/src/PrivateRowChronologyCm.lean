/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedPrivateSurveyCm

public section

/-! Store the framed private rows in reverse on a resident tape, then
reverse that tape onto the public input. Each private append charges
only its newly accepted row. -/
noncomputable section
namespace PrivateRowChronologyCm

open BitTape BitTape.Packing BitXCode

@[expose] def bank (src dst : List Cell) : Store Bool Cell
  | false => src
  | true => dst

private def transferRule (marker : Option Cell) : Rule Bool Cell Bool
  | true, _ => (true, fun _ => .stay)
  | false, v =>
    match v false with
    | some cell => (false, fun i => if i then .push cell else .pop)
    | none => (true, fun i => if i then (marker.elim .stay Cmd.push) else .stay)

private def finish (marker : Option Cell) (dst : List Cell) :=
  marker.elim dst (· :: dst)

private theorem transferRuns (marker : Option Cell) (src dst : List Cell) :
    Runs (transferRule marker) false (bank src dst) true
      (bank [] (finish marker (src.reverse ++ dst))) (src.length + 1) := by
  induction src generalizing dst with
  | nil =>
    cases marker <;> exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons a tail ih =>
    have step : Runs (transferRule marker) false (bank (a :: tail) dst) false (bank tail (a :: dst)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have read := step.trans (ih (a :: dst))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm, Nat.add_assoc] using read

private def transfer (marker : Option Cell) :=
  (Sweep.identity Bool).call (transferRule marker) false true (fun _ => rfl)

private theorem transferExec (marker : Option Cell) (src dst : List Cell) :
    (transfer marker).Exec (bank src dst)
      (bank [] (finish marker (src.reverse ++ dst))) (src.length + 1) :=
  (Sweep.identity Bool).invoke (fun _ => rfl) (transferRuns marker src dst)
    (fun _ => rfl) (fun _ => rfl) (by intro i impossible; cases impossible)

private def pushTag (b : Bool) (_ : View Bool Cell) (i : Bool) : Cmd Cell :=
  if i then .stay else .push (.bit b)

def appendRow := ((Order.Control.one (pushTag true)).seq (Order.Control.one (pushTag false))).seq
  (transfer (some .last))

theorem append_exec (r : TenScreenPrivateParityCm.Row) (ledger : List Cell) :
    let raw := TenScreenPrivateParityCm.result r
    let frame := Packing.segment (CorrectedPrivateSurveyCm.input (.inl r))
    appendRow.Exec (bank (TreeIO.tape raw) ledger) (bank [] (frame.reverse ++ ledger))
      (TreeIO.width raw + 7) := by
  intro raw frame
  let word := TreeIO.tape raw
  let yes := bank (.bit true :: word) ledger
  let both := bank (.bit false :: .bit true :: word) ledger
  have a := Order.Control.exec (pushTag true) (bank word ledger) yes (by intro i; cases i <;> rfl)
  have b := Order.Control.exec (pushTag false) yes both (by intro i; cases i <;> rfl)
  have c := transferExec (some .last) (.bit false :: .bit true :: word) ledger
  have encoded : TreeIO.tape (CorrectedPrivateSurveyCm.input (.inl r)) =
      .bit false :: .bit true :: word := rfl
  have next : frame.reverse ++ ledger =
      finish (some .last) ((.bit false :: .bit true :: word).reverse ++ ledger) := by
    unfold frame Packing.segment
    rw [List.reverse_append, List.reverse_singleton, encoded]
    rfl
  rw [next]
  have all := (a.seq b).seq c
  have width : word.length = TreeIO.width raw := TreeIO.tape_len raw
  exact all.mono (by simp only [List.length_cons]; omega)

def flush := transfer none

theorem flush_exec (privateStream publicStream : List Cell) :
    flush.Exec (bank privateStream.reverse publicStream)
      (bank [] (privateStream ++ publicStream)) (privateStream.length + 1) := by
  simpa only [flush, finish, Option.elim, List.reverse_reverse, List.length_reverse] using
    transferExec none privateStream.reverse publicStream

theorem append_private (rs : List TenScreenPrivateParityCm.Row)
    (r : TenScreenPrivateParityCm.Row) :
    let old := batch CorrectedPrivateSurveyCm.input (rs.map Sum.inl)
    let next := batch CorrectedPrivateSurveyCm.input ((rs ++ [r]).map Sum.inl)
    appendRow.Exec (bank (TreeIO.tape (TenScreenPrivateParityCm.result r)) old.reverse)
      (bank [] next.reverse) (TreeIO.width (TenScreenPrivateParityCm.result r) + 7) := by
  intro old next
  have canonical : next.reverse = (Packing.segment (CorrectedPrivateSurveyCm.input (.inl r))).reverse ++ old.reverse := by
    simp [next, old, batch, List.flatMap_append]
  rw [canonical]
  exact append_exec r old.reverse

end PrivateRowChronologyCm

#print axioms PrivateRowChronologyCm.append_private
#print axioms PrivateRowChronologyCm.flush_exec
