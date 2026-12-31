/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm
import all CompactSourceTemplateCm

public section

/-! Encode the selected list of numerical band jobs on tape. Each list
item contains the bounds tree and the numerical window suffix. Add the
empty Survey counters and frame the resulting two trees. -/
noncomputable section
namespace RuntimeBandJobFramesCm

open BitTape BitXCode
open TreeIO (tape width)
open CorrectedRuntimeBandQueueCm (Job schedule)
open BandLowerDependenciesCm (bounds)

set_option maxHeartbeats 2400000
set_option maxRecDepth 28000

def Job.tree (j : Job) : T := .pair (bounds j.lower j.upper) j.band.tree.right

def jobs (js : List Job) : T := js.foldr (fun j tail => .pair (Job.tree j) tail) .nil

inductive Port where
  | source | pending | reverse | output
  deriving DecidableEq

@[expose] instance : Fintype Port := ⟨{.source, .pending, .reverse, .output}, by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (source pending reverse output : A) : Port → A
  | .source => source
  | .pending => pending
  | .reverse => reverse
  | .output => output

inductive PC where
  | item | job | counter | pair | zero | read (isWindow : Bool) | rewind | done
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.item, .job, .counter, .pair, .zero, .read false, .read true, .rewind, .done}, by
    intro i; cases i <;> simp⟩

def rule : Rule Port Cell PC
  | .item, v =>
    match v .source with
    | some (.bit false) => (.job, bank .pop .stay .stay .stay)
    | some (.bit true) => (.rewind, bank .pop .stay .stay .stay)
    | _ => (.done, fun _ => .stay)
  | .job, v =>
    match v .source with
    | some (.bit false) => (.counter, bank .pop .stay (.push (.bit false)) .stay)
    | _ => (.done, fun _ => .stay)
  | .counter, _ => (.pair, bank .stay .stay (.push (.bit true)) .stay)
  | .pair, _ => (.zero, bank .stay .stay (.push (.bit false)) .stay)
  | .zero, _ => (.read false, bank .stay (.push .mark) (.push (.bit true)) .stay)
  | .read isWindow, v =>
    if (v .pending).isNone then
      if isWindow then (.item, bank .stay .stay (.push .last) .stay)
      else (.read true, bank .stay (.push .mark) (.push .last) .stay)
    else
      match v .source with
      | some (.bit false) => (.read isWindow, bank .pop (.push .mark) (.push (.bit false)) .stay)
      | some (.bit true) => (.read isWindow, bank .pop .pop (.push (.bit true)) .stay)
      | _ => (.done, fun _ => .stay)
  | .rewind, v =>
    match v .reverse with
    | some cell => (.rewind, bank .stay .stay .pop (.push cell))
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem stopped : Stopped rule .done := fun _ => rfl

def block := (Sweep.identity Port).call rule .item .done stopped

private theorem tree (win : Bool) (x : T) (tail prior : List Cell) (pending : ℕ) :
    Runs rule (.read win) (bank (tape x ++ tail) (Arena.tally (pending + 1)) prior []) (.read win)
      (bank tail (Arena.tally pending) ((tape x).reverse ++ prior) []) (width x) := by
  induction x generalizing tail prior pending with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | pair left right ihL ihR =>
    let rest := tape left ++ tape right ++ tail
    have root : Runs rule (.read win)
        (bank (.bit false :: rest) (Arena.tally (pending + 1)) prior []) (.read win)
        (bank rest (Arena.tally (pending + 1 + 1)) (.bit false :: prior) []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    have a := ihL (tape right ++ tail) (.bit false :: prior) (pending + 1)
    have b := ihR tail ((tape left).reverse ++ .bit false :: prior) pending
    have paid := (root.trans (by simpa only [rest, List.append_assoc] using a)).trans b
    simpa only [Packing.Walk.pair_tape, List.cons_append, List.append_assoc, List.reverse_cons,
      List.reverse_append, List.singleton_append, List.nil_append, TreeIO.pair_width, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, rest] using paid

def rowFee (j : Job) := width (bounds j.lower j.upper) + width j.band.tree.right + 7

private theorem row (j : Job) (js : List Job) (acc : List Cell) :
    Runs rule .item (bank (tape (jobs (j :: js))) [] acc []) .item
      (bank (tape (jobs js)) [] (j.frame.reverse ++ acc) []) (rowFee j) := by
  let bounds := bounds j.lower j.upper
  let window := j.band.tree.right
  let tail := tape (jobs js)
  let payload := tape bounds ++ tape window ++ tail
  let header : List Cell := [.bit false, .bit true, .bit false, .bit true]
  have whole : tape (jobs (j :: js)) = .bit false :: .bit false :: payload := by
    simp [jobs, Job.tree, payload, bounds, window, tail, List.append_assoc]
  have one : Runs rule .item (bank (tape (jobs (j :: js))) [] acc []) .job
      (bank (.bit false :: payload) [] acc []) 1 := by
    rw [whole]
    exact .one rfl (by intro i; cases i <;> rfl)
  have two : Runs rule .job (bank (.bit false :: payload) [] acc []) .counter
      (bank payload [] (.bit false :: acc) []) 1 := .one rfl (by intro i; cases i <;> rfl)
  have three : Runs rule .counter (bank payload [] (.bit false :: acc) []) .pair
      (bank payload [] (.bit true :: .bit false :: acc) []) 1 := .one rfl (by intro i; cases i <;> rfl)
  have four : Runs rule .pair (bank payload [] (.bit true :: .bit false :: acc) []) .zero
      (bank payload [] (.bit false :: .bit true :: .bit false :: acc) []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have five : Runs rule .zero (bank payload [] (.bit false :: .bit true :: .bit false :: acc) [])
      (.read false) (bank payload [.mark] (header.reverse ++ acc) []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have ctx := tree false bounds (tape window ++ tail) (header.reverse ++ acc) 0
  let framedContext := (tape bounds).reverse ++ header.reverse ++ acc
  have delivered : Runs rule (.read false) (bank (tape window ++ tail) [] framedContext []) (.read true)
      (bank (tape window ++ tail) [.mark] (.last :: framedContext) []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have win := tree true window tail (.last :: framedContext) 0
  have ending : Runs rule (.read true) (bank tail [] ((tape window).reverse ++ .last :: framedContext) []) .item
      (bank tail [] (.last :: ((tape window).reverse ++ .last :: framedContext)) []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have framed : j.frame = header ++ tape bounds ++ .last :: (tape window ++ [.last]) := by
    simp [CorrectedRuntimeBandQueueCm.Job.frame, CorrectedRuntimeBandQueueCm.Job.context,
      Packing.segment, Packing.Survey.state, bounds, window, header, List.append_assoc]
    rfl
  have out : .last :: ((tape window).reverse ++ .last :: framedContext) = j.frame.reverse ++ acc := by
    rw [framed]
    simp [framedContext, List.reverse_append, List.append_assoc]
  have started := (((one.trans two).trans three).trans four).trans five
  rw [show Arena.tally 0 = [] from rfl, show Arena.tally (0 + 1) = [Cell.mark] from rfl] at ctx win
  have formatted := ((ctx.trans (by simpa only [framedContext, List.append_assoc] using delivered)).trans win).trans ending
  have both := started.trans (by simpa only [payload, List.append_assoc] using formatted)
  rw [out] at both
  exact both.mono (by change _ ≤ width bounds + width window + 7; omega)

def rowsFee (js : List Job) := (js.map rowFee).sum

private theorem collect (js : List Job) (acc : List Cell) :
    Runs rule .item (bank (tape (jobs js)) [] acc []) .rewind
      (bank [] [] ((schedule js).reverse ++ acc) []) (rowsFee js + 1) := by
  induction js generalizing acc with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons j js ih =>
    have first := row j js acc
    have rest := ih (j.frame.reverse ++ acc)
    simpa only [schedule, List.flatMap_cons, List.reverse_append, List.append_assoc,
      rowsFee, List.map_cons, List.sum_cons, Nat.add_assoc] using first.trans rest

private theorem rewind (rev out : List Cell) :
    Runs rule .rewind (bank [] [] rev out) .done (bank [] [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons x rev ih =>
    have tick : Runs rule .rewind (bank [] [] (x :: rev) out) .rewind (bank [] [] rev (x :: out)) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm] using tick.trans (ih (x :: out))

def fee (js : List Job) := rowsFee js + 1 + ((schedule js).length + 1)

theorem run (js : List Job) :
    block.Exec (bank (tape (jobs js)) [] [] []) (bank [] [] [] (schedule js)) (fee js) := by
  have a := collect js []
  rw [List.append_nil] at a
  have b := rewind (schedule js).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at b
  exact (Sweep.identity Port).invoke stopped (a.trans b) (fun _ => rfl) (fun _ => rfl)
    (by intro i h; cases h)

end RuntimeBandJobFramesCm

#print axioms RuntimeBandJobFramesCm.run
