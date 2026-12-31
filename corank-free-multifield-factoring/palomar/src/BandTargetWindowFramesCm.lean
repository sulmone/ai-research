/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TerminalKeyFramesCm
public import CompactSourceTemplateCm
import all CompactSourceTemplateCm

public section

/-! Expand canonical numerical key frames with the band parameters
already on a resident tape. Stream the frames in order and omit the
fixed-width maintenance address from each resulting window. -/
noncomputable section
namespace BandTargetWindowFramesCm

open BitTape BitXCode
open BitTape.Packing (batch)
open TreeIO (tape width word)
open CompactSourceTemplateCm (Window)
open RelaxedTerminalQueueCm (label records)
open TerminalLedgerCm (address)

set_option maxHeartbeats 2600000
set_option maxRecDepth 26000

@[expose] def atKey (band : Window) (p : ℕ) : Window := { band with prime := p }

@[expose] def windows (band : Window) (keys : List ℕ) : List Window := keys.map (atKey band)

@[expose] def suffix (band : Window) : List Cell := tape band.tree.right

inductive Port where
  | source | band | copy | reverse | output
  deriving DecidableEq

@[expose] instance : Fintype Port :=
  ⟨{.source, .band, .copy, .reverse, .output}, by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (source band copy reverse output : A) : Port → A
  | .source => source
  | .band => band
  | .copy => copy
  | .reverse => reverse
  | .output => output

inductive PC where
  | start | take (held : Bool) | copy | restore | skip | rewind | done
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.start, .take false, .take true, .copy, .restore, .skip, .rewind, .done}, by
    intro i; cases i <;> simp⟩

def rule : Rule Port Cell PC
  | .start, v =>
    match v .source with
    | none => (.rewind, fun _ => .stay)
    | some (.bit false) => (.take false, bank .pop .stay .stay .stay .stay)
    | _ => (.done, fun _ => .stay)
  | .take held, v =>
    match v .source with
    | some (.bit b) => (.take b, bank .pop .stay .stay (.push (.bit held)) .stay)
    | some .last =>
      if held then (.copy, bank .pop .stay .stay .stay .stay) else (.done, fun _ => .stay)
    | _ => (.done, fun _ => .stay)
  | .copy, v =>
    match v .band with
    | some x => (.copy, bank .stay .pop (.push x) (.push x) .stay)
    | none => (.restore, fun _ => .stay)
  | .restore, v =>
    match v .copy with
    | some x => (.restore, bank .stay (.push x) .pop .stay .stay)
    | none => (.skip, bank .stay .stay .stay (.push .last) .stay)
  | .skip, v =>
    match v .source with
    | some .last => (.start, bank .pop .stay .stay .stay .stay)
    | some _ => (.skip, bank .pop .stay .stay .stay .stay)
    | none => (.done, fun _ => .stay)
  | .rewind, v =>
    match v .reverse with
    | some x => (.rewind, bank .stay .stay .stay .pop (.push x))
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem stopped : Stopped rule .done := fun _ => rfl

def block := (Sweep.identity Port).call rule .start .done stopped

private theorem take (held : Bool) (digits : List Bool) (rest band rev : List Cell) :
    Runs rule (.take held) (bank (bits digits ++ .bit true :: .last :: rest) band [] rev [])
      .copy (bank rest band [] ((.bit held :: bits digits).reverse ++ rev) [])
      (digits.length + 2) := by
  induction digits generalizing held rev with
  | nil =>
    have a : Runs rule (.take held) (bank (.bit true :: .last :: rest) band [] rev [])
        (.take true) (bank (.last :: rest) band [] (.bit held :: rev) []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    have b : Runs rule (.take true) (bank (.last :: rest) band [] (.bit held :: rev) [])
        .copy (bank rest band [] (.bit held :: rev) []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact a.trans b
  | cons b digits ih =>
    have a : Runs rule (.take held) (bank (.bit b :: (bits digits ++ .bit true :: .last :: rest)) band [] rev [])
        (.take b) (bank (bits digits ++ .bit true :: .last :: rest) band [] (.bit held :: rev) []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa only [bits, List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.nil_append, List.length_cons, Nat.add_left_comm, Nat.add_assoc] using
      a.trans (ih b (.bit held :: rev))

private theorem copyBand (src band tmp rev : List Cell) :
    Runs rule .copy (bank src band tmp rev []) .restore
      (bank src [] (band.reverse ++ tmp) (band.reverse ++ rev) []) (band.length + 1) := by
  induction band generalizing tmp rev with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons x band ih =>
    have first : Runs rule .copy (bank src (x :: band) tmp rev []) .copy
        (bank src band (x :: tmp) (x :: rev) []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm] using first.trans (ih (x :: tmp) (x :: rev))

private theorem restoreBand (src tmp band rev : List Cell) :
    Runs rule .restore (bank src band tmp rev []) .skip
      (bank src (tmp.reverse ++ band) [] (.last :: rev) []) (tmp.length + 1) := by
  induction tmp generalizing band with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons x tmp ih =>
    have first : Runs rule .restore (bank src band (x :: tmp) rev []) .restore
        (bank src (x :: band) tmp rev []) 1 := .one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm] using first.trans (ih (x :: band))

private theorem skipAddress (a rest band rev : List Cell) (clean : Cell.last ∉ a) :
    Runs rule .skip (bank (a ++ .last :: rest) band [] rev []) .start
      (bank rest band [] rev []) (a.length + 1) := by
  induction a with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons x a ih =>
    have good : Cell.last ∉ a := fun h => clean (List.mem_cons_of_mem _ h)
    have first : Runs rule .skip (bank (x :: (a ++ .last :: rest)) band [] rev []) .skip
        (bank (a ++ .last :: rest) band [] rev []) 1 := by
      cases x <;> first
        | exact .one rfl (by intro i; cases i <;> rfl)
        | exact (clean List.mem_cons_self).elim
    simpa only [List.cons_append, List.length_cons, Nat.add_left_comm] using first.trans (ih good)

private theorem rewind (band rev out : List Cell) :
    Runs rule .rewind (bank [] band [] rev out) .done
      (bank [] band [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons x rev ih =>
    have first : Runs rule .rewind (bank [] band [] (x :: rev) out) .rewind
        (bank [] band [] rev (x :: out)) 1 := .one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_left_comm] using first.trans (ih (x :: out))

@[expose] def rowFee (band : Window) (w p : ℕ) :=
  width (num p) + 2 * (suffix band).length + (address w p).length + 6

private theorem row (band : Window) (w p : ℕ) (rest rev : List Cell) :
    Runs rule .start (bank (records w [p] ++ rest) (suffix band) [] rev []) .start
      (bank rest (suffix band) [] ((Packing.segment (atKey band p).tree).reverse ++ rev) [])
      (rowFee band w p) := by
  let a := address w p
  let tail := a ++ .last :: rest
  let pref := .bit false :: tape (num p)
  have whole : records w [p] ++ rest = pref ++ .bit true :: .last :: tail := by
    simp [records, Packing.segment, label, tape, word, bits, pref, tail, a, List.append_assoc]
  have new : Packing.segment (atKey band p).tree = pref ++ suffix band ++ [.last] := by
    rw [show (atKey band p).tree = T.pair (num p) band.tree.right from rfl]
    simp [Packing.segment, suffix, tape, word, bits, pref]
  have start : Runs rule .start (bank (records w [p] ++ rest) (suffix band) [] rev [])
      (.take false) (bank (bits (word (num p)) ++ .bit true :: .last :: tail) (suffix band) [] rev []) 1 := by
    rw [whole]
    exact .one rfl (by intro i; cases i <;> rfl)
  have moved := take false (word (num p)) tail (suffix band) rev
  change Runs rule (.take false) _ .copy (bank tail (suffix band) [] (pref.reverse ++ rev) [])
    (width (num p) + 2) at moved
  have copy := copyBand tail (suffix band) [] (pref.reverse ++ rev)
  rw [List.append_nil] at copy
  have restored := restoreBand tail (suffix band).reverse []
    ((suffix band).reverse ++ (pref.reverse ++ rev))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at restored
  have clean : Cell.last ∉ a := by simp [a, address, bits]
  have dropped := skipAddress a rest (suffix band)
    (.last :: ((suffix band).reverse ++ (pref.reverse ++ rev))) clean
  rw [new, List.reverse_append, List.reverse_append, List.reverse_singleton]
  simp only [List.cons_append, List.append_assoc]
  have paid : 1 + (width (num p) + 2) + ((suffix band).length + 1) + ((suffix band).length + 1) +
      (a.length + 1) ≤ rowFee band w p := by unfold rowFee a; omega
  exact ((((start.trans moved).trans copy).trans restored).trans dropped).mono paid

@[expose] def stageFee (band : Window) (w : ℕ) (ps : List ℕ) := (ps.map (rowFee band w)).sum

private theorem collect (band : Window) (w : ℕ) (ps : List ℕ) (rev : List Cell) :
    Runs rule .start (bank (records w ps) (suffix band) [] rev []) .start
      (bank [] (suffix band) [] ((batch Window.tree (windows band ps)).reverse ++ rev) [])
      (stageFee band w ps) := by
  induction ps generalizing rev with
  | nil => exact .refl _ _
  | cons p ps ih =>
    have a := row band w p (records w ps) rev
    have b := ih ((Packing.segment (atKey band p).tree).reverse ++ rev)
    have head : records w (p :: ps) = records w [p] ++ records w ps := by
      simp [records, List.flatMap_cons]
    rw [head]
    simpa only [windows, List.map_cons, batch, List.flatMap_cons, List.reverse_append,
      List.append_assoc, stageFee, List.sum_cons] using a.trans b

@[expose] def fee (band : Window) (w : ℕ) (ps : List ℕ) :=
  stageFee band w ps + 1 + ((batch Window.tree (windows band ps)).length + 1)

/-- The output visits precisely the numerical keys carried by the real
request frames, in that order and with the resident band suffix. -/
theorem run (band : Window) (w : ℕ) (ps : List ℕ) :
    block.Exec (bank (records w ps) (suffix band) [] [] [])
      (bank [] (suffix band) [] [] (batch Window.tree (windows band ps))) (fee band w ps) := by
  let out := batch Window.tree (windows band ps)
  have copied := collect band w ps []
  rw [List.append_nil] at copied
  have turn : Runs rule .start (bank [] (suffix band) [] out.reverse []) .rewind
      (bank [] (suffix band) [] out.reverse []) 1 := .one rfl (by intro i; cases i <;> rfl)
  have rest := rewind (suffix band) out.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at rest
  exact (Sweep.identity Port).invoke stopped ((copied.trans turn).trans rest)
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)

end BandTargetWindowFramesCm

#print axioms BandTargetWindowFramesCm.run
