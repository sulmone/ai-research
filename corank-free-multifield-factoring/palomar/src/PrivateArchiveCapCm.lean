/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateRowChronologyCm

public section

/-! Select the first scheduled private records from the chronological
tape. Count only complete frames and keep their order for the solver. -/
noncomputable section
namespace PrivateArchiveCapCm

open BitTape BitTape.Packing BitXCode

inductive Port where
  | src | dst | count
  deriving DecidableEq

@[expose] instance : Fintype Port := ⟨{.src, .dst, .count}, by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (input output limit : A) : Port → A
  | .src => input
  | .dst => output
  | .count => limit

private def rule : Rule Port Cell Bool
  | true, _ => (true, fun _ => .stay)
  | false, v =>
    if (v .count).isNone then (true, fun _ => .stay)
    else match v .src with
    | none => (true, fun _ => .stay)
    | some .last => (false, bank .pop (.push .last) .pop)
    | some c => (false, bank .pop (.push c) .stay)

def block := (Sweep.identity Port).call rule false true (fun _ => rfl)

private theorem row (count : List Cell) (word : List Bool) (todo archive : List Cell) :
    Runs rule false (bank (bits word ++ Cell.last :: todo) archive (.mark :: count)) false
      (bank todo ((bits word ++ [Cell.last]).reverse ++ archive) count) (word.length + 1) := by
  induction word generalizing archive with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b word ih =>
    have first : Runs rule false
        (bank (.bit b :: bits word ++ Cell.last :: todo) archive (.mark :: count)) false
        (bank (bits word ++ Cell.last :: todo) (.bit b :: archive) (.mark :: count)) 1 := by
      exact Runs.one rfl (by intro i; cases i <;> rfl)
    have along := first.trans (ih (.bit b :: archive))
    simp only [bits, List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc,
      List.length_cons, Nat.add_left_comm, Nat.add_comm] at along ⊢
    exact along

abbrev Record := TenScreenPrivateParityCm.Row

@[expose] def encode (r : Record) := CorrectedPrivateSurveyCm.input (.inl r)

@[expose] def stream (rows : List Record) := batch encode rows

private theorem capped (n : ℕ) (rs : List Record) (archive : List Cell) :
    Runs rule false (bank (stream rs) archive (Arena.tally n)) true
      (bank (stream (rs.drop n)) ((stream (rs.take n)).reverse ++ archive) (Arena.tally (n - rs.length)))
      ((stream (rs.take n)).length + 1) := by
  induction n generalizing rs archive with
  | zero =>
    simp only [List.drop_zero, List.take_zero, stream, batch, List.flatMap_nil, List.reverse_nil,
      List.nil_append, Nat.zero_sub, List.length_nil, Nat.zero_add, Arena.tally, List.replicate_zero]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ n ih =>
    cases rs with
    | nil =>
      simp only [stream, batch, List.take_nil, List.drop_nil, List.flatMap_nil, List.reverse_nil, List.nil_append,
        List.length_nil, Nat.sub_zero, Nat.zero_add]
      exact Runs.one rfl (by intro i; cases i <;> rfl)
    | cons a rs =>
      let frame := Packing.segment (encode a)
      have head : Runs rule false (bank (frame ++ stream rs) archive (.mark :: Arena.tally n))
          false (bank (stream rs) (frame.reverse ++ archive) (Arena.tally n)) frame.length := by
        simpa only [frame, Packing.segment, TreeIO.tape, bits, List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton, List.length_map] using
          row (Arena.tally n) (TreeIO.word (encode a)) (stream rs) archive
      have step := head.trans (ih rs (frame.reverse ++ archive))
      simpa only [stream, batch, List.flatMap_cons, List.take_succ_cons, List.drop_succ_cons, List.length_cons,
        Nat.succ_sub_succ_eq_sub, List.length_append, List.reverse_append, List.append_assoc,
        Arena.tally, List.replicate_succ, Nat.add_assoc, frame] using step

theorem exec (n : ℕ) (rs : List Record) (existing : List Cell) :
    block.Exec (bank (stream rs) existing (Arena.tally n))
      (bank (stream (rs.drop n)) ((stream (rs.take n)).reverse ++ existing) (Arena.tally (n - rs.length)))
      ((stream (rs.take n)).length + 1) :=
  (Sweep.identity Port).invoke (fun _ => rfl) (capped n rs existing)
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)

end PrivateArchiveCapCm

#print axioms PrivateArchiveCapCm.exec
