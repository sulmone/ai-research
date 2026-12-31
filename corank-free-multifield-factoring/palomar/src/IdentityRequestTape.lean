module

public import BitTapeMerge
public import BitTapeRank
import all BitTapeMerge
import all BitTapeRank

@[expose] public section

/-! Convert one occurrence per dictionary key into a request whose
source and destination keys agree. The dictionary is low-bit-first. -/

namespace IdentityRequestTape

open BitTape

inductive Tape where
  | source | reverseWord | forwardWord | reverseOutput | output
  deriving DecidableEq

inductive State where
  | start | read | high | low | rewind | done
  deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.source, .reverseWord, .forwardWord, .reverseOutput, .output}, by intro i; cases i <;> simp⟩

instance : Fintype State :=
  ⟨{.start, .read, .high, .low, .rewind, .done}, by intro i; cases i <;> simp⟩

def bank {A : Type} (source reverseWord forwardWord reverseOutput output : A) : Tape → A
  | .source => source
  | .reverseWord => reverseWord
  | .forwardWord => forwardWord
  | .reverseOutput => reverseOutput
  | .output => output

def setup (source output : List Cell) := bank source [] [] [] output

def rule : Rule Tape Cell State
  | .start, view =>
    if (view .source).isNone then (.rewind, fun _ => .stay)
    else (.read, bank .stay .stay .stay (.push .mark) .stay)
  | .read, view =>
    match view .source with
    | some (.bit b) => (.read, bank .pop (.push (.bit b)) .stay .stay .stay)
    | some .last => (.high, bank .pop .stay .stay .stay .stay)
    | _ => (.done, fun _ => .stay)
  | .high, view =>
    match view .reverseWord with
    | some (.bit b) => (.high, bank .stay .pop (.push (.bit b)) (.push (.bit b)) .stay)
    | none => (.low, bank .stay .stay .stay (.push .sep) .stay)
    | _ => (.done, fun _ => .stay)
  | .low, view =>
    match view .forwardWord with
    | some (.bit b) => (.low, bank .stay .stay .pop (.push (.bit b)) .stay)
    | none => (.start, bank .stay .stay .stay (.push .last) .stay)
    | _ => (.done, fun _ => .stay)
  | .rewind, view =>
    match view .reverseOutput with
    | some c => (.rewind, bank .stay .stay .stay .pop (.push c))
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

private theorem readBits (word : List Bool) (rest reverse out : List Cell) :
    Runs rule .read (bank (bits word ++ .last :: rest) reverse [] out []) .high
      (bank rest (bits word.reverse ++ reverse) [] out []) (word.length + 1) := by
  induction word generalizing reverse with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b word ih =>
    have tick : Runs rule .read (bank (bits (b :: word) ++ .last :: rest) reverse [] out []) .read
        (bank (bits word ++ .last :: rest) (.bit b :: reverse) [] out []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [bits, List.reverse_cons, List.map_append, List.append_assoc, Nat.add_comm] using
      tick.trans (ih (.bit b :: reverse))

private theorem emitHigh (word : List Bool) (rest forward out : List Cell) :
    Runs rule .high (bank rest (bits word) forward out []) .low
      (bank rest [] (bits word.reverse ++ forward) (.sep :: bits word.reverse ++ out) [])
      (word.length + 1) := by
  induction word generalizing forward out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b word ih =>
    have tick : Runs rule .high (bank rest (bits (b :: word)) forward out []) .high
        (bank rest (bits word) (.bit b :: forward) (.bit b :: out) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [bits, List.reverse_cons, List.map_append, List.append_assoc, Nat.add_comm] using
      tick.trans (ih (.bit b :: forward) (.bit b :: out))

private theorem emitLow (word : List Bool) (rest out : List Cell) :
    Runs rule .low (bank rest [] (bits word) out []) .start
      (bank rest [] [] (.last :: bits word.reverse ++ out) []) (word.length + 1) := by
  induction word generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b word ih =>
    have tick : Runs rule .low (bank rest [] (bits (b :: word)) out []) .low
        (bank rest [] (bits word) (.bit b :: out) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [bits, List.reverse_cons, List.map_append, List.append_assoc, Nat.add_comm] using
      tick.trans (ih (.bit b :: out))

private theorem rewindCells (reverse out : List Cell) :
    Runs rule .rewind (bank [] [] [] reverse out) .done
      (setup [] (reverse.reverse ++ out)) (reverse.length + 1) := by
  induction reverse generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c rest ih =>
    have tick : Runs rule .rewind (bank [] [] [] (c :: rest) out) .rewind
        (bank [] [] [] rest (c :: out)) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using tick.trans (ih (c :: out))

def selfEdges (keys : List ℕ) : List (ℕ × ℕ) := keys.map fun key => (key, key)

private theorem oneWord (w key : ℕ) (rest out : List Cell) :
    Runs rule .start (bank (Rank.label w key ++ rest) [] [] out []) .start
      (bank rest [] [] ((Merge.edge w key key).reverse ++ out) []) (3 * w + 4) := by
  have start : Runs rule .start (bank (Rank.label w key ++ rest) [] [] out []) .read
      (bank (Rank.label w key ++ rest) [] [] (.mark :: out) []) 1 := by
    apply Runs.one
    · simp [rule, peek, bank, Rank.label]
    · intro i
      cases i <;> simp [rule, peek, bank, Rank.label, Cmd.act]
  have read := readBits (BitTape.low key w) rest [] (.mark :: out)
  have high := emitHigh (BitTape.low key w).reverse rest [] (.mark :: out)
  have low := emitLow (BitTape.low key w) rest
    (.sep :: bits (BitTape.low key w) ++ .mark :: out)
  simp only [List.append_nil, List.reverse_reverse] at read high
  have start' : Runs rule .start (bank (Rank.label w key ++ rest) [] [] out []) .read
      (bank (bits (BitTape.low key w) ++ .last :: rest) [] [] (.mark :: out) []) 1 := by
    simpa only [Rank.label, List.append_assoc, List.singleton_append] using start
  have combined := ((start'.trans read).trans high).trans low
  have lengthWord : (BitTape.low key w).length = w := by simp [BitTape.low]
  have outputEq : (Merge.edge w key key).reverse ++ out =
      .last :: bits (BitTape.low key w).reverse ++ .sep :: bits (BitTape.low key w) ++ .mark :: out := by
    simp [Merge.edge, ready, stage, pack, BitTape.high, BitTape.low, bits, digits,
      List.reverse_append, List.append_assoc]
  rw [outputEq]
  rw [List.length_reverse, lengthWord] at combined
  have payment : 1 + (w + 1) + (w + 1) + (w + 1) ≤ 3 * w + 4 := by omega
  simpa only [List.append_assoc] using combined.mono payment

private theorem runAux (w : ℕ) (keys : List ℕ) (out : List Cell) :
    Runs rule .start (bank (Rank.labels w keys) [] [] out []) .done
      (setup [] (out.reverse ++ Merge.support w (selfEdges keys)))
      (out.length + keys.length * (5 * w + 7) + 2) := by
  induction keys generalizing out with
  | nil =>
    have start : Runs rule .start (bank [] [] [] out []) .rewind
        (bank [] [] [] out []) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [Rank.labels, selfEdges, Merge.support, BitTape.output, BitTape.block, Nat.add_comm,
      Nat.add_left_comm] using start.trans (rewindCells out [])
  | cons key keys ih =>
    have row := oneWord w key (Rank.labels w keys) out
    have rest := ih ((Merge.edge w key key).reverse ++ out)
    rw [List.reverse_append, List.reverse_reverse, List.length_append, List.length_reverse,
      Merge.edge_length] at rest
    have room : 3 * w + 4 + (2 * w + 3 + out.length + keys.length * (5 * w + 7) + 2) ≤
        out.length + (key :: keys).length * (5 * w + 7) + 2 := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    simpa only [Rank.labels, List.flatMap_cons, selfEdges, List.map_cons, Merge.support_cons,
      List.append_assoc] using (row.trans rest).mono room

theorem run (w : ℕ) (keys : List ℕ) :
    Runs rule .start (setup (Rank.labels w keys) []) .done
      (setup [] (Merge.support w (selfEdges keys))) (keys.length * (5 * w + 7) + 2) := by
  simpa [setup] using runAux w keys []

end IdentityRequestTape

#print axioms IdentityRequestTape.run
