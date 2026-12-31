module

public import BitTapeRecord
public import BitTapeCompile
import all BitTapeRecord
import all BitTapeCompile

@[expose] public section

/-! Decode the cell payloads of a materialized ledger. The three-bit
encoding reserves invalid codes. An invalid payload never releases output. -/
namespace MaterializedLedgerDecode

open BitTape

inductive Tape where
  | source | reverse | output
  deriving DecidableEq

instance : Fintype Tape := ⟨{.source, .reverse, .output}, by intro i; cases i <;> simp⟩

inductive PC where
  | start | header | read | next (a : Bool) | last (a b : Bool) | rewind | done | bad
  deriving DecidableEq

instance : Fintype PC where
  elems := {.start, .header, .read, .next false, .next true,
    .last false false, .last false true, .last true false, .last true true, .rewind, .done, .bad}
  complete i := by
    cases i
    case next a => cases a <;> simp
    case last a b => cases a <;> cases b <;> simp
    all_goals simp

def bank {A : Type} (source reverse output : A) : Tape → A
  | .source => source
  | .reverse => reverse
  | .output => output

def encodeCell : Cell → List Bool
  | .bit false => [false, false, false]
  | .bit true => [false, false, true]
  | .mark => [false, true, false]
  | .sep => [false, true, true]
  | .last => [true, false, false]

def decodeCell : Bool → Bool → Bool → Option Cell
  | false, false, b => some (.bit b)
  | false, true, false => some .mark
  | false, true, true => some .sep
  | true, false, false => some .last
  | _, _, _ => none

def encodePayload (cells : List Cell) : List Bool := cells.flatMap encodeCell

def rule : Rule Tape Cell PC
  | .start, v =>
    (if (v .source).isNone then .rewind else .header, fun _ => .stay)
  | .header, v =>
    match v .source with
    | some .sep => (.read, bank .pop .stay .stay)
    | some _ => (.header, bank .pop .stay .stay)
    | none => (.bad, fun _ => .stay)
  | .read, v =>
    match v .source with
    | some .last => (.start, bank .pop .stay .stay)
    | some (.bit a) => (.next a, bank .pop .stay .stay)
    | _ => (.bad, fun _ => .stay)
  | .next a, v =>
    match v .source with
    | some (.bit b) => (.last a b, bank .pop .stay .stay)
    | _ => (.bad, fun _ => .stay)
  | .last a b, v =>
    match v .source with
    | some (.bit c) => match decodeCell a b c with
      | some cell => (.read, bank .pop (.push cell) .stay)
      | none => (.bad, fun _ => .stay)
    | _ => (.bad, fun _ => .stay)
  | .rewind, v =>
    match v .reverse with
    | some c => (.rewind, bank .stay .pop (.push c))
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)
  | .bad, _ => (.bad, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

private theorem skipHeader (prefixTape rest reverse : List Cell) (valid : .sep ∉ prefixTape) :
    Runs rule .header (bank (prefixTape ++ .sep :: rest) reverse []) .read
      (bank rest reverse []) (prefixTape.length + 1) := by
  induction prefixTape with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c cs ih =>
    have tick : Runs rule .header (bank ((c :: cs) ++ .sep :: rest) reverse []) .header
      (bank (cs ++ .sep :: rest) reverse []) 1 := by
      cases c
      all_goals first | exact Runs.one rfl (by intro i; cases i <;> rfl) | simp at valid
    have tail := ih (fun bad => valid (List.mem_cons_of_mem _ bad))
    exact (tick.trans tail).mono (by simp; omega)

private theorem readCode (cell : Cell) (rest reverse : List Cell) :
    Runs rule .read (bank (bits (encodeCell cell) ++ rest) reverse []) .read
      (bank rest (cell :: reverse) []) 3 := by
  have emit (a b c : Bool) (decoded : decodeCell a b c = some cell) :
      Runs rule .read (bank (.bit a :: .bit b :: .bit c :: rest) reverse []) .read
        (bank rest (cell :: reverse) []) 3 := by
    have first : Runs rule .read (bank (.bit a :: .bit b :: .bit c :: rest) reverse []) (.next a)
        (bank (.bit b :: .bit c :: rest) reverse []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have second : Runs rule (.next a) (bank (.bit b :: .bit c :: rest) reverse []) (.last a b)
        (bank (.bit c :: rest) reverse []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have third : Runs rule (.last a b) (bank (.bit c :: rest) reverse []) .read
        (bank rest (cell :: reverse) []) 1 := by
      apply Runs.one
      · simp [rule, peek, bank, decoded]
      · intro i; cases i <;> simp [rule, peek, bank, decoded, Cmd.act]
    exact (first.trans second).trans third
  cases cell with
  | bit b => cases b <;> first | exact emit false false false rfl | exact emit false false true rfl
  | mark => exact emit false true false rfl
  | sep => exact emit false true true rfl
  | last => exact emit true false false rfl

private theorem readPayload (cells rest reverse : List Cell) :
    Runs rule .read (bank (bits (encodePayload cells) ++ .last :: rest) reverse []) .start
      (bank rest (cells.reverse ++ reverse) []) (3 * cells.length + 1) := by
  induction cells generalizing reverse with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c cs ih =>
    have first := readCode c (bits (encodePayload cs) ++ .last :: rest) reverse
    have more := first.trans (ih (c :: reverse))
    simpa only [encodePayload, List.flatMap_cons, bits, List.map_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.length_cons, Nat.mul_add, Nat.mul_one,
      Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using more

private theorem flush (reverse out : List Cell) :
    Runs rule .rewind (bank [] reverse out) .done (bank [] [] (reverse.reverse ++ out))
      (reverse.length + 1) := by
  induction reverse generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c rest ih =>
    have tick : Runs rule .rewind (bank [] (c :: rest) out) .rewind (bank [] rest (c :: out)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using tick.trans (ih (c :: out))

def frame (w : ℕ) (rows : List (ℕ × List Cell)) : List Cell :=
  input w (rows.map fun r => (r.1, encodePayload r.2))

private theorem frame_cons (w k : ℕ) (cells : List Cell) (rows : List (ℕ × List Cell)) :
    frame w ((k, cells) :: rows) =
      (bits (low k w) ++ [.mark]) ++ .sep :: (bits (encodePayload cells) ++ .last :: frame w rows) := by
  simp [frame, input, block, stage, pack, bits, low, high, digits, List.append_assoc]

def steps (w : ℕ) : List (ℕ × List Cell) → ℕ
  | [] => 2
  | (_, cells) :: rest => w + 4 * cells.length + 4 + steps w rest

private theorem decode_aux (w : ℕ) (rows : List (ℕ × List Cell)) (reverse : List Cell) :
    Runs rule .start (bank (frame w rows) reverse []) .done
      (bank [] [] (reverse.reverse ++ rows.flatMap Prod.snd)) (steps w rows + reverse.length) := by
  induction rows generalizing reverse with
  | nil =>
    have tick : Runs rule .start (bank [] reverse []) .rewind (bank [] reverse []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have cost : 1 + (reverse.length + 1) ≤ 2 + reverse.length := by omega
    simpa [frame, input, block, steps] using (tick.trans (flush reverse [])).mono cost
  | cons item rows ih =>
    obtain ⟨k, cells⟩ := item
    let label := bits (low k w) ++ [.mark]
    let rest := bits (encodePayload cells) ++ .last :: frame w rows
    have labelSafe : .sep ∉ label := by simp [label, bits]
    have labelLength : label.length = w + 1 := by simp [label, bits, low]
    have tick : Runs rule .start (bank (label ++ .sep :: rest) reverse []) .header
        (bank (label ++ .sep :: rest) reverse []) 1 := by
      apply Runs.one
      · simp [rule, peek, bank, label]
      · intro i; cases i <;> simp [rule, peek, bank, label, Cmd.act]
    have pre := skipHeader label rest reverse labelSafe
    have data := readPayload cells (frame w rows) reverse
    have tail := ih (cells.reverse ++ reverse)
    rw [List.reverse_append, List.reverse_reverse, List.length_append, List.length_reverse] at tail
    rw [frame_cons]
    have all := (((tick.trans pre).trans data).trans tail)
    rw [labelLength] at all
    have bound : 1 + (w + 1 + 1) + (3 * cells.length + 1) +
        (steps w rows + (cells.length + reverse.length)) ≤ steps w ((k, cells) :: rows) + reverse.length := by
      simp only [steps]
      omega
    simpa only [label, rest, List.flatMap_cons, List.append_assoc] using all.mono bound

theorem run (w : ℕ) (rows : List (ℕ × List Cell)) :
    Runs rule .start (bank (frame w rows) [] []) .done
      (bank [] [] (rows.flatMap Prod.snd)) (steps w rows) := by
  simpa using decode_aux w rows []

end MaterializedLedgerDecode

#print axioms MaterializedLedgerDecode.run
