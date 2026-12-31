module

public import AnchorBandBody
public import RelaxedTerminalQueueCm
public import BitTapeModUpdate
public import BitTapePackDemandOrder
import all BitTapeModUpdate
import all BitTapePackDemandOrder

public section

/-! Encode the exact output of the band request dictionary as physical
terminal requests, retaining each original fixed-width ledger address. -/
namespace TerminalKeyFramesCm

open BitTape
open BitTape.Rect (stripHigh trim)
open TerminalLedgerCm (address)
open RelaxedTerminalQueueCm (label records)

set_option autoImplicit false
set_option maxHeartbeats 1800000

private inductive Tape where
  | source | number | address | frame | reverse | output
  deriving DecidableEq

private instance : Fintype Tape :=
  ⟨{.source, .number, .address, .frame, .reverse, .output}, by intro i; cases i <;> simp⟩

private inductive Phase where
  | start | take | addressLast | addressSep | addressMark | addressCopy
  | labelLast | labelNil | numberNil | trim | encode | secondTrue | interior | pairStart
  | save | rewind | done
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.start, .take, .addressLast, .addressSep, .addressMark, .addressCopy,
    .labelLast, .labelNil, .numberNil, .trim, .encode, .secondTrue, .interior, .pairStart,
    .save, .rewind, .done}, by intro i; cases i <;> simp⟩

private def bank {A : Type} (source number address frame reverse output : A) : Tape → A
  | .source => source
  | .number => number
  | .address => address
  | .frame => frame
  | .reverse => reverse
  | .output => output

private def rule : Rule Tape Cell Phase
  | .start, v => (if (v .source).isSome then .take else .rewind, fun _ => .stay)
  | .take, v => match v .source with
    | some (.bit b) => (.take, bank .pop (.push (.bit b)) (.push (.bit b)) .stay .stay .stay)
    | some .last => (.addressLast, bank .pop .stay .stay .stay .stay .stay)
    | _ => (.done, fun _ => .stay)
  | .addressLast, _ => (.addressSep, bank .stay .stay .stay (.push .last) .stay .stay)
  | .addressSep, _ => (.addressMark, bank .stay .stay .stay (.push .sep) .stay .stay)
  | .addressMark, _ => (.addressCopy, bank .stay .stay .stay (.push .mark) .stay .stay)
  | .addressCopy, v => match v .address with
    | some x => (.addressCopy, bank .stay .stay .pop (.push x) .stay .stay)
    | none => (.labelLast, fun _ => .stay)
  | .labelLast, _ => (.labelNil, bank .stay .stay .stay (.push .last) .stay .stay)
  | .labelNil, _ => (.numberNil, bank .stay .stay .stay (.push (.bit true)) .stay .stay)
  | .numberNil, _ => (.trim, bank .stay .stay .stay (.push (.bit true)) .stay .stay)
  | .trim, v => match v .number with
    | some (.bit false) => (.trim, bank .stay .pop .stay .stay .stay .stay)
    | _ => (.encode, fun _ => .stay)
  | .encode, v => match v .number with
    | some (.bit b) =>
      (if b then .secondTrue else .pairStart, bank .stay .pop .stay (.push (.bit true)) .stay .stay)
    | _ => (.save, bank .stay .stay .stay (.push (.bit false)) .stay .stay)
  | .secondTrue, _ => (.interior, bank .stay .stay .stay (.push (.bit true)) .stay .stay)
  | .interior, _ => (.pairStart, bank .stay .stay .stay (.push (.bit false)) .stay .stay)
  | .pairStart, _ => (.encode, bank .stay .stay .stay (.push (.bit false)) .stay .stay)
  | .save, v => match v .frame with
    | some x => (.save, bank .stay .stay .stay .pop (.push x) .stay)
    | none => (.start, fun _ => .stay)
  | .rewind, v => match v .reverse with
    | some x => (.rewind, bank .stay .stay .stay .stay .pop (.push x))
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem stopped : Stopped rule .done := fun _ => rfl

private def work (source number address frame reverse : List Cell) : Store Tape Cell :=
  bank source number address frame reverse []

private theorem read (digits : List Bool) (rest n a rev : List Cell) :
    Runs rule .take (work (bits digits ++ .last :: rest) n a [] rev) .addressLast
      (work rest (bits digits.reverse ++ n) (bits digits.reverse ++ a) [] rev) (digits.length + 1) := by
  induction digits generalizing n a with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b digits ih =>
    have tick : Runs rule .take (work (bits (b :: digits) ++ .last :: rest) n a [] rev) .take
        (work (bits digits ++ .last :: rest) (.bit b :: n) (.bit b :: a) [] rev) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [bits, List.reverse_cons, List.map_append, List.append_assoc, Nat.add_assoc, Nat.add_comm]
      using tick.trans (ih (.bit b :: n) (.bit b :: a))

private theorem copyAddress (rest n a frame rev : List Cell) :
    Runs rule .addressCopy (work rest n a frame rev) .labelLast
      (work rest n [] (a.reverse ++ frame) rev) (a.length + 1) := by
  induction a generalizing frame with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x a ih =>
    have tick : Runs rule .addressCopy (work rest n (x :: a) frame rev) .addressCopy
        (work rest n a (x :: frame) rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm] using
      tick.trans (ih (x :: frame))

private theorem addressHeader (rest n a rev : List Cell) :
    Runs rule .addressLast (work rest n a [] rev) .labelLast
      (work rest n [] (a.reverse ++ [.mark, .sep, .last]) rev) (a.length + 4) := by
  have e₁ : Runs rule .addressLast (work rest n a [] rev) .addressSep
      (work rest n a [.last] rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
  have e₂ : Runs rule .addressSep (work rest n a [.last] rev) .addressMark
      (work rest n a [.sep, .last] rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
  have e₃ : Runs rule .addressMark (work rest n a [.sep, .last] rev) .addressCopy
      (work rest n a [.mark, .sep, .last] rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
  exact (((e₁.trans e₂).trans e₃).trans (copyAddress rest n a _ rev)).mono (by omega)

private theorem delimiters (rest n frame rev : List Cell) :
    Runs rule .labelLast (work rest n [] frame rev) .trim
      (work rest n [] (.bit true :: .bit true :: .last :: frame) rev) 3 := by
  have e₁ : Runs rule .labelLast (work rest n [] frame rev) .labelNil
      (work rest n [] (.last :: frame) rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
  have e₂ : Runs rule .labelNil (work rest n [] (.last :: frame) rev) .numberNil
      (work rest n [] (.bit true :: .last :: frame) rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
  have e₃ : Runs rule .numberNil (work rest n [] (.bit true :: .last :: frame) rev) .trim
      (work rest n [] (.bit true :: .bit true :: .last :: frame) rev) 1 :=
    Runs.one rfl (by intro i; cases i <;> rfl)
  exact (e₁.trans e₂).trans e₃

private theorem trimRun (rest frame rev : List Cell) (digits : List Bool) :
    Runs rule .trim (work rest (bits digits) [] frame rev) .encode
      (work rest (bits (stripHigh digits)) [] frame rev) (digits.length + 1) := by
  induction digits with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b digits ih =>
    cases b
    · have tick : Runs rule .trim (work rest (bits (false :: digits)) [] frame rev) .trim
          (work rest (bits digits) [] frame rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
      simpa only [stripHigh, List.length_cons, Nat.add_left_comm] using tick.trans ih
    · have tick : Runs rule .trim (work rest (bits (true :: digits)) [] frame rev) .encode
          (work rest (bits (true :: digits)) [] frame rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
      exact tick.mono (by simp)

private def glyph (b : Bool) : List Cell :=
  if b then [.bit false, .bit false, .bit true, .bit true] else [.bit false, .bit true]

private theorem encodeDigit (rest frame rev : List Cell) (b : Bool) (digits : List Bool) :
    Runs rule .encode (work rest (bits (b :: digits)) [] frame rev) .encode
      (work rest (bits digits) [] (glyph b ++ frame) rev) 4 := by
  let next := bits digits
  cases b
  · have e₁ : Runs rule .encode (work rest (bits (false :: digits)) [] frame rev) .pairStart
        (work rest next [] (.bit true :: frame) rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    have e₂ : Runs rule .pairStart (work rest next [] (.bit true :: frame) rev) .encode
        (work rest next [] (.bit false :: .bit true :: frame) rev) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact (e₁.trans e₂).mono (by decide)
  · have e₁ : Runs rule .encode (work rest (bits (true :: digits)) [] frame rev) .secondTrue
        (work rest next [] (.bit true :: frame) rev) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    have e₂ : Runs rule .secondTrue (work rest next [] (.bit true :: frame) rev) .interior
        (work rest next [] (.bit true :: .bit true :: frame) rev) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have e₃ : Runs rule .interior (work rest next [] (.bit true :: .bit true :: frame) rev) .pairStart
        (work rest next [] (.bit false :: .bit true :: .bit true :: frame) rev) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have e₄ : Runs rule .pairStart (work rest next [] (.bit false :: .bit true :: .bit true :: frame) rev)
        .encode (work rest next [] (.bit false :: .bit false :: .bit true :: .bit true :: frame) rev) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact ((e₁.trans e₂).trans e₃).trans e₄

private theorem encodeRun (rest frame rev : List Cell) (digits : List Bool) :
    Runs rule .encode (work rest (bits digits) [] frame rev) .save
      (work rest [] [] (.bit false :: (digits.reverse.flatMap glyph ++ frame)) rev)
      (4 * digits.length + 1) := by
  induction digits generalizing frame with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b digits ih =>
    have step := (encodeDigit rest frame rev b digits).trans (ih (glyph b ++ frame))
    simpa [List.reverse_cons, List.flatMap_append, List.append_assoc, Nat.mul_succ,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step

private theorem save (rest frame rev : List Cell) :
    Runs rule .save (work rest [] [] frame rev) .start (work rest [] [] [] (frame.reverse ++ rev))
      (frame.length + 1) := by
  induction frame generalizing rev with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x frame ih =>
    have tick : Runs rule .save (work rest [] [] (x :: frame) rev) .save
        (work rest [] [] frame (x :: rev)) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm] using
      tick.trans (ih (x :: rev))

private theorem rewind (rev output : List Cell) :
    Runs rule .rewind (bank [] [] [] [] rev output) .done
      (bank [] [] [] [] [] (rev.reverse ++ output)) (rev.length + 1) := by
  induction rev generalizing output with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x rev ih =>
    have tick : Runs rule .rewind (bank [] [] [] [] (x :: rev) output) .rewind
        (bank [] [] [] [] rev (x :: output)) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm] using
      tick.trans (ih (x :: output))

private theorem tapeBits (digits : List Bool) :
    TreeIO.tape (BitXCode.T.bits digits) = digits.flatMap glyph ++ [.bit true] := by
  induction digits with
  | nil => rfl
  | cons b digits ih =>
    cases b <;> simp [BitXCode.T.bits, TreeIO.tape, TreeIO.word, BitXCode.T.bit, bits, glyph,
      ← ih]

private theorem strip_le (digits : List Bool) : (stripHigh digits).length ≤ digits.length := by
  induction digits with
  | nil => exact le_rfl
  | cons b digits ih =>
    cases b
    · exact ih.trans (Nat.le_succ _)
    · exact le_rfl

private def item (w p : ℕ) : List Cell := BitTape.Packing.segment (label p) ++ address w p ++ [.last]

private theorem itemLen {w p : ℕ} (fits : p < 2 ^ w) : (item w p).length ≤ 5 * w + 7 := by
  have digit := Nat.size_le.mpr fits
  have width := Genus.width_num p
  simp only [item, BitTape.Packing.segment, address, label, List.length_append, List.length_cons,
    List.length_nil, TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width, bits, List.length_map,
    low, digits_length]
  omega

private theorem frameEq {w p : ℕ} (fits : p < 2 ^ w) :
    (.bit false :: (stripHigh (low p w).reverse).reverse.flatMap glyph ++
      [.bit true, .bit true, .last] ++ address w p ++ [.last]) = item w p := by
  have canonical : trim (low p w) = BitXHeap.encode p.size p := by
    rw [Rect.trim_eq, Mod.Update.low_eq, BitXHeap.value_encode fits]
  unfold trim at canonical
  rw [canonical]
  rw [item, BitTape.Packing.segment, label, BitXCode.num_eq]
  have pairTape (x y : BitXCode.T) :
      TreeIO.tape (.pair x y) = .bit false :: (TreeIO.tape x ++ TreeIO.tape y) := by
    simp [TreeIO.tape, TreeIO.word, bits]
  rw [pairTape, tapeBits]
  simp [List.append_assoc, show TreeIO.tape .nil = [.bit true] from rfl]

private theorem step {w p : ℕ} (fits : p < 2 ^ w) (rest rev : List Cell) :
    Runs rule .start (work (Rank.label w p ++ rest) [] [] [] rev) .start
      (work rest [] [] [] ((item w p).reverse ++ rev)) (12 * w + 24) := by
  let digits := low p w
  let line := address w p ++ [.last]
  have e : Runs rule .start (work (Rank.label w p ++ rest) [] [] [] rev) .take
      (work (bits digits ++ .last :: rest) [] [] [] rev) 1 := by
    apply Runs.one
    · simp [rule, peek, work, bank, Rank.label]
    · intro i; cases i <;> simp [rule, peek, work, bank, Rank.label, digits, Cmd.act]
  have a := read digits rest [] [] rev
  simp only [List.append_nil] at a
  have b := addressHeader rest (bits digits.reverse) (bits digits.reverse) rev
  have reversed : (bits digits.reverse).reverse ++ [.mark, .sep, .last] = line := by
    simp [line, address, digits, bits, List.map_reverse, List.append_assoc]
  rw [reversed] at b
  have d := delimiters rest (bits digits.reverse) line rev
  have t := trimRun rest (.bit true :: .bit true :: .last :: line) rev digits.reverse
  have n := encodeRun rest (.bit true :: .bit true :: .last :: line) rev (stripHigh digits.reverse)
  have encoded : (.bit false :: ((stripHigh digits.reverse).reverse.flatMap glyph ++
      .bit true :: .bit true :: .last :: line)) = item w p := by
    simpa [digits, line, List.append_assoc] using frameEq fits
  rw [encoded] at n
  have whole := (((((e.trans a).trans b).trans d).trans t).trans n).trans (save rest (item w p) rev)
  have digitsLen : digits.length = w := by simp [digits, low]
  have trimLen := strip_le digits.reverse
  have itemBound := itemLen fits
  simp only [List.length_reverse, bits, List.length_map, digitsLen] at whole trimLen
  exact whole.mono (by omega)

private theorem recordsLen (w : ℕ) (ps : List ℕ) (fits : ∀ p ∈ ps, p < 2 ^ w) :
    (records w ps).length ≤ ps.length * (5 * w + 7) := by
  induction ps with
  | nil => simp [records]
  | cons p ps ih =>
    have h := itemLen (fits p List.mem_cons_self)
    have t := ih (fun q mem => fits q (List.mem_cons_of_mem _ mem))
    change (item w p ++ records w ps).length ≤ _
    rw [List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem items (w : ℕ) (ps : List ℕ) (fits : ∀ p ∈ ps, p < 2 ^ w) (rev : List Cell) :
    Runs rule .start (work (Rank.labels w ps) [] [] [] rev) .start
      (work [] [] [] [] ((records w ps).reverse ++ rev)) (ps.length * (12 * w + 24)) := by
  induction ps generalizing rev with
  | nil =>
    simp only [Rank.labels, records, List.flatMap_nil, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_mul]
    exact Runs.refl _ _
  | cons p ps ih =>
    have first := step (fits p List.mem_cons_self) (Rank.labels w ps) rev
    have later := ih (fun q mem => fits q (List.mem_cons_of_mem _ mem)) ((item w p).reverse ++ rev)
    change Runs rule .start (work (Rank.label w p ++ Rank.labels w ps) [] [] [] rev) .start
      (work [] [] [] [] ((item w p ++ records w ps).reverse ++ rev)) _
    simpa [List.reverse_append, List.append_assoc, Nat.succ_mul, Nat.add_comm] using first.trans later

private def link : Link Tape Packing.Once.Port where
  toSlot | .source => some .out | .output => some .x | _ => none
  fromSlot | .out => some .source | .x => some .output
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block : Block Packing.Once.Port := link.call rule .start .done stopped

@[expose] def price (w n : ℕ) : ℕ := n * (12 * w + 24) + 1 + (n * (5 * w + 7) + 1)

theorem run (w : ℕ) (ps : List ℕ) (fits : ∀ p ∈ ps, p < 2 ^ w) :
    block.Exec (Packing.Once.bank [] (Rank.labels w ps)) (Packing.Once.bank (records w ps) [])
      (price w ps.length) := by
  have rows := items w ps fits []
  rw [List.append_nil] at rows
  have pivot : Runs rule .start (work [] [] [] [] (records w ps).reverse) .rewind
      (work [] [] [] [] (records w ps).reverse) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
  have finish := rewind (records w ps).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at finish
  have total := ((rows.trans pivot).trans finish).mono
    (Nat.add_le_add_left (Nat.add_le_add_right (recordsLen w ps fits) 1) _)
  exact link.invoke stopped total (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i h; cases i <;> cases h)

/-- Read the terminal band's existing request stream, deduplicate its
keys with Brown's dictionary, and produce the queue's exact input format. -/
theorem from_requests (requests : List (List ℕ)) :
    let w := AnchorBandBody.codeWidth requests
    let primes := AnchorBandBody.keys requests
    (Packing.Demand.Dictionary.program.seq block).Exec
      (Packing.Once.bank (Rank.zeros w) (Packing.Emit.stream w requests 0))
      (Packing.Once.bank (records w primes) [])
      (Packing.Demand.Dictionary.cost w (Packing.Emit.pairs requests 0).length + 1 + price w primes.length) := by
  intro w primes
  exact (Packing.Demand.Dictionary.exec requests).seq
    (run w primes (fun p mem => Packing.Demand.Dictionary.keys_fit requests p mem))

end TerminalKeyFramesCm

#print axioms TerminalKeyFramesCm.run
#print axioms TerminalKeyFramesCm.from_requests
