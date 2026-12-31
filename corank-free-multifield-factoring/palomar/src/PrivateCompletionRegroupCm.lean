module

public import PrivateRadixQueriesCm
public import BitTapeZeroBits
import all BitTapeZeroBits

public section

/-! Read positional Lookup replies, detecting omitted factor tickets.
A boundary reply publishes the accumulated status of its own row. -/
noncomputable section
namespace PrivateCompletionRegroupCm

open BitTape
open BitTape.Zero (bump bump_low)

set_option maxRecDepth 26000
set_option maxHeartbeats 900000

abbrev Reply := ℕ × Bool

@[expose] def replies (w : ℕ) (rs : List Reply) : List Cell :=
  BitTape.output w (rs.map (fun p => (p.1, [p.2])))

@[expose] def decoded (w : ℕ) (next : ℕ) (good : Bool) : List Reply → List Bool
  | [] => []
  | (ticket, stop)::rs =>
    let complete := good && (low ticket w == low next w)
    if stop then complete :: decoded w (ticket+1) true rs else decoded w (ticket+1) complete rs

inductive Tape where
  | replies | counter | current | next | mask | output
  deriving DecidableEq

@[expose] instance : Fintype Tape :=
  ⟨{.replies,.counter,.current,.next,.mask,.output}, by intro i; cases i <;> simp⟩

private inductive Phase where
  | tag (good : Bool)
  | load (good : Bool)
  | compare (good carry : Bool)
  | rewind (good : Bool)
  | value (good : Bool)
  | finish (good marker : Bool)
  | done
  deriving Fintype, DecidableEq

@[expose] def bank (reply counter current next mask output : List Cell) : Store Tape Cell
  | .replies => reply
  | .counter => counter
  | .current => current
  | .next => next
  | .mask => mask
  | .output => output

private def command (reply counter current next mask : Cmd Cell) : Tape → Cmd Cell
  | .replies => reply
  | .counter => counter
  | .current => current
  | .next => next
  | .mask => mask
  | .output => .stay

private def idle : Tape → Cmd Cell := fun _ => .stay

private def rule : Rule Tape Cell Phase
  | .tag good, v =>
    if v .replies = some .mark then (.load good, command .pop .stay .stay .stay .stay)
    else (.done, idle)
  | .load good, v =>
    match v .replies with
    | some (.bit b) => (.load good, command .pop .stay (.push (.bit b)) .stay .stay)
    | some .sep => (.compare good true, command .pop .stay .stay .stay .stay)
    | _ => (.done, idle)
  | .compare good carry, v =>
    match v .current, v .counter with
    | some (.bit b), some (.bit old) =>
      (.compare (good && (b == old)) (b && carry), command .stay .pop .pop (.push (.bit (b != carry))) .stay)
    | none, none => (.rewind good, idle)
    | _, _ => (.done, idle)
  | .rewind good, v =>
    match v .next with
    | some c => (.rewind good, command .stay (.push c) .stay .pop .stay)
    | none => (.value good, idle)
  | .value good, v =>
    match v .replies with
    | some (.bit marker) => (.finish good marker, command .pop .stay .stay .stay .stay)
    | _ => (.done, idle)
  | .finish good marker, v =>
    if v .replies = some .last then
      (.tag (marker || good), command .pop .stay .stay .stay (if marker then .push (.bit good) else .stay))
    else (.done, idle)
  | .done, _ => (.done, idle)

private theorem stopped : Stopped rule .done := fun _ => rfl

private def phase := (Sweep.identity Tape).call rule (.tag true) .done stopped

private def rotateLink : Link Bool Tape where
  toSlot | false => some .mask | true => some .output
  fromSlot | .mask => some false | .output => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block := phase.seq (rotateLink.subcall PrivateRowChronologyCm.flush)

private theorem loaded (word : List Bool) (good : Bool) (rest counter current rev : List Cell) :
    Runs rule (.load good) (bank (bits word ++ .sep :: rest) counter current [] rev [])
      (.compare good true) (bank rest counter ((bits word).reverse ++ current) [] rev []) (word.length+1) := by
  induction word generalizing current with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons b bs ih =>
    have step : Runs rule (.load good) (bank (bits (b::bs) ++ .sep :: rest) counter current [] rev [])
        (.load good) (bank (bits bs ++ .sep :: rest) counter (.bit b :: current) [] rev []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    have read := step.trans (ih (.bit b :: current))
    simpa only [bits, List.map_cons, List.reverse_cons, List.singleton_append, List.append_assoc,
      List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using read

private theorem compared (a b : List Bool) (same : a.length = b.length) (good carry : Bool)
    (rest accum rev : List Cell) :
    Runs rule (.compare good carry) (bank rest (bits b) (bits a) accum rev [])
      (.rewind (good && (a == b))) (bank rest [] [] ((bits (bump carry a)).reverse ++ accum) rev []) (a.length+1) := by
  induction a generalizing b good carry accum with
  | nil =>
    cases b with
    | nil =>
      cases good <;> exact .one rfl (by intro i; cases i <;> rfl)
    | cons x xs => simp at same
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      have lengthEq : xs.length = ys.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using same
      have step : Runs rule (.compare good carry) (bank rest (bits (y::ys)) (bits (x::xs)) accum rev [])
          (.compare (good && (x == y)) (x && carry))
          (bank rest (bits ys) (bits xs) (.bit (x != carry)::accum) rev []) 1 :=
        .one rfl (by intro i; cases i <;> rfl)
      have read := step.trans (ih ys lengthEq (good && (x == y)) (x && carry) (.bit (x != carry)::accum))
      simpa only [List.cons_beq_cons, Bool.and_assoc, bump, bits, List.map_cons, List.reverse_cons,
        List.singleton_append, List.append_assoc, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using read

private theorem rewound (good : Bool) (rest counter written rev : List Cell) :
    Runs rule (.rewind good) (bank rest counter [] written rev [])
      (.value good) (bank rest (written.reverse ++ counter) [] [] rev []) (written.length+1) := by
  induction written generalizing counter with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c cs ih =>
    have step : Runs rule (.rewind good) (bank rest counter [] (c::cs) rev [])
        (.rewind good) (bank rest (c::counter) [] cs rev []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    have read := step.trans (ih (c::counter))
    simpa only [List.reverse_cons, List.singleton_append, List.append_assoc, List.length_cons,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using read

private theorem replyFrame (w ticket : ℕ) (marker : Bool) :
    BitTape.ready w (ticket,[marker]) = .mark :: (bits (high ticket w) ++ [.sep,.bit marker,.last]) := by
  simp [BitTape.ready, BitTape.stage, BitTape.pack, bits, digits]

private theorem one (w ticket expected : ℕ) (marker good : Bool) (rest rev : List Cell) :
    let hit := good && (low ticket w == low expected w)
    Runs rule (.tag good) (bank (BitTape.ready w (ticket,[marker]) ++ rest) (bits (low expected w)) [] [] rev [])
      (.tag (marker || hit)) (bank rest (bits (low (ticket+1) w)) [] []
        (if marker then .bit hit::rev else rev) []) (3*w+6) := by
  intro hit
  let tail := .bit marker :: .last :: rest
  let body := bits (high ticket w) ++ .sep :: tail
  have frame : (BitTape.ready w (ticket,[marker]) ++ rest) = .mark::body := by
    rw [replyFrame]
    simp only [List.cons_append, List.append_assoc, body, tail, List.nil_append]
  rw [frame]
  have first : Runs rule (.tag good) (bank (.mark::body) (bits (low expected w)) [] [] rev [])
      (.load good) (bank body (bits (low expected w)) [] [] rev []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have read := loaded (high ticket w) good tail (bits (low expected w)) [] rev
  have undo : (bits (high ticket w)).reverse = bits (low ticket w) := by simp [bits, high, List.map_reverse]
  rw [undo, List.append_nil, show (high ticket w).length = w by simp [high,low]] at read
  have comparison := compared (low ticket w) (low expected w) (by simp [low]) good true tail [] rev
  rw [bump_low, Bool.toNat_true, List.append_nil, show (low ticket w).length = w by simp [low]] at comparison
  have restore := rewound hit tail [] ((bits (low (ticket+1) w)).reverse) rev
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, show (bits (low (ticket+1) w)).length = w by simp [bits,low]] at restore
  have seen : Runs rule (.value hit) (bank tail (bits (low (ticket+1) w)) [] [] rev [])
      (.finish hit marker) (bank (.last::rest) (bits (low (ticket+1) w)) [] [] rev []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have next : Runs rule (.finish hit marker) (bank (.last::rest) (bits (low (ticket+1) w)) [] [] rev [])
      (.tag (marker || hit)) (bank rest (bits (low (ticket+1) w)) [] [] (if marker then .bit hit::rev else rev) []) 1 :=
    .one rfl (by intro i; cases marker <;> cases i <;> rfl)
  exact (((((first.trans read).trans comparison).trans restore).trans seen).trans next).mono (by omega)

private theorem walk (w next : ℕ) (good : Bool) (rs : List Reply) (rev : List Cell) :
    ∃ last, Runs rule (.tag good) (bank (replies w rs) (bits (low next w)) [] [] rev [])
      .done (bank [] (bits (low last w)) [] [] ((bits (decoded w next good rs)).reverse ++ rev) [])
      (rs.length*(3*w+6)+1) := by
  induction rs generalizing next good rev with
  | nil =>
    have stop : Runs rule (.tag good) (bank [] (bits (low next w)) [] [] rev [])
        .done (bank [] (bits (low next w)) [] [] rev []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact ⟨next, by simpa [replies, BitTape.output, BitTape.block, decoded, bits] using stop⟩
  | cons r rs ih =>
    rcases r with ⟨ticket,marker⟩
    let hit := good && (low ticket w == low next w)
    let push := if marker then .bit hit :: rev else rev
    obtain ⟨last, later⟩ := ih (ticket+1) (marker || hit) push
    have step := one w ticket next marker good (replies w rs) rev
    have total := step.trans later
    refine ⟨last, ?_⟩
    cases marker <;> simpa only [replies, BitTape.output, BitTape.block, BitTape.ready, decoded, hit, push,
      bits, List.map_cons, List.flatMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
      Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_false, ite_true] using total

@[expose] def input (w : ℕ) (rs : List Reply) :=
  bank (replies w rs) (bits (low 0 w)) [] [] [] []

@[expose] def output (w last : ℕ) (rs : List Reply) :=
  bank [] (bits (low last w)) [] [] [] (bits (decoded w 0 true rs))

@[expose] def price (w : ℕ) (rs : List Reply) :=
  rs.length*(3*w+6)+1+1+((decoded w 0 true rs).length+1)

theorem exec (w : ℕ) (rs : List Reply) :
    ∃ last, block.Exec (input w rs) (output w last rs) (price w rs) := by
  let answer := bits (decoded w 0 true rs)
  obtain ⟨last, reached⟩ := walk w 0 true rs []
  rw [List.append_nil] at reached
  let ready := bank [] (bits (low last w)) [] [] answer.reverse []
  have parsed := (Sweep.identity Tape).invoke stopped reached (m := input w rs) (s := ready)
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)
  have reverse := rotateLink.subrun (PrivateRowChronologyCm.flush_exec answer []) (m := ready) (s := output w last rs)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i; rfl; change answer ++ [] = answer; exact List.append_nil answer)
    (by intro i h; cases i <;> first | rfl | cases h)
  rw [show answer.length = (decoded w 0 true rs).length by simp [answer,bits]] at reverse
  exact ⟨last, parsed.seq reverse⟩

@[expose] def rowReplies : List Bool → ℕ → List Reply
  | [], i => [(i,true)]
  | b::bs, i => if b then (i,false)::rowReplies bs (i+1) else rowReplies bs (i+1)

@[expose] def rowSpan (rows : List (List Bool)) : ℕ := (rows.map (fun r => r.length+1)).sum

@[expose] def groupedReplies : List (List Bool) → ℕ → List Reply
  | [], _ => []
  | r::rs, i => rowReplies r i ++ groupedReplies rs (i+(r.length+1))

private theorem low_eq_test {w a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    (low a w == low b w) = (a == b) := by
  by_cases same : a = b
  · subst b
    simp
  · have differ : low a w ≠ low b w := by
      intro e
      rw [Mod.Update.low_eq, Mod.Update.low_eq] at e
      have h := congrArg BitXHeap.value e
      rw [BitXHeap.value_encode ha, BitXHeap.value_encode hb] at h
      exact same h
    rw [beq_eq_false_iff_ne.mpr differ, beq_eq_false_iff_ne.mpr same]

theorem decoded_row (w : ℕ) (hits : List Bool) (i expected : ℕ) (good : Bool)
    (before : expected ≤ i) (fit : i+hits.length < 2^w) (rest : List Reply) :
    decoded w expected good (rowReplies hits i ++ rest) =
      (good && (i == expected) && hits.all id) :: decoded w (i+hits.length+1) true rest := by
  induction hits generalizing i expected good with
  | nil =>
    have small : i < 2^w := by simpa using fit
    simp only [rowReplies, List.singleton_append, decoded, ite_true, List.length_nil, Nat.add_zero,
      List.all_nil, Bool.and_true, low_eq_test small (before.trans_lt small)]
  | cons found hits ih =>
    have small : i < 2^w := by omega
    have nextFit : i+1+hits.length < 2^w := by
      simp only [List.length_cons] at fit
      omega
    have countEq : i+1+hits.length+1 = i+(hits.length+1)+1 := by omega
    cases found with
    | false =>
      have nextBefore : expected ≤ i+1 := by omega
      have missed : i+1 ≠ expected := by omega
      rw [rowReplies, ite_eq_right (by decide : false ≠ true), ih (i+1) expected good nextBefore nextFit]
      simp only [List.length_cons, List.all_cons, id_eq, Bool.false_and, Bool.and_false,
        beq_eq_false_iff_ne.mpr missed, countEq]
    | true =>
      rw [rowReplies, ite_eq_left rfl]
      change decoded w expected good ((i,false)::(rowReplies hits (i+1) ++ rest)) = _
      simp only [decoded, Bool.false_eq_true, ite_false, low_eq_test small (before.trans_lt small)]
      rw [ih (i+1) (i+1) (good && (i == expected)) le_rfl nextFit]
      simp only [List.length_cons, List.all_cons, id_eq, Bool.true_and, beq_self_eq_true, Bool.and_true, countEq]

/-- A boundary marker closes each row. Any missing ticket since the
previous marker clears precisely that row's completion bit. -/
theorem decoded_groups (w : ℕ) (rows : List (List Bool)) (i : ℕ) (fit : i + rowSpan rows ≤ 2^w) :
    decoded w i true (groupedReplies rows i) = rows.map (fun hits => hits.all id) := by
  induction rows generalizing i with
  | nil => rfl
  | cons hits rest ih =>
    have total : i + (hits.length+1+rowSpan rest) ≤ 2^w := fit
    have head : i+hits.length < 2^w := by omega
    have tail : i+(hits.length+1)+rowSpan rest ≤ 2^w := by omega
    rw [groupedReplies, decoded_row w hits i i true le_rfl head]
    simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, List.map_cons, Nat.add_assoc]
    exact congrArg (List.cons _) (ih (i+(hits.length+1)) tail)

end PrivateCompletionRegroupCm

#print axioms PrivateCompletionRegroupCm.exec
#print axioms PrivateCompletionRegroupCm.decoded_groups
