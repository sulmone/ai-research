module

public import ChronologicalPrivateSlotCm
public import BitTapeCountdown
public import BitTapeDFSLoop
public import BitTapeRationalBranch
import all BitTapeCountdown
import all BitTapeDFSLoop
import all BitTapeRationalBranch

public section

/-! Apply reached completion decisions to the actual private ledger.
The output uses its original chronological framing and a physical
canonical binary count for the retained private prefix. -/
noncomputable section
namespace CompletedPrivatePrefixCm

open BitTape BitXCode BitTape.Packing

set_option maxRecDepth 26000
set_option maxHeartbeats 600000

abbrev Row := TenScreenPrivateParityCm.Row
abbrev Entry := Row × Bool

inductive Tape where
  | resident | archive | completion | count | carry
  deriving DecidableEq

@[expose] instance : Fintype Tape :=
  ⟨{.resident, .archive, .completion, .count, .carry}, by intro i; cases i <;> simp⟩

@[expose] def bank (resident archive completion : List Cell) (count : ℕ) (carry : List Cell := []) : Store Tape Cell
  | .resident => resident
  | .archive => archive
  | .completion => completion
  | .count => Compact.bin count
  | .carry => carry

@[expose] def decisionBits (entries : List Entry) : List Cell := bits (entries.map Prod.snd)

@[expose] def allRows (entries : List Entry) := entries.map Prod.fst
@[expose] def retained (entries : List Entry) := (entries.filter Prod.snd).map Prod.fst

private def flushLink : Link Bool Tape where
  toSlot | false => some .resident | true => some .archive
  fromSlot | .resident => some false | .archive => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def countLink : Link Bool Tape where
  toSlot | false => some .count | true => some .carry
  fromSlot | .count => some false | .carry => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def flush := flushLink.subcall PrivateRowChronologyCm.flush
private def advance := countLink.call Countdown.rule (.scan true) .done Countdown.stopped

private def routeCell (keep : Bool) (c : Cell) : Tape → Cmd Cell
  | .resident => if keep then .push c else .stay
  | .archive => .pop
  | _ => .stay

private def frameRule (keep : Bool) : Rule Tape Cell Bool
  | false, v => match v .archive with
    | none => (true, fun _ => .stay)
    | some c => (decide (c = .last), routeCell keep c)
  | true, _ => (true, fun _ => .stay)

private def frame (keep : Bool) :=
  (Sweep.identity Tape).call (frameRule keep) false true (fun _ => rfl)

private theorem frameRuns (keep : Bool) (w : List Cell) (clean : Cell.last ∉ w)
    (out rest decisions : List Cell) (n : ℕ) :
    Runs (frameRule keep) false (bank out (w ++ [Cell.last] ++ rest) decisions n) true
      (bank (if keep then (w ++ [Cell.last]).reverse ++ out else out) rest decisions n) (w.length+1) := by
  induction w generalizing out with
  | nil =>
    cases keep <;> exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c w ih =>
    have ne : c ≠ Cell.last := fun eq => clean (by simp [eq])
    have tailClean : Cell.last ∉ w := fun h => clean (List.mem_cons_of_mem _ h)
    let pushed := if keep then c::out else out
    have first : Runs (frameRule keep) false (bank out ((c::w) ++ [Cell.last] ++ rest) decisions n) false
        (bank pushed (w ++ [Cell.last] ++ rest) decisions n) 1 := by
      apply Runs.one
      · simp [frameRule, bank, peek, ne]
      · intro i
        cases keep <;> cases i <;> rfl
    have all := first.trans (ih tailClean pushed)
    cases keep <;> simpa only [pushed, Bool.false_eq_true, ite_false, ite_true, List.cons_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append, List.length_cons,
      Nat.add_comm 1, Nat.add_assoc] using all

private def record (row : Row) := CorrectedPrivateSurveyCm.input (.inl row)
private def segmentOf (row : Row) := Packing.segment (record row)

private theorem frame_exec (keep : Bool) (row : Row) (out rest decisions : List Cell) (n : ℕ) :
    (frame keep).Exec (bank out (segmentOf row ++ rest) decisions n)
      (bank (if keep then (segmentOf row).reverse ++ out else out) rest decisions n)
      ((segmentOf row).length) := by
  have clean : Cell.last ∉ TreeIO.tape (record row) := by simp [TreeIO.tape, bits]
  have reached := frameRuns keep (TreeIO.tape (record row)) clean out rest decisions n
  have exactFee : (segmentOf row).length = (TreeIO.tape (record row)).length+1 := by simp [segmentOf, Packing.segment]
  rw [exactFee]
  exact (Sweep.identity Tape).invoke (fun _ => rfl) reached (fun _ => rfl) (fun _ => rfl)
    (by intro i h; cases h)

private theorem increment (out rest decisions : List Cell) (n : ℕ) :
    advance.Exec (bank out rest decisions n) (bank out rest decisions (n+1))
      (2*Countdown.borrow (Countdown.code (n+1))+3) := by
  apply countLink.invoke Countdown.stopped (Countdown.up n)
  · intro b; cases b <;> rfl
  · intro b; cases b <;> rfl
  · intro b h; cases b <;> first | rfl | cases h

private def complete (v : View Tape Cell) := v .completion == some (.bit true)

private def consume (_ : View Tape Cell) : Tape → Cmd Cell
  | .completion => .pop
  | _ => .stay

private def select := Rational.Branch.choose complete ((frame true).seq advance) (frame false)

private def lap := (select.seq (Order.Control.one consume)).draw

private def frameFee (e : Entry) (n : ℕ) :=
  (segmentOf e.1).length + if e.2 then 1 + (2*Countdown.borrow (Countdown.code (n+1))+3) else 0

private def lapFee (e : Entry) (n : ℕ) := frameFee e n + 2 + 1 + 1

private theorem lap_exec (e : Entry) (out rest decisions : List Cell) (n : ℕ) :
    lap.Exec (bank out (segmentOf e.1 ++ rest) (.bit e.2 :: decisions) n)
      (bank (if e.2 then (segmentOf e.1).reverse ++ out else out) rest decisions
        (n+e.2.toNat)) [] (lapFee e n) := by
  rcases e with ⟨row, keep⟩
  cases keep with
  | false =>
    have raw := frame_exec false row out rest (.bit false :: decisions) n
    have chosen := Rational.Branch.choose_no (P := (frame true).seq advance) (cond := complete) rfl raw
    have next := Order.Control.exec consume (bank out rest (.bit false :: decisions) n)
      (bank out rest decisions n) (by intro i; cases i <;> rfl)
    simpa only [lap, select, lapFee, frameFee, Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false] using
      (chosen.seq next).draw
  | true =>
    have raw := frame_exec true row out rest (.bit true :: decisions) n
    let after := (segmentOf row).reverse ++ out
    have advanced := raw.seq (increment after rest (.bit true :: decisions) n)
    have chosen := Rational.Branch.choose_yes (D := frame false) (cond := complete) rfl advanced
    have next := Order.Control.exec consume (bank after rest (.bit true :: decisions) (n+1))
      (bank after rest decisions (n+1)) (by intro i; cases i <;> rfl)
    simpa only [lap, select, lapFee, frameFee, Bool.toNat_true, ite_true, Nat.add_assoc] using
      (chosen.seq next).draw

def scanFee : List Entry → ℕ → ℕ
  | [], _ => 0
  | e::es, n => lapFee e n + 2 + scanFee es (n+e.2.toNat)

private theorem travel (entries : List Entry) (out : List Cell) (n : ℕ) :
    lap.Travel .archive
      (bank out (ChronologicalPrivateSlotCm.privateStream (allRows entries)) (decisionBits entries) n)
      (bank ((ChronologicalPrivateSlotCm.privateStream (retained entries)).reverse ++ out) [] []
        (n + (retained entries).length)) [] (scanFee entries n) := by
  induction entries generalizing out n with
  | nil => exact Draw.Runs.refl _ _
  | cons e es ih =>
    let rest := ChronologicalPrivateSlotCm.privateStream (allRows es)
    let decisions := decisionBits es
    let next := if e.2 then (segmentOf e.1).reverse ++ out else out
    have one := lap_exec e out rest decisions n
    have nonempty : bank out (segmentOf e.1 ++ rest) (.bit e.2 :: decisions) n [] .archive ≠ [] := by
      change (segmentOf e.1 ++ rest) ≠ []
      simp [segmentOf, Packing.segment, List.append_assoc]
    have replay := (one.travel nonempty).trans (ih next (n+e.2.toNat))
    rcases e with ⟨row, keep⟩
    cases keep <;>
      simpa only [scanFee, allRows, retained, decisionBits, rest, decisions, next, Prod.snd, Prod.fst,
        List.map_cons, List.filter_cons, Bool.false_eq_true, ite_false, ite_true, Bool.toNat_false,
        Bool.toNat_true, Nat.add_zero, List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, List.nil_append, bits, List.map_cons,
        ChronologicalPrivateSlotCm.privateStream, batch, List.flatMap_cons, segmentOf, record,
        List.reverse_append, List.append_assoc] using replay

def block := flush.draw.seq (lap.again .archive)

@[expose] def input (entries : List Entry) :=
  bank (ChronologicalPrivateSlotCm.privateStream (allRows entries)).reverse [] (decisionBits entries) 0

@[expose] def output (entries : List Entry) :=
  bank (ChronologicalPrivateSlotCm.privateStream (retained entries)).reverse [] [] (retained entries).length

def price (entries : List Entry) :=
  (ChronologicalPrivateSlotCm.privateStream (allRows entries)).length + 1 + 1 + (scanFee entries 0+1)

theorem exec (entries : List Entry) : block.Exec (input entries) (output entries) [] (price entries) := by
  let raw := ChronologicalPrivateSlotCm.privateStream (allRows entries)
  let ds := decisionBits entries
  let ready := bank [] raw ds 0
  have reversed := flushLink.subrun (PrivateRowChronologyCm.flush_exec raw []) (m := input entries) (s := ready)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i; rfl; simp only [PrivateRowChronologyCm.bank, List.append_nil]; rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have wrote := (travel entries [] 0).exit rfl
  simpa only [block, flush, price, output, List.nil_append, List.append_nil, Nat.zero_add] using reversed.draw.seq wrote

end CompletedPrivatePrefixCm

#print axioms CompletedPrivatePrefixCm.exec
