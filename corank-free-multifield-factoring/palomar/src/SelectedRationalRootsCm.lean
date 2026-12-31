module

public import LedgerSelectedRowsCm
public import BitTapePickFold
public import BitTapeRationalRun
import all BitTapePickFold
import all BitTapeRationalRun
import all LedgerSelectedRowsCm

public section

/-! Select arithmetic records by the same validated binary reply, decode
those records physically, then run the checked rational or scalar fold. -/
namespace SelectedRationalRootsCm

open BitTape
open MainInternalChildLoop (Outcome)
open LiteralPublicRational (Entry)
open FifthSignedSourceWord (RationalKey)
open BitTape.Pick.Scalar (num)

@[expose] def chosen {X : Type} (xs : List X) (reply : Pick.Answer) := Pick.chosen xs (reply.getD [])

theorem chosen_map {X : Type} (f : X → List Cell) (rows : List X) (reply : Pick.Answer) :
    LedgerSelectedRowsCm.chosen (rows.map f) reply = (chosen rows reply).map f := by
  change Pick.chosen (rows.map f) (reply.getD []) = (Pick.chosen rows (reply.getD [])).map f
  generalize reply.getD [] = marks
  induction rows generalizing marks with
  | nil => rfl
  | cons a rows ih =>
    cases marks with
    | nil => rfl
    | cons m marks =>
      by_cases hit : m.2 = 1 <;> simp [Pick.chosen, hit] at ih ⊢
      all_goals rw [ih]

abbrev Tape (I : Type) := Option Pick.Stack ⊕ I

@[expose] def bank {I : Type} (selection : Store (Option Pick.Stack) Cell) (arithmetic : Store I Cell) : Store (Tape I) Cell :=
  Sum.elim selection arithmetic

private def selector {I : Type} : Link (Option Pick.Stack) (Tape I) where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def consumer {I : Type} : Link (Option I) (Tape I) where
  toSlot | none => some (.inl none) | some i => some (.inr i)
  fromSlot | .inl none => some none | .inl (some _) => none | .inr i => some (some i)
  forward := by
    rintro (_|i) j h
    · cases h; rfl
    · cases h; rfl
  backward := by rintro ((_ | j) | j) i h <;> cases h <;> rfl

def block {I : Type} [Fintype I] [DecidableEq I] (sink : I) (consume : Block I) : Block (Tape I) :=
  (selector.subcall LedgerSelectedRowsCm.block).seq (consumer.subcall (LedgerBatchFeed.feed sink consume))

@[expose] def drained (s : Store (Option Pick.Stack) Cell) : Store (Option Pick.Stack) Cell
  | none => []
  | some i => s (some i)

@[expose] def records (view : List (List Cell)) (reply : Pick.Answer) : List (ℕ × List Cell) :=
  (LedgerSelectedRowsCm.chosen view reply).map fun cs => (0, cs)

@[expose] def fee (w : ℕ) (view : List (List Cell)) (reply : Pick.Answer) (arithmetic : ℕ) : ℕ :=
  LedgerSelectedRowsCm.selectionPrice w view reply + 1 +
    (MaterializedLedgerDecode.steps 0 (records view reply) + 1 + arithmetic)

theorem selected_exec {I : Type} [Fintype I] [DecidableEq I] (sink : I) (consume : Block I)
    (w : ℕ) (view : List (List Cell)) (reply : Pick.Answer) {initial ready out : Store I Cell}
    {cost : ℕ} (blank : initial sink = []) (contents : ready sink = (LedgerSelectedRowsCm.chosen view reply).flatten)
    (same : ∀ i, i ≠ sink → initial i = ready i) (used : consume.Exec ready out cost) :
    (block sink consume).Exec (bank (LedgerSelectedRowsCm.input w view reply) initial)
      (bank (drained (LedgerSelectedRowsCm.output view reply)) out) (fee w view reply cost) := by
  have selected := selector.subrun (LedgerSelectedRowsCm.exec w view reply)
    (m := bank (LedgerSelectedRowsCm.input w view reply) initial)
    (s := bank (LedgerSelectedRowsCm.output view reply) initial)
    (by intro i; rfl) (by intro i; rfl) (by rintro (i|i) h <;> first | rfl | cases h)
  have payload : ready sink = (records view reply).flatMap Prod.snd := by
    rw [records, List.flatMap_map, show (fun cs : List Cell => ((0 : ℕ), cs).2) = id from rfl]
    have flatten (xs : List (List Cell)) : xs.flatMap id = xs.flatten := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp [ih]
    rw [flatten]
    exact contents
  have consumed := consumer.subrun (LedgerBatchFeed.feed_exec sink consume 0 (records view reply)
    blank payload same used)
    (m := bank (LedgerSelectedRowsCm.output view reply) initial)
    (s := bank (drained (LedgerSelectedRowsCm.output view reply)) out)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by rintro ((_|i)|i) h <;> first | rfl | cases h)
  exact selected.seq consumed

variable {N : ℕ} [NeZero N]

@[expose] def signedView (r : RationalKey → ZMod N) (w d : ℕ) (rows : List (List Entry)) :=
  rows.map (Rational.source r w d)

@[expose] def selectedEntries (rows : List (List Entry)) (reply : Pick.Answer) := (chosen rows reply).flatten

omit [NeZero N] in
private theorem source_append (r : RationalKey → ZMod N) (w d : ℕ) (a b : List Entry) :
    Rational.source r w d (a ++ b) = Rational.source r w d a ++ Rational.source r w d b := by
  simp [Rational.source, Rational.rows, BitTape.input, BitTape.block]

omit [NeZero N] in
theorem signed_serialized (r : RationalKey → ZMod N) (w d : ℕ) (rows : List (List Entry)) (reply : Pick.Answer) :
    (LedgerSelectedRowsCm.chosen (signedView r w d rows) reply).flatten = Rational.source r w d (selectedEntries rows reply) := by
  rw [signedView, chosen_map, selectedEntries]
  induction chosen rows reply with
  | nil => rfl
  | cons a rs ih => simp only [List.map_cons, List.flatten_cons, source_append, ih]

def publicBlock := block Rational.Port.src Rational.program

@[expose] def publicOutcome (A : ℕ) (r : RationalKey → ZMod N) (rows : List (List Entry)) (reply : Pick.Answer) :=
  (BitPublicBackendClock.rationalRun A r (selectedEntries rows reply)).1

omit [NeZero N] in
/-- Compute the public rational multiplier from selected signed entries.
The checked accumulator still returns early factors and rejected entries. -/
theorem public_exec (big : 1 < N) (A keyWidth exponentWidth replyWidth : ℕ) (r : RationalKey → ZMod N)
    (rows : List (List Entry)) (reply : Pick.Answer)
    (fit : Rational.Fit keyWidth exponentWidth (selectedEntries rows reply)) :
    let view := signedView r keyWidth exponentWidth rows
    publicBlock.Exec (bank (LedgerSelectedRowsCm.input replyWidth view reply) (Rational.ready N []))
      (bank (drained (LedgerSelectedRowsCm.output view reply)) (Rational.result (publicOutcome A r rows reply)))
      (fee replyWidth view reply (Rational.fee keyWidth exponentWidth N.size (selectedEntries rows reply).length)) := by
  intro view
  apply selected_exec Rational.Port.src Rational.program replyWidth view reply (ready :=
    Rational.ready N (Rational.source r keyWidth exponentWidth (selectedEntries rows reply)))
  · rfl
  · exact (signed_serialized r keyWidth exponentWidth rows reply).symm
  · intro i h; cases i <;> first | rfl | exact (h rfl).elim
  · exact Rational.exec big A r fit

@[expose] def scalarView (rows : List (Option (ZMod N))) := rows.map fun x =>
  BitTape.Tickets.plain N.size (x.toList.map ZMod.val)

@[expose] def selectedScalars (rows : List (Option (ZMod N))) (reply : Pick.Answer) :=
  (chosen rows reply).filterMap id

omit [NeZero N] in
theorem scalar_serialized (rows : List (Option (ZMod N))) (reply : Pick.Answer) :
    (LedgerSelectedRowsCm.chosen (scalarView rows) reply).flatten =
    BitTape.Tickets.plain N.size ((selectedScalars rows reply).map ZMod.val) := by
  rw [scalarView, chosen_map, selectedScalars]
  induction chosen rows reply with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp_all [BitTape.Tickets.plain, List.flatten_cons]

def privateBlock := block Pick.Fold.Stack.src Pick.Fold.program

@[expose] def privateRoot (a : ZMod N) (rows : List (Option (ZMod N))) (reply : Pick.Answer) :=
  a^((selectedScalars rows reply).length/2) * (selectedScalars rows reply).prod

/-- Compute Brown's private comparison root from the selected scalar
records. Missing scalar certificates must be excluded by the caller's
archive-coverage invariant. Public rows use the empty scalar record. -/
theorem private_exec (big : 1 < N) (w : ℕ) (a : ZMod N) (rows : List (Option (ZMod N))) (reply : Pick.Answer) :
    let view := scalarView rows
    privateBlock.Exec (bank (LedgerSelectedRowsCm.input w view reply)
        (Pick.Fold.bank (num N.size a.val) (num N.size N) [] []))
      (bank (drained (LedgerSelectedRowsCm.output view reply))
        (Pick.Fold.bank (num N.size a.val) (num N.size N) [] (num N.size (privateRoot a rows reply).val)))
      (fee w view reply (Pick.Fold.price N.size (selectedScalars rows reply).length)) := by
  intro view
  apply selected_exec Pick.Fold.Stack.src Pick.Fold.program w view reply (ready :=
    Pick.Fold.bank (num N.size a.val) (num N.size N)
      (BitTape.Tickets.plain N.size ((selectedScalars rows reply).map ZMod.val)) [])
  · rfl
  · exact (scalar_serialized rows reply).symm
  · intro i h; cases i <;> first | rfl | exact (h rfl).elim
  · exact Pick.Fold.run big (Nat.lt_size_self N) a (selectedScalars rows reply)

end SelectedRationalRootsCm

#print axioms SelectedRationalRootsCm.selected_exec
#print axioms SelectedRationalRootsCm.public_exec
#print axioms SelectedRationalRootsCm.private_exec
