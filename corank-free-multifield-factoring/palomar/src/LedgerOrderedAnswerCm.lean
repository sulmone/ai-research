module

public import LedgerBatchFeed
public import BitTapeOrderAnswer
public import BitTapePreHitMainNormalize
public import BitTapeRationalBranch
public import BitTapeCompareGuard
import all BitTapeOrderAnswer
import all BitTapePreHitMainNormalize
import all BitTapeRationalBranch
import all BitTapeCompareGuard

public section

/-! Fold a selected field ledger directly into the ordered-answer block.
An evaluated root is normalized, then compared to the rational root on
physical tapes. The ordered block's own factor and failure tags survive. -/
namespace LedgerOrderedAnswerCm

open BitTape
open BitTape.Order
open BitTape.Order.Stream (word words)
open BitTape.PreHit.Main
open BitTape.Pick.Scalar (num)
open LiteralPublicOrder (Word initial initial_length)
open BitPublicOrderClock BitPublicModularClock
open MainInternalChildLoop (Outcome)

inductive Extra where
  | ledger | factors | rational | modulus | factor | status
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.ledger, .factors, .rational, .modulus, .factor, .status}, by intro i; cases i <;> simp⟩

abbrev Tape := Lift.Slot ⊕ Extra

@[expose] def bank (v : Lift.Mem) (ledger factors rational modulus factor status : List Cell) : Store Tape Cell
  | .inl i => v i
  | .inr .ledger => ledger
  | .inr .factors => factors
  | .inr .rational => rational
  | .inr .modulus => modulus
  | .inr .factor => factor
  | .inr .status => status

private def foldLink : Link (Option Add.Port) Tape where
  toSlot
    | none => some (.inr .ledger)
    | some .x => some (.inl 3)
    | some .y => some (.inr .factors)
    | some .out => some (.inl 2)
  fromSlot
    | .inl i => if i = 3 then some (some .x) else if i = 2 then some (some .out) else none
    | .inr .ledger => some none
    | .inr .factors => some (some .y)
    | _ => none
  forward := by
    intro i j h
    cases i with
    | none => cases h; rfl
    | some i => cases i <;> cases h <;> rfl
  backward := by
    rintro (j|j) i h
    · fin_cases j <;> cases h <;> rfl
    · cases j <;> cases h <;> rfl

private def answerLink : Link Lift.Slot Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def normalizeLink : Link Loader.Reg Tape where
  toSlot
    | .modulus => some (.inl 0)
    | .points => some (.inl 5)
    | _ => none
  fromSlot
    | .inl i => if i = 0 then some .modulus else if i = 5 then some .points else none
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (j|j) i h
    · fin_cases j <;> cases h <;> rfl
    · cases h

private def compareLink : Link Compare.Port Tape where
  toSlot
    | .left => some (.inr .rational)
    | .right => some (.inl 5)
    | .modulus => some (.inr .modulus)
    | .factor => some (.inr .factor)
    | .status => some (.inr .status)
  fromSlot
    | .inl i => if i = 5 then some .right else none
    | .inr .rational => some .left
    | .inr .modulus => some .modulus
    | .inr .factor => some .factor
    | .inr .status => some .status
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (j|j) i h
    · fin_cases j <;> cases h
      rfl
    · cases j <;> cases h <;> rfl

private def compare := (normalizeLink.subcall Loader.normalize).seq
  (compareLink.subcall Compare.Guard.block)

private def rowTag (v : View Tape Cell) : Bool := v (.inl 5) == some (.bit false)
private def terminal := Rational.Branch.choose rowTag compare (Block.clear (.inr .ledger : Tape))

def block : Block Tape := ((foldLink.subcall LedgerBatchFeed.fieldProduct).seq
  (answerLink.subcall Answer.block)).seq terminal

variable {N : ℕ} [NeZero N]

@[expose] def prepared (l p v : Word) (m rational : ZMod N) (ledger : List Cell) : Store Tape Cell :=
  bank (Answer.input l p v m) ledger [] (num N.size rational.val) (num N.size N) [] []

@[expose] def answered (l p v : Word) (m rational : ZMod N) (y : Outcome N (ZMod N)) : Store Tape Cell :=
  bank (Lift.put (Answer.input l p v m) 5 (Answer.result y)) [] []
    (num N.size rational.val) (num N.size N) [] []

@[expose] def verdict (A : ℕ) (l p v : Word) (m rational : ZMod N) : Outcome N (ZMod N) → Store Tape Cell
  | .row z =>
    let ans := Compare.Guard.answer A rational z
    bank (Lift.put (Lift.put (Answer.input l p v m) 5 (num N.size z.val)) 0 []) [] []
      (num N.size rational.val) (num N.size N) ((ans.map (num N.size)).getD []) [.bit ans.isSome]
  | y => answered l p v m rational y

@[expose] def terminalPrice (rational : ZMod N) : Outcome N (ZMod N) → ℕ
  | .row z => 5*N.size + 12 + 1 + Compare.Guard.price N.size rational z + 2
  | _ => 4

private theorem terminal_exec (A : ℕ) (l p v : Word) (m rational : ZMod N) (y : Outcome N (ZMod N)) :
    terminal.Exec (answered l p v m rational y) (verdict A l p v m rational y)
      (terminalPrice rational y) := by
  cases y with
  | row z =>
    let a := Answer.input l p v m
    let plain := bank (Lift.put (Lift.put a 5 (num N.size z.val)) 0 []) [] []
      (num N.size rational.val) (num N.size N) [] []
    have normalize := normalizeLink.subrun (Loader.normalize_run (ZMod.val_lt z) [] [])
      (m := answered l p v m rational (.row z)) (s := plain)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by
        rintro (i|i) h
        · have h0 : i ≠ 0 := by intro eq; subst i; cases h
          have h5 : i ≠ 5 := by intro eq; subst i; cases h
          simp only [answered, plain, bank, Lift.put, ite_eq_right h0, ite_eq_right h5, a]
        · cases i <;> rfl)
    have gcd := compareLink.subrun (Compare.Guard.exec A (Nat.lt_size_self N) rational z)
      (m := plain) (s := verdict A l p v m rational (.row z))
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by
        rintro (i|i) h
        · rfl
        · cases i <;> first | rfl | cases h)
    have hit : rowTag (peek (answered l p v m rational (.row z))) = true := by
      change ((Order.Evaluate.enc z).head? == some (.bit false)) = true
      rw [Order.Evaluate.enc, Loader.signed]
      rfl
    exact Rational.Branch.choose_yes (cond := rowTag) hit (normalize.seq gcd)
  | failed =>
    apply Rational.Branch.choose_no (cond := rowTag) rfl
    exact Block.clear_exec (.inr .ledger : Tape) (a := []) rfl rfl (by intros; rfl)
  | factor d safe =>
    apply Rational.Branch.choose_no (cond := rowTag) rfl
    exact Block.clear_exec (.inr .ledger : Tape) (a := []) rfl rfl (by intros; rfl)

/-- Run the ordered product, Hensel answer, and guarded square comparison
with a single physical execution and a summed charge. -/
theorem exec (A addressWidth : ℕ) (records : List (ℕ × List Cell)) (l v : Word)
    (m rational : ZMod N) (factors : List Word) (big : 1 < N) (pos : 0 < l.length)
    (nonempty : ∀ q ∈ factors, q ≠ []) (serialized : records.flatMap Prod.snd = words factors) :
    let start := initial l.length 1
    let p := (productRun A l factors start).1
    let y := (answerRun A l p v m).1
    block.Exec (prepared l start v m rational (MaterializedLedgerDecode.frame addressWidth records))
      (verdict A l p v m rational y)
      (MaterializedLedgerDecode.steps addressWidth records + 1 + 36 * (productRun A l factors start).2 +
        1 + Answer.price N l.length (answerRun A l p v m).2 + 1 + terminalPrice rational y) := by
  intro start p y
  have start_ne : start ≠ [] := by
    intro e
    have size : start.length = l.length := initial_length _ _
    rw [e, List.length_nil] at size
    omega
  have width : p.length = l.length := by
    rw [show p = (productRun A l factors start).1 from rfl, product_value]
    have fold_width (s : Word) (h : s.length = l.length) (qs : List Word) :
        (qs.foldl (LiteralPublicOrder.multiply l) s).length = l.length := by
      induction qs generalizing s with
      | nil => exact h
      | cons q qs ih => exact ih _ (LiteralPublicOrder.multiply_length l s q pos)
    exact fold_width _ (initial_length _ _) _
  have fold := foldLink.subrun (LedgerBatchFeed.fieldProduct_exec addressWidth records A l start
    factors serialized pos start_ne nonempty)
    (m := prepared l start v m rational (MaterializedLedgerDecode.frame addressWidth records))
    (s := prepared l p v m rational [])
    (by
      intro i
      cases i with
      | none => rfl
      | some i => cases i <;> rfl)
    (by
      intro i
      cases i with
      | none => rfl
      | some i => cases i <;> rfl)
    (by
      rintro (i|i) h
      · have h3 : i ≠ 3 := by intro eq; subst i; cases h
        simp [prepared, bank, Answer.input, Lift.put, h3]
      · cases i <;> first | rfl | cases h)
  have answer := answerLink.subrun (Answer.exec A l p v m big pos width)
    (m := prepared l p v m rational []) (s := answered l p v m rational y)
    (by intro i; rfl) (by intro i; rfl) (by
      rintro (i|i) h
      · cases h
      · cases i <;> rfl)
  exact (fold.seq answer).seq (terminal_exec A l p v m rational y)


/-- Failure is a rejected ordered answer or a rejected physical square
comparison. An ordered factor can terminate before the comparison. -/
@[expose] def result (A : ℕ) (rational : ZMod N) : Outcome N (ZMod N) → Option ℕ
  | .row z => Compare.Guard.answer A rational z
  | .factor d _ => some d
  | .failed => none

theorem safe (A : ℕ) (rational : ZMod N) (y : Outcome N (ZMod N)) (d : ℕ)
    (hit : result A rational y = some d) : BitXHeap.Safe N d := by
  cases y with
  | failed => cases hit
  | factor e proper =>
    change some e = some d at hit
    cases hit
    exact proper
  | row z =>
    change Compare.Guard.answer A rational z = some d at hit
    unfold Compare.Guard.answer at hit
    split at hit
    · obtain ⟨e, _, eq⟩ := Option.map_eq_some_iff.mp hit
      exact eq ▸ e.property
    · cases hit

theorem row_success_square (A : ℕ) (rational z : ZMod N) (d : ℕ)
    (hit : result A rational (.row z) = some d) : rational ^ 2 = z ^ 2 := by
  by_contra never
  simp [result, Compare.Guard.answer, never] at hit

end LedgerOrderedAnswerCm

#print axioms LedgerOrderedAnswerCm.exec
#print axioms LedgerOrderedAnswerCm.safe
