module

public import LedgerOrderedAnswerCm
public import BitTapePreHitMainFieldLoop
public import CoefficientPrefixCm
import all BitTapePreHitMainFieldLoop

public section

/-! A stream of prepared field packets feeds the same checked Hensel
answer and running modular product. The first failed field or early factor
ends the scan. Successful fields preserve the remaining packet stream. -/
namespace MultiFieldFoldCm

open BitTape BitTape.Order BitTape.PreHit.Main
open BitTape.Order.Stream (word words)
open BitTape.Pick.Scalar (num)
open LiteralPublicOrder (Word initial initial_length)
open MainInternalChildLoop (Outcome)
open BitPublicModularClock BitPublicOrderClock

structure Packet (N : ℕ) where
  modulus : Word
  factors : List Word
  denominator : Word
  root : ZMod N
  positive : 0 < modulus.length
  nonempty : ∀ q ∈ factors, q ≠ []

@[expose] def Packet.initial {N : ℕ} (p : Packet N) := LiteralPublicOrder.initial p.modulus.length 1

@[expose] def Packet.product {N : ℕ} (p : Packet N) := OrderedProductRecovery.orderedProduct p.modulus p.factors

theorem Packet.width {N : ℕ} (p : Packet N) : p.product.length = p.modulus.length := by
  have width (s : Word) (h : s.length = p.modulus.length) (qs : List Word) :
      (qs.foldl (LiteralPublicOrder.multiply p.modulus) s).length = p.modulus.length := by
    induction qs generalizing s with
    | nil => exact h
    | cons q qs ih => exact ih _ (LiteralPublicOrder.multiply_length p.modulus s q p.positive)
  exact width _ (initial_length _ _) _

@[expose] def Packet.prefix {N : ℕ} (p : Packet N) : List Cell :=
  Params.piece (word p.initial) (Height.nat N) (Evaluate.enc p.root)
    (word p.modulus) (word p.denominator)

@[expose] def Packet.entry {N : ℕ} (p : Packet N) : List Cell := p.prefix ++ CoefficientPrefixCm.encode p.factors

@[expose] def Packet.answer {N : ℕ} (p : Packet N) (A : ℕ) : Outcome N (ZMod N) :=
  (answerRun A p.modulus p.product p.denominator p.root).1

@[expose] def Packet.cost {N : ℕ} (p : Packet N) (A : ℕ) : ℕ :=
  2 * (p.prefix.length + 4 + 1 + ((words p.factors).length + 1) + 1 +
    36 * (productRun A p.modulus p.factors p.initial).2 + 1 + Answer.price N p.modulus.length
      (answerRun A p.modulus p.product p.denominator p.root).2) + 2

@[expose] def stream {N : ℕ} (ps : List (Packet N)) : List Cell := ps.flatMap Packet.entry

private def loaded {N : ℕ} (p : Packet N) (s : List Cell) (y : List Cell) : Store Loader.Reg Cell :=
  Loader.bank s (word p.product) [] (Height.nat N) (Evaluate.enc p.root)
    (word p.modulus) (word p.denominator) y

private def foldLink : Link Add.Port Loader.Reg where
  toSlot | .x => some .key | .y => some .rows | .out => some .low
  fromSlot := Loader.bank none (some .x) (some .y) none none (some .out) none none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def answerLink : Link Lift.Slot Loader.Reg where
  toSlot i :=
    if i = 0 then some .modulus else if i = 1 then some .arg else if i = 2 then some .low
    else if i = 3 then some .key else if i = 4 then some .lead else if i = 5 then some .points else none
  fromSlot := Loader.bank none (some 3) none (some 0) (some 1) (some 2) (some 4) (some 5)
  forward := by intro i j h; fin_cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def keep := Loader.bank true false true true false false false true

private def prepare := (Loader.extract.seq CoefficientPrefixCm.block).seq (foldLink.subcall Stream.fold)
private def solve := (prepare.seq (answerLink.subcall Answer.block)).seq (Sweep.program keep)

variable {N : ℕ} [NeZero N]

private theorem solve_exec (A : ℕ) (p : Packet N) (big : 1 < N) (s : List Cell) :
    solve.Exec (Loader.plain (p.entry ++ s) [] [] [])
      (Loader.ready s [] N (Answer.result (p.answer A))) (p.cost A) := by
  have clean : Cell.sep ∉ word p.initial ∧ Cell.sep ∉ Height.nat N ∧
      Cell.sep ∉ Evaluate.enc p.root ∧ Cell.sep ∉ word p.modulus ∧ Cell.sep ∉ word p.denominator := by
    refine ⟨Stream.no_sep _, ?_, ?_, Stream.no_sep _, Stream.no_sep _⟩
    · simp [Height.nat, Stream.term_eq, bits]
    · simp [Evaluate.enc, Height.nat, Stream.term_eq, bits]
  have read := Loader.load _ _ _ _ _ (CoefficientPrefixCm.encode p.factors ++ s) [] clean
  rw [←List.append_assoc] at read
  change Loader.extract.Exec (Loader.plain (p.entry ++ s) [] [] [])
    (Loader.bank (CoefficientPrefixCm.encode p.factors ++ s) (word p.initial) [] (Height.nat N)
      (Evaluate.enc p.root) (word p.modulus) (word p.denominator) []) (p.prefix.length+4) at read
  have readFactors := CoefficientPrefixCm.exec s (word p.initial) (Height.nat N) (Evaluate.enc p.root)
    (word p.modulus) (word p.denominator) [] p.factors
  have seed : p.initial ≠ [] := by
    intro e
    have size : p.initial.length = p.modulus.length := initial_length _ _
    rw [e, List.length_nil] at size
    exact (Nat.ne_of_gt p.positive) size.symm
  have folded := Stream.product_exec A p.modulus p.initial p.factors p.positive seed p.nonempty
  rw [product_value] at folded
  have fold := foldLink.subrun folded
    (m := Loader.bank s (word p.initial) (words p.factors) (Height.nat N)
      (Evaluate.enc p.root) (word p.modulus) (word p.denominator) [])
    (s := loaded p s [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have lift := answerLink.subrun (Answer.exec A p.modulus p.product p.denominator p.root big p.positive p.width)
    (m := loaded p s []) (s := loaded p s (Answer.result (p.answer A)))
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  apply (((read.seq readFactors).seq fold).seq lift).sweep (b := 0) keep
  · intro i h; cases i <;> first | rfl | cases h
  · funext i; cases i <;> rfl

def step : Block Loader.Wide := (Loader.localPorts.subcall solve).seq Loader.advance

def block : Block Loader.Wide := step.loop (.inl .src)

@[expose] def start (s : List Cell) (a : ZMod N) := Loader.state (Loader.plain s [] [] []) a

@[expose] def outcome (A : ℕ) : List (Packet N) → ZMod N → Outcome N (ZMod N)
  | [], a => .row a
  | p::ps, a =>
    match p.answer A with
    | .row value => outcome A ps (a*value)
    | .failed => .failed
    | .factor d good => .factor d good

@[expose] def endState (a : ZMod N) : Outcome N (ZMod N) → Store Loader.Wide Cell
  | .row b => Loader.state (Loader.plain [] [] [] []) b
  | .factor d _ => Loader.state (Loader.plain [] [] [] (num N.size d)) a
  | .failed => Loader.state (Loader.plain [] [] [] [.mark]) a

@[expose] def advanceCost (N : ℕ) := 5*N.size+Mod.Update.price N.size+19

private theorem advance_row (s : List Cell) (a b : ZMod N) :
    Loader.advance.Exec (Loader.state (Loader.ready s [] N (Answer.result (.row b))) a)
      (start s (a*b)) (advanceCost N) := by
  have h : Loader.empty (peek (Loader.state (Loader.ready s [] N (Height.nat b.val)) a)) = false := by
    rw [Loader.signed]
    rfl
  have j : Loader.finish (peek (Loader.state (Loader.ready s [] N (Height.nat b.val)) a)) = false := by
    rw [Loader.signed]
    rfl
  have d := Rational.Branch.choose_no (P := Loader.localPorts.subcall Loader.reject) h
    (Loader.accumulate_run s [] a b)
  exact (Rational.Branch.choose_no (P := Loader.localPorts.subcall Loader.extractFactor) j d).mono
    (by unfold advanceCost; omega)

@[expose] def bill (A : ℕ) (ps : List (Packet N)) :=
  (ps.map fun p => p.cost A + advanceCost N + 3).sum + (stream ps).length + 1

/-- The total branch overhead is linear in the number of fields. The
unread descriptor suffix is cleared at most once. -/
theorem exec (A : ℕ) (ps : List (Packet N)) (a : ZMod N) (big : 1 < N) :
    ∃ carried : ZMod N, block.Exec (start (stream ps) a)
      (endState carried (outcome A ps a)) (bill A ps) := by
  induction ps generalizing a with
  | nil =>
    exact ⟨a, Block.exit step (i := .inl .src) (m := start [] a) rfl⟩
  | cons p ps ih =>
    let s := stream ps
    have nonempty : start (p.entry ++ s) a (.inl .src) ≠ [] := by
      have h := Params.piece_length (word p.initial) (Height.nat N) (Evaluate.enc p.root)
        (word p.modulus) (word p.denominator)
      change (p.entry ++ s) ≠ []
      intro empty
      have size := congrArg List.length empty
      simp only [List.length_append, List.length_nil, Packet.entry, List.length_append, Packet.prefix, h] at size
      omega
    have order := Loader.liftLocal (solve_exec A p big s) (num N.size N) (num N.size a.val)
    change ∃ carried, block.Exec (start (p.entry ++ s) a)
      (endState carried (outcome A (p::ps) a)) _
    rw [outcome]
    cases h : p.answer A with
    | row b =>
      obtain ⟨carried, rest⟩ := ih (a*b)
      rw [h] at order
      have tick := order.seq (advance_row s a b)
      change step.Exec (start (p.entry ++ s) a) (start s (a*b)) _ at tick
      change (step.loop (.inl .src)).Exec (start (stream ps) (a*b)) _ _ at rest
      have run := Block.Exec.iter (i := .inl .src) tick nonempty rest
      refine ⟨carried, run.mono ?_⟩
      simp only [bill, List.map_cons, List.sum_cons, stream, List.flatMap_cons, List.length_append]
      omega
    | failed =>
      rw [h] at order
      have tick := order.seq (Loader.advance_run s [] a .failed)
      change step.Exec (start (p.entry ++ s) a) (endState a .failed) _ at tick
      have done := Block.exit step (i := .inl .src) (m := endState a .failed) rfl
      have run := Block.Exec.iter (i := .inl .src) tick nonempty done
      refine ⟨a, run.mono ?_⟩
      simp only [bill, List.map_cons, List.sum_cons, stream, List.flatMap_cons, List.length_append, s, advanceCost]
      omega
    | factor d safe =>
      rw [h] at order
      have tick := order.seq (Loader.advance_run s [] a (.factor d safe))
      change step.Exec (start (p.entry ++ s) a) (endState a (.factor d safe)) _ at tick
      have done := Block.exit step (i := .inl .src) (m := endState a (.factor d safe)) rfl
      have run := Block.Exec.iter (i := .inl .src) tick nonempty done
      refine ⟨a, run.mono ?_⟩
      simp only [bill, List.map_cons, List.sum_cons, stream, List.flatMap_cons, List.length_append, s, advanceCost]
      omega

omit [NeZero N] in
theorem outcome_of_roots (A : ℕ) (ps : List (Packet N)) (rs : List (ZMod N)) (a : ZMod N)
    (exact : ps.map (fun p => p.answer A) = rs.map Outcome.row) :
    outcome A ps a = .row (a * rs.prod) := by
  induction ps generalizing rs a with
  | nil =>
    cases rs with
    | nil => simp [outcome]
    | cons r rs => cases exact
  | cons p ps ih =>
    cases rs with
    | nil => cases exact
    | cons r rs =>
      obtain ⟨one, rest⟩ := List.cons.inj exact
      simpa only [outcome, one, List.prod_cons, mul_assoc] using ih rs (a*r) rest

end MultiFieldFoldCm

#print axioms MultiFieldFoldCm.exec
#print axioms MultiFieldFoldCm.outcome_of_roots
