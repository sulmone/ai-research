module

public import MultiFieldFoldCm
public import BitTapeCompareGuard
import all BitTapeCompareGuard

public section

/-! Finish the multi-field product with a checked divisor. A field may
return a proper factor before the comparison. Both paths use one public
factor tape, which the four-attempt switch can inspect. -/
namespace MultiFieldFactorCm

open BitTape BitTape.PreHit.Main
open BitTape.Pick.Scalar (num)
open MainInternalChildLoop (Outcome)

inductive Extra where
  | rational | factor | status
  deriving DecidableEq

@[expose] instance : Fintype Extra := ⟨{.rational, .factor, .status}, by intro i; cases i <;> simp⟩

abbrev Tape := Loader.Wide ⊕ Extra

@[expose] def factorSlot : Tape := .inr .factor
private def pointsSlot : Tape := .inl (.inl .points)

@[expose] def bank (field : Store Loader.Wide Cell) (r d status : List Cell) : Store Tape Cell
  | .inl i => field i
  | .inr .rational => r
  | .inr .factor => d
  | .inr .status => status

private def foldLink : Link Loader.Wide Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def compareLink : Link Compare.Port Tape where
  toSlot
    | .left => some (.inr .rational)
    | .right => some (.inl (.inr true))
    | .modulus => some (.inl (.inr false))
    | .factor => some factorSlot
    | .status => some (.inr .status)
  fromSlot
    | .inr .rational => some .left
    | .inl (.inr true) => some .right
    | .inl (.inr false) => some .modulus
    | .inr .factor => some .factor
    | .inr .status => some .status
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((j|(_|_))|j) i h
    · cases h
    · cases h; rfl
    · cases h; rfl
    · cases j <;> cases h <;> rfl

private def compare := compareLink.subcall Compare.Guard.block
private def allRoots (v : View Tape Cell) : Bool := (v pointsSlot).isNone
private def failure (v : View Tape Cell) : Bool := v pointsSlot == some .mark
private def markStatus (b : Bool) (_ : View Tape Cell) : Tape → Cmd Cell
  | .inr .status => .push (.bit b)
  | _ => .stay
private def reject := Order.Control.one (markStatus false)
private def moveFactor := Block.move pointsSlot factorSlot (by decide)
private def early := moveFactor.seq (Order.Control.one (markStatus true))
private def finish := Rational.Branch.choose allRoots compare (Rational.Branch.choose failure reject early)

def block : Block Tape := (foldLink.subcall MultiFieldFoldCm.block).seq finish

variable {N : ℕ} [NeZero N]

@[expose] def result (A : ℕ) (rational : ZMod N) : Outcome N (ZMod N) → Option ℕ :=
  LedgerOrderedAnswerCm.result A rational

@[expose] def output (A : ℕ) (rational carry : ZMod N) (y : Outcome N (ZMod N)) : Store Tape Cell :=
  let got := result A rational y
  let field := match y with
    | .factor _ _ => MultiFieldFoldCm.start [] carry
    | _ => MultiFieldFoldCm.endState carry y
  bank field (num N.size rational.val) ((got.map (num N.size)).getD []) [.bit got.isSome]

@[expose] def finishCost (rational : ZMod N) : Outcome N (ZMod N) → ℕ
  | .row b => Compare.Guard.price N.size rational b + 2
  | .factor _ _ => 4 * N.size + 13
  | .failed => 5

private theorem finish_exec (A : ℕ) (rational carry : ZMod N) (y : Outcome N (ZMod N)) :
    finish.Exec (bank (MultiFieldFoldCm.endState carry y) (num N.size rational.val) [] [])
      (output A rational carry y) (finishCost rational y) := by
  cases y with
  | row b =>
    have go := compareLink.subrun (Compare.Guard.exec A (Nat.lt_size_self N) rational b)
      (m := bank (MultiFieldFoldCm.endState carry (.row b)) (num N.size rational.val) [] [])
      (s := output A rational carry (.row b))
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by rintro ((i|i)|i) h <;> first | rfl | cases i <;> first | rfl | cases h)
    exact Rational.Branch.choose_yes (cond := allRoots) rfl go
  | failed =>
    have go : reject.Exec (bank (MultiFieldFoldCm.endState carry .failed) (num N.size rational.val) [] [])
        (output A rational carry .failed) 1 := by
      apply Order.Control.exec
      rintro (i|i)
      · rfl
      · cases i <;> rfl
    exact Rational.Branch.choose_no (cond := allRoots) rfl
      (Rational.Branch.choose_yes (cond := failure) rfl go)
  | factor d safe =>
    have positiveSize : 0 < N.size := by
      have z := Nat.lt_size_self N
      by_contra off
      rw [show N.size = 0 by omega, pow_zero] at z
      omega
    let m := bank (MultiFieldFoldCm.endState carry (.factor d safe)) (num N.size rational.val) [] []
    let t := bank (MultiFieldFoldCm.start [] carry) (num N.size rational.val) (num N.size d) []
    have move : moveFactor.Exec m t (4 * N.size + 7) := by
      have go := Block.move_exec (m := m) (s := t) pointsSlot factorSlot (by decide)
        (a := num N.size d) rfl rfl rfl rfl (by
          rintro ((i|i)|i) h₁ h₂
          · cases i <;> first | rfl | exact (h₁ rfl).elim
          · cases i <;> rfl
          · cases i <;> first | rfl | exact (h₂ rfl).elim)
      simpa only [moveFactor, Mod.Update.num_length] using go
    have publish : (Order.Control.one (markStatus true)).Exec t (output A rational carry (.factor d safe)) 1 := by
      apply Order.Control.exec
      rintro (i|i)
      · rfl
      · cases i <;> rfl
    have tag : ∃ b, peek m pointsSlot = some (.bit b) := by
      cases size : N.size with
      | zero => omega
      | succ k =>
        change ∃ b, (num N.size d).head? = some (.bit b)
        rw [num, size]
        exact ⟨d.testBit 0, rfl⟩
    obtain ⟨b, tag⟩ := tag
    have off : failure (peek m) = false := by simp [failure, tag]
    have somePoint : allRoots (peek m) = false := by simp [allRoots, tag]
    exact Rational.Branch.choose_no (cond := allRoots) somePoint
      (Rational.Branch.choose_no (cond := failure) off (move.seq publish))

theorem exec (A : ℕ) (ps : List (MultiFieldFoldCm.Packet N)) (rational a : ZMod N) (big : 1 < N) :
    let y := MultiFieldFoldCm.outcome A ps a
    ∃ carry, block.Exec
      (bank (MultiFieldFoldCm.start (MultiFieldFoldCm.stream ps) a) (num N.size rational.val) [] [])
      (output A rational carry y) (MultiFieldFoldCm.bill A ps + 1 + finishCost rational y) := by
  intro y
  obtain ⟨carry, folded⟩ := MultiFieldFoldCm.exec A ps a big
  have fold := foldLink.subrun folded
    (m := bank (MultiFieldFoldCm.start (MultiFieldFoldCm.stream ps) a) (num N.size rational.val) [] [])
    (s := bank (MultiFieldFoldCm.endState carry y) (num N.size rational.val) [] [])
    (by intro i; rfl) (by intro i; rfl) (by
      rintro (i|i) h
      · cases h
      · cases i <;> rfl)
  exact ⟨carry, fold.seq (finish_exec A rational carry y)⟩

theorem safe (A : ℕ) (rational : ZMod N) (y : Outcome N (ZMod N)) (d : ℕ)
    (hit : result A rational y = some d) : BitXHeap.Safe N d :=
  LedgerOrderedAnswerCm.safe A rational y d hit

/-- Equal roots are a possible complete miss of the square guard and
GCD path. Fresh draws still need an argument ruling out this behavior. -/
theorem identical_root_miss (A : ℕ) (r : ZMod N) : result A r (.row r) = none := by
  simp [result, LedgerOrderedAnswerCm.result, Compare.Guard.answer, BitPublicFinalClock.compare_value,
    PublicCanonicalFactor.compare, PublicCanonicalFactor.diff, PublicCanonicalFactor.check,
    KalaiCompositeHalving.proper]

end MultiFieldFactorCm

#print axioms MultiFieldFactorCm.exec
#print axioms MultiFieldFactorCm.safe
#print axioms MultiFieldFactorCm.identical_root_miss
