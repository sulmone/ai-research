module

public import BitTapeOrderProduct
public import OrderedHenselPackets
import all BitTapeOrderProduct

public section

/-! Fold the selected coefficient records in one field, then feed the
resulting ordered product into the physical 2-adic recovery routine. -/

namespace OrderedProductRecovery

open BitTape LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Stream (word words)

inductive Tape where
  | modulus | factors | product | recovered
  deriving DecidableEq

@[expose] instance : Fintype Tape := ⟨{.modulus, .factors, .product, .recovered}, by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (modulus factors product recovered : A) : Tape → A
  | .modulus => modulus
  | .factors => factors
  | .product => product
  | .recovered => recovered

private def foldLink : Link Order.Add.Port Tape where
  toSlot | .x => some .product | .y => some .factors | .out => some .modulus
  fromSlot | .product => some .x | .factors => some .y | .modulus => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

private def rootLink : Link Order.Add.Port Tape where
  toSlot | .x => some .modulus | .y => some .product | .out => some .recovered
  fromSlot | .modulus => some .x | .product => some .y | .recovered => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def block : Block Tape :=
  (foldLink.subcall Order.Stream.fold).seq (rootLink.subcall Order.Recover.block)

@[expose] def orderedProduct (modulus : Word) (factors : List Word) : Word :=
  factors.foldl (multiply modulus) (initial modulus.length 1)

private theorem foldWidth (modulus : Word) (positive : 0 < modulus.length)
    (factors : List Word) (seed : Word) (seedWidth : seed.length = modulus.length) :
    (factors.foldl (multiply modulus) seed).length = modulus.length := by
  induction factors generalizing seed with
  | nil => exact seedWidth
  | cons p rest ih =>
    exact ih (multiply modulus seed p) (multiply_length _ _ _ positive)

@[expose] def price (A : ℕ) (modulus : Word) (factors : List Word) : ℕ :=
  36 * (productRun A modulus factors (initial modulus.length 1)).2 + 1 +
    Order.Recover.price modulus.length (BitPublicLiftClock.recoverRun A modulus (orderedProduct modulus factors)).2

theorem fold_and_recover_paid (A : ℕ) (modulus : Word) (factors : List Word)
    (positive : 0 < modulus.length) (nonempty : ∀ p ∈ factors, p ≠ []) :
    block.Paid (bank (word modulus) (words factors) (word (initial modulus.length 1)) [])
      (bank (word modulus) [] (word (orderedProduct modulus factors))
        (Order.Seed.result (LiteralPublicSquare.recoverPrepared modulus (orderedProduct modulus factors))))
      (2 * price A modulus factors) := by
  let initialWord := initial modulus.length 1
  let product := orderedProduct modulus factors
  have initialNonempty : initialWord ≠ [] := by
    intro zero
    have zeroLen := congrArg List.length zero
    rw [initial_length] at zeroLen
    exact (Nat.ne_of_gt positive) zeroLen
  have folded := Order.Stream.product_exec A modulus initialWord factors positive initialNonempty nonempty
  have value : (productRun A modulus factors initialWord).1 = product :=
    product_value _ _ _ _
  rw [value] at folded
  have first := foldLink.subrun folded
    (m := bank (word modulus) (words factors) (word initialWord) [])
    (s := bank (word modulus) [] (word product) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have width : product.length = modulus.length :=
    foldWidth modulus positive factors initialWord (initial_length _ _)
  have recover := Order.Recover.exec A modulus product positive width
  rw [BitPublicLiftClock.recover_value] at recover
  have second := rootLink.subrun recover
    (m := bank (word modulus) [] (word product) [])
    (s := bank (word modulus) [] (word product)
      (Order.Seed.result (LiteralPublicSquare.recoverPrepared modulus product)))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact (first.seq second).paid

end OrderedProductRecovery

#print axioms OrderedProductRecovery.fold_and_recover_paid
