/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalRetimedFieldLawCm
public import CofinalIdealGenusFloorCm
public import Batteries.Tactic.OpenPrivate
import all CofinalIdealWinningFloorCm

@[expose] public section

/-! Read the erase mask from the same finite address and coefficient
word used by the retimed Main setup. -/
noncomputable section
namespace CofinalRetimedMaskCm

open Finset FiniteExpectation FairStoppedSuffix FairStoppedSuffix.Reader
open OriginalRationalFieldDraw
open FifthIncoming (envSize)
open CofinalIdealGenusFloorCm (uniformWords uniformWords_mean)
open CofinalIdealWinningFloorCm (Word)
open CofinalRetimedFieldLawCm (Raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (harmonicLoss harmonicBudget budget_identity)
open private word_avg from CofinalIdealWinningFloorCm
open scoped Classical BigOperators

set_option maxRecDepth 35500
set_option maxHeartbeats 6300000

def field (N n : ℕ) [NeZero N] (B : ℚ) :=
  CofinalRetimedFieldLawCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N) n
    (RetimedMainExactSetupCm.sigma N B)

def mask {N n : ℕ} [NeZero N] (B : ℚ) (readMask : Raw→Mask N) {fuel : ℕ} (word : Word fuel) : Mask N :=
  match (field N n B).read (List.ofFn word) with
  | some (some row,_)=>readMask row
  | _=>fun _ _=>False

private theorem empty_loss (N : ℕ) : harmonicLoss (N:=N) (fun _ _=>False)=0 := by
  simp [harmonicLoss]

theorem exact_harmonic {N n fuel : ℕ} [NeZero N] (B : ℚ) (readMask : Raw→Mask N)
    (fits : (field N n B).depth≤fuel) :
    harmonicBudget (uniformWords fuel) (mask (N:=N) (n:=n) B readMask)=
      (field N n B).mean (fun x=>x.elim 0 (fun row=>harmonicLoss (readMask row))) := by
  let r := field N n B
  let pay := fun (x : Option Raw) => x.elim 0 (fun row=>harmonicLoss (readMask row))
  let wordPay : List Bool→ℝ := fun bits=>match r.read bits with
    | none=>0 | some (x,_)=>pay x
  let payoff : Option Raw→List Bool→ℝ := fun x _=>pay x
  have actual : uniform fuel wordPay=r.mean pay := by
    have right := Reader.uniform_suffix r fuel 0 fits payoff
    rw [Nat.add_zero] at right
    have meanEq : r.mean (fun x=>uniform 0 (payoff x))=r.mean pay := by
      apply congrArg r.mean
      funext x
      rfl
    refine Eq.trans ?_ (right.trans meanEq)
    apply congrArg (uniform fuel)
    funext bits
    unfold wordPay
    cases r.read bits with
    | none => rfl
    | some hit =>
      cases hit
      rfl
  rw [←budget_identity,uniformWords_mean]
  calc
    _ = ReachedProductMeanDraft.avg (fun w : Word fuel=>wordPay (List.ofFn w)) := by
      apply congrArg ReachedProductMeanDraft.avg
      funext w
      unfold mask wordPay r
      cases (field N n B).read (List.ofFn w) with
      | none => exact empty_loss N
      | some hit =>
        rcases hit with ⟨out,tail⟩
        cases out with
        | none => exact empty_loss N
        | some row => rfl
    _ = uniform fuel wordPay := (word_avg fuel wordPay).symm
    _ = _ := actual

theorem priced_harmonic {N n fuel : ℕ} [NeZero N] (B : ℚ) (readMask : Raw→Mask N)
    (fits : (field N n B).depth≤fuel)
    (large : 64≤N.size) (degree : n+2=Wave3GPrivateTenMainInputs.degree N)
    (prime : ∀ p,NativeLiteralPrimeTest.test p=true ↔ p.Prime)
    (environment : 0<envSize (Wave3GPrivateTenMainInputs.fieldHeight N)) :
    harmonicBudget (uniformWords fuel) (mask (N:=N) (n:=n) B readMask) ≤
      harmonicBudget (Wave3GPrivateTenMainInputs.law N B large environment)
        (fun point=>readMask (CofinalRetimedFieldLawCm.rawOf point)) := by
  rw [exact_harmonic B readMask fits,←budget_identity]
  exact CofinalRetimedFieldLawCm.main_debit B large degree prime environment
    (fun row=>harmonicLoss (readMask row))
    (fun row=>by unfold harmonicLoss; exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by split <;> positivity)))

end CofinalRetimedMaskCm

#print axioms CofinalRetimedMaskCm.exact_harmonic
#print axioms CofinalRetimedMaskCm.priced_harmonic
