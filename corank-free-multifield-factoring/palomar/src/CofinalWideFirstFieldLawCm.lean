/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstErasureRelativeCm
public import WideReachedOriginalTapeCm
public import FreshAuxReachedLawCm

@[expose] public section

/-! Reach the live Wide field before the adaptive callbacks. The
address censor can only decrease a nonnegative erasure loss. -/
noncomputable section
namespace CofinalWideFirstFieldLawCm

open BitTape
open FairStoppedSuffix FairStoppedSuffix.Reader
open FiniteExpectation OriginalRationalFieldDraw
open FifthIncoming (envSize)
open RelaxedDispatchCm (Mount)
open WideReachedOriginalTapeCm (Raw law reached)
open CappedPrivateDescendantDemandCm (Record)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open CofinalWideFirstErasureCm (Leaf charged)
open CofinalWideFirstErasureLawCm (debit)
open PrivateVirtualUniform (indicator)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 5650000

def fields (N M n : ℕ) [NeZero N]
    (keep : ℕ → ℕ → List (Option ℤ) → Prop) (mount : ℕ → ℕ → List (Option ℤ) → Mount N) :
    Reader (Option (Mount N)) :=
  (FreshAuxReachedLawCm.reader N M n).bind fun raw => .done (raw.bind (fun x => reached keep mount ⟨x.1,x.2⟩))

theorem dominate {N M n : ℕ} [NeZero N] (large : 64≤N.size) (env : 0<envSize M)
    (correct : ∀ p, NativeLiteralPrimeTest.test p=true ↔ p.Prime)
    (keep : ℕ → ℕ → List (Option ℤ) → Prop) (mount : ℕ → ℕ → List (Option ℤ) → Mount N)
    (pay : Option (Mount N) → ℝ) (zero : pay none=0) (nonnegative : ∀ a,0≤pay a) :
    (fields N M n keep mount).mean pay ≤ (law N n M large env).mean (fun x=>pay (reached keep mount x)) := by
  let f (x : FreshAuxReachedLawCm.Raw) := pay (reached keep mount ⟨x.1,x.2⟩)
  have payEq : (fields N M n keep mount).mean pay =
      (FreshAuxReachedLawCm.reader N M n).mean (fun a => a.elim 0 f) := by
    rw [fields, Reader.mean_bind]
    apply congrArg (FreshAuxReachedLawCm.reader N M n).mean
    funext x
    cases x with
    | none => exact zero
    | some a => rfl
  rw [payEq, FreshAuxReachedLawCm.exact_mean ((by decide : 0<64).trans_le large) correct env f]
  let P := law N n M large env
  have exactLaw : OriginalFieldLaw.joint (PhysicalUnmarkedLaw.rational M env)
      (fun _ => SharedRootDrawCm.coefficientLaw N n ((by decide : 0<64).trans_le large)) = P := rfl
  rw [exactLaw]
  have unitLoss : P.mean (fun x => if IsUnit (x.1.1 : ZMod N) then f (x.1,x.2) else 0) ≤
      P.mean (fun x => pay (reached keep mount x)) := by
    apply P.mono
    intro x _
    obtain ⟨address, coefficients⟩ := x
    split
    · rfl
    · exact nonnegative _
  have live := PhysicalRationalEpochRate.live_bounds M N.size
  exact (mul_le_mul_of_nonneg_left unitLoss live.1).trans
    (mul_le_of_le_one_left (P.mean_nonneg (fun _ _ => nonnegative _)) live.2)

theorem reached_stage {N M n : ℕ} [NeZero N] (large : 64≤N.size) (env : 0<envSize M)
    (correct : ∀ p, NativeLiteralPrimeTest.test p=true ↔ p.Prime)
    (keep : ℕ → ℕ → List (Option ℤ) → Prop) (mount : ℕ → ℕ → List (Option ℤ) → Mount N)
    (main : List (Record N)) (occurrence ordinal lower top hi want : ℕ) (ps : List ℕ)
    (next : Mount N → List (Outcome N Word) → Reader Leaf) :
    (CofinalWideFirstErasureRelativeCm.stage (fields N M n keep mount) main occurrence ordinal lower top hi want ps next).mean indicator ≤
      (law N n M large env).mean
        (debit (reached keep mount) main occurrence ordinal lower top hi want ps (fun _=>next)) := by
  let pay : Option (Mount N) → ℝ
    | none => 0
    | some c => (charged c main occurrence ordinal lower top hi want ps (next c)).mean indicator
  have nn : ∀ x,0≤pay x := by
    intro x
    cases x with
    | none => exact le_rfl
    | some c =>
      change 0 ≤ (charged c main occurrence ordinal lower top hi want ps (next c)).mean indicator
      rw [← Reader.mean_const (charged c main occurrence ordinal lower top hi want ps (next c)) 0]
      exact PrintedDovetailRound.mean_mono _ (fun a => PrivateVirtualUniform.indicator_nonneg a)
  have read : (CofinalWideFirstErasureRelativeCm.stage (fields N M n keep mount) main occurrence ordinal lower top hi want ps next).mean indicator =
      (fields N M n keep mount).mean pay := by
    unfold CofinalWideFirstErasureRelativeCm.stage
    rw [Reader.mean_bind]
    apply congrArg (fields N M n keep mount).mean
    funext x
    cases x with
    | none => exact ite_eq_right id
    | some c => rfl
  rw [read]
  exact dominate large env correct keep mount pay rfl nn

end CofinalWideFirstFieldLawCm

#print axioms CofinalWideFirstFieldLawCm.dominate
#print axioms CofinalWideFirstFieldLawCm.reached_stage
