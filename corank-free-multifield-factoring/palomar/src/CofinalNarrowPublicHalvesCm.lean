/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOddNarrowReachedClockCm
public import CofinalPublicWorkArithmeticCm
public import CofinalScheduleBudgetSplitCm

@[expose] public section

/-! Include the exact reached Narrow invoice in the additive public
continuation and spend the two independently proved rates under one
scheduled cutoff. -/
noncomputable section
namespace CofinalNarrowPublicHalvesCm

open Filter BitTape BitYBackend
open ScheduledNativeClockCm (cutoff gen)
open CofinalScheduleBudgetSplitCm (reserve publicBudget)
open CofinalPublicWorkArithmeticCm (nativeWork)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

theorem fits {X Y : ℕ → Type} {a b : ℝ} (k : ℕ) (privateWork : Cost X)
    (narrow : ∀ N, Y N → CofinalOddNarrowReachedClockCm.Reach)
    (opening receipt prepare wide scan mixed resume : Cost Y)
    (privateRate : Rate a privateWork)
    (narrowRate : Rate b (fun N y=>CofinalOddNarrowReachedClockCm.work (narrow N y)))
    (openingRate : Rate b opening) (receiptRate : Rate b receipt) (prepareRate : Rate b prepare)
    (wideRate : Rate b wide) (scanRate : Rate b scan) (mixedRate : Rate b mixed) (resumeRate : Rate b resume)
    (privateStrict : a<(BitYCutoffCm.coefficient (gen k):ℝ))
    (publicStrict : b<(BitYCutoffCm.coefficient (gen k):ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      (∀ x,privateWork N x ≤ reserve k N) ∧
      ∀ y,
        CofinalScheduledWorkCm.guardBound k (fun N' y'=>nativeWork (opening N' y') (receipt N' y')
          (prepare N' y') (CofinalOddNarrowReachedClockCm.work (narrow N' y')) (wide N' y') (scan N' y')
          (mixed N' y') (resume N' y')) N y ≤ publicBudget k N := by
  have core := CofinalPublicWorkArithmeticCm.native_rate openingRate receiptRate prepareRate narrowRate
    wideRate scanRate mixedRate resumeRate
  have publicRate := CofinalScheduledWorkCm.guard_rate k core
  exact CofinalScheduleBudgetSplitCm.fits k privateRate publicRate privateStrict publicStrict

end CofinalNarrowPublicHalvesCm

#print axioms CofinalNarrowPublicHalvesCm.fits
