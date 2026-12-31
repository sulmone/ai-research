/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScheduledNativeClockCm
public import CofinalFixedIndexClosureCm

@[expose] public section

/-! A fixed share of the selected countdown pays the private prefix.
The public reader uses the remaining clock on every reached store. -/
noncomputable section
namespace CofinalScheduleBudgetSplitCm

open BitYBackend Filter
open ScheduledNativeClockCm (cutoff gen)

def reserve (k N : ℕ) := cutoff k N/2
def publicBudget (k N : ℕ) := cutoff k N-reserve k N

theorem paid (k N : ℕ) : reserve k N+publicBudget k N=cutoff k N := by
  unfold publicBudget reserve
  omega

theorem fits {X Y : ℕ→Type} {a b : ℝ} {privateWork : Cost X} {publicWork : Cost Y} (k : ℕ)
    (privateRate : Rate a privateWork) (publicRate : Rate b publicWork)
    (privateRoom : a < (BitYCutoffCm.coefficient (gen k) : ℝ))
    (publicRoom : b < (BitYCutoffCm.coefficient (gen k) : ℝ)) :
    ∀ᶠ N : ℕ in atTop,(∀ x,privateWork N x≤reserve k N) ∧ (∀ y,publicWork N y≤publicBudget k N) := by
  have first := CofinalFixedIndexClosureCm.fits (gen k) ((Rate.c 2).left privateRate) privateRoom
  have second := CofinalFixedIndexClosureCm.fits (gen k) ((Rate.c 2).left publicRate) publicRoom
  filter_upwards [first,second] with N h₁ h₂
  constructor
  · intro x
    have cost : 2*privateWork N x≤cutoff k N := h₁ x
    unfold reserve
    omega
  · intro y
    have cost : 2*publicWork N y≤cutoff k N := h₂ y
    unfold publicBudget reserve
    omega

end CofinalScheduleBudgetSplitCm

#print axioms CofinalScheduleBudgetSplitCm.fits
