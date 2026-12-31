/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGuardedPlanDepthCm
public import CofinalProductionWordDepthCm
public import CofinalPrivateScreenDebitCm
public import CofinalMainPoolAdmissionCm
public import CofinalOversampleClosedReplayCm

@[expose] public section

/-! Select one finite fair word for the screen prefix, Main field and
bounded oversampled public continuation. -/
noncomputable section
namespace CofinalOversampleWordDepthCm

open BitTape
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPrivateScreenDebitCm (missing)
open CofinalGuardedIdealFloorCm (priced)
open CofinalOversampleClosedReplayCm (finish)
open CofinalProductionWordDepthCm (privateWordDepth prefixes)
open KalaiClassLaw (Reduced)
open ReachedPrivatePlanAgreement (fixed)
open Wave3GPrivateTenCenteredVisit (raw)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8100000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]

theorem paidReaderFits (narrow trim : Draw.Block CofinalWinningDriverCm.Tape)
    (column privateRates : Parameters) (margin : ℚ) (k n fields : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    let draws := raw (u * v) (B privateRates) (ζ privateRates)
    let before := privateWordDepth rh grh (u * v) draws
    let fresh := max (publicBudget k (u * v)) (CofinalMainPoolAdmissionCm.field (u * v) n fields (B column)).depth
    (CofinalMainPoolAdmissionCm.field (u * v) n fields (B column)).depth ≤ fresh ∧
    ∀ I (t : Fin draws → Reduced (u * v)),
      (screens rh grh I t empty).depth ≤ before ∧
      (missing rh grh I t).depth ≤ before ∧
      (fixed (priced (u := u) (v := v) (B privateRates) (ζ privateRates) rh grh
          (finish narrow trim column privateRates margin (u * v) k pos) I) t).depth ≤ before + fresh := by
  intro draws before fresh
  refine ⟨le_max_right _ _, fun I t => ?_⟩
  have first := prefixes rh grh I t
  refine ⟨first.1, first.2, ?_⟩
  apply CofinalGuardedPlanDepthCm.plan_depth (B privateRates) (ζ privateRates) rh grh before fresh
    (finish narrow trim column privateRates margin (u * v) k pos)
  · intro seed data
    exact (prefixes rh grh seed data).1
  · intro seed history
    exact (CofinalGuardedPlanDepthCm.public_depth _ _ _).trans (le_max_left _ _)

end CofinalOversampleWordDepthCm

#print axioms CofinalOversampleWordDepthCm.paidReaderFits
