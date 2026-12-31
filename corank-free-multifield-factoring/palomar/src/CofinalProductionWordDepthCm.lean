/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGuardedPlanDepthCm
public import CofinalPrivateScreenDebitCm
public import CofinalMainPoolAdmissionCm
public import CofinalWideFirstClosedReplayCm

@[expose] public section

/-! Select one finite fair word for the actual screen prefix, Main field
and bounded public continuation. The physical cutoff is fixed. -/
noncomputable section
namespace CofinalProductionWordDepthCm

open BitTape Finset
open FairStoppedSuffix (Reader)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPrivateScreenDebitCm (missing)
open CofinalGuardedIdealFloorCm (priced)
open CofinalWideFirstClosedReplayCm (finish)
open KalaiClassLaw (Reduced)
open ReachedPrivatePlanAgreement (fixed)
open Wave3GPrivateTenCenteredVisit (raw)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8100000

def privateWordDepth (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N n : ℕ) : ℕ :=
  univ.sup (fun x : Reduced N × (Fin n→Reduced N)=>
    max (screens rh grh x.1 x.2 empty).depth (missing rh grh x.1 x.2).depth)

theorem prefixes {N n : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (I : Reduced N) (draws : Fin n→Reduced N) :
    (screens rh grh I draws empty).depth ≤ privateWordDepth rh grh N n ∧
      (missing rh grh I draws).depth ≤ privateWordDepth rh grh N n := by
  have bound : max (screens rh grh I draws empty).depth (missing rh grh I draws).depth≤
      privateWordDepth rh grh N n :=
    Finset.le_sup (f:=fun x : Reduced N × (Fin n→Reduced N)=>
      max (screens rh grh x.1 x.2 empty).depth (missing rh grh x.1 x.2).depth)
      (mem_univ (I,draws))
  exact ⟨(le_max_left _ _).trans bound,(le_max_right _ _).trans bound⟩

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]

theorem paidReaderFits (narrow : Draw.Block CofinalWinningDriverCm.Tape)
    (column privateRates : Parameters) (margin : ℚ) (k n fields : ℕ) (pos : 0<u*v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    let draws := raw (u*v) (B privateRates) (ζ privateRates)
    let before := privateWordDepth rh grh (u*v) draws
    let fresh := max (publicBudget k (u*v)) (CofinalMainPoolAdmissionCm.field (u*v) n fields (B column)).depth
    (CofinalMainPoolAdmissionCm.field (u*v) n fields (B column)).depth ≤ fresh ∧
    ∀ I (t : Fin draws→Reduced (u*v)),
      (screens rh grh I t empty).depth ≤ before ∧
      (missing rh grh I t).depth ≤ before ∧
      (fixed (priced (u:=u) (v:=v) (B privateRates) (ζ privateRates) rh grh
          (finish narrow column privateRates margin (u*v) k pos) I) t).depth ≤ before+fresh := by
  intro draws before fresh
  refine ⟨le_max_right _ _,fun I t=>?_⟩
  have first := prefixes rh grh I t
  refine ⟨first.1,first.2,?_⟩
  apply CofinalGuardedPlanDepthCm.plan_depth (B privateRates) (ζ privateRates) rh grh before fresh
    (finish narrow column privateRates margin (u*v) k pos)
  · intro seed data
    exact (prefixes rh grh seed data).1
  · intro seed history
    exact (CofinalGuardedPlanDepthCm.public_depth _ _ _).trans (le_max_left _ _)

end CofinalProductionWordDepthCm

#print axioms CofinalProductionWordDepthCm.prefixes
#print axioms CofinalProductionWordDepthCm.paidReaderFits
