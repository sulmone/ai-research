/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalActualPrivateHalfBoundsCm
public import CofinalSplitPrivateColumnPlanCm
public import CofinalWideFirstPaidPrivateCm

@[expose] public section

/-! Both accepted finite guard branches pay the actual private bill on
the literal selected native core. -/
noncomputable section
namespace CofinalWideFirstClosedReplayCm

open BitTape BitXCode Filter
open FixedCofinalParametersCm (Parameters privateQuery)
open ScheduledNativeClockCm (generator cutoff gen generator_index)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalSelectedNativePlanCm (knobs probe rest)
open CofinalSplitPrivateColumnPlanCm (private_index)
open CofinalScheduleBudgetSplitCm (publicBudget)
open Wave3GPrivateTenCenteredVisit (raw)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 7900000
set_option synthInstance.maxSize 165000

def finish (narrow : Draw.Block CofinalWinningDriverCm.Tape) (column p : Parameters) (margin : ℚ) (N k : ℕ) (pos : 0 < N) :=
  CofinalWideFirstPaidPrivateCm.finish narrow (privateQuery p N pos) k (publicBudget k N)
    (knobs column margin) (probe column margin) (rest column margin)

def plan (narrow : Draw.Block CofinalWinningDriverCm.Tape) (column p : Parameters) (margin : ℚ) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2<u)] [Fact (2<v)] (pos : 0 < u*v) :=
  CofinalBoundedPrivatePlanCm.plan (u:=u) (v:=v) (B p) (ζ p) rh grh (finish narrow column p margin (u*v) k pos)

theorem replay (narrow : Draw.Block CofinalWinningDriverCm.Tape) (column p : Parameters) (margin : ℚ) (k padding : ℕ)
    (literal : k = CofinalSplitPrivateColumnPlanCm.index column p margin padding)
    (base : (19/20:ℝ) ≤ B p) (zp : (0:ℝ) < ζ p) (small : (ζ p:ℝ) ≤ 1/4000)
    (room : 2*(B p:ℝ) < (BitYCutoffCm.coefficient (gen k):ℝ))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],u*v=N →
      ∀ (pos : 0 < u*v) (odd : Odd (u*v)) (large : 4 ≤ u*v) (bits : List Bool),
        NumericPrivateExtractionCm.inputBits rh grh (u*v) (raw (u*v) (B p) (ζ p)) ≤ bits.length →
        (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh (raw (u*v) (B p) (ζ p)) (u*v))
          (plan narrow column p margin k rh grh pos) bits).1=true →
        CofinalClockedTransportCm.Replay generator (CofinalWideFirstCoreCm.checked narrow) (u*v) k bits := by
  filter_upwards [CofinalActualPrivateHalfBoundsCm.budgets p (knobs column margin) (probe column margin)
    (rest column margin) k padding base zp small room] with N paid
  intro u v _ _ same pos odd large bits adequate won
  subst N
  let q := privateQuery p (u*v) pos
  let f := cutoff k (u*v)
  have index : k = EnumeratedScheduleCm.index
      (PlannedPrivateEntryCm.plan q (knobs column margin) (probe column margin) (rest column margin)) padding :=
    literal.trans (private_index column p margin padding (u*v) pos)
  have sourceEq : CofinalPrivateHistoryReceiptCm.source q (knobs column margin) (probe column margin) (rest column margin)
      padding f f = CofinalHistoryWinningLandingCm.source generator q k := by
    unfold CofinalPrivateHistoryReceiptCm.source CofinalHistoryWinningLandingCm.source
      CofinalClockedBoundedCm.input
    rw [generator_index,ScheduledNativeClockCm.packedIndex,←index]
    rfl
  apply CofinalWideFirstPaidPrivateCm.replay narrow p pos k padding (knobs column margin) (probe column margin)
    (rest column margin) rh grh odd large (by rfl) index adequate won
  · intro I visits bill count fixed quota order widths charges
    have bounds := paid u v rfl pos rh grh visits bill count.le fixed quota order widths charges
    have complete := bounds.1
    unfold CofinalPrivateHalfRateCm.completedCost at complete
    rwa [sourceEq] at complete
  · intro I J d visits bill safe hit count fixed quota order widths charges
    have bounds := paid u v rfl pos rh grh visits bill count.le fixed
      (fun i => (Nat.le_add_right _ _).trans (quota i)) order widths charges
    exact bounds.2 J d safe hit

end CofinalWideFirstClosedReplayCm

#print axioms CofinalWideFirstClosedReplayCm.replay
