/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversamplePaidPrivateCm
public import CofinalSplitPrivateColumnPlanCm

@[expose] public section

/-! Both accepted finite guard branches pay the actual oversampled private
bill on the literal selected native core. -/
noncomputable section
namespace CofinalOversampleClosedReplayCm

open BitTape BitXCode Filter
open FixedCofinalParametersCm (Parameters privateQuery)
open ScheduledNativeClockCm (generator cutoff gen)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalSelectedNativePlanCm (knobs probe rest)
open CofinalSplitPrivateColumnPlanCm (private_index)
open CofinalScheduleBudgetSplitCm (publicBudget)
open Wave3GPrivateTenCenteredVisit (raw)
open NumericPrivateOversamplePaidHistoryCm (fitsQuery)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 165000

def finish (narrow trim : Draw.Block CofinalWinningDriverCm.Tape)
    (column p : Parameters) (margin : ℚ) (N k : ℕ) (pos : 0 < N) :=
  CofinalOversamplePaidPrivateCm.finish narrow trim (fitsQuery p N pos) k (publicBudget k N)
    (knobs column margin) (probe column margin) (rest column margin)

def plan (narrow trim : Draw.Block CofinalWinningDriverCm.Tape)
    (column p : Parameters) (margin : ℚ) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (pos : 0 < u * v) :=
  CofinalBoundedPrivatePlanCm.plan (u := u) (v := v) (B p) (ζ p) rh grh
    (finish narrow trim column p margin (u * v) k pos)

theorem replay (narrow trim : Draw.Block CofinalWinningDriverCm.Tape)
    (column p : Parameters) (margin : ℚ) (k padding : ℕ)
    (literal : k = CofinalSplitPrivateColumnPlanCm.index column p margin padding)
    (base : (19/20 : ℝ) ≤ B p) (zp : (0 : ℝ) < ζ p) (small : (ζ p : ℝ) ≤ 1/4000)
    (room : 2 * (B p : ℝ) < (BitYCutoffCm.coefficient (gen k) : ℝ))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
      ∀ (pos : 0 < u * v) (odd : Odd (u * v)) (large : 4 ≤ u * v) (bits : List Bool),
        NumericPrivateExtractionCm.inputBits rh grh (u * v) (raw (u * v) (B p) (ζ p)) ≤ bits.length →
        (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh (raw (u * v) (B p) (ζ p)) (u * v))
          (plan narrow trim column p margin k rh grh pos) bits).1 = true →
        CofinalClockedTransportCm.Replay generator
          (CofinalOversampledWideFirstCoreCm.checked narrow trim) (u * v) k bits := by
  filter_upwards [NumericPrivateOversamplePaidHistoryCm.budgets p (knobs column margin) (probe column margin)
    (rest column margin) k padding base zp small room] with N paid
  intro u v _ _ same pos odd large bits adequate won
  subst N
  let q := privateQuery p (u * v) pos
  have index : k = EnumeratedScheduleCm.index
      (PlannedPrivateEntryCm.plan q (knobs column margin) (probe column margin) (rest column margin)) padding :=
    literal.trans (private_index column p margin padding (u * v) pos)
  apply CofinalOversamplePaidPrivateCm.replay narrow trim p pos k padding (knobs column margin)
    (probe column margin) (rest column margin) rh grh odd large (by rfl) index adequate won
  · intro I visits bill count fixed quota order widths charges
    exact (paid u v rfl pos rh grh visits bill count.le fixed quota order widths charges).1
  · intro I J d visits bill safe hit count fixed quota order widths charges
    exact (paid u v rfl pos rh grh visits bill count.le fixed
      (fun i => (Nat.le_add_right _ _).trans (quota i)) order widths charges).2 J d safe hit

end CofinalOversampleClosedReplayCm

#print axioms CofinalOversampleClosedReplayCm.replay
