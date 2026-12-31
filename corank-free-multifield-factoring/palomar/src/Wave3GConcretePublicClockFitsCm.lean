/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcretePublicBudgetRoomCm
public import Wave3GGoldenWholeRunCm
public import Wave3GConcreteTotalClockCm
public import CofinalGeneratedRoomCm
public import Wave3GConcretePrivateSourceCm

@[expose] public section

noncomputable section
namespace Wave3GConcretePublicClockFitsCm

open BitTape
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open KalaiCompositeRow (Classes classEquiv)
open ReachedCRTAdaptiveReblockCm (Draws)
open Wave3GPrivateTenCenteredVisit (raw)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 4000000

/-- The strict clock-rate room inequalities from `CofinalGeneratedRoomCm.Room`
and `hclock` for both the `privateRates` and `column` rate halves. -/
theorem room_rate_strict_bounds {target : ℝ} {g : ℕ}
    (room : CofinalGeneratedRoomCm.Room target g)
    (column privateRates : FixedCofinalParametersCm.Parameters)
    (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (mp : 0 < (margin : ℝ))
    (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : ScheduledNativeClockCm.gen k = g)
    (colEq : RationalBandSpecsCm.value column.base = room.common)
    (hclock : 2 * (RationalBandSpecsCm.value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    2 * (CofinalPrivateSizeRatesCm.B privateRates : ℝ) < CofinalScheduledWinsCm.coefficient k ∧
    2 * (CofinalPrivateSizeRatesCm.B privateRates : ℝ) + (z : ℝ) / 2 <
      CofinalScheduledWinsCm.coefficient k ∧
    2 * (CofinalPrivateSizeRatesCm.B column : ℝ) + (margin : ℝ) / 2 <
      CofinalScheduledWinsCm.coefficient k ∧
    2 * (CofinalPrivateSizeRatesCm.B column : ℝ) + (margin : ℝ) / 4 <
      CofinalScheduledWinsCm.coefficient k := by
  have hBpriv : CofinalPrivateSizeRatesCm.B privateRates =
      RationalBandSpecsCm.value privateRates.base := rfl
  have hBcol : CofinalPrivateSizeRatesCm.B column =
      RationalBandSpecsCm.value column.base := rfl
  have hcoef : CofinalScheduledWinsCm.coefficient k =
      (BitYCutoffCm.coefficient (ScheduledNativeClockCm.gen k) : ℝ) := rfl
  have hroom : 2 * (room.common : ℝ) + room.reserve <
      (BitYCutoffCm.coefficient g : ℝ) := room.room
  rw [genEq] at hcoef
  rw [hcoef]
  rw [hBpriv, hBcol, colEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- Any `candidate.Exec` on `(source privateRates k pos)` returning
`Compact.output (u * v) (some d)` whose guard bill fits `publicBudget k (u * v)`
immediately yields `False` in the presence of `∃ p, nativeFault p x`. -/
theorem early_factor_contradicts_nativeFault
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : FixedCofinalParametersCm.Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) (CofinalPrivateSizeRatesCm.B privateRates)
        (CofinalPrivateSizeRatesCm.ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History)
    (afterA privateCoins suffixBits tail : List Bool)
    (privateWork candidateWork d : ℕ)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (hcut : afterA = suffixBits ++ tail)
    (privateRun : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank
        (CofinalOversampleProductionObservedCm.source privateRates k pos))
      (CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos
        (KalaiCompositeRow.classEquiv.symm x.1) hA)
      privateCoins privateWork)
    (candRun : (CofinalOversampledWideFirstCoreCm.candidate
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      (CofinalOversampleProductionObservedCm.source privateRates k pos)
      (BitTape.Compact.output (u * v) (some d))
      (privateCoins ++ suffixBits) candidateWork)
    (safe : BitXHeap.Safe (u * v) d)
    (fits : CompactCandidateGuardBillCm.bill (u * v)
      (BitTape.Compact.output (u * v) (some d)) candidateWork ≤
      CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) :
    False := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  have hnoWin : ¬ CofinalOversampleProductionObservedCm.returnedWinner
      column privateRates margin k pos rh cg x :=
    (Wave3GConcretePublicBudgetRoomCm.nativeFault_unpack odd pos s x hfault).2.1
  obtain ⟨sw, hsw_fits, hran, _⟩ :=
    Wave3GGoldenWholeRunCm.landing_to_actualStore column privateRates margin k pos rh cg
      x.1 x.2.1 (List.ofFn x.2.2) hA afterA privateCoins suffixBits tail privateWork
      candidateWork (some d) hcomp hcut
      (Wave3GConcretePrivateSourceCm.source_x_eq privateRates k pos) privateRun candRun
      (fun d' hd => Option.some.inj hd ▸ safe) fits
  refine hnoWin ?_
  refine ⟨hA, afterA, suffixBits, tail,
    Block.fill checked.raw.Aux (BitTape.Compact.output (u * v) (some d)), sw,
    hcomp, hcut, hsw_fits, rfl, hran⟩

end Wave3GConcretePublicClockFitsCm

#print axioms Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds
#print axioms Wave3GConcretePublicClockFitsCm.early_factor_contradicts_nativeFault
