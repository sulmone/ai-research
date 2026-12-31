/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1BridgeCm
public import Wave3GConcreteGoldenFibreMemberCm
public import MainMarkedLevelGeometryCm
public import CofinalOddIndexedColumnRunCm
public import Wave3GConcreteNarrowAndSparseClosedCm
public import Wave3GConcretePrivMaxRateCm
public import Batteries.Tactic.OpenPrivate
public import MainLevelTapeNumbersCm
import all MainLevelTapeNumbersCm
public import BitAuxiliaryNumberSchedule
import all BitAuxiliaryNumberSchedule
public import ScheduledPrivateDivisorReturnCm
import all ScheduledPrivateDivisorReturnCm
import all Wave3GConcreteGoldenExecInstCm_draft
import all CofinalTypedTerminalAtomCm

public section

/-! Eventual arithmetic, geometry, early-bill, and Stage-4 quota discharges for `MasterCloseCm`:

1. `stage2_mainOrigin_geometry_eventual` & `concreteMainOriginCert_of_stage12`:
   Discharges `MainHybridReturnedNormCm.Geometry st1.cPlan st1.aKey`,
   `RetimedMainFloorOverrideCm.rational ≤ rationalCutoff`, and all three width bounds
   `≤ LateUniformProbeFamily.width` eventually from room hypotheses + `Stage1BridgeData`,
   and wraps `concreteMainOriginCert_of_stage2` with zero manual `V`/`hFloorCut`/`hSame*` obligations.
2. `stage2_earlyBillFits_eventual`:
   Uniformly bounds `ScheduledPrivateDivisorReturnCm.price` and `(tape (saved (some d))).length`
   over all proper divisors `d : Proper (u * v)` at `Rate 0`, combines with
   `stage2_total_work_rate_oversampled_full`, `CofinalPublicReceiptCostCm.receipt_rate`, and
   `MainReachedFactorReturnCm.scanFee` at `Rate (2 * B privateRates + z / 2) < coefficient k`,
   and discharges `hEarlyBillFits` via `Wave3GConcretePrivMaxRateCm.eventual_landingBill_fits_publicBudget`.
3. `stage4_concreteLedger_quota_eventual`:
   Upgrades `CofinalOddIndexedColumnRunCm.actual_access` to `r.base + len ≤ r.wideBase`
   (matching `narrowCert.belowWide` on `buildStage4ConcreteLedger`!), proves `GoodRows` and
   `CofinalActualOddRankSurplusCm.Binding` automatically, and discharges
   `CofinalFormedSparseQuotaCm.Quota ref.records ref.count` (`Stage34ExecInstBundle.hQuotaRef`)
   via `Wave3GConcreteNarrowAndSparseClosedCm.room_sparse_quota_eventual`.
-/

noncomputable section
namespace Wave3GConcreteGoldenStage24EventualCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open BitTape.TreeIO (tape width)
open BitTape.Private.Entry (Setting)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open PrivateMixedDriverTailCm (Ledger)
open KalaiCompositeRow (Classes classEquiv)
open CofinalIdealWinningFloorCm (Seeded)
open Wave3GPrivateTenCenteredVisit (raw)
open CofinalPrivateHistoryPlanCm (History)
open CofinalOversampleProductionObservedCm (source privateOut)
open CofinalScheduleBudgetSplitCm (publicBudget)
open Wave3GConcreteOpeningWiringCm (SetupOpened SetupScales nMain nWide nGrp auxCount auxGroups)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (Stage1Point)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData)
open Wave3GConcreteGoldenStage2ReadyCm (stage2FrameCap stage2_total_work_rate_oversampled_full)
open Wave3GConcreteGoldenStage4InstCm (SetupProposalsMatched concreteFamilyOfOpened
  concreteFieldsOfOpened narrowFieldSlotOfOrdinal)
open Wave3GConcreteGoldenExecInstCm (ConcreteMainOriginCert ConcreteWideItemsCert
  ConcreteNarrowMultiCert ReadyPeelFits buildStage4ConcreteLedger concreteCountCall)
open Wave3GConcreteGoldenFibreMemberCm (concreteMainOriginCert_of_stage2)
open private floor_bound from MainLevelTapeNumbersCm
open private ceil_cast from BitAuxiliaryNumberSchedule
open private readsCost code from ScheduledPrivateDivisorReturnCm
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 125000
set_option linter.style.haveILetI false

/-! ## Section 1. Main Hybrid Geometry, Width Bounds, & `stage2_mainOrigin_geometry_eventual` -/

private theorem H_mul_le_size_eventual (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ N : ℕ in atTop, K * IntegerInputScales.H N ≤ (N.size : ℝ) := by
  have hKpos : (0 : ℝ) < K := by linarith
  filter_upwards [IntegerInputScales.Dtop.eventually_ge_atTop (K ^ 3),
    IntegerInputScales.geometry, eventually_ge_atTop (4 : ℕ)] with N hDK hGeo hN4
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hDge1 : 1 ≤ IntegerInputScales.D N := hGeo.1
  have hLamPos : 0 < IntegerInputScales.lam N := by linarith [hGeo.2.1]
  have hCube : K ^ 3 ≤ ((IntegerInputScales.D N) ^ (1 / 3 : ℝ)) ^ 3 := by
    have hDnn : 0 ≤ IntegerInputScales.D N := by linarith
    have hpow : ((IntegerInputScales.D N) ^ (1 / 3 : ℝ)) ^ 3 = IntegerInputScales.D N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDnn]
      norm_num
    rw [hpow]
    exact hDK
  have hKLeD13 : K ≤ (IntegerInputScales.D N) ^ (1 / 3 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hD13nn : 0 ≤ (IntegerInputScales.D N) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : ((IntegerInputScales.D N) ^ (1 / 3 : ℝ)) ^ 3 < K ^ 3 :=
      pow_lt_pow_left₀ hlt hD13nn (by decide : 3 ≠ 0)
    linarith
  have hD13ge1 : 1 ≤ (IntegerInputScales.D N) ^ (1 / 3 : ℝ) := hK.trans hKLeD13
  have hKD13LeD : K * (IntegerInputScales.D N) ^ (1 / 3 : ℝ) ≤ IntegerInputScales.D N := by
    have hDnn : 0 ≤ IntegerInputScales.D N := by linarith
    have hpow : ((IntegerInputScales.D N) ^ (1 / 3 : ℝ)) ^ 3 = IntegerInputScales.D N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDnn]
      norm_num
    nlinarith [sq_nonneg ((IntegerInputScales.D N) ^ (1 / 3 : ℝ))]
  have hKHLeLog : K * IntegerInputScales.H N ≤ Real.log (N : ℝ) := by
    unfold IntegerInputScales.H
    have hDlam : IntegerInputScales.D N * IntegerInputScales.lam N = Real.log (N : ℝ) :=
      div_mul_cancel₀ _ hLamPos.ne'
    calc K * ((IntegerInputScales.D N) ^ (1 / 3 : ℝ) * IntegerInputScales.lam N)
        = (K * (IntegerInputScales.D N) ^ (1 / 3 : ℝ)) * IntegerInputScales.lam N := by ring
      _ ≤ IntegerInputScales.D N * IntegerInputScales.lam N :=
          mul_le_mul_of_nonneg_right hKD13LeD hLamPos.le
      _ = Real.log (N : ℝ) := hDlam
  have hLogLeSize : Real.log (N : ℝ) ≤ (N.size : ℝ) := by
    have hLt2 : (N : ℝ) < (2 : ℝ) ^ N.size := by exact_mod_cast Nat.lt_size_self N
    have hLog2 : Real.log (N : ℝ) < (N.size : ℝ) * Real.log 2 := by
      have h := Real.log_lt_log hNpos hLt2
      rwa [Real.log_pow] at h
    have hL2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hSnn : (0 : ℝ) ≤ N.size := Nat.cast_nonneg _
    nlinarith
  exact hKHLeLog.trans hLogLeSize

private theorem timeBits_le_div100_eventual :
    ∀ᶠ N : ℕ in atTop, 100 * (FifthWindowCase.timeBits N + 1) ≤ N.size := by
  have hU := (LatePrivateCutoffs.units_limit (c := (1 : ℚ)) (by norm_num : (0 : ℝ) < ((1 : ℚ) : ℝ))).eventually
    (Iio_mem_nhds (by norm_num : ((1 : ℚ) : ℝ) < 2))
  filter_upwards [hU, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    H_mul_le_size_eventual 800 (by norm_num), eventually_ge_atTop (2 ^ 200 : ℕ)] with N hU1 hHpos hKH hBig
  have hLogU : Real.log (LatePrivateCutoffs.units 1 N : ℝ) < 2 * IntegerInputScales.H N :=
    (div_lt_iff₀ hHpos).mp hU1
  have hTLeCeil : (FifthWindowCase.timeBits N : ℝ) ≤
      (⌈(1 : ℚ) * (FifthWindowCase.timeBits N : ℚ) / (83 / 100)⌉₊ : ℕ) := by
    have hcast : (⌈(1 : ℚ) * (FifthWindowCase.timeBits N : ℚ) / (83 / 100)⌉₊ : ℕ) =
        ⌈((1 : ℚ) : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100)⌉₊ := by
      rw [← ceil_cast]; push_cast; rfl
    rw [hcast]
    have hnn : (0 : ℝ) ≤ FifthWindowCase.timeBits N := Nat.cast_nonneg _
    exact (show (FifthWindowCase.timeBits N : ℝ) ≤
        ((1 : ℚ) : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100) by push_cast; linarith).trans
      (Nat.le_ceil _)
  have hLogPow : Real.log (LatePrivateCutoffs.units 1 N : ℝ) =
      (⌈(1 : ℚ) * (FifthWindowCase.timeBits N : ℚ) / (83 / 100)⌉₊ : ℝ) * Real.log 2 := by
    unfold LatePrivateCutoffs.units
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hLog2Lo : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (show (1 / 2 : ℝ) < 0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
  have hTReal : (FifthWindowCase.timeBits N : ℝ) ≤ 4 * IntegerInputScales.H N := by
    have h1 : (FifthWindowCase.timeBits N : ℝ) * (1 / 2 : ℝ) ≤
        (⌈(1 : ℚ) * (FifthWindowCase.timeBits N : ℚ) / (83 / 100)⌉₊ : ℝ) * Real.log 2 :=
      mul_le_mul hTLeCeil hLog2Lo (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hSz200 : 200 ≤ N.size := by
    have h := Nat.size_le_size hBig
    rw [Nat.size_pow] at h
    omega
  have h100Real : (100 * (FifthWindowCase.timeBits N + 1) : ℝ) ≤ (N.size : ℝ) := by
    have hSzR : (200 : ℝ) ≤ N.size := by exact_mod_cast hSz200
    linarith
  exact_mod_cast h100Real

private theorem floor_search_le_uniform_eventual {B : ℚ} (hB0 : 0 ≤ B) (hB1 : B ≤ 24 / 25) :
    ∀ᶠ N : ℕ in atTop,
      RetimedMainFloorOverrideCm.search N B ≤ LateUniformProbeFamily.width N := by
  have hdp : 0 < RetimedMainFloorOverrideCm.delta := by
    norm_num [RetimedMainFloorOverrideCm.delta, TenScreenSchedule.delta_10]
  have hScale := (AuxiliaryPrintedScales.alphabetScale RetimedMainFloorOverrideCm.delta
    ((B : ℝ) + 1 / 100) hdp (by
      have hB0r : (0 : ℝ) ≤ B := by exact_mod_cast hB0
      linarith)).eventually (Iio_mem_nhds (by
        have hB1r : (B : ℝ) ≤ ((24 / 25 : ℚ) : ℝ) := by exact_mod_cast hB1
        norm_num at hB1r
        linarith : (B : ℝ) + 1 / 100 < 2))
  filter_upwards [hScale, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    H_mul_le_size_eventual 4 (by norm_num), eventually_gt_atTop (0 : ℕ)] with N hSc hHpos h4H hPos
  rw [RetimedMainFloorOverrideCm.search_eq hPos B]
  unfold AuxiliaryPrintedScales.alphabet LateUniformProbeFamily.width
  apply Nat.pow_le_pow_right (by decide)
  have hLog : Real.log (AuxiliaryPrintedScales.alphabet RetimedMainFloorOverrideCm.delta
      ((B : ℝ) + 1 / 100) N : ℝ) < 2 * IntegerInputScales.H N :=
    (div_lt_iff₀ hHpos).mp hSc
  have hLogPow : Real.log (AuxiliaryPrintedScales.alphabet RetimedMainFloorOverrideCm.delta
      ((B : ℝ) + 1 / 100) N : ℝ) =
      (AuxiliaryPrintedScales.bits RetimedMainFloorOverrideCm.delta ((B : ℝ) + 1 / 100) N : ℝ) *
        Real.log 2 := by
    unfold AuxiliaryPrintedScales.alphabet
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hLog2Lo : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (show (1 / 2 : ℝ) < 0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
  have hBitsReal : (AuxiliaryPrintedScales.bits RetimedMainFloorOverrideCm.delta
      ((B : ℝ) + 1 / 100) N : ℝ) ≤ (2 * N.size : ℝ) := by
    have hnn : (0 : ℝ) ≤ AuxiliaryPrintedScales.bits RetimedMainFloorOverrideCm.delta
        ((B : ℝ) + 1 / 100) N := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hBitsReal

/-- Eventually for any cofinal `column` with `0 ≤ B column ≤ 24/25`, the retimed Main floor
rational cutoff fits below `FifthOwnRationalPopulation.rationalCutoff N` and EVERY Main frame width
(`first`, `later`, and `RetimedMainFloorOverrideCm.search`) fits below `LateUniformProbeFamily.width N`. -/
theorem main_plan_widths_le_uniform_eventual (column : Parameters)
    (hB0 : (0 : ℚ) ≤ B column) (hB1 : B column ≤ 24 / 25) :
    ∀ᶠ N : ℕ in atTop,
      RetimedMainFloorOverrideCm.rational N ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      (∀ k (a : Setting k N) p,
        ((MainRetimedMarkedReserveCm.plan N (B column)).first a p).s.V ≤
          LateUniformProbeFamily.width N) ∧
      (∀ k (a : Setting k N) h j q (s : ZMod q),
        ((MainRetimedMarkedReserveCm.plan N (B column)).later a q s h j).s.V ≤
          LateUniformProbeFamily.width N) ∧
      RetimedMainFloorOverrideCm.search N (MainRetimedMarkedReserveCm.plan N (B column)).floor ≤
        LateUniformProbeFamily.width N := by
  filter_upwards [CofinalMainStockReceiptCm.floor_stock, timeBits_le_div100_eventual,
    floor_search_le_uniform_eventual hB0 hB1, eventually_gt_atTop (0 : ℕ)] with N hCut hTB hFl hPos
  let inp : MainLevelTapeNumbersCm.Input :=
    { N := N
      a := column.base.numerator
      b := column.base.denominator
      j := 0
      live := hPos
      den := column.base.positive
      baseLe := column.baseBound
      indexLe := Nat.zero_le _ }
  have hBinp : MainLevelTapeNumbersCm.B inp = B column := rfl
  have hBaseLe : Wave3GPrivateTenMainInputs.base N (B column) ≤ N.size := by
    have h1 := floor_bound inp
    rw [hBinp] at h1
    dsimp only [inp] at h1
    have hEq : Wave3GPrivateTenMainInputs.base N (B column) =
        MainRetimedCutRecurrenceCm.base N (B column) :=
      (MainRetimedCutRecurrenceCm.floor_eq N (B column)).symm
    rw [hEq]
    omega
  have hCapLe : MainLevelTapeNumbersCm.cap N ≤ 2 * N.size := by
    unfold MainLevelTapeNumbersCm.cap
    omega
  have hBoxLe : ∀ e, e ≤ 2 * N.size →
      Wave3GPrivateTenMainInputs.width N (B column) e ≤ LateUniformProbeFamily.width N := by
    intro e he
    unfold Wave3GPrivateTenMainInputs.width LateUniformProbeFamily.width FifthWindowCase.boxBits
    apply Nat.pow_le_pow_right (by decide)
    omega
  refine ⟨hCut, ?_, ?_, hFl⟩
  · intro k a p
    have hri : RetimedMainCallbackCm.routes ((MainRetimedMarkedReserveCm.plan N (B column)).tag p) ≤ 6 := by
      have := RetimedMainWidthCm.route_bound ((MainRetimedMarkedReserveCm.plan N (B column)).tag p)
      omega
    have hLvlEq : MainRoutedSchedule.levelBits N
        (RetimedMainCallbackCm.routes ((MainRetimedMarkedReserveCm.plan N (B column)).tag p)) =
        MainRetimedMarkedReserveCm.level N (B column)
          (RetimedMainCallbackCm.routes ((MainRetimedMarkedReserveCm.plan N (B column)).tag p)) := by
      unfold MainRetimedMarkedReserveCm.level
      rw [ite_eq_left hri]
    change Wave3GPrivateTenMainInputs.width N (B column)
      (MainRoutedSchedule.levelBits N
        (RetimedMainCallbackCm.routes ((MainRetimedMarkedReserveCm.plan N (B column)).tag p))) ≤ _
    rw [hLvlEq]
    have hBnd := MainMarkedLevelTapeNumbersCm.level_bound inp
      (RetimedMainCallbackCm.routes ((MainRetimedMarkedReserveCm.plan N (B column)).tag p))
    rw [hBinp] at hBnd
    exact hBoxLe _ (hBnd.trans hCapLe)
  · intro k a h j q s
    change Wave3GPrivateTenMainInputs.width N (B column)
      (MainRetimedMarkedReserveCm.level N (B column) j) ≤ _
    have hBnd := MainMarkedLevelTapeNumbersCm.level_bound inp j
    rw [hBinp] at hBnd
    exact hBoxLe _ (hBnd.trans hCapLe)

private theorem cursor_run_length {σ j : ℕ} :
    ∀ {d : ℕ} {bits tail : List Bool} {xs : List (Option ℤ)},
      RoughDyadicCoefficientCursor.run σ j d bits = some (xs, tail) → xs.length = d
  | 0, _, _, _, h => by
    simp only [RoughDyadicCoefficientCursor.run, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | d + 1, bits, tail, xs, h => by
    unfold RoughDyadicCoefficientCursor.run at h
    cases h1 : RoughDyadicCoefficientCursor.scalarCursor σ j (j ^ 24) bits with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨z, mid⟩ := p
      simp only [h1, Option.bind_some] at h
      cases h2 : RoughDyadicCoefficientCursor.run σ j d mid with
      | none => simp [h2] at h
      | some p2 =>
        obtain ⟨zs, last⟩ := p2
        simp only [h2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, cursor_run_length h2]

private theorem xs_eq_listed_decode {d : ℕ} {xs : List (Option ℤ)}
    (hlen : xs.length = d) (hno : none ∉ xs) :
    xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs) := by
  apply List.ext_getElem
  · simp [VectorCoefficientLaw.listed, hlen]
  · intro i hi1 hi2
    have hgetSome : ∃ z : ℤ, xs[i]'hi1 = some z := by
      cases hval : xs[i]'hi1 with
      | none => exact False.elim (hno (hval ▸ List.getElem_mem hi1))
      | some z => exact ⟨z, rfl⟩
    obtain ⟨z, hz⟩ := hgetSome
    simp only [VectorCoefficientLaw.listed, PhysicalFiniteSampler.decode, List.getElem_ofFn]
    rw [List.getElem?_eq_getElem hi1, hz]
    rfl

private theorem main_leaf_valid_and_decoded {N n Q r σ : ℕ} [NeZero N]
    {leaf : Accepted n} {mid tail : List Bool}
    (hSlot : (RetimedMainNoiseSlotCm.reader σ N n Q r).read mid = some (.row leaf, tail)) :
    leaf.Q = Q ∧ leaf.r = r ∧
    leaf.field = MainParentChildIncidences.tapeForm leaf.Q leaf.r
      (BitYSetup.Field.baseForm N n leaf.Q leaf.r) leaf.coefficients ∧
    leaf.coefficients = VectorCoefficientLaw.listed
      (PhysicalFiniteSampler.decode (n + 2) leaf.coefficients) := by
  rw [RetimedMainNoiseSlotCm.reader_read] at hSlot
  obtain ⟨xs, hRun, hRes⟩ := RetimedMainNoiseSlotCm.slot_reached hSlot
  have hLen : xs.length = n + 2 := cursor_run_length hRun
  have hPool : RetimedMainNoisePoolCm.poolRun (N := N) σ (BitYSetup.Field.baseForm N n) Q r 1 mid =
      some ([.row leaf], tail) := by
    unfold RetimedMainNoisePoolCm.poolRun
    rw [hSlot]; rfl
  obtain ⟨hQ, hR, hValid⟩ := RetimedMainNoisePoolCm.pool_rows hPool leaf List.mem_cons_self
  unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at hRes
  cases hSetup : PhysicalFieldSetup.run (N := N) Q r (BitYSetup.Field.baseForm N n Q r) xs with
  | failed => simp [hSetup] at hRes
  | factor _ _ => simp [hSetup] at hRes
  | row F =>
    have hLeafEq : leaf = ⟨Q, r, xs, F⟩ := Outcome.row.inj (N := N) (by simpa [hSetup] using hRes)
    have hXsEq : leaf.coefficients = xs := congrArg Accepted.coefficients hLeafEq
    refine ⟨hQ, hR, ?_, ?_⟩
    · rw [hQ, hR]; exact hValid.coefficients
    · exact xs_eq_listed_decode (hXsEq ▸ hLen) hValid.complete

/-- Extract `MainHybridReturnedNormCm.Geometry st1.cPlan st1.aKey`, `hSameQ`, `hSameR`,
`hSameD`, `hSameF`, `hFloorCut`, `hTopV`, `hLaterV`, and `hFloorV` eventually from room
hypotheses + `Stage1BridgeData`, plus a 1-line `concreteMainOriginCert_of_stage12` constructor! -/
theorem stage2_mainOrigin_geometry_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] (_huv : u * v = N)
        (odd : Odd (u * v)) (pos : 0 < u * v)
        (s : ConcreteSetup rh grh column privateRates margin k odd pos)
        (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
          (s.toAdmitted.before + s.toAdmitted.fresh))
        (hA : History) (afterA : List Bool)
        (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
        (_hMatch : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupProposalsMatched setupOut)
        (wFirst wGrouped wPrelude wFeed : ℕ)
        (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA
          setupOut wFirst wGrouped wPrelude wFeed),
        MainHybridReturnedNormCm.Geometry st1.cPlan st1.aKey ∧
        RetimedMainFloorOverrideCm.rational st1.qSplit.N ≤
          FifthOwnRationalPopulation.rationalCutoff st1.qSplit.N ∧
        (∀ p, (st1.cPlan.first st1.aKey p).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N) ∧
        (∀ h j q (sZ : ZMod q),
          (st1.cPlan.later st1.aKey q sZ h j).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N) ∧
        RetimedMainFloorOverrideCm.search st1.qSplit.N st1.cPlan.floor ≤
          LateUniformProbeFamily.width st1.qSplit.N ∧
        (letI : NeZero (u * v) := ⟨pos.ne'⟩
         (setupOut.main.PMain none).Q = (st1.hqN ▸ st1.aKey).s.Q ∧
         (setupOut.main.PMain none).r = (st1.hqN ▸ st1.aKey).s.r ∧
         (st1.hqN ▸ st1.aKey).s.n + 2 = nMain (u * v) + 2 ∧
         HEq (BitYSetup.Field.Guard.F (st1.hqN ▸ st1.aKey).s) (setupOut.main.PMain none).form) := by
  obtain ⟨hLoR, _, hHi, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hLoQ : (9508 / 10000 : ℚ) ≤ B column :=
    (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hLoR)
  have hB0 : (0 : ℚ) ≤ B column := (by norm_num : (0 : ℚ) ≤ 9508 / 10000).trans hLoQ
  filter_upwards [MainMarkedLevelGeometryCm.geometry hLoQ hHi,
    main_plan_widths_le_uniform_eventual column hB0 hHi] with N hGeoPlan hWidths
  intro u v hu hv huv odd pos s x hA afterA setupOut hMatch wFirst wGrouped wPrelude wFeed st1
  subst huv
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  obtain ⟨hLeafQ, hLeafR, hLeafField, hLeafDec⟩ := main_leaf_valid_and_decoded setupOut.main.hMainSlot
  rcases st1 with ⟨qSplit, hqN, pStock, headBand, restBands, hDesc, firstJob, restJobs, hJobs,
    cFirst, cGrouped, cPrelude, hAfterSplit, cPlan, aKey, tag, levels, probes, mounted, geom,
    aKey_n_eq, aKey_Q_eq, aKey_r_eq, aKey_f_eq, aKey_xs_eq, aKey_bad_eq, hPlanEq,
    outSetup, outAux, outWide, mainPhase, grpTape, wideTape, outFirstOf, outGroupedOf, outPreludeOf,
    hWideSourcesIndep, hExecH, hOutWideGeom, hPhasePortH, hGrpTapePortH, hWideTapePortH,
    MMainSeed, MWideSeed, MGrpSeed, outsMain, rowsMain, outsWide, rowsWide, outsGrp, rowsGrp,
    hTypedMain, hAccMain, hTypedWide, hAccWide, hWideArchiveTape, hWideScanTape,
    hTypedGrp, hAccGrp, hGrpArchiveTape, hGrpScanTape,
    _, _, _, _, _, _, _, _, _, _, _⟩
  rcases qSplit with ⟨qN, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩
  change qN = u * v at hqN
  subst hqN
  dsimp only at aKey_n_eq aKey_Q_eq aKey_r_eq aKey_f_eq aKey_xs_eq hPlanEq
  have hQEq : (setupOut.main.PMain none).Q = aKey.s.Q :=
    hMatch.main.Q.trans aKey_Q_eq.symm
  have hREq : (setupOut.main.PMain none).r = aKey.s.r :=
    hMatch.main.r.trans aKey_r_eq.symm
  have hNEq : aKey.s.n = nMain (u * v) := aKey_n_eq
  have hXsEq : aKey.s.xs = setupOut.main.leafMain.coefficients := aKey_xs_eq
  have hDecCast : aKey.s.xs =
      VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (aKey.s.n + 2) aKey.s.xs) := by
    rw [hNEq, hXsEq]
    exact hLeafDec
  have hGuardF : HEq (BitYSetup.Field.Guard.F aKey.s) (setupOut.main.PMain none).form := by
    have hFormEq : (setupOut.main.PMain none).form =
        MainParentChildIncidences.tapeForm setupOut.main.leafMain.Q setupOut.main.leafMain.r
          (BitYSetup.Field.baseForm (u * v) (nMain (u * v))
            setupOut.main.leafMain.Q setupOut.main.leafMain.r)
          setupOut.main.leafMain.coefficients := by
      rw [setupOut.main.hPMainForm none]
      exact hLeafField
    rw [hFormEq]
    have hBaseHEq : HEq aKey.s.f
        (BitYSetup.Field.baseForm (u * v) (nMain (u * v))
          setupOut.main.leafMain.Q setupOut.main.leafMain.r) := by
      have hRec : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
          (f₁ : FieldIncidences.Form (n₁ + 2)) (f₂ : FieldIncidences.Form (n₂ + 2)),
          hn ▸ f₁ = f₂ → HEq f₁ f₂ := by
        intro n₁ n₂ hn f₁ f₂ h
        subst hn
        exact heq_of_eq h
      exact hRec aKey_n_eq aKey.s.f _ aKey_f_eq
    have hCast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        {Q₁ Q₂ r₁ r₂ : ℕ} (hQ : Q₁ = Q₂) (hR : r₁ = r₂)
        {f₁ : FieldIncidences.Form (n₁ + 2)} {f₂ : FieldIncidences.Form (n₂ + 2)}
        (hf : HEq f₁ f₂) {xs₁ xs₂ : List (Option ℤ)} (hxs : xs₁ = xs₂),
        HEq (MainParentChildIncidences.tapeForm Q₁ r₁ f₁ xs₁)
            (MainParentChildIncidences.tapeForm Q₂ r₂ f₂ xs₂) := by
      intro n₁ n₂ hn Q₁ Q₂ r₁ r₂ hQ hR f₁ f₂ hf xs₁ xs₂ hxs
      subst hn hQ hR hxs
      cases eq_of_heq hf
      exact HEq.rfl
    exact hCast hNEq aKey_Q_eq aKey_r_eq hBaseHEq hXsEq
  have hMainGeo : MainHybridReturnedNormCm.Geometry cPlan aKey := by
    rw [hPlanEq]
    exact hGeoPlan k aKey geom hDecCast
  dsimp only
  refine ⟨hMainGeo, hWidths.1, ?_, ?_, ?_, hQEq, hREq, congrArg (· + 2) hNEq, hGuardF⟩
  · intro p
    rw [hPlanEq]
    exact hWidths.2.1 k aKey p
  · intro h j q sZ
    rw [hPlanEq]
    exact hWidths.2.2.1 k aKey h j q sZ
  · rw [hPlanEq]
    exact hWidths.2.2.2

/-- One-line wrapper constructing `ConcreteMainOriginCert` directly from `Stage1BridgeData` +
`stage2_mainOrigin_geometry_eventual` + Stage-2 `completed`/`numbered`/`hPaid`, with ZERO manual
`V` / `hFloorCut` / `hTopV` / `hLaterV` / `hFloorV` / `hSame*` obligations! -/
@[expose] def concreteMainOriginCert_of_stage12
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    {wFirst wGrouped wPrelude wFeed : ℕ}
    (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA
      setupOut wFirst wGrouped wPrelude wFeed)
    (hGeo : MainHybridReturnedNormCm.Geometry st1.cPlan st1.aKey)
    (hFloorCut : RetimedMainFloorOverrideCm.rational st1.qSplit.N ≤
      FifthOwnRationalPopulation.rationalCutoff st1.qSplit.N)
    (hTopV : ∀ p, (st1.cPlan.first st1.aKey p).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N)
    (hLaterV : ∀ h j q (sZ : ZMod q),
      (st1.cPlan.later st1.aKey q sZ h j).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N)
    (hFloorV : RetimedMainFloorOverrideCm.search st1.qSplit.N st1.cPlan.floor ≤
      LateUniformProbeFamily.width st1.qSplit.N)
    (hSame : letI : NeZero (u * v) := ⟨pos.ne'⟩
      (setupOut.main.PMain none).Q = (st1.hqN ▸ st1.aKey).s.Q ∧
      (setupOut.main.PMain none).r = (st1.hqN ▸ st1.aKey).s.r ∧
      (st1.hqN ▸ st1.aKey).s.n + 2 = nMain (u * v) + 2 ∧
      HEq (BitYSetup.Field.Guard.F (st1.hqN ▸ st1.aKey).s) (setupOut.main.PMain none).form)
    (hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    {lo hi W fare minRows rowCount : ℕ}
    (completed : List (ReachedRow (u * v))) (numbered : List (Record (u * v)))
    (hIdx : completed.map ReachedRow.index = List.range' 0 rowCount)
    (hRecs : completed.map (ReachedRow.receipt lo hi) = numbered.map (frame lo hi))
    (hPaid : ∀ r ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 MainSettledSettingCm.coordinates
      (st1.hqN ▸ st1.aKey).key lo hi (st1.hqN ▸ st1.aKey).s.Q (st1.hqN ▸ st1.aKey).s.r
      20 W fare (MainHybridReaderCm.source (st1.hqN ▸ st1.cPlan) (st1.hqN ▸ st1.aKey)) r)
    (mask : List Bool) :
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    ConcreteMainOriginCert setupOut rowCount
      ((((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
        (2 * minRows)).map Prod.fst) mask := by
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  rcases st1 with ⟨qSplit, hqN, pStock, headBand, restBands, hDesc, firstJob, restJobs, hJobs,
    cFirst, cGrouped, cPrelude, hAfterSplit, cPlan, aKey, tag, levels, probes, mounted, geom,
    aKey_n_eq, aKey_Q_eq, aKey_r_eq, aKey_f_eq, aKey_xs_eq, aKey_bad_eq, hPlanEq,
    outSetup, outAux, outWide, mainPhase, grpTape, wideTape, outFirstOf, outGroupedOf, outPreludeOf,
    hWideSourcesIndep, hExecH, hOutWideGeom, hPhasePortH, hGrpTapePortH, hWideTapePortH,
    MMainSeed, MWideSeed, MGrpSeed, outsMain, rowsMain, outsWide, rowsWide, outsGrp, rowsGrp,
    hTypedMain, hAccMain, hTypedWide, hAccWide, hWideArchiveTape, hWideScanTape,
    hTypedGrp, hAccGrp, hGrpArchiveTape, hGrpScanTape,
    _, _, _, _, _, _, _, _, _, _, _⟩
  rcases qSplit with ⟨qN, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩
  change qN = u * v at hqN
  subst hqN
  exact concreteMainOriginCert_of_stage2 setupOut cPlan aKey
    hSame.1 hSame.2.1 hSame.2.2.1 hSame.2.2.2 hGeo hFloorCut hTopV hLaterV hFloorV hRoughCut
    completed numbered hIdx hRecs hPaid mask

/-! ## Section 2. Stage-2 Early-Factor Bill Fit (`stage2_earlyBillFits_eventual`) -/

private structure EarlyDivPair where
  n : ℕ
  v : ℕ
  a : ℕ

private def EarlyDivPair.base (p : EarlyDivPair) : ℕ := p.n.size + p.v + p.a.size

private theorem earlyDivPair_small :
    BitYFeasible.Small EarlyDivPair.base (fun p =>
      Pair.cost p.n 0 (BitZGate.fuel code p.n 0 p.v) p.a 1) := by
  have nBits : BitYFeasible.Small EarlyDivPair.base (fun p => p.n.size) :=
    BitYFeasible.Small.scale.mono (fun p => by unfold EarlyDivPair.base; omega)
  have kBits : BitYFeasible.Small EarlyDivPair.base (fun _ => (0 : ℕ).size) := .const 0
  have visit : BitYFeasible.Small EarlyDivPair.base (fun p => p.v) :=
    BitYFeasible.Small.scale.mono (fun p => by unfold EarlyDivPair.base; omega)
  have aBits : BitYFeasible.Small EarlyDivPair.base (fun p => p.a.size) :=
    BitYFeasible.Small.scale.mono (fun p => by unfold EarlyDivPair.base; omega)
  have bBits : BitYFeasible.Small EarlyDivPair.base (fun _ => (1 : ℕ).size) := .const 1
  have packed : BitYFeasible.Small EarlyDivPair.base (fun _ => (BitYBatch.pack 0 0).size) :=
    .const (BitYBatch.pack 0 0).size
  have steps := ((((((BitYFeasible.Small.const (BitXCursor.Heap.mountOps code).length).add
    ((BitYFeasible.Small.const 9).mul nBits)).add ((BitYFeasible.Small.const 11).mul kBits)).add
    (.const 15)).add (.const 12)).add (.const 8)).add
    (((BitYFeasible.Small.const 93).mul visit).add (.const 6))
  exact Pair.price_small nBits packed steps aBits bBits

private theorem discovered_nil_width_le {N d : ℕ} (hd : d < N) :
    width (BitTape.Private.Capture.Slot.discovered .nil d) ≤ 4 * N.size + 20 := by
  have hNumD := Genus.width_num d
  have hSzD : d.size ≤ N.size := Nat.size_le_size hd.le
  have hTag2 : width (T.tag 2) ≤ 10 := by decide
  unfold BitTape.Private.Capture.Slot.discovered BitTape.Private.Capture.Slot.closed
  simp only [TreeIO.pair_width, TreeIO.nil_width]
  omega

/-- Uniform `Rate 0` bound on `ScheduledPrivateDivisorReturnCm.price N (Compact.bin j) (Compact.bin f) [] .nil d`
and `(tape (MainFactorPickCm.saved (some d))).length` over ALL proper divisors `d : MainFactorPickCm.Proper N`! -/
theorem earlyDivisorReturn_rate0 {X : ℕ → Type} (j f : Cost X)
    (hj : Rate 0 (fun N x => (j N x).size)) (hf : Rate 0 (fun N x => (f N x).size)) :
    ∃ cap : Cost X, Rate 0 cap ∧
      ∀ N (x : X N) (d : MainFactorPickCm.Proper N),
        ScheduledPrivateDivisorReturnCm.price N (Compact.bin (j N x)) (Compact.bin (f N x))
          [] .nil d.val + (tape (MainFactorPickCm.saved (some d))).length ≤ cap N x := by
  obtain ⟨deg, hdeg⟩ := earlyDivPair_small
  let base : Cost X := fun N _ => (2 * (4 * N.size + 20) + 2) + (40 * (4 * N.size + 20) + 30) + N.size
  let cap : Cost X := fun N x =>
    (base N x + 2) ^ deg + 12 * N.size + (j N x).size + (f N x).size + (4 * N.size + 20) + 60
  have hBaseR : Rate 0 base :=
    ((((Rate.c 2).left (((Rate.c 4).left Rate.bits).add (Rate.c 20))).add (Rate.c 2)).add
      (((Rate.c 40).left (((Rate.c 4).left Rate.bits).add (Rate.c 20))).add (Rate.c 30))).add Rate.bits
  have hCapR : Rate 0 cap :=
    ((((((hBaseR.add (Rate.c 2)).pow deg).add ((Rate.c 12).left Rate.bits)).add hj).add hf).add
      (((Rate.c 4).left Rate.bits).add (Rate.c 20))).add (Rate.c 60)
  refine ⟨cap, hCapR, fun N x d => ?_⟩
  have hdLt : d.val < N := d.property.2.1
  have hW : width (BitTape.Private.Capture.Slot.discovered .nil d.val) ≤ 4 * N.size + 20 :=
    discovered_nil_width_le hdLt
  have hTokSz : (TreeIO.token (BitTape.Private.Capture.Slot.discovered .nil d.val)).size ≤
      2 * (4 * N.size + 20) + 2 := by
    have h1 : (TreeIO.token (BitTape.Private.Capture.Slot.discovered .nil d.val)).size =
        width (BitTape.Private.Capture.Slot.discovered .nil d.val) := by
      rw [← Compact.bin_len, TreeIO.bin_token, TreeIO.tape_len]
    omega
  have hDSz : d.val.size ≤ N.size := Nat.size_le_size hdLt.le
  have hPairLe : Pair.cost (TreeIO.token (BitTape.Private.Capture.Slot.discovered .nil d.val)) 0
      (BitZGate.fuel code (TreeIO.token (BitTape.Private.Capture.Slot.discovered .nil d.val)) 0
        (readsCost (BitTape.Private.Capture.Slot.discovered .nil d.val))) d.val 1 ≤
      (base N x + 2) ^ deg := by
    let p : EarlyDivPair :=
      ⟨TreeIO.token (BitTape.Private.Capture.Slot.discovered .nil d.val),
       readsCost (BitTape.Private.Capture.Slot.discovered .nil d.val), d.val⟩
    have hp := hdeg p
    have hpBase : p.base ≤ base N x := by
      dsimp only [p, EarlyDivPair.base, readsCost, base]
      omega
    exact hp.trans (Nat.pow_le_pow_left (by omega) deg)
  have hSavedLen : (tape (MainFactorPickCm.saved (some d))).length ≤ 4 * N.size + 20 := by
    rw [TreeIO.tape_len]
    exact hW
  unfold ScheduledPrivateDivisorReturnCm.price CompactFactorReturnCm.price
  simp only [Arena.payload, Verify.bits_length, BitXHeap.encode_length, Compact.bin_len,
    List.length_nil]
  dsimp only [cap]
  omega

private theorem batch_length_le_mul {α : Type} (f : α → T) (M : ℕ) :
    ∀ (xs : List α), (∀ a ∈ xs, width (f a) ≤ M) →
      (batch f xs).length ≤ xs.length * (M + 2)
  | [], _ => by simp [batch]
  | a :: xs, h => by
    have ha : width (f a) ≤ M := h a List.mem_cons_self
    have hrest : (batch f xs).length ≤ xs.length * (M + 2) :=
      batch_length_le_mul f M xs (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hseg : (BitTape.Packing.segment (f a)).length ≤ M + 2 := by
      simp only [BitTape.Packing.segment, List.length_append, TreeIO.tape_len,
        List.length_cons, List.length_nil]
      omega
    have hcons : (batch f (a :: xs)).length =
        (BitTape.Packing.segment (f a)).length + (batch f xs).length := by
      simp only [batch, List.flatMap_cons, List.length_append]
    rw [hcons, List.length_cons, Nat.succ_mul]
    omega

private theorem batch_length_le_of_seg {α : Type} (f : α → T) (M : ℕ) :
    ∀ (xs : List α), (∀ a ∈ xs, (BitTape.Packing.segment (f a)).length ≤ M) →
      (batch f xs).length ≤ xs.length * M
  | [], _ => by simp [batch]
  | a :: xs, h => by
    have ha := h a List.mem_cons_self
    have hrest := batch_length_le_of_seg f M xs (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hcons : (batch f (a :: xs)).length =
        (BitTape.Packing.segment (f a)).length + (batch f xs).length := by
      simp only [batch, List.flatMap_cons, List.length_append]
    rw [hcons, List.length_cons, Nat.succ_mul]
    omega

private theorem landingBill_mono {N s₁ s₂ p₁ p₂ w₁ w₂ : ℕ}
    (hs : s₁ ≤ s₂) (hp : p₁ ≤ p₂) (hw : w₁ ≤ w₂) :
    Wave3GConcreteRunsFromLandingCm.landingBill N s₁ p₁ w₁ ≤
      Wave3GConcreteRunsFromLandingCm.landingBill N s₂ p₂ w₂ := by
  unfold Wave3GConcreteRunsFromLandingCm.landingBill
  omega

/-- Eventual Stage-2 early-factor bill fit (`hEarlyBillFits` for `stage12_clearD_to_stage34_exec`
and `stage2_concrete_exec_from_prelude_clearD`) under the room hypotheses, `Rate (15 / 8)` on
`wFirst, wGrouped, wPrelude`, `Rate 0` on `wFeed, ctxFare, M, overhead`, `Rate (B priv + z/2)` on
`loadPrice`, and `Rate (B col)` on `topFare`! -/
theorem stage2_earlyBillFits_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen k = g) (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < CofinalScheduledWinsCm.coefficient k)
    {X : ℕ → Type}
    (wFirst wGrouped wPrelude wFeed ctxFare loadCost M overhead topFare : Cost X)
    (rFirst : Rate (15 / 8) wFirst)
    (rGrouped : Rate (15 / 8) wGrouped)
    (rPrelude : Rate (15 / 8) wPrelude)
    (rFeed : Rate 0 wFeed)
    (rCtx : Rate 0 ctxFare)
    (rLoad : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) loadCost)
    (rM : Rate 0 M)
    (rOverhead : Rate 0 overhead)
    (rTop : Rate (B column : ℝ) topFare) :
    ∀ᶠ N : ℕ in atTop, ∀ (x : X N) (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)]
      (_huv : u * v = N) (pos : 0 < u * v)
      (seed : Classes u v) (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
      (coins afterA : List Bool) (hA : History),
      (CofinalIdealPrivatePrefixCm.screens rh (Link1AcceptedClosure.production_character_grh grh)
        (classEquiv.symm seed) (fun i => classEquiv.symm (draws i))
        CofinalPrivateHistoryPlanCm.empty).read coins = some (.complete hA, afterA) →
      ∀ (lo hi : ℕ) (completed : List (ReachedRow (u * v))) (numbered : List (Record (u * v)))
        (d : MainFactorPickCm.Proper (u * v)),
        completed.length ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates) →
        numbered.length = completed.length →
        (completed.map ReachedRow.work).sum ≤
          completed.length * (overhead N x + N.size * topFare N x) →
        MainReceiptProjectionCm.fits lo hi (M N x) completed →
        MainFactorPickCm.Fits lo hi (M N x) numbered →
        let j := Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v))
        let f := Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))
        let wMain := Wave3GConcreteStages23ExecCm.mainRestWork (wFeed N x) (ctxFare N x)
          (loadCost N x) (completed.map ReachedRow.work).sum
        let wRec := CofinalPublicReceiptCostCm.receiptWork
          (batch (ReachedRow.output 0 lo hi) completed).length
          (batch (ReachedRow.receipt lo hi) completed).length completed.length (M N x)
        Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
          (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
          (Wave3GConcreteRunsFromLandingCm.privMaxLen
            (privateOut column privateRates margin k pos (classEquiv.symm seed) hA))
          (wFirst N x + wGrouped N x + wPrelude N x + wMain +
            ((wRec + 1 +
              ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi (M N x) numbered + 1 +
                (ScheduledPrivateDivisorReturnCm.price (u * v) j f [] .nil d.val + 2))) + 1 +
                ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
          publicBudget k (u * v) := by
  obtain ⟨hlow, _, _, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hGap : (B column : ℝ) < (B privateRates : ℝ) := by
    change (value column.base : ℝ) < (value privateRates.base : ℝ); exact marginBase
  have hBase1920 : (19 / 20 : ℝ) ≤ B privateRates := by linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hZetaPos : (0 : ℝ) < ζ privateRates := by linarith
  have hZetaSmall : (ζ privateRates : ℝ) ≤ 1 / 4000 := by linarith
  obtain ⟨hPrivClock, hPrivHalfLt, _, _⟩ :=
    Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds room column privateRates z margin k
      zp mp mr genEq colEq hclock
  have hRateWiden : (15 / 8 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hTar0 : (0 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  -- Uniform Rate 0 bound for `packedIndex`, `cutoff`, and early divisor return
  have hfSz : Rate (X := X) 0 (fun N _ => (ScheduledNativeClockCm.cutoff k N).size) :=
    (Wave3GConcretePrivMaxRateCm.sourceEnvelope_rate (X := X) k).mono (Eventually.of_forall fun N _ => by
      unfold Wave3GConcretePrivMaxRateCm.sourceEnvelope; omega)
  have hjSz : Rate (X := X) 0 (fun N _ => (ScheduledNativeClockCm.packedIndex k N).size) :=
    (Wave3GConcretePrivMaxRateCm.sourceEnvelope_rate (X := X) k).mono (Eventually.of_forall fun N _ => by
      unfold ScheduledNativeClockCm.packedIndex Wave3GConcretePrivMaxRateCm.sourceEnvelope
      rw [BitYBatch.size_pack]; omega)
  obtain ⟨divCap, hDivCapR, hDivCapLe⟩ := earlyDivisorReturn_rate0
    (fun N _ => ScheduledNativeClockCm.packedIndex k N)
    (fun N _ => ScheduledNativeClockCm.cutoff k N) hjSz hfSz
  -- Ceiling rate (`B privateRates + z / 2`)
  let ceilFn : Cost X := fun N _ =>
    CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates)
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  have hCeilR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) ceilFn := by
    have h1 : Rate (((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)) ceilFn :=
      RetimedMainFloorSharpRateCm.units_rate hCeilPos
    exact h1.widen (by push_cast; rw [hZetaEq])
  have hCeilFull : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) ceilFn :=
    hCeilR.widen (by linarith)
  let segCap : Cost X := fun N x => ceilFn N x * (M N x + 2)
  have hSegR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) segCap :=
    hCeilFull.right (rM.add (Rate.c 2))
  let recCap : Cost X := fun N x =>
    CofinalPublicReceiptCostCm.receiptWork (segCap N x) (segCap N x) (ceilFn N x) (M N x)
  have hRecR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) recCap :=
    CofinalPublicReceiptCostCm.receipt_rate hSegR hSegR hCeilFull rM
  let scanCap : Cost X := fun N x =>
    (3 * segCap N x + 4 + 1 + (segCap N x + 1)) + 1 +
      Walk.price MainFactorPickCm.program (M N x) (ceilFn N x)
  have hScanR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) scanCap := by
    have hW := Walk.price_rate MainFactorPickCm.program rM hCeilFull
    exact (((((Rate.c 3).left hSegR).add ((Rate.c 5).widen hTar0)).add
      (hSegR.add ((Rate.c 1).widen hTar0))).add ((Rate.c 1).widen hTar0)).add hW
  let rowSumCap : Cost X := fun N x => ceilFn N x * (overhead N x + N.size * topFare N x)
  have hStage2Full := (stage2_total_work_rate_oversampled_full room column privateRates z margin k
    zp mp mr genEq colEq privateSlack marginBase hclock
    rFeed rCtx rLoad (Eventually.of_forall fun _ _ => le_rfl) rOverhead rTop
    (Eventually.of_forall fun _ _ => le_rfl)
    recCap scanCap divCap (fun _ _ => 20)
    hRecR hScanR (hDivCapR.widen hTar0) ((Rate.c 20).widen hTar0)).2
  let totalCap : Cost X := fun N x =>
    wFirst N x + wGrouped N x + wPrelude N x +
      (Wave3GConcreteStages23ExecCm.mainRestWork (wFeed N x) (ctxFare N x) (loadCost N x)
        (rowSumCap N x) + recCap N x + scanCap N x + divCap N x + 20)
  have hTotalR : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) totalCap :=
    (((rFirst.widen hRateWiden).add (rGrouped.widen hRateWiden)).add
      (rPrelude.widen hRateWiden)).add hStage2Full
  filter_upwards [
    Wave3GConcretePrivMaxRateCm.eventual_landingBill_fits_publicBudget column privateRates margin k
      totalCap hTotalR hPrivHalfLt hBase1920 hZetaPos hZetaSmall hPrivClock,
    eventually_ge_atTop (4 : ℕ)] with N hBillEv hN4
  intro x u v hu hv huv pos seed draws coins afterA hA hcomp lo hi completed numbered d
    hLenCeil hNumLen hWorkSum hRecFits hPickFits
  subst huv
  have hStartLe : Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos) ≤
      Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v) :=
    Wave3GConcretePrivMaxRateCm.source_startMaxLen_le privateRates k pos
  have hStreamLe : (PrivateArchiveCapCm.stream hA.rows).length ≤
      Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates) *
        NumericPrivateOuterRateCm.recordBound (u * v) :=
    Wave3GConcretePrivMaxRateCm.screens_empty_stream_len rh
      (Link1AcceptedClosure.production_character_grh grh) hN4 (classEquiv.symm seed)
      (fun i => classEquiv.symm (draws i)) hA coins afterA hcomp
  have hPrivLe : Wave3GConcreteRunsFromLandingCm.privMaxLen
      (privateOut column privateRates margin k pos (classEquiv.symm seed) hA) ≤
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v) :=
    Wave3GConcretePrivMaxRateCm.privMaxLen_le column privateRates margin k pos
      (classEquiv.symm seed) hA hStreamLe
  have hRowSumLe : (completed.map ReachedRow.work).sum ≤ rowSumCap (u * v) x :=
    hWorkSum.trans (Nat.mul_le_mul_right _ hLenCeil)
  have hOutBatchLe : (batch (ReachedRow.output 0 lo hi) completed).length ≤ segCap (u * v) x :=
    (batch_length_le_mul (ReachedRow.output 0 lo hi) (M (u * v) x) completed
      (fun r hr => (hRecFits r hr).2.1)).trans (Nat.mul_le_mul_right _ hLenCeil)
  have hRecBatchLe : (batch (ReachedRow.receipt lo hi) completed).length ≤ segCap (u * v) x :=
    ((batch_length_le_of_seg (ReachedRow.receipt lo hi) (M (u * v) x) completed
      (fun r hr => (hRecFits r hr).2.2.2)).trans
      (Nat.mul_le_mul_left _ (by omega : M (u * v) x ≤ M (u * v) x + 2))).trans
      (Nat.mul_le_mul_right _ hLenCeil)
  have hRecWorkLe : CofinalPublicReceiptCostCm.receiptWork
      (batch (ReachedRow.output 0 lo hi) completed).length
      (batch (ReachedRow.receipt lo hi) completed).length completed.length (M (u * v) x) ≤
      recCap (u * v) x := by
    unfold recCap CofinalPublicReceiptCostCm.receiptWork
    dsimp only [ceilFn]
    have hMul := Nat.mul_le_mul_right (Walk.unit MainReceiptProjectionCm.program (M (u * v) x) + 2) hLenCeil
    omega
  have hNumBatchLe : (batch (HistoryDemandSurveyCm.mainFrame lo hi) numbered).length ≤ segCap (u * v) x := by
    have h1 := batch_length_le_mul (HistoryDemandSurveyCm.mainFrame lo hi) (M (u * v) x) numbered
      (fun r hr => (hPickFits.2 r hr).1)
    rw [hNumLen] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hLenCeil)
  have hScanFeeLe : MainReachedFactorReturnCm.scanFee lo hi (M (u * v) x) numbered ≤
      scanCap (u * v) x := by
    unfold scanCap MainReachedFactorReturnCm.scanFee Walk.price
    dsimp only [ceilFn]
    have hMul1 : numbered.length * (Walk.unit MainFactorPickCm.program (M (u * v) x) + 2) ≤
        CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
          (Walk.unit MainFactorPickCm.program (M (u * v) x) + 2) := by
      rw [hNumLen]; exact Nat.mul_le_mul_right _ hLenCeil
    have hMul2 : numbered.length * M (u * v) x ≤
        CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) *
          M (u * v) x := by
      rw [hNumLen]; exact Nat.mul_le_mul_right _ hLenCeil
    omega
  have hDivLe := hDivCapLe (u * v) x d
  have hWorkLe :
      wFirst (u * v) x + wGrouped (u * v) x + wPrelude (u * v) x +
        Wave3GConcreteStages23ExecCm.mainRestWork (wFeed (u * v) x) (ctxFare (u * v) x)
          (loadCost (u * v) x) (completed.map ReachedRow.work).sum +
        ((CofinalPublicReceiptCostCm.receiptWork
            (batch (ReachedRow.output 0 lo hi) completed).length
            (batch (ReachedRow.receipt lo hi) completed).length completed.length (M (u * v) x) + 1 +
          ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi (M (u * v) x) numbered + 1 +
            (ScheduledPrivateDivisorReturnCm.price (u * v)
              (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
              (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) [] .nil d.val + 2))) + 1 +
            ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2) ≤
      totalCap (u * v) x := by
    dsimp only [totalCap]
    unfold Wave3GConcreteStages23ExecCm.mainRestWork
    omega
  exact (landingBill_mono hStartLe hPrivLe hWorkLe).trans (hBillEv x)

/-! ## Section 3. Stage-4 Concrete Ledger Quota (`stage4_concreteLedger_quota_eventual`) -/

/-- Every archive row produced by `NarrowOddCertificateSurveyCm.rows` is automatically `GoodRows`! -/
theorem narrow_survey_goodRows (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item) :
    CofinalNativeCorrectedArchivesCm.GoodRows
      (NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems) := by
  intro row hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · obtain ⟨it, _, rfl⟩ := List.mem_map.mp h1
    exact ⟨it.job, rfl⟩
  · obtain ⟨it, _, rfl⟩ := List.mem_map.mp h2
    exact ⟨it.job, rfl⟩

/-- Upgrade `CofinalOddIndexedColumnRunCm.actual_access` from `r.wideBase = r.base + len` to the
actual inequality `r.base + len ≤ r.wideBase` (matching `narrowCert.belowWide` on
`buildStage4ConcreteLedger`!). -/
theorem actual_access_le (r : MixedExpandedFlagsCm.Resident)
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (correct : CofinalTypedTerminalAtomCm.Corrected r)
    (order : r.archive.map PairedBandOrdinalCm.archiveAt =
      (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).map some)
    (stopLe : r.base + (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length ≤ r.wideBase)
    (typed : ∀ a ∈ ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives, 2 ≤ a.field) :
    CofinalOddIndexedColumnRunCm.Access r r.base
      (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives) := by
  intro j a arrived
  have atIndex := congrArg (fun xs : List (Option BandArchiveRationalParityCm.Archive) => xs[j]?) order
  rw [List.getElem?_map, List.getElem?_map, arrived] at atIndex
  cases cell : r.archive[j]? with
  | none =>
    rw [cell] at atIndex
    cases atIndex
  | some row =>
    rw [cell] at atIndex
    cases row with
    | terminal req bound fit => cases atIndex
    | archive req bound fit =>
      have content : req.archive = a := Option.some.inj (Option.some.inj atIndex)
      obtain ⟨g, exactReq⟩ := correct j req bound fit cell
      subst req
      have index : j < (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length :=
        (List.getElem?_eq_some_iff.mp arrived).1
      have hArchEq : g.archive = a := content
      have fitField : 2 ≤ g.archive.field := by
        rw [hArchEq]
        exact typed a (List.mem_iff_getElem?.mpr ⟨j, arrived⟩)
      have place : r.base + j - r.base = j := by omega
      have found : r.archive[r.base + j - r.base]? =
          some (.archive (CorrectedArchiveFrameCm.request g) bound fit) := by
        rw [place]; exact cell
      exact ⟨g, content, fitField, ⟨bound, fit, found⟩, by omega, by omega⟩

/-- Construct `CofinalActualOddRankSurplusCm.Binding` directly on `ref := buildStage4ConcreteLedger ...`
from `narrowCert` (`belowWide : rowCount + len ≤ WideAuxJobInputCm.origin rowCount (u * v)`),
`hRaw`, and `hRows` — automatically discharging `GoodRows`, `archiveAt`, `2 ≤ a.field`, and `rulesRead`! -/
def binding_of_buildStage4ConcreteLedger
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (big : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (body : T) (columns countCall : ℕ)
    (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (hCost : concreteCountCall setupOut.groupedPool.aTailGrp.length columns ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi rowCount peelLimit : ℕ) (report : List Bool)
    (original : List (ReachedRow (u * v))) (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems)
    (Fw : CofinalActualOddColumnSupportCm.Fields) (Y A : ℕ)
    (hRaw : ∀ m ∈ ms, CofinalOddIndexedColumnRunCm.Raw A m)
    (hRows : ∀ r ∈ (buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
        erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report
        original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert).retained,
      CofinalActualOddColumnSupportCm.RowEvidence Fw Y A r) :
    CofinalActualOddRankSurplusCm.Binding
      (buildStage4ConcreteLedger big setupOut body columns countCall ready hCost erasure wideItems
        ms pastItems frontItems aux ctx lo hi rowCount peelLimit report original mask hLatch
        hShape hActualMask hPeelFits mainCert wideCert narrowCert) Fw Y A := by
  let ref := buildStage4ConcreteLedger big setupOut body columns countCall ready hCost erasure
    wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report original mask
    hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
  have hCorr : CofinalTypedTerminalAtomCm.Corrected ref.resident.probes :=
    CofinalNativeCorrectedArchivesCm.resident ref.resident.probes
      (narrow_survey_goodRows pastItems frontItems)
  have hOrder : ref.resident.probes.archive.map PairedBandOrdinalCm.archiveAt =
      (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).map some := by
    change (NarrowOddCertificateSurveyCm.rows pastItems ++
      NarrowOddCertificateSurveyCm.rows frontItems).map PairedBandOrdinalCm.archiveAt = _
    rw [List.map_append, Wave3GConcreteGoldenOddNarrowReachCm.rows_map_archiveAt,
      Wave3GConcreteGoldenOddNarrowReachCm.rows_map_archiveAt, ← List.map_append]
    rw [← narrowCert.archivesEq]
    simp [NarrowOddCertificateSurveyCm.archives, List.map_append]
  have hLenEq : (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length =
      (pastItems ++ frontItems).length := by
    rw [← narrowCert.archivesEq]
    simp [NarrowOddCertificateSurveyCm.archives]
  have hStopLe : ref.resident.probes.base +
      (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length ≤
      ref.resident.probes.wideBase := by
    change rowCount + (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length ≤
      WideAuxJobInputCm.origin rowCount (u * v)
    rw [hLenEq]
    exact narrowCert.belowWide
  have hTyped : ∀ a ∈ ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives, 2 ≤ a.field := by
    intro a ha
    rw [← narrowCert.archivesEq] at ha
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    exact (narrowCert.itemCert it hit).1
  exact
    { book := hCorr
      certificates := ms
      actual := CofinalOddIndexedColumnRunCm.run
        (actual_access_le ref.resident.probes ms hCorr hOrder hStopLe hTyped) hRaw
      rulesRead := rfl
      rows := hRows }

private def castAcceptedBook {M N : ℕ} {g : CofinalOddPeeledColumnWeightCm.Geometry}
    (h : M = N) (b : CofinalOddFieldExtrasRateCm.AcceptedBook M g) :
    CofinalOddFieldExtrasRateCm.AcceptedBook N g := h ▸ b

/-- Ready-to-plug Stage-4 sparse quota theorem (`Stage34ExecInstBundle.hQuotaRef`):
under the room hypotheses, eventually ANY family of `buildStage4ConcreteLedger` (or general
`Ledger N` with `r.base + len ≤ r.wideBase`!) instances whose Narrow multi-rules satisfy
`CofinalOddIndexedColumnRunCm.Raw (alphabet kappa_u room.algebraic N)`, `RowEvidence`, and
`32 * LatePrivateCutoffs.units (B privateRates) N ≤ ref.count` automatically satisfies
`CofinalFormedSparseQuotaCm.Quota ref.records ref.count`! -/
theorem stage4_concreteLedger_quota_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    {X : ℕ → Type}
    (uOf vOf : ∀ N, X N → ℕ)
    (hu : ∀ N (w : X N), Fact (2 < uOf N w))
    (hv : ∀ N (w : X N), Fact (2 < vOf N w))
    (huv : ∀ N (w : X N), uOf N w * vOf N w = N)
    (posOf : ∀ N (w : X N), 0 < uOf N w * vOf N w)
    (beforeOf freshOf : Cost X)
    (xOf : ∀ N (w : X N), Seeded (Classes (uOf N w) (vOf N w))
      (raw (uOf N w * vOf N w) (B privateRates) (ζ privateRates)) (beforeOf N w + freshOf N w))
    (hAOf : ∀ N (_w : X N), History)
    (afterAOf : ∀ N (_w : X N), List Bool)
    (openedOf : ∀ N (w : X N),
      @SetupOpened rh grh (uOf N w) (vOf N w) (hu N w) (hv N w) ⟨(posOf N w).ne'⟩
        column (B privateRates) (ζ privateRates) (beforeOf N w) (freshOf N w)
        (xOf N w) (hAOf N w) (afterAOf N w))
    (matchedOf : ∀ N (w : X N),
      @SetupProposalsMatched rh grh (uOf N w) (vOf N w) (hu N w) (hv N w) ⟨(posOf N w).ne'⟩
        column (B privateRates) (ζ privateRates) (beforeOf N w) (freshOf N w)
        (xOf N w) (hAOf N w) (afterAOf N w) (openedOf N w))
    (wideBadOf : ∀ N (_w : X N), ℤ)
    (wideBadNz : ∀ N (w : X N), wideBadOf N w ≠ 0)
    (wideLead : ∀ N (w : X N), ((openedOf N w).wide.PWide none).A ∣ wideBadOf N w)
    (wideBadSize : ∀ᶠ N : ℕ in atTop, ∀ w : X N, (wideBadOf N w).natAbs.size ≤ N.size ^ 3 + 1)
    (ledgerOf : ∀ N, X N → Ledger N)
    (bindingsLe : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      let Fw : CofinalActualOddColumnSupportCm.Fields :=
        @concreteFieldsOfOpened rh grh (uOf N w) (vOf N w) (hu N w) (hv N w) ⟨(posOf N w).ne'⟩
          column (B privateRates) (ζ privateRates) (beforeOf N w) (freshOf N w)
          (xOf N w) (hAOf N w) (afterAOf N w) (openedOf N w) (matchedOf N w)
          (wideBadOf N w) (wideBadNz N w) (wideLead N w)
      Nonempty (CofinalActualOddRankSurplusCm.Binding (ledgerOf N w) Fw
        (LatePrivateCutoffs.units (B column) N)
        (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N)))
    (retained : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      32 * LatePrivateCutoffs.units (B privateRates) N ≤ (ledgerOf N w).count) :
    ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      CofinalFormedSparseQuotaCm.Quota (ledgerOf N w).records (ledgerOf N w).count := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  have hauxEqRoom : (value column.auxiliaryCount : ℝ) = room.auxiliaryCount := by
    rw [auxEq, room.countValue]
  let fieldsFn : ∀ N, X N → CofinalActualOddColumnSupportCm.Fields := fun N w =>
    @concreteFieldsOfOpened rh grh (uOf N w) (vOf N w) (hu N w) (hv N w) ⟨(posOf N w).ne'⟩
      column (B privateRates) (ζ privateRates) (beforeOf N w) (freshOf N w)
      (xOf N w) (hAOf N w) (afterAOf N w) (openedOf N w) (matchedOf N w)
      (wideBadOf N w) (wideBadNz N w) (wideLead N w)
  let badCap : Cost X := fun N _ => N.size ^ 3 + 1
  have hBadRate : Rate 0 badCap := ((Rate.bits (X := X)).pow 3).add (Rate.c 1)
  have hFieldsRate : Rate (room.auxiliaryCount : ℝ) (fun N w => (fieldsFn N w).narrowFields.card) := by
    have hAuxQNonneg : (0 : ℚ) ≤ value column.auxiliaryCount := by
      unfold RationalBandSpecsCm.value; positivity
    have hAuxRNonneg : (0 : ℝ) ≤ (value column.auxiliaryCount : ℝ) := by exact_mod_cast hAuxQNonneg
    have hRoomAuxNonneg : (0 : ℝ) ≤ (room.auxiliaryCount : ℝ) := by rwa [← hauxEqRoom]
    have hUnitsAux : Rate (X := X) (room.auxiliaryCount : ℝ) (fun N _ => auxCount column N) := by
      rw [← hauxEqRoom]
      by_cases hPos : 0 < (value column.auxiliaryCount : ℝ)
      · exact RetimedMainFloorSharpRateCm.units_rate hPos
      · have hZero : value column.auxiliaryCount = 0 := by
          have : (value column.auxiliaryCount : ℝ) = 0 := le_antisymm (not_lt.mp hPos) hAuxRNonneg
          exact Rat.cast_eq_zero.mp this
        have hEq1 : ∀ N, auxCount column N = 1 := fun N => by
          unfold auxCount LatePrivateCutoffs.units; rw [hZero]; simp
        exact (Rate.c (X := X) 1).widen hAuxRNonneg |>.mono
          (Eventually.of_forall fun N _ => (hEq1 N).le)
    have hAuxGrp0 : Rate (X := X) 0 (fun N _ => auxGroups N) :=
      ((Rate.c 8).left (Rate.bits (X := X))).mono (Eventually.of_forall fun N _ => by
        unfold auxGroups GroupedAuxNumeralsCm.groups; omega)
    have hGrpCap : Rate (X := X) (room.auxiliaryCount : ℝ)
        (fun N _ => auxGroups N * auxCount column N + 3) :=
      (hAuxGrp0.left hUnitsAux).add ((Rate.c 3).widen hRoomAuxNonneg)
    refine hGrpCap.mono (Eventually.of_forall fun N w => ?_)
    have hSub : (fieldsFn N w).narrowFields ⊆
        Finset.range ((openedOf N w).groupedPool.aTailGrp.length + 3) :=
      fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hCardLe : (fieldsFn N w).narrowFields.card ≤
        (openedOf N w).groupedPool.aTailGrp.length + 3 :=
      (Finset.card_le_card hSub).trans_eq (Finset.card_range _)
    have hmB : (openedOf N w).groupedPool.aTailGrp.length ≤ auxGroups N * auxCount column N :=
      (openedOf N w).groupedPool.hmGrpBound.trans_eq (by rw [huv N w])
    omega
  have hBooks : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      64 ≤ N.size ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (fieldsFn N w).main) ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (fieldsFn N w).wide) ∧
      (∀ j ∈ (fieldsFn N w).narrowFields,
        Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N ((fieldsFn N w).narrowField j))) ∧
      (fieldsFn N w).main.bad.natAbs.size ≤ badCap N w ∧
      (fieldsFn N w).wide.bad.natAbs.size ≤ badCap N w ∧
      (∀ j ∈ (fieldsFn N w).narrowFields,
        ((fieldsFn N w).narrowField j).bad.natAbs.size ≤ badCap N w) := by
    filter_upwards [
      Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
        z k zp colEq privateSlack marginBase hclock haux, wideBadSize]
      with N hSc hWBS w
    have hN : uOf N w * vOf N w = N := huv N w
    have hSzEq : (uOf N w * vOf N w).size = N.size := congrArg Nat.size hN
    have hSzLe3 : N.size ≤ N.size ^ 3 + 1 := by
      have hp1 : N.size ≤ N.size ^ 3 := Nat.le_self_pow (by decide) _
      omega
    refine ⟨hSc.h64, ?_, ?_, ?_, ?_, hWBS w, ?_⟩
    · exact ⟨castAcceptedBook hN (Wave3GConcreteCRTDepositRootCm.acceptedBookOfProposal
        ((openedOf N w).main.PMain none) _ _ _ _ (hN.symm ▸ hSc.hdeg2Main)
        ((openedOf N w).main.hPMainCoeff none))⟩
    · exact ⟨castAcceptedBook hN (Wave3GConcreteCRTDepositRootCm.acceptedBookOfProposal
        ((openedOf N w).wide.PWide none) _ _ _ _ (hN.symm ▸ hSc.hdeg2Wide)
        ((openedOf N w).wide.hPWideCoeff none))⟩
    · intro j _
      exact ⟨castAcceptedBook hN (Wave3GConcreteCRTDepositRootCm.acceptedBookOfProposal
        ((openedOf N w).groupedProbe.PGrp _) _ _ _ _ (hN.symm ▸ hSc.hdeg2Grp)
        ((openedOf N w).groupedProbe.hPGrpCoeff _))⟩
    · exact (Nat.size_le_size ((openedOf N w).main.hPMainCoeff none (Fin.last _))).trans
        (hSzEq ▸ hSzLe3)
    · intro j _
      exact (Nat.size_le_size ((openedOf N w).groupedProbe.hPGrpCoeff
        (narrowFieldSlotOfOrdinal (openedOf N w).groupedPool.aTailGrp.length j) (Fin.last _))).trans
        (hSzEq ▸ hSzLe3)
  have hMainDeg : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      (fieldsFn N w).main.poly.natDegree ≤ ActualFieldDegree.degree (83 / 100) N := by
    have h83 : Wave3GPrivateTenMainInputs.δ ≤ (83 / 100 : ℝ) := by
      norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
    refine Eventually.of_forall fun N w => ?_
    rw [CofinalOddArchiveRootReceiptCm.degree]
    change nMain (uOf N w * vOf N w) + 2 ≤ ActualFieldDegree.degree (83 / 100) N
    rw [huv N w]
    have hge3 : 3 ≤ Wave3GPrivateTenMainInputs.degree N := (ActualFieldDegree.rounding _).2.1
    have hdn : nMain N + 2 = Wave3GPrivateTenMainInputs.degree N := by unfold nMain; omega
    rw [hdn]
    unfold Wave3GPrivateTenMainInputs.degree ActualFieldDegree.degree
    have hRnd := ActualFieldDegree.rounding (ActualFieldDegree.target (83 / 100) N)
    refine ActualFieldDegree.least hRnd.1 hRnd.2.1 ?_
    have hBq0 : 0 ≤ (InputDegreeScale.bitQuot N) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by unfold InputDegreeScale.bitQuot; positivity) _
    unfold ActualFieldDegree.target
    exact (mul_le_mul_of_nonneg_right h83 hBq0).trans hRnd.2.2.1
  have hWideDeg : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      (fieldsFn N w).wide.poly.natDegree ≤
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N := by
    refine Eventually.of_forall fun N w => ?_
    rw [CofinalOddArchiveRootReceiptCm.degree]
    change nWide (B column) (uOf N w * vOf N w) + 2 ≤ _
    rw [huv N w]
    have hge3 : 3 ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N :=
      (ActualFieldDegree.rounding _).2.1
    unfold nWide
    omega
  exact Wave3GConcreteNarrowAndSparseClosedCm.room_sparse_quota_eventual
    room column privateRates colEq marginBase ledgerOf fieldsFn badCap hBadRate hFieldsRate
    hBooks bindingsLe hMainDeg hWideDeg retained

end Wave3GConcreteGoldenStage24EventualCm

#print axioms Wave3GConcreteGoldenStage24EventualCm.main_plan_widths_le_uniform_eventual
#print axioms Wave3GConcreteGoldenStage24EventualCm.stage2_mainOrigin_geometry_eventual
#print axioms Wave3GConcreteGoldenStage24EventualCm.concreteMainOriginCert_of_stage12
#print axioms Wave3GConcreteGoldenStage24EventualCm.earlyDivisorReturn_rate0
#print axioms Wave3GConcreteGoldenStage24EventualCm.stage2_earlyBillFits_eventual
#print axioms Wave3GConcreteGoldenStage24EventualCm.narrow_survey_goodRows
#print axioms Wave3GConcreteGoldenStage24EventualCm.actual_access_le
#print axioms Wave3GConcreteGoldenStage24EventualCm.binding_of_buildStage4ConcreteLedger
#print axioms Wave3GConcreteGoldenStage24EventualCm.stage4_concreteLedger_quota_eventual
