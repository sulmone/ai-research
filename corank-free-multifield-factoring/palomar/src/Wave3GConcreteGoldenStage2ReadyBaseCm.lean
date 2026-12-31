/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage2InstCm
public import CofinalMainCallbackOutputRateCm
public import MainMarkedPlanRateCm
public import MainMarkedLevelTapeCm
public import MainMarkedRootTagSelectorCm
public import MainActualFloorDispatchCm
public import CofinalMainCorrectedKeyCm
public import MainHybridRunCm
public import MainPaidSignedLedgerCm
public import Batteries.Tactic.OpenPrivate
import all MainMarkedLevelTapeCm
public import MainLevelTapeNumbersCm
import all MainLevelTapeNumbersCm
public import MainRetimedPlanRateCm
import all MainRetimedPlanRateCm
public import BitAuxiliaryNumberSchedule
import all BitAuxiliaryNumberSchedule
public import CappedPrivateDescendantWalkCm
import all CappedPrivateDescendantWalkCm
public import BandLowerDependenciesCm
import all BandLowerDependenciesCm
public import InitialMainSignedLedgerCm
import all InitialMainSignedLedgerCm
public import CappedPrivateDescendantSlotCm
import all CappedPrivateDescendantSlotCm
public import InitialMainSignedReachedCm
import all InitialMainSignedReachedCm
import all MainHybridRunCm
import all MainMarkedRootTagSelectorCm
import all MainActualTagTapeCm
import all MainFloorHybridTrialCm
import all TenScreenNumericCm
import all ExactAuxJobCodecCm
import all MainPaidSignedLedgerCm
import all MainPaidSignedRowCm

public section

/-! Concrete Stage-1 -> Stage-2 Ready/Paid & Full Work-Rate Bridge (Part 1 & 2).

1. Constructs concrete `S U W top : ℕ` and `cost : ℕ → ℕ → ℕ` (with `Rate 0` on
   `S, U, W` and `Rate (B : ℝ)` on `top + fixed W (fuel N)`) satisfying
   `MainHybridRunCm.Ready`, `MainHybridRunCm.Paid`, `q.N.size + 1 ≤ W`, and
   `BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W` directly from
   Stage 1's `MainActualResidentDispatchCm.Bound`.
2. Bounds every local term in `MainPaidSignedLedgerCm.lapPrice` by a `Rate 0`
   overhead cap and proves `stage2_total_work_rate_oversampled_full` for the full
   `MainPaidSignedLedgerCm.work_bound` Stage-2 work expression at
   `Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2)` (`< CofinalScheduledWinsCm.coefficient k`). -/

noncomputable section
namespace Wave3GConcreteGoldenStage2ReadyCm

open Filter Real IntegerInputScales BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open BitTape.TreeIO (tape state width)
open BitTape.Private.Entry (Setting Served)
open BitTape.Private.Entry.Setting (span form mul mul_ge mul_step charge_one)
open BitTape.Private.Source (Boundary Dispatched dispatchTree childRequest bill outTree)
open BitYSource (TopWidth FrameWidth reportScale)
open BitYSource.Climb (toll)
open LateInternalGatePrices (genus)
open RetimedMainCallbackCm (Plan Limits routes rawFee algFee)
open MainResidentFloorDispatchCm (dispatch choose stage skip stored)
open MainResidentFloorWorkCm (engine fixed fare)
open RetimedMainFloorOrdinaryCm (floorContext request issued quota rawFare reportFare trialSpace)
open MainSettledSettingCm (accessor carry)
open MainHybridRunCm (Ready Paid desk fuel charge)
open MainFloorHybridTrialCm (overhead)
open ProbePlanNumbersCm (Query saved)
open MainLevelTapeNumbersCm (Input config B cap)
open MainCofinalLevelMountCm (query)
open MainRetimedMarkedReserveCm (plan)
open CappedPrivateDescendantSlotCm (Row result)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open private floor_bound from MainLevelTapeNumbersCm
open private stock_geometry from MainRetimedPlanRateCm
open private ceil_cast from BitAuxiliaryNumberSchedule
open private rawFast from MainMarkedLevelTapeCm
open private tick tickPrice from CappedPrivateDescendantWalkCm
open private rowFee from BandLowerDependenciesCm
open scoped Classical

namespace LapPriv
open private prepare from InitialMainSignedLedgerCm
private abbrev ledgerPrepare := prepare
end LapPriv

namespace SlotPriv
open CappedPrivateDescendantSlotCm (commit)
open private prepare from CappedPrivateDescendantSlotCm
private abbrev slotPrepare := prepare
private abbrev slotCommit := commit
end SlotPriv

namespace RowPriv
open private prepare commit from InitialMainSignedReachedCm
private abbrev rowPrepare := prepare
private abbrev rowCommit := commit
end RowPriv

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 178000

/-! ### Section 1. Concrete `MainHybridRunCm.{Ready, Paid}` + Stack Widths & Rates -/

section Stage2ReadyPaid

private theorem treeIO_bill_le_fee (p x y : T) (b : Bool) (n M : ℕ)
    (h : width x + width y + n ≤ M) :
    TreeIO.bill p x y b n ≤ TreeIO.fee p M := by
  have h1 := (TreeIO.each p).choose_spec x y b n
  have h2 : (width x + width y + n + 2) ^ (TreeIO.each p).choose ≤ (M + 2) ^ (TreeIO.each p).choose :=
    Nat.pow_le_pow_left (by omega) _
  exact (Nat.le_add_right _ 2).trans (h1.trans h2)

private theorem forms_fits_mono {N M₁ M₂ : ℕ} {bad : ℤ} {s : BitYSetup.Field.Guard.Input}
    (h : BitYSource.Forms.Fits N bad s M₁) (hle : M₁ ≤ M₂) :
    BitYSource.Forms.Fits N bad s M₂ := by
  obtain ⟨⟨hN, hn, hQ, hr, hxs, hK, hB⟩, hlim⟩ := h
  exact ⟨⟨hN, hn.trans hle, hQ.trans hle, hr.trans hle, hxs.trans hle, hK.trans hle, hB.trans hle⟩, hlim⟩

private theorem span_mono {N M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : span N M₁ ≤ span N M₂ := by
  have hroom : BitYSource.Forms.room M₁ ≤ BitYSource.Forms.room M₂ := by
    unfold BitYSource.Forms.room BitYSource.Forms.cap
    have h1 : (6 * M₁ + 3) ^ BitYSource.Forms.width false ≤ (6 * M₂ + 3) ^ BitYSource.Forms.width false :=
      Nat.pow_le_pow_left (by omega) _
    have h2 : (6 * M₁ + 3) ^ BitYSource.Forms.exp false ≤ (6 * M₂ + 3) ^ BitYSource.Forms.exp false :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : (6 * M₁ + 3) ^ BitYSource.Forms.width true ≤ (6 * M₂ + 3) ^ BitYSource.Forms.width true :=
      Nat.pow_le_pow_left (by omega) _
    have h4 : (6 * M₁ + 3) ^ BitYSource.Forms.exp true ≤ (6 * M₂ + 3) ^ BitYSource.Forms.exp true :=
      Nat.pow_le_pow_left (by omega) _
    omega
  unfold span; omega

/-- Width bound for `MainRetimedMarkedReserveCm.plan` parameters, floor override
parameters, and the paid level table fee. -/
@[expose] def planParamCap (s : MainLevelTapeNumbersCm.Input) : ℕ :=
  (Wave3GPrivateTenMainInputs.fieldHeight s.N).size +
  (2 * cap s.N + 5) +
  (FifthOwnRationalPopulation.rationalCutoff s.N).size +
  (MainTenQuotaNumeralsCm.fast s.N).raw.size +
  (MainTenQuotaNumeralsCm.fast s.N).alg.size +
  (MainTenQuotaNumeralsCm.fast s.N).cand.size +
  (MainTenQuotaNumeralsCm.ordinary s.N (MainLevelTapeNumbersCm.B s)).raw.size +
  (MainTenQuotaNumeralsCm.ordinary s.N (MainLevelTapeNumbersCm.B s)).alg.size +
  (MainTenQuotaNumeralsCm.ordinary s.N (MainLevelTapeNumbersCm.B s)).cand.size +
  (RetimedMainFloorOverrideCm.search s.N (MainLevelTapeNumbersCm.B s)).size +
  (RetimedMainFloorOverrideCm.rational s.N).size +
  (quota (MainLevelTapeNumbersCm.B s) s.N).size +
  (MainMarkedLevelTapeCm.tableFee s + cap s.N) +
  10 * s.N.size + 100

/-- Uniform `Rate 0` bound on `MainMarkedRootTagSelectorCm.fare s p` over all `p ≤ s.N`. -/
@[expose] def maxTagFare (s : MainLevelTapeNumbersCm.Input) : ℕ :=
  TenScreenNumericCm.valuePrice s.N + 10 * (152 * s.N.size + 350) + 100 +
  MainMarkedRootTagSelectorCm.routeFare +
  MainMarkedLevelTapeCm.tableFee s +
  (2 * BitYArithmetic.powCost 2 (cap s.N) + 100) + 80

private theorem powStepCost_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) :
    BitYArithmetic.powStepCost w₁ ≤ BitYArithmetic.powStepCost w₂ := by
  unfold BitYArithmetic.powStepCost
  have h1 := Nat.mul_le_mul h (show 64 * w₁ + 60 ≤ 64 * w₂ + 60 by omega)
  omega

private theorem powCost_two_mono {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    BitYArithmetic.powCost 2 e₁ ≤ BitYArithmetic.powCost 2 e₂ := by
  unfold BitYArithmetic.powCost
  have h1 : Nat.size (2 ^ e₁) ≤ Nat.size (2 ^ e₂) :=
    Nat.size_le_size (Nat.pow_le_pow_right (by decide) h)
  have h2 : e₁.size ≤ e₂.size := Nat.size_le_size h
  have h3 := powStepCost_mono (max_le_max_left 1 h1)
  have h4 := Nat.mul_le_mul h2 h3
  omega

private theorem fare_le_maxTagFare (s : MainLevelTapeNumbersCm.Input) {p : ℕ} (hp : p ≤ s.N) :
    MainMarkedRootTagSelectorCm.fare s p ≤ maxTagFare s := by
  let i := RetimedMainTagCm.tag s.N p
  let j := MainMarkedRootTagSelectorCm.atRoute s i
  have hTag : MainActualTagTapeCm.fare s.N p ≤
      TenScreenNumericCm.valuePrice s.N + 10 * (152 * s.N.size + 350) + 100 := by
    unfold MainActualTagTapeCm.fare
    have hs : p.size ≤ s.N.size := Nat.size_le_size hp
    change TenScreenNumericCm.valuePrice s.N + 10 * (152 * p.size + 350) + 100 ≤ _
    omega
  have hLvl : MainMarkedLevelTapeCm.fee j ≤ MainMarkedLevelTapeCm.tableFee s := by
    unfold MainMarkedLevelTapeCm.fee MainMarkedLevelTapeCm.tableFee MainLevelTapeNumbersCm.room
    have hri : (routes i).size ≤ (s.N.size.size + 6).size :=
      Nat.size_le_size ((RetimedMainWidthCm.route_bound i).trans (by omega))
    change (s.N.size + s.a.size + s.b.size + (routes i).size + 2) ^ _ ≤ _ + 10
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.le_add_right _ 10)
  have hRoot : MainActualRootFrameCm.fee s.N (MainLevelTapeNumbersCm.B s) i ≤
      2 * BitYArithmetic.powCost 2 (cap s.N) + 100 := by
    unfold MainActualRootFrameCm.fee
    dsimp only
    have hlow : ((MainRetimedCutRecurrenceCm.plan s.N (MainLevelTapeNumbersCm.B s)).level
        (routes i)).frame.lower ≤ cap s.N := by
      have hb := floor_bound s
      have heq : ((MainRetimedCutRecurrenceCm.plan s.N (MainLevelTapeNumbersCm.B s)).level
          (routes i)).frame.lower = MainRetimedCutRecurrenceCm.base s.N (MainLevelTapeNumbersCm.B s) :=
        (MainRetimedCutRecurrenceCm.floor_eq s.N (MainLevelTapeNumbersCm.B s)).symm
      rw [heq]
      unfold MainLevelTapeNumbersCm.cap
      omega
    have hcut : ((MainRetimedCutRecurrenceCm.plan s.N (MainLevelTapeNumbersCm.B s)).level
        (routes i)).frame.cut ≤ cap s.N := by
      have hri : routes i + 1 ≤ 6 := by
        have hrb := RetimedMainWidthCm.route_bound i
        omega
      have hsame : MainRetimedCutRecurrenceCm.level s.N (MainLevelTapeNumbersCm.B s) (routes i + 1) =
          MainRetimedMarkedReserveCm.level s.N (MainLevelTapeNumbersCm.B s) (routes i + 1) := by
        simp only [MainRetimedCutRecurrenceCm.level, MainRetimedMarkedReserveCm.level, ite_eq_left hri]
      change MainRetimedCutRecurrenceCm.level s.N (MainLevelTapeNumbersCm.B s) (routes i + 1) ≤ cap s.N
      rw [hsame]
      exact MainMarkedLevelTapeNumbersCm.level_bound s (routes i + 1)
    have h1 := powCost_two_mono hlow
    have h2 := powCost_two_mono hcut
    omega
  unfold MainMarkedRootTagSelectorCm.fare maxTagFare
  dsimp only [i, j] at hLvl hRoot ⊢
  omega

/-- Concrete `S` parameter for `MainHybridRunCm.Ready` / `Paid`. -/
@[expose] def stage2S (s : MainLevelTapeNumbersCm.Input) (fieldM keyW : ℕ) : ℕ :=
  planParamCap s + fieldM + keyW + 50

/-- Concrete floor-request width parameter `U` for `MainHybridRunCm.Ready` / `Paid`. -/
@[expose] def stage2U (s : MainLevelTapeNumbersCm.Input) (fieldM keyW : ℕ) : ℕ :=
  Setting.space accessor ScreenReport.exponent s.N (stage2S s fieldM keyW) +
  span s.N (stage2S s fieldM keyW + 16 * s.N.size + 200) + 100

/-- Concrete stack width `W` for `MainHybridRunCm.Ready` / `Paid`, accommodating
all dispatch keys/trees, floor children, `N.size + 1`, and `output N (desk N U) (fuel N)`. -/
@[expose] def stage2W (s : MainLevelTapeNumbersCm.Input) (fieldM keyW : ℕ) : ℕ :=
  span s.N (stage2S s fieldM keyW + 16 * s.N.size + 200) +
  (MainResidentDispatchCm.rootFee s.N (stage2S s fieldM keyW) (maxTagFare s) + 70) +
  (MainResidentDispatchCm.childFee s.N (stage2S s fieldM keyW) +
    MainResidentFloorDispatchCm.overhead (MainLevelTapeNumbersCm.B s) s.N + 50) +
  (s.N.size + 1) +
  BitTape.Private.Source.output s.N (desk s.N (stage2U s fieldM keyW)) (fuel s.N) + 100

/-- Uniform `Rate 0` bound on `MainFloorHybridTrialCm.overhead req terminal` when `width req ≤ M`. -/
@[expose] def hybridOvCap (M : ℕ) : ℕ :=
  TreeIO.fee MainFloorHybridTrialCm.select (2 * M + 20) + 5

private theorem hybrid_overhead_le {req : T} {terminal : Bool} {M : ℕ} (h : width req ≤ M) :
    overhead req terminal ≤ hybridOvCap M := by
  unfold overhead hybridOvCap
  have hb := treeIO_bill_le_fee MainFloorHybridTrialCm.select req req terminal 20 (2 * M + 20) (by omega)
  cases terminal <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Uniform floor-trial fare upper bound depending only on `(N, B, U, W)`. -/
@[expose] def maxFloorFare (N : ℕ) (Bf : ℚ) (U W : ℕ) : ℕ :=
  bill (fixed W (fuel N))
    (hybridOvCap U + rawFare (form accessor) N U (RetimedMainFloorOverrideCm.rational N))
    (reportFare (form accessor) N U (LatePrivateCutoffs.units Bf N))
    (fixed W (fuel N)) (quota Bf N) (quota Bf N) (quota Bf N) 0

private theorem floor_fare_le_of_width {k q : ℕ} (s : MainLevelTapeNumbersCm.Input)
    (a : Setting k s.N) (sl : ZMod q) (h j U W M : ℕ)
    (hw : width (Trial.request (floorContext a sl h j)
      (request (plan s.N (MainLevelTapeNumbersCm.B s)) a sl h j)) ≤ M) :
    fare (plan s.N (MainLevelTapeNumbersCm.B s)) a sl h j U W (fuel s.N) ≤
      bill (fixed W (fuel s.N))
        (hybridOvCap M + rawFare (form accessor) s.N U (RetimedMainFloorOverrideCm.rational s.N))
        (reportFare (form accessor) s.N U (LatePrivateCutoffs.units (MainLevelTapeNumbersCm.B s) s.N))
        (fixed W (fuel s.N))
        (quota (MainLevelTapeNumbersCm.B s) s.N)
        (quota (MainLevelTapeNumbersCm.B s) s.N)
        (quota (MainLevelTapeNumbersCm.B s) s.N) 0 := by
  let c := plan s.N (MainLevelTapeNumbersCm.B s)
  have hfl : c.floor = MainLevelTapeNumbersCm.B s := rfl
  have hreqY : (request c a sl h j).params.Y = LatePrivateCutoffs.units c.floor s.N := c.floor_eq
  have hreqy : (request c a sl h j).params.y = RetimedMainFloorOverrideCm.rational s.N := rfl
  have hov : overhead (Trial.request (floorContext a sl h j) (request c a sl h j)) true ≤
      hybridOvCap M := hybrid_overhead_le hw
  unfold fare MainResidentFloorWorkCm.localFare bill
  dsimp only
  change fixed W (fuel s.N) +
    ((quota c.floor s.N + 1) * fixed W (fuel s.N) +
      quota c.floor s.N * (overhead (Trial.request (floorContext a sl h j) (request c a sl h j)) true +
        rawFare (form accessor) s.N U (request c a sl h j).params.y) +
      quota c.floor s.N * reportFare (form accessor) s.N U (request c a sl h j).params.Y +
      quota c.floor s.N * ((0 + 1) * (fixed W (fuel s.N) + 2 * fixed W (fuel s.N)))) ≤ _
  rw [hreqY, hreqy, hfl]
  have hmul := Nat.mul_le_mul_left (quota (MainLevelTapeNumbersCm.B s) s.N)
    (Nat.add_le_add_right hov (rawFare (form accessor) s.N U (RetimedMainFloorOverrideCm.rational s.N)))
  omega

/-- Floor-aware internal recurrence for the reachable region `h + j ≤ N.size.size + 5`. -/
@[expose] def hybridInternal {N : ℕ} (c : Plan N) (fl : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => max 1 fl
  | h + 1, j =>
    let level := c.cut (j + 1)
    let next := hybridInternal c fl h (j + 1)
    max next (MainRecursiveFareCm.line N (FifthOwnRationalPopulation.rationalCutoff N)
      (reportScale level.fast (2 ^ c.schedule.terminal) (2 ^ level.next)) next level.limits)

@[expose] def hybridRoot {N : ℕ} (c : Plan N) (fl : ℕ) (i : Fin 10) : ℕ :=
  MainRecursiveFareCm.line N (c.top i).rational (reportScale true (c.top i).base (c.top i).target)
    (hybridInternal c fl N.size.size (routes i)) (c.root i)

@[expose] def hybridLargest {N : ℕ} (c : Plan N) (fl : ℕ) : ℕ :=
  Finset.univ.sup (hybridRoot c fl)

private theorem hybridInternal_ge_max {N : ℕ} (c : Plan N) (fl h j : ℕ) :
    max 1 fl ≤ hybridInternal c fl h j := by
  induction h generalizing j with
  | zero => exact le_rfl
  | succ h ih => exact (ih (j + 1)).trans (le_max_left _ _)

/-- Fallback cost recurrence for the unreachable region `h + j > N.size.size + 5`
(note `h + (j + 1) = (h + 1) + j`, so the two regions never interact). -/
@[expose] def stage2CostBig (s : MainLevelTapeNumbersCm.Input) (fieldM keyW : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => fixed (stage2W s fieldM keyW) (fuel s.N)
  | h + 1, j =>
    let N := s.N
    let Bf := MainLevelTapeNumbersCm.B s
    let c := plan N Bf
    let S := stage2S s fieldM keyW
    let U := stage2U s fieldM keyW
    let W := stage2W s fieldM keyW
    let F := fixed W (fuel N)
    let Mhj := S + 4 * h.size + 4 * (j + 1).size + 16 * N.size + 300
    let e := c.cut (j + 1)
    let b := e.limits
    let prev := stage2CostBig s fieldM keyW h (j + 1)
    let rawReg := hybridOvCap (span N Mhj) +
      (Setting.routeTime N S +
        Setting.space accessor ScreenReport.exponent N S *
          genus (FifthOwnRationalPopulation.rationalCutoff N))
    let algReg := Setting.space accessor ScreenReport.exponent N S *
      reportScale e.fast (2 ^ c.schedule.terminal) (2 ^ e.next)
    let chg := bill F rawReg algReg prev b.raw b.alg b.cand (N.size + 1)
    let Q := quota Bf N
    let flBig := bill F (hybridOvCap (span N Mhj) +
        rawFare (form accessor) N U (RetimedMainFloorOverrideCm.rational N))
      (reportFare (form accessor) N U (LatePrivateCutoffs.units Bf N)) F Q Q Q 0
    max prev (max chg flBig)

private theorem stage2CostBig_ge_fixed (s : MainLevelTapeNumbersCm.Input) (fieldM keyW h j : ℕ) :
    fixed (stage2W s fieldM keyW) (fuel s.N) ≤ stage2CostBig s fieldM keyW h j := by
  induction h generalizing j with
  | zero => exact le_rfl
  | succ h ih => exact (ih (j + 1)).trans (le_max_left _ _)

/-- Concrete `cost` table for `MainHybridRunCm.Paid`. On the reachable region
`h + j ≤ N.size.size + 5` it equals `mul F' Z' V' h * hybridInternal c fl h j`. -/
@[expose] def stage2Cost (s : MainLevelTapeNumbersCm.Input) (fieldM keyW : ℕ) (h j : ℕ) : ℕ :=
  if h + j ≤ s.N.size.size + 5 then
    mul (fixed (stage2W s fieldM keyW) (fuel s.N))
      (hybridOvCap (span s.N (stage2S s fieldM keyW)) + Setting.routeTime s.N (stage2S s fieldM keyW))
      (Setting.space accessor ScreenReport.exponent s.N (stage2S s fieldM keyW)) h *
    hybridInternal (plan s.N (MainLevelTapeNumbersCm.B s))
      (maxFloorFare s.N (MainLevelTapeNumbersCm.B s) (stage2U s fieldM keyW) (stage2W s fieldM keyW)) h j
  else
    stage2CostBig s fieldM keyW h j

/-- Concrete `top` launch bound for `MainHybridRunCm.Paid`. -/
@[expose] def stage2Top (s : MainLevelTapeNumbersCm.Input) (fieldM keyW : ℕ) : ℕ :=
  mul (fixed (stage2W s fieldM keyW) (fuel s.N))
    (hybridOvCap (span s.N (stage2S s fieldM keyW)) + Setting.routeTime s.N (stage2S s fieldM keyW))
    (Setting.space accessor ScreenReport.exponent s.N (stage2S s fieldM keyW)) (s.N.size.size + 1) *
  hybridLargest (plan s.N (MainLevelTapeNumbersCm.B s))
    (maxFloorFare s.N (MainLevelTapeNumbersCm.B s) (stage2U s fieldM keyW) (stage2W s fieldM keyW))

private theorem boxBits_le_sum (e b : ℕ) : FifthWindowCase.boxBits e b ≤ e + b + 1 := by
  unfold FifthWindowCase.boxBits
  have h1 : 5001 * e + 5099 * b + 9999 ≤ 10000 * (e + b + 1) := by omega
  have h2 := Nat.div_le_div_right (c := 10000) h1
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 10000)] at h2
  exact h2

private theorem width_size_le_cap (s : MainLevelTapeNumbersCm.Input) {e : ℕ} (he : e ≤ cap s.N) :
    (Wave3GPrivateTenMainInputs.width s.N (MainLevelTapeNumbersCm.B s) e).size ≤ 2 * cap s.N + 5 := by
  unfold Wave3GPrivateTenMainInputs.width
  rw [Nat.size_pow]
  have hb := floor_bound s
  have hbase : Wave3GPrivateTenMainInputs.base s.N (MainLevelTapeNumbersCm.B s) ≤ cap s.N := by
    rw [← MainRetimedCutRecurrenceCm.floor_eq]
    unfold MainLevelTapeNumbersCm.cap
    omega
  have hbb := boxBits_le_sum e (Wave3GPrivateTenMainInputs.base s.N (MainLevelTapeNumbersCm.B s))
  omega

private theorem stage2_all_levels_frameWidth (s : MainLevelTapeNumbersCm.Input) (fieldM keyW : ℕ) :
    ∀ j : ℕ, FrameWidth ((plan s.N (MainLevelTapeNumbersCm.B s)).level j).frame
      (stage2S s fieldM keyW) := by
  have hb_cap : Wave3GPrivateTenMainInputs.base s.N (MainLevelTapeNumbersCm.B s) ≤ cap s.N := by
    rw [← MainRetimedCutRecurrenceCm.floor_eq]
    have hb := floor_bound s
    unfold MainLevelTapeNumbersCm.cap
    omega
  intro j
  have he0 : MainRetimedMarkedReserveCm.level s.N (MainLevelTapeNumbersCm.B s) j ≤ cap s.N :=
    MainMarkedLevelTapeNumbersCm.level_bound s j
  have he1 : MainRetimedMarkedReserveCm.level s.N (MainLevelTapeNumbersCm.B s) (j + 1) ≤ cap s.N :=
    MainMarkedLevelTapeNumbersCm.level_bound s (j + 1)
  have hmax : MainRoutedSchedule.levelBits s.N 1 ≤ cap s.N := by
    have h := MainMarkedLevelTapeNumbersCm.level_bound s 1
    simpa only [MainRetimedMarkedReserveCm.level, ite_eq_left (by decide : (1 : ℕ) ≤ 6)] using h
  have hw := width_size_le_cap s he0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (Wave3GPrivateTenMainInputs.fieldHeight s.N).size ≤ stage2S s fieldM keyW
    unfold stage2S planParamCap; omega
  · change (Wave3GPrivateTenMainInputs.width s.N (MainLevelTapeNumbersCm.B s)
      (MainRetimedMarkedReserveCm.level s.N (MainLevelTapeNumbersCm.B s) j)).size ≤ stage2S s fieldM keyW
    exact hw.trans (by unfold stage2S planParamCap; omega)
  · change (FifthOwnRationalPopulation.rationalCutoff s.N).size ≤ stage2S s fieldM keyW
    unfold stage2S planParamCap; omega
  · change Wave3GPrivateTenMainInputs.base s.N (MainLevelTapeNumbersCm.B s) ≤ stage2S s fieldM keyW
    exact hb_cap.trans (by unfold stage2S planParamCap; omega)
  · change MainRoutedSchedule.levelBits s.N 1 ≤ stage2S s fieldM keyW
    exact hmax.trans (by unfold stage2S planParamCap; omega)
  · change MainRetimedMarkedReserveCm.level s.N (MainLevelTapeNumbersCm.B s) (j + 1) ≤ stage2S s fieldM keyW
    exact he1.trans (by unfold stage2S planParamCap; omega)
  · change (if BitPrivateNumberSchedule.high s.N
        (MainRetimedMarkedReserveCm.level s.N (MainLevelTapeNumbersCm.B s) j)
      then MainTenQuotaNumeralsCm.fast s.N
      else MainTenQuotaNumeralsCm.ordinary s.N (MainLevelTapeNumbersCm.B s)).raw.size ≤ stage2S s fieldM keyW
    split <;> (unfold stage2S planParamCap; omega)
  · change (if BitPrivateNumberSchedule.high s.N
        (MainRetimedMarkedReserveCm.level s.N (MainLevelTapeNumbersCm.B s) j)
      then MainTenQuotaNumeralsCm.fast s.N
      else MainTenQuotaNumeralsCm.ordinary s.N (MainLevelTapeNumbersCm.B s)).alg.size ≤ stage2S s fieldM keyW
    split <;> (unfold stage2S planParamCap; omega)
  · change (if BitPrivateNumberSchedule.high s.N
        (MainRetimedMarkedReserveCm.level s.N (MainLevelTapeNumbersCm.B s) j)
      then MainTenQuotaNumeralsCm.fast s.N
      else MainTenQuotaNumeralsCm.ordinary s.N (MainLevelTapeNumbersCm.B s)).cand.size ≤ stage2S s fieldM keyW
    split <;> (unfold stage2S planParamCap; omega)

private theorem stage2_visible {k : ℕ} (s : MainLevelTapeNumbersCm.Input)
    (a : Setting k s.N) {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound (plan s.N (MainLevelTapeNumbersCm.B s)) a tag levels probes)
    {fieldM keyW : ℕ}
    (hFits : BitYSource.Forms.Fits s.N a.bad a.s fieldM)
    (hKeyW : width a.key ≤ keyW) :
    RetimedMainWidthCm.Visible (plan s.N (MainLevelTapeNumbersCm.B s)) a accessor
      (stage2S s fieldM keyW) := by
  have h4 : 4 ≤ stage2S s fieldM keyW := by unfold stage2S planParamCap; omega
  have hget : Call accessor a.key a.data (stage2S s fieldM keyW) := by
    have hc : Call accessor a.key a.data 4 := by
      rw [mounted]
      exact Call.body (Within.arg.right.left.mono (by decide))
    exact hc.mono h4
  have hsmall : width a.key ≤ stage2S s fieldM keyW := hKeyW.trans (by unfold stage2S; omega)
  have hfitsS : BitYSource.Forms.Fits s.N a.bad a.s (stage2S s fieldM keyW) :=
    forms_fits_mono hFits (by unfold stage2S; omega)
  have hb_cap : Wave3GPrivateTenMainInputs.base s.N (MainLevelTapeNumbersCm.B s) ≤ cap s.N := by
    rw [← MainRetimedCutRecurrenceCm.floor_eq]
    have hb := floor_bound s
    unfold MainLevelTapeNumbersCm.cap
    omega
  have htop : ∀ i : Fin 10, TopWidth ((plan s.N (MainLevelTapeNumbersCm.B s)).top i) (stage2S s fieldM keyW) := by
    intro i
    have hri : routes i ≤ 6 := (RetimedMainWidthCm.route_bound i).trans (by decide)
    have hri1 : routes i + 1 ≤ 6 := by have := RetimedMainWidthCm.route_bound i; omega
    have he0 : MainRoutedSchedule.levelBits s.N (routes i) ≤ cap s.N := by
      have h := MainMarkedLevelTapeNumbersCm.level_bound s (routes i)
      simpa only [MainRetimedMarkedReserveCm.level, ite_eq_left hri] using h
    have he1 : MainRoutedSchedule.levelBits s.N (routes i + 1) ≤ cap s.N := by
      have h := MainMarkedLevelTapeNumbersCm.level_bound s (routes i + 1)
      simpa only [MainRetimedMarkedReserveCm.level, ite_eq_left hri1] using h
    have hw := width_size_le_cap s he0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (Wave3GPrivateTenMainInputs.fieldHeight s.N).size ≤ stage2S s fieldM keyW
      unfold stage2S planParamCap; omega
    · change (Wave3GPrivateTenMainInputs.width s.N (MainLevelTapeNumbersCm.B s)
        (MainRoutedSchedule.levelBits s.N (routes i))).size ≤ stage2S s fieldM keyW
      exact hw.trans (by unfold stage2S planParamCap; omega)
    · change (FifthOwnRationalPopulation.rationalCutoff s.N).size ≤ stage2S s fieldM keyW
      unfold stage2S planParamCap; omega
    · change ((2 : ℕ) ^ Wave3GPrivateTenMainInputs.base s.N (MainLevelTapeNumbersCm.B s)).size ≤ stage2S s fieldM keyW
      rw [Nat.size_pow]; unfold stage2S planParamCap; omega
    · change ((2 : ℕ) ^ MainRoutedSchedule.levelBits s.N (routes i + 1)).size ≤ stage2S s fieldM keyW
      rw [Nat.size_pow]; unfold stage2S planParamCap; omega
    · change (MainTenQuotaNumeralsCm.fast s.N).raw.size ≤ stage2S s fieldM keyW
      unfold stage2S planParamCap; omega
    · change (MainTenQuotaNumeralsCm.fast s.N).alg.size ≤ stage2S s fieldM keyW
      unfold stage2S planParamCap; omega
    · change (MainTenQuotaNumeralsCm.fast s.N).cand.size ≤ stage2S s fieldM keyW
      unfold stage2S planParamCap; omega
  exact ⟨hget, hsmall, hfitsS, htop, fun j _ => stage2_all_levels_frameWidth s fieldM keyW j⟩

private theorem floor_form_call {k q : ℕ} (s : MainLevelTapeNumbersCm.Input)
    (a : Setting k s.N) {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound (plan s.N (MainLevelTapeNumbersCm.B s)) a tag levels probes)
    (sl : ZMod q) (h j M : ℕ) (hM : 4 ≤ M) :
    Call (form accessor) (floorContext a sl h j)
      (BitYSource.Forms.region s.N a.bad true a.s).f (M + 50) := by
  have hget : Call accessor a.key a.data M := by
    have hc : Call accessor a.key a.data 4 := by
      rw [mounted]
      exact Call.body (Within.arg.right.left.mono (by decide))
    exact hc.mono hM
  apply Call.body
  have t : Within .arg (.pair (floorContext a sl h j) (form accessor)) (floorContext a sl h j) 2 := .arg
  have z := (hget.run Within.literal t.right.left).right.right.right.right.right.left
  exact ((t.left.left.yes Within.literal).mk z).mono (by omega)

private theorem floor_ctx_bound {k q : ℕ} {N S : ℕ} {c : Plan N} {a : Setting k N}
    (vis : RetimedMainWidthCm.Visible c a accessor S)
    (sl : ZMod q) {h j : ℕ} (hj : h + j ≤ N.size.size + 5) (small : q.size ≤ 3 * N.size + 1) :
    width (floorContext a sl h j) ≤ (S + 16 * N.size + 200) + 4 * N.size + 40 := by
  have w := vis.small
  have sN := BitYPre.size_self N.size
  have sh := BitYPre.size_self h
  have sj := BitYPre.size_self j
  have xh := Genus.width_num h
  have xj := Genus.width_num j
  have xq := Genus.width_num q
  have hpos : width (.bit true) ≤ 3 := by decide
  have hpair : floorContext a sl h j =
      .pair (.pair (.bit true) (num q)) (.pair a.key (.pair (num h) (num j))) := rfl
  rw [hpair]
  simp only [TreeIO.pair_width]
  omega

private theorem any_hj_request_widths {k q : ℕ} (s : MainLevelTapeNumbersCm.Input)
    (a : Setting k s.N) {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound (plan s.N (MainLevelTapeNumbersCm.B s)) a tag levels probes)
    {fieldM keyW : ℕ}
    (hFits : BitYSource.Forms.Fits s.N a.bad a.s fieldM)
    (hKeyW : width a.key ≤ keyW)
    (h j : ℕ) (sl : ZMod q) (qpos : 0 < q) (small : q.size ≤ 3 * s.N.size + 1) :
    let c := plan s.N (MainLevelTapeNumbersCm.B s)
    let Mhj := stage2S s fieldM keyW + 4 * h.size + 4 * j.size + 16 * s.N.size + 300
    width (Trial.request (a.ctx true h j) (c.later a q sl h j)) ≤ span s.N Mhj ∧
    width (Trial.request (floorContext a sl h j) (request c a sl h j)) ≤ span s.N Mhj := by
  intro c Mhj
  have vis := stage2_visible s a mounted hFits hKeyW
  have hSM : stage2S s fieldM keyW ≤ Mhj := by dsimp only [Mhj]; omega
  have hFitsM : BitYSource.Forms.Fits s.N a.bad a.s Mhj := forms_fits_mono vis.fits hSM
  have v := BitYSource.Forms.width_bound hFitsM true
  have w := stage2_all_levels_frameWidth s fieldM keyW j
  have hctx : width (a.ctx true h j) ≤ Mhj + 4 * s.N.size + 40 := by
    have b : width (.bit true) ≤ 3 := by decide
    have ws := vis.small
    have xh := Genus.width_num h
    have xj := Genus.width_num j
    simp only [Setting.ctx, TreeIO.pair_width, TreeIO.nil_width, Mhj]
    omega
  have hfctx : width (floorContext a sl h j) ≤ Mhj + 4 * s.N.size + 40 := by
    have b : width (.bit true) ≤ 3 := by decide
    have ws := vis.small
    have xh := Genus.width_num h
    have xj := Genus.width_num j
    have xq := Genus.width_num q
    have hpair : floorContext a sl h j =
        .pair (.pair (.bit true) (num q)) (.pair a.key (.pair (num h) (num j))) := rfl
    rw [hpair]
    simp only [TreeIO.pair_width, Mhj]
    omega
  have hsz1 : (c.later a q sl h j).sized
      (BitYSource.Rank.Region.capacity s.N (BitYSource.Forms.room Mhj)) := by
    have ⟨hq, hr, hn, hW, hK, _⟩ := v
    have ⟨hM, hV, hy, hb, _, ht, _, _, _⟩ := w
    have ss := BitYPre.residue_width qpos sl
    have m := BitYSource.Forms.room_ge Mhj
    dsimp only [c] at *
    simp only [Plan.later, BitYSource.Rank.Request.sized, BitYSource.Rank.Region.internal,
      BitYPublic.Floor.Strip.size, BitYSource.Rank.Region.capacity, Nat.size_pow]
    omega
  have bx1 := Setting.payload_bound (M := Mhj) (r := c.later a q sl h j) hsz1 hctx v.bad le_rfl rfl
    (w.raw.trans hSM) (w.algebraic.trans hSM) (w.candidates.trans hSM)
  have hsearch : (RetimedMainFloorOverrideCm.search s.N c.floor).size ≤ Mhj := by
    change (RetimedMainFloorOverrideCm.search s.N (MainLevelTapeNumbersCm.B s)).size ≤ Mhj
    dsimp only [Mhj]; unfold stage2S planParamCap; omega
  have hrat : (RetimedMainFloorOverrideCm.rational s.N).size ≤ Mhj := by
    dsimp only [Mhj]; unfold stage2S planParamCap; omega
  have hqsz : (quota c.floor s.N).size ≤ Mhj := by
    change (quota (MainLevelTapeNumbersCm.B s) s.N).size ≤ Mhj
    dsimp only [Mhj]; unfold stage2S planParamCap; omega
  have hbase : ((2 : ℕ) ^ c.schedule.terminal).size ≤ Mhj := by
    rw [Nat.size_pow]
    have hb : c.schedule.terminal ≤ stage2S s fieldM keyW := w.lower
    dsimp only [Mhj]; omega
  have hsz2 : (request c a sl h j).sized
      (BitYSource.Rank.Region.capacity s.N (BitYSource.Forms.room Mhj)) := by
    have ⟨hq, hr, hn, hW, hK, _⟩ := v
    have ⟨hM, _, _, _, _, _, _, _, _⟩ := w
    have ss := BitYPre.residue_width qpos sl
    have m := BitYSource.Forms.room_ge Mhj
    dsimp only [c] at *
    simp only [request, RetimedMainFloorOverrideCm.widened, Plan.later,
      BitYSource.Rank.Request.sized, BitYSource.Rank.Region.internal,
      BitYPublic.Floor.Strip.size, BitYSource.Rank.Region.capacity, Nat.size_pow]
    omega
  have bx2 := Setting.payload_bound (M := Mhj) (r := request c a sl h j) hsz2 hfctx v.bad
    (Nat.zero_le _) rfl hqsz hqsz hqsz
  exact ⟨(BitTape.Private.Source.width_left _).trans bx1,
    (BitTape.Private.Source.width_left _).trans bx2⟩

private theorem floor_issued_ok {k q : ℕ} (s : MainLevelTapeNumbersCm.Input)
    (a : Setting k s.N) {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound (plan s.N (MainLevelTapeNumbersCm.B s)) a tag levels probes)
    {fieldM keyW : ℕ}
    (hFits : BitYSource.Forms.Fits s.N a.bad a.s fieldM)
    (hKeyW : width a.key ≤ keyW)
    (sl : ZMod q) {h j : ℕ} (hj : h + j ≤ s.N.size.size + 5)
    (qpos : 0 < q) (small : q.size ≤ 3 * s.N.size + 1) :
    let c := plan s.N (MainLevelTapeNumbersCm.B s)
    let Mf := stage2S s fieldM keyW + 16 * s.N.size + 200
    width (dispatchTree (issued c a sl h j)) ≤ span s.N Mf ∧
    Trial.Ok (form accessor) (floorContext a sl h j) (request c a sl h j) (stage2U s fieldM keyW) := by
  intro c Mf
  have vis := stage2_visible s a mounted hFits hKeyW
  have hSMf : stage2S s fieldM keyW ≤ Mf := by dsimp only [Mf]; omega
  have hFitsMf : BitYSource.Forms.Fits s.N a.bad a.s Mf := forms_fits_mono vis.fits hSMf
  have v := BitYSource.Forms.width_bound hFitsMf true
  have w := vis.levels j (by omega)
  have u := floor_ctx_bound vis sl hj small
  have hsearch : (RetimedMainFloorOverrideCm.search s.N c.floor).size ≤ Mf := by
    change (RetimedMainFloorOverrideCm.search s.N (MainLevelTapeNumbersCm.B s)).size ≤ Mf
    dsimp only [Mf]; unfold stage2S planParamCap; omega
  have hrat : (RetimedMainFloorOverrideCm.rational s.N).size ≤ Mf := by
    dsimp only [Mf]; unfold stage2S planParamCap; omega
  have hqsz : (quota c.floor s.N).size ≤ Mf := by
    change (quota (MainLevelTapeNumbersCm.B s) s.N).size ≤ Mf
    dsimp only [Mf]; unfold stage2S planParamCap; omega
  have hbase : ((2 : ℕ) ^ c.schedule.terminal).size ≤ Mf := by
    rw [Nat.size_pow]
    have hb : c.schedule.terminal ≤ stage2S s fieldM keyW := w.lower
    dsimp only [Mf]; omega
  have sz : (request c a sl h j).sized (BitYSource.Rank.Region.capacity s.N (BitYSource.Forms.room Mf)) := by
    have ⟨hq, hr, hn, hW, hK, _⟩ := v
    have ⟨hM, _, _, _, _, _, _, _, _⟩ := w
    have ss := BitYPre.residue_width qpos sl
    have m := BitYSource.Forms.room_ge Mf
    dsimp only [c] at *
    simp only [request, RetimedMainFloorOverrideCm.widened, Plan.later,
      BitYSource.Rank.Request.sized, BitYSource.Rank.Region.internal,
      BitYPublic.Floor.Strip.size, BitYSource.Rank.Region.capacity, Nat.size_pow]
    omega
  have bx := Setting.payload_bound (M := Mf) (r := request c a sl h j) sz u v.bad
    (Nat.zero_le _) rfl hqsz hqsz hqsz
  have hspanU : span s.N Mf ≤ stage2U s fieldM keyW := by
    unfold stage2U; dsimp only [Mf]; omega
  have hM4 : 4 ≤ Mf := by dsimp only [Mf]; unfold stage2S planParamCap; omega
  have hfc := (floor_form_call s a mounted sl h j Mf hM4).mono (by
    have hsp : Mf + 50 ≤ span s.N Mf := by unfold span; omega
    exact hsp.trans hspanU)
  have hszU : (request c a sl h j).sized (stage2U s fieldM keyW) := by
    have h1 := Setting.sized_mono sz
    exact ⟨h1.1.trans hspanU, h1.2.1.trans hspanU, h1.2.2.1.trans hspanU, h1.2.2.2.trans hspanU⟩
  refine ⟨bx, hfc, ((BitTape.Private.Source.width_left _).trans bx).trans hspanU, hszU, v.bad, Nat.zero_le _⟩

private theorem choose_width_le {k q : ℕ} (s : MainLevelTapeNumbersCm.Input)
    (a : Setting k s.N) {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound (plan s.N (MainLevelTapeNumbersCm.B s)) a tag levels probes)
    {fieldM keyW : ℕ}
    (hFits : BitYSource.Forms.Fits s.N a.bad a.s fieldM)
    (hKeyW : width a.key ≤ keyW)
    (inside : Bool) (sl : ZMod q) {h j : ℕ} (hj : h + j ≤ s.N.size.size + 5)
    (qpos : 0 < q) (small : q.size ≤ 3 * s.N.size + 1) :
    width (dispatchTree (choose (plan s.N (MainLevelTapeNumbersCm.B s)) a inside sl h j)) ≤
      span s.N (stage2S s fieldM keyW + 16 * s.N.size + 200) := by
  let c := plan s.N (MainLevelTapeNumbersCm.B s)
  let Mf := stage2S s fieldM keyW + 16 * s.N.size + 200
  have vis := stage2_visible s a mounted hFits hKeyW
  have hnil : width (dispatchTree (.failed : Dispatched s.N)) ≤ span s.N Mf := by
    change 1 ≤ span s.N Mf; unfold span; omega
  have hempty : width (dispatchTree (.empty : Dispatched s.N)) ≤ span s.N Mf := by
    change 3 ≤ span s.N Mf; unfold span; omega
  have hspan_mono : span s.N (stage2S s fieldM keyW) ≤ span s.N Mf :=
    span_mono (by dsimp only [Mf]; omega)
  have hskip : ∀ h' j', h' + j' ≤ s.N.size.size + 5 →
      width (dispatchTree (skip c a sl h' j')) ≤ span s.N Mf := by
    intro h'
    induction h' with
    | zero => intro j' _; exact hnil
    | succ h' ih =>
      intro j' hj'
      rw [MainResidentFloorDispatchCm.skip]
      split
      · split
        · exact ih (j' + 1) (by omega)
        · unfold MainResidentFloorDispatchCm.stage
          split
          · exact (floor_issued_ok s a mounted hFits hKeyW sl (by omega) qpos small).1
          · exact (RetimedMainWidthCm.inner_ok vis (by omega) small qpos sl).1.trans hspan_mono
      · exact hnil
  unfold MainResidentFloorDispatchCm.choose
  split
  · cases inside
    · exact hempty
    · exact hnil
  · split
    · exact hskip h j hj
    · exact hnil

private theorem table_mono {N M₁ M₂ : ℕ} {c : Plan N} {levels : T}
    (t : RetimedMainWalkCm.Table c levels M₁) (h : M₁ ≤ M₂) :
    RetimedMainWalkCm.Table c levels M₂ := by
  constructor
  · intro j hj
    obtain ⟨z, hcall, hrepr⟩ := t.lookup j hj
    exact ⟨z, hcall.mono h, hrepr⟩
  · intro j hj
    obtain ⟨h1, h2, h3⟩ := t.fits j hj
    exact ⟨h1.trans h, h2.trans h, h3.trans h⟩

private theorem bill_mono_raw {F R₁ R₂ A U raw alg cand room : ℕ} (h : R₁ ≤ R₂) :
    bill F R₁ A U raw alg cand room ≤ bill F R₂ A U raw alg cand room := by
  unfold bill
  have h1 := Nat.mul_le_mul_left raw h
  omega

/-- Concrete Stage-2 `MainHybridRunCm.Ready`, `MainHybridRunCm.Paid`, `inputFits`, and
`outputFits` built directly from Stage 1's `MainActualResidentDispatchCm.Bound`. -/
theorem stage2_hybrid_ready_paid {k : ℕ}
    (q : Query) (a b : ℕ) (positive : 0 < b) (lo : a ≤ b)
    (field : Setting k q.N) (probes : T)
    (hGeom : MainHybridParityCm.Geometry (CofinalMainCorrectedKeyCm.installed q a b positive lo field probes))
    {fieldM keyW : ℕ}
    (hFits : BitYSource.Forms.Fits q.N field.bad field.s fieldM)
    (hKeyW : width (CofinalMainCorrectedKeyCm.installed q a b positive lo field probes).key ≤ keyW)
    (hEarly : ∀ i : Fin 10, BitPrivateNumberSchedule.high q.N
      (MainRetimedCutRecurrenceCm.level q.N (ScheduledThresholdCm.coefficient a b) (routes i)) = true) :
    let s := query q a b positive lo
    let c := plan q.N (MainLevelTapeNumbersCm.B s)
    let aSet := CofinalMainCorrectedKeyCm.installed q a b positive lo field probes
    let S := stage2S s fieldM keyW
    let U := stage2U s fieldM keyW
    let W := stage2W s fieldM keyW
    Ready c aSet S U W ∧
    Paid c aSet S U W (stage2Cost s fieldM keyW) (stage2Top s fieldM keyW) ∧
    q.N.size + 1 ≤ W ∧
    BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W := by
  intro s c aSet S U W
  have hmounted : MainActualResidentDispatchCm.Bound c aSet
      (CofinalMainCorrectedKeyCm.selectors q a b positive lo).1
      (CofinalMainCorrectedKeyCm.selectors q a b positive lo).2
      (stored c probes) := rfl
  have hFitsA : BitYSource.Forms.Fits q.N aSet.bad aSet.s fieldM := hFits
  have vis : RetimedMainWidthCm.Visible c aSet accessor S :=
    stage2_visible s aSet hmounted hFitsA hKeyW
  have hspanMf_le_W : span q.N (S + 16 * q.N.size + 200) ≤ W := by
    dsimp only [W, S]; unfold stage2W; change span s.N (stage2S s fieldM keyW + 16 * s.N.size + 200) ≤ _; omega
  have hspan_le_W : span q.N S ≤ W :=
    (span_mono (by omega : S ≤ S + 16 * q.N.size + 200)).trans hspanMf_le_W
  have htable : RetimedMainWalkCm.Table c (CofinalMainCorrectedKeyCm.selectors q a b positive lo).2 S :=
    table_mono (MainMarkedLevelTapeCm.table s) (by dsimp only [S]; unfold stage2S planParamCap; omega)
  have htermS : c.schedule.terminal ≤ S := (vis.levels 0 (Nat.zero_le _)).lower
  have hmaxS : c.schedule.maxLabel ≤ S := (vis.levels 0 (Nat.zero_le _)).upper
  have hReady : Ready c aSet S U W := by
    refine ⟨hGeom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p prime hp
      have hkey := (RetimedMainWidthCm.root_bound vis hp).trans hspan_le_W
      have htree := (RetimedMainWidthCm.root_ok vis prime hp).1.trans hspan_le_W
      have hcall := CofinalMainCorrectedKeyCm.root_dispatch q a b positive lo field probes
        vis.fits prime hp hEarly
      have hfee : MainResidentDispatchCm.rootFee q.N S (MainMarkedRootTagSelectorCm.fare s p) + 70 ≤ W := by
        have hf := fare_le_maxTagFare s hp
        have hrf : MainResidentDispatchCm.rootFee q.N S (MainMarkedRootTagSelectorCm.fare s p) ≤
            MainResidentDispatchCm.rootFee q.N S (maxTagFare s) := by
          unfold MainResidentDispatchCm.rootFee; omega
        exact (Nat.add_le_add_right hrf 70).trans (by
          dsimp only [W, S]; unfold stage2W; change MainResidentDispatchCm.rootFee s.N _ _ + 70 ≤ _; omega)
      exact ⟨hkey, htree, hcall.mono hfee⟩
    · intro inside h j p sl hj prime small
      have hkey := (RetimedMainWidthCm.child_bound vis inside hj small prime.pos sl).trans hspan_le_W
      have htree := (choose_width_le s aSet hmounted hFitsA hKeyW inside sl hj prime.pos small).trans hspanMf_le_W
      have hcall := MainActualFloorDispatchCm.child_dispatch hmounted vis.fits.bound.2.1
        htable htermS hmaxS inside hj small prime.pos sl
      have hfee : MainResidentDispatchCm.childFee q.N S +
          MainResidentFloorDispatchCm.overhead c.floor q.N + 50 ≤ W := by
        dsimp only [W, S, c]; unfold stage2W
        change MainResidentDispatchCm.childFee s.N (stage2S s fieldM keyW) +
          MainResidentFloorDispatchCm.overhead (MainLevelTapeNumbersCm.B s) s.N + 50 ≤ _
        omega
      exact ⟨hkey, htree, hcall.mono hfee⟩
    · intro p prime hp
      exact (RetimedMainWidthCm.root_ok vis prime hp).2
    · intro h j p sl hj prime small
      exact (RetimedMainWidthCm.inner_ok vis hj small prime.pos sl).2
    · intro h j p sl hj prime small
      exact (floor_issued_ok s aSet hmounted hFitsA hKeyW sl hj prime.pos small).2
    · intro h j p sl hj prime small p' t' prime' small'
      have hfc := floor_ctx_bound vis sl hj small
      have bp := Genus.width_num p'
      have btv := Genus.width_num t'.val
      have bt := BitYPre.residue_width prime'.pos t'
      have hcr : width (childRequest (floorContext aSet sl h j) p' t') ≤
          span q.N (S + 16 * q.N.size + 200) := by
        simp only [childRequest, TreeIO.pair_width, BitYPre.residue_pos prime'.pos, span]
        omega
      exact hcr.trans hspanMf_le_W
    · dsimp only [W]; unfold stage2W; omega
    · have hspU : Setting.space accessor ScreenReport.exponent q.N S ≤ U := by
        dsimp only [U, S]; unfold stage2U
        change Setting.space accessor ScreenReport.exponent s.N (stage2S s fieldM keyW) ≤ _
        omega
      have hUdesk : U ≤ desk q.N U := by
        unfold desk trialSpace BitTape.Trial.Auxiliary.space; omega
      exact hspU.trans hUdesk
  have hPaid : Paid c aSet S U W (stage2Cost s fieldM keyW) (stage2Top s fieldM keyW) := by
    let F' := fixed W (fuel q.N)
    let Z' := hybridOvCap (span q.N S) + Setting.routeTime q.N S
    let V' := Setting.space accessor ScreenReport.exponent q.N S
    let fl := maxFloorFare q.N (MainLevelTapeNumbersCm.B s) U W
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h j
      unfold stage2Cost
      by_cases hj : h + j ≤ s.N.size.size + 5
      · rw [ite_eq_left hj]
        have h1 := mul_ge F' Z' V' h
        have h2 : 1 ≤ hybridInternal c fl h j := (le_max_left 1 fl).trans (hybridInternal_ge_max c fl h j)
        have h3 := Nat.le_mul_of_pos_right (mul F' Z' V' h) h2
        change F' ≤ mul F' Z' V' h * hybridInternal c fl h j
        omega
      · rw [ite_eq_right hj]
        exact stage2CostBig_ge_fixed s fieldM keyW h j
    · intro h j
      unfold stage2Cost
      have hsum : h + (j + 1) = (h + 1) + j := by omega
      by_cases hj : h + (j + 1) ≤ s.N.size.size + 5
      · have hj' : (h + 1) + j ≤ s.N.size.size + 5 := hsum ▸ hj
        rw [ite_eq_left hj, ite_eq_left hj']
        change mul F' Z' V' h * hybridInternal c fl h (j + 1) ≤
          mul F' Z' V' (h + 1) * hybridInternal c fl (h + 1) j
        rw [mul_step]
        exact Nat.mul_le_mul (by omega) (le_max_left _ _)
      · have hj' : ¬ (h + 1) + j ≤ s.N.size.size + 5 := fun h' => hj (hsum.symm ▸ h')
        rw [ite_eq_right hj, ite_eq_right hj']
        exact le_max_left _ _
    · intro h j p sl prime small
      unfold stage2Cost
      have hsum : h + (j + 1) = (h + 1) + j := by omega
      by_cases hj : h + (j + 1) ≤ s.N.size.size + 5
      · have hj' : (h + 1) + j ≤ s.N.size.size + 5 := hsum ▸ hj
        rw [ite_eq_left hj, ite_eq_left hj']
        let e := c.cut (j + 1)
        let y := FifthOwnRationalPopulation.rationalCutoff q.N
        let alg := reportScale e.fast (2 ^ c.schedule.terminal) (2 ^ e.next)
        have hok := (hReady.normal h (j + 1) p sl hj prime small).2.1
        have hov : overhead (Trial.request (aSet.ctx true h (j + 1)) (c.later aSet p sl h (j + 1))) false ≤
            hybridOvCap (span q.N S) := hybrid_overhead_le hok
        have hraw : overhead (Trial.request (aSet.ctx true h (j + 1)) (c.later aSet p sl h (j + 1))) false +
            rawFee accessor q.N S (c.later aSet p sl h (j + 1)) ≤ Z' + V' * genus y := by
          unfold rawFee Z' V' y
          change _ + (Setting.routeTime q.N S + Setting.space accessor ScreenReport.exponent q.N S *
            genus (FifthOwnRationalPopulation.rationalCutoff q.N)) ≤ _
          omega
        have halg : algFee accessor q.N S (c.later aSet p sl h (j + 1)) = V' * alg := rfl
        have hstep := bill_mono_raw (F := F') (A := V' * alg)
          (U := mul F' Z' V' h * hybridInternal c fl h (j + 1))
          (raw := e.limits.raw) (alg := e.limits.alg) (cand := e.limits.cand)
          (room := q.N.size + 1) hraw
        have htake := charge_one (N := q.N) (F := F') (Z := Z') (V := V')
          (h := h) (t := hybridInternal c fl h (j + 1))
          e.limits.raw e.limits.alg e.limits.cand (genus y) alg (q.N.size + 1) 1
          (by unfold genus; positivity) le_rfl le_rfl
        rw [one_mul] at htake
        have hup : MainRecursiveFareCm.line q.N y alg (hybridInternal c fl h (j + 1)) e.limits ≤
            hybridInternal c fl (h + 1) j := le_max_right _ _
        change bill F' (overhead _ false + rawFee accessor q.N S _)
          (algFee accessor q.N S _) (mul F' Z' V' h * hybridInternal c fl h (j + 1))
          e.limits.raw e.limits.alg e.limits.cand (q.N.size + 1) ≤
          mul F' Z' V' (h + 1) * hybridInternal c fl (h + 1) j
        rw [halg]
        exact hstep.trans (htake.trans (Nat.mul_le_mul_left _ hup))
      · have hj' : ¬ (h + 1) + j ≤ s.N.size.size + 5 := fun h' => hj (hsum.symm ▸ h')
        rw [ite_eq_right hj, ite_eq_right hj']
        have hw := (any_hj_request_widths s aSet hmounted hFitsA hKeyW h (j + 1) sl prime.pos small).1
        have hov := hybrid_overhead_le (terminal := false) hw
        have hraw : overhead (Trial.request (aSet.ctx true h (j + 1)) (c.later aSet p sl h (j + 1))) false +
            rawFee accessor q.N S (c.later aSet p sl h (j + 1)) ≤
            hybridOvCap (span q.N (S + 4 * h.size + 4 * (j + 1).size + 16 * q.N.size + 300)) +
              (Setting.routeTime q.N S + Setting.space accessor ScreenReport.exponent q.N S *
                genus (FifthOwnRationalPopulation.rationalCutoff q.N)) :=
          Nat.add_le_add_right hov _
        have hstep := bill_mono_raw (F := F')
          (A := algFee accessor q.N S (c.later aSet p sl h (j + 1)))
          (U := stage2CostBig s fieldM keyW h (j + 1))
          (raw := (c.cut (j + 1)).limits.raw) (alg := (c.cut (j + 1)).limits.alg)
          (cand := (c.cut (j + 1)).limits.cand) (room := q.N.size + 1) hraw
        exact hstep.trans ((le_max_left _ _).trans (le_max_right _ _))
    · intro h j p sl prime small
      unfold stage2Cost
      have hsum : h + (j + 1) = (h + 1) + j := by omega
      by_cases hj : h + (j + 1) ≤ s.N.size.size + 5
      · have hj' : (h + 1) + j ≤ s.N.size.size + 5 := hsum ▸ hj
        rw [ite_eq_left hj']
        have hok := (hReady.floor h (j + 1) p sl hj prime small).2.1
        have hfl : fare c aSet sl h (j + 1) U W (fuel q.N) ≤ fl :=
          floor_fare_le_of_width s aSet sl h (j + 1) U W U hok
        have hge : fl ≤ hybridInternal c fl (h + 1) j :=
          (le_max_right 1 fl).trans (hybridInternal_ge_max c fl (h + 1) j)
        have hmul_pos : 1 ≤ mul F' Z' V' (h + 1) := by have := mul_ge F' Z' V' (h + 1); omega
        exact hfl.trans (hge.trans (Nat.le_mul_of_pos_left _ hmul_pos))
      · have hj' : ¬ (h + 1) + j ≤ s.N.size.size + 5 := fun h' => hj (hsum.symm ▸ h')
        rw [ite_eq_right hj']
        have hw := (any_hj_request_widths s aSet hmounted hFitsA hKeyW h (j + 1) sl prime.pos small).2
        have hfl := floor_fare_le_of_width s aSet sl h (j + 1) U W
          (span q.N (S + 4 * h.size + 4 * (j + 1).size + 16 * q.N.size + 300)) hw
        exact hfl.trans ((le_max_right _ _).trans (le_max_right _ _))
    · intro p prime hp
      let i := c.tag p
      have hri : q.N.size.size + routes i ≤ s.N.size.size + 5 :=
        Nat.add_le_add_left (RetimedMainWidthCm.route_bound i) q.N.size.size
      have hcost : stage2Cost s fieldM keyW q.N.size.size (routes i) =
          mul F' Z' V' q.N.size.size * hybridInternal c fl q.N.size.size (routes i) := by
        unfold stage2Cost
        rw [ite_eq_left hri]
        rfl
      have hok := (hReady.top p prime hp).2.1
      have hov : overhead (Trial.request (aSet.ctx false q.N.size.size (routes i)) (c.first aSet p)) false ≤
          hybridOvCap (span q.N S) := hybrid_overhead_le hok
      let e := c.top i
      have hraw : overhead (Trial.request (aSet.ctx false q.N.size.size (routes i)) (c.first aSet p)) false +
          rawFee accessor q.N S (c.first aSet p) ≤ Z' + V' * genus e.rational := by
        unfold rawFee Z' V' e
        change _ + (Setting.routeTime q.N S + Setting.space accessor ScreenReport.exponent q.N S *
          genus (c.top i).rational) ≤ _
        omega
      have halg : algFee accessor q.N S (c.first aSet p) =
          V' * reportScale true e.base e.target := rfl
      have hstep := bill_mono_raw (F := F') (A := V' * reportScale true e.base e.target)
        (U := mul F' Z' V' q.N.size.size * hybridInternal c fl q.N.size.size (routes i))
        (raw := (c.root i).raw) (alg := (c.root i).alg) (cand := (c.root i).cand)
        (room := q.N.size + 1) hraw
      have htake := charge_one (N := q.N) (F := F') (Z := Z') (V := V')
        (h := q.N.size.size) (t := hybridInternal c fl q.N.size.size (routes i))
        (c.root i).raw (c.root i).alg (c.root i).cand
        (genus e.rational) (reportScale true e.base e.target) (q.N.size + 1) 1
        (by unfold genus; positivity) le_rfl le_rfl
      rw [one_mul] at htake
      have hup : hybridRoot c fl i ≤ hybridLargest c fl :=
        Finset.le_sup (s := Finset.univ) (f := hybridRoot c fl) (Finset.mem_univ i)
      change bill F' (overhead _ false + rawFee accessor q.N S (c.first aSet p))
        (algFee accessor q.N S (c.first aSet p))
        (stage2Cost s fieldM keyW q.N.size.size (routes i))
        (c.root i).raw (c.root i).alg (c.root i).cand (q.N.size + 1) ≤
        mul F' Z' V' (q.N.size.size + 1) * hybridLargest c fl
      rw [hcost, halg]
      exact hstep.trans (htake.trans (Nat.mul_le_mul_left _ hup))
  refine ⟨hReady, hPaid, ?_, ?_⟩
  · dsimp only [W]; unfold stage2W; change s.N.size + 1 ≤ _; omega
  · dsimp only [W, U]; unfold stage2W
    change BitTape.Private.Source.output s.N (desk s.N (stage2U s fieldM keyW)) (fuel s.N) ≤ _; omega

/-! #### Rates for `stage2S`, `stage2U`, `stage2W`, `maxFloorFare`, and `stage2Top + fixed` -/

private theorem spread_rate0 {X : ℕ → Type} {f : ℕ → ℕ}
    (r : RetimedMainFloorRateCm.Rate0 f) : Rate (X := X) 0 (fun N _ => f N) :=
  ⟨r.sign, fun η hp => (r.bound η hp).mono fun _ h _ => h ()⟩

private theorem timeBits_rate0 {X : ℕ → Type} :
    Rate (X := X) 0 (fun N _ => FifthWindowCase.timeBits N) := by
  have h1 : Rate (X := X) ((1 : ℚ) : ℝ) (fun N _ => LatePrivateCutoffs.units 1 N) :=
    RetimedMainFloorSharpRateCm.units_rate (b := 1) (by norm_num)
  refine h1.size.mono (Eventually.of_forall fun N _ => ?_)
  unfold LatePrivateCutoffs.units
  rw [Nat.size_pow]
  have hceil : (FifthWindowCase.timeBits N : ℝ) ≤
      ⌈((1 : ℚ) : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100)⌉₊ := by
    have hnn : (0 : ℝ) ≤ FifthWindowCase.timeBits N := Nat.cast_nonneg _
    have hq : (FifthWindowCase.timeBits N : ℝ) ≤
        ((1 : ℚ) : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100) := by
      push_cast; linarith
    exact hq.trans (Nat.le_ceil _)
  have hnat : FifthWindowCase.timeBits N ≤
      ⌈((1 : ℚ) : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100)⌉₊ :=
    Nat.cast_le (α := ℝ) |>.mp hceil
  have hcast : ⌈(1 : ℚ) * (FifthWindowCase.timeBits N : ℚ) / (83 / 100)⌉₊ =
      ⌈((1 : ℚ) : ℝ) * (FifthWindowCase.timeBits N : ℝ) / (83 / 100)⌉₊ := by
    rw [← ceil_cast]; push_cast; rfl
  rw [hcast]; omega

theorem cap_rate0 {X : ℕ → Type} : Rate (X := X) 0 (fun N _ => cap N) := by
  unfold cap
  exact Rate.bits.add ((Rate.c 100).left (timeBits_rate0.add (Rate.c 1)))

private theorem powCost_two_rate {X : ℕ → Type} {e : Cost X} (he : Rate 0 e) :
    Rate 0 (fun N x => BitYArithmetic.powCost 2 (e N x)) := by
  have hsz : Rate 0 (fun N x => (2 ^ e N x).size) :=
    (he.add (Rate.c 1)).mono (Eventually.of_forall fun N x => by rw [Nat.size_pow])
  have hmax : Rate 0 (fun N x => max 1 (2 ^ e N x).size) :=
    ((Rate.c 1).add hsz).mono (Eventually.of_forall fun N x => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have hstep : Rate 0 (fun N x => BitYArithmetic.powStepCost (max 1 (2 ^ e N x).size)) := by
    unfold BitYArithmetic.powStepCost
    exact ((Rate.c 2).left (hmax.left (((Rate.c 64).left hmax).add (Rate.c 60)))).add (Rate.c 77)
  unfold BitYArithmetic.powCost
  exact (he.size.left hstep).add (Rate.c 18)

private theorem seek_le (count : ℕ → ℕ) (rank fuel lo hi : ℕ) (h : lo ≤ hi) :
    PhysicalPrefixRank.seek count rank fuel lo hi ≤ hi := by
  induction fuel generalizing lo hi with
  | zero => exact h
  | succ fuel ih =>
    unfold PhysicalPrefixRank.seek
    split
    · exact h
    · dsimp only
      split
      · exact (ih lo ((lo + hi) / 2) (by omega)).trans (by omega)
      · exact ih ((lo + hi) / 2) hi (by omega)

private theorem firstTrue_le (m : ℕ) (P : ℕ → Bool) :
    BitSeedSelection.IntegerSchedule.firstTrue m P ≤ m + 1 := by
  unfold BitSeedSelection.IntegerSchedule.firstTrue
  split
  · omega
  · have h := seek_le (fun n => if P n then 1 else 0) 0 m.size 0 m (Nat.zero_le m)
    omega

private theorem numericBits_rate0 {X : ℕ → Type} (scale : ℚ) :
    Rate (X := X) 0 (fun N _ => RetimedMainFloorOverrideCm.numericBits N scale) := by
  let K : ℕ := ⌈|scale| * (500 / 409 : ℚ)⌉₊ + 1
  have hbound : Rate (X := X) 0 (fun N _ => K * ((2 * N.size + 5) * N.size.size) + 1) :=
    ((Rate.c K).left ((((Rate.c 2).left Rate.bits).add (Rate.c 5)).left Rate.bits.size)).add (Rate.c 1)
  refine hbound.mono (Eventually.of_forall fun N _ => ?_)
  unfold RetimedMainFloorOverrideCm.numericBits
  have hdeg : BitSeedSelection.IntegerSchedule.degree 409 500 N ≤ 2 * N.size + 5 := by
    unfold BitSeedSelection.IntegerSchedule.degree
    have hft := firstTrue_le N.size (BitSeedSelection.IntegerSchedule.enoughDegree 409 500 N)
    omega
  have hK : scale / (409 / 500 : ℚ) ≤ (K : ℚ) := by
    have habs : scale ≤ |scale| := le_abs_self scale
    have hmul : scale / (409 / 500 : ℚ) = scale * (500 / 409 : ℚ) := by ring
    rw [hmul]
    have h1 : scale * (500 / 409 : ℚ) ≤ |scale| * (500 / 409 : ℚ) :=
      mul_le_mul_of_nonneg_right habs (by norm_num)
    have h2 : |scale| * (500 / 409 : ℚ) ≤ (⌈|scale| * (500 / 409 : ℚ)⌉₊ : ℚ) := Nat.le_ceil _
    have h3 : (⌈|scale| * (500 / 409 : ℚ)⌉₊ : ℚ) ≤ (K : ℚ) := by
      dsimp only [K]; push_cast; linarith
    exact h1.trans (h2.trans h3)
  apply Nat.ceil_le.mpr
  have hnn : (0 : ℚ) ≤ ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) :=
    Nat.cast_nonneg _
  have hprod : ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) ≤
      (((2 * N.size + 5) * N.size.size : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_le_mul_right N.size.size hdeg
  have hKnn : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg _
  have hdiv : scale * ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) /
      (409 / 500) = (scale / (409 / 500)) *
      ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) := by ring
  rw [hdiv]
  have h1 := mul_le_mul_of_nonneg_right hK hnn
  have h2 := mul_le_mul_of_nonneg_left hprod hKnn
  have h3 : (K : ℚ) * (((2 * N.size + 5) * N.size.size : ℕ) : ℚ) ≤
      ((K * ((2 * N.size + 5) * N.size.size) + 1 : ℕ) : ℚ) := by
    push_cast; linarith
  exact h1.trans (h2.trans h3)

private theorem rawFromInverse_size_rate0 {X : ℕ → Type} {b : ℚ} (pos : (0 : ℝ) < b) :
    Rate (X := X) 0 (fun N _ =>
      (FifthPrintedStoppedSource.rawFromInverse (LatePrivateCutoffs.units b N) N).size) :=
  (((Rate.c 4096).left (BitTape.Public.cand_rate.add BitTape.Public.repeats_rate)).left
    (RetimedMainFloorSharpRateCm.units_rate pos)).size

private theorem algCap_size_rate0 {X : ℕ → Type} {b : ℚ} (pos : (0 : ℝ) < b) :
    Rate (X := X) 0 (fun N _ =>
      (RoutedSourceTransaction.algebraicCap N (LatePrivateCutoffs.units b N)).size) :=
  (((Rate.c 4096).left (RetimedMainFloorSharpRateCm.units_rate pos)).right
    BitTape.Public.repeats_rate).size

private theorem tableFee_rate {X : ℕ → Type}
    (s : ∀ N, X N → MainLevelTapeNumbersCm.Input)
    (hsN : ∀ N x, (s N x).N = N)
    (haR : Rate 0 (fun N x => (s N x).a.size))
    (hbR : Rate 0 (fun N x => (s N x).b.size)) :
    Rate 0 (fun N x => MainMarkedLevelTapeCm.tableFee (s N x)) := by
  have hidx : Rate (X := X) 0 (fun N _ => (N.size.size + 6).size) :=
    (Rate.bits.size.add (Rate.c 6)).size
  have hbase : Rate 0 (fun N x => N.size + (s N x).a.size + (s N x).b.size + (N.size.size + 6).size + 2) :=
    (((Rate.bits.add haR).add hbR).add hidx).add (Rate.c 2)
  refine ((hbase.pow (BitYSeed.exp rawFast)).add (Rate.c 10)).mono (Eventually.of_forall fun N x => ?_)
  unfold MainMarkedLevelTapeCm.tableFee
  rw [hsN N x]

theorem planParamCap_rate {X : ℕ → Type} {B0 : ℚ}
    (hB0pos : (0 : ℝ) < ((B0 - 1 / 100000 : ℚ) : ℝ))
    (s : ∀ N, X N → MainLevelTapeNumbersCm.Input)
    (hsN : ∀ N x, (s N x).N = N)
    (hsB : ∀ N x, MainLevelTapeNumbersCm.B (s N x) = B0)
    (haR : Rate 0 (fun N x => (s N x).a.size))
    (hbR : Rate 0 (fun N x => (s N x).b.size)) :
    Rate 0 (fun N x => planParamCap (s N x)) := by
  have hFH : Rate (X := X) 0 (fun N _ => (Wave3GPrivateTenMainInputs.fieldHeight N).size) := by
    refine Rate.bits.mono ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1
    intro _
    apply Nat.size_le_size
    unfold Wave3GPrivateTenMainInputs.fieldHeight AuxiliaryPrintedScales.height
    apply Nat.floor_le_of_le
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hdeg1 : (1 : ℝ) ≤ (ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N : ℝ) := by
      unfold ActualFieldDegree.degree ActualFieldDegree.rounded
      exact_mod_cast (by omega : 1 ≤ 2 * max 1 ⌈(ActualFieldDegree.target Wave3GPrivateTenMainInputs.δ N - 1) / 2⌉₊ + 1)
    have hexp : 1 / (ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).mpr hdeg1
    exact (Real.rpow_le_rpow_of_exponent_le h1 hexp).trans (by rw [Real.rpow_one])
  have hCap2 : Rate (X := X) 0 (fun N _ => 2 * cap N + 5) :=
    ((Rate.c 2).left cap_rate0).add (Rate.c 5)
  have hRat : Rate (X := X) 0 (fun N _ => (FifthOwnRationalPopulation.rationalCutoff N).size) := by
    have hr : Rate (X := X) 1024 (fun N _ => FifthOwnRationalPopulation.rationalCutoff N) := by
      refine (RetimedMainFloorSharpRateCm.units_rate (X := X) (b := 1024) (by norm_num)).mono
        (Eventually.of_forall fun N _ => ?_)
      have heq : FifthOwnRationalPopulation.rationalCutoff N = LatePrivateCutoffs.units 1024 N := by
        unfold FifthOwnRationalPopulation.rationalCutoff FifthOwnRationalPopulation.rationalBits
          LatePrivateCutoffs.units
        rw [← ceil_cast, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
        norm_num
      exact le_of_eq heq
    exact hr.size
  have hFraw : Rate (X := X) 0 (fun N _ => (MainTenQuotaNumeralsCm.fast N).raw.size) :=
    rawFromInverse_size_rate0 (b := 3341 / 10000) (by norm_num)
  have hFalg : Rate (X := X) 0 (fun N _ => (MainTenQuotaNumeralsCm.fast N).alg.size) :=
    algCap_size_rate0 (b := 3335 / 10000) (by norm_num)
  have hFcand : Rate (X := X) 0 (fun N _ => (MainTenQuotaNumeralsCm.fast N).cand.size) :=
    BitTape.Public.cand_rate.size
  have hOraw : Rate (X := X) 0 (fun N _ => (MainTenQuotaNumeralsCm.ordinary N B0).raw.size) :=
    rawFromInverse_size_rate0 hB0pos
  have hOalg : Rate (X := X) 0 (fun N _ => (MainTenQuotaNumeralsCm.ordinary N B0).alg.size) :=
    algCap_size_rate0 hB0pos
  have hOcand : Rate (X := X) 0 (fun N _ => (MainTenQuotaNumeralsCm.ordinary N B0).cand.size) :=
    BitTape.Public.cand_rate.size
  have hSearch : Rate (X := X) 0 (fun N _ => (RetimedMainFloorOverrideCm.search N B0).size) :=
    ((numericBits_rate0 (B0 + 1 / 100)).add (Rate.c 1)).mono (Eventually.of_forall fun N _ => by
      unfold RetimedMainFloorOverrideCm.search; rw [Nat.size_pow])
  have hFloorRat : Rate (X := X) 0 (fun N _ => (RetimedMainFloorOverrideCm.rational N).size) :=
    ((numericBits_rate0 1000).add (Rate.c 1)).mono (Eventually.of_forall fun N _ => by
      unfold RetimedMainFloorOverrideCm.rational; rw [Nat.size_pow])
  have hQuota : Rate (X := X) 0 (fun N _ => (quota B0 N).size) :=
    (RetimedMainFloorSharpRateCm.units_rate hB0pos).size
  have hTab : Rate 0 (fun N x => MainMarkedLevelTapeCm.tableFee (s N x) + cap N) :=
    (tableFee_rate s hsN haR hbR).add cap_rate0
  have hcomb := (((((((((((((hFH.add hCap2).add hRat).add hFraw).add hFalg).add hFcand).add
    hOraw).add hOalg).add hOcand).add hSearch).add hFloorRat).add hQuota).add hTab).add
    (((Rate.c 10).left Rate.bits).add (Rate.c 100)))
  refine hcomb.mono (Eventually.of_forall fun N x => ?_)
  unfold planParamCap
  rw [hsN N x, hsB N x]
  omega

theorem stage2_SUW_rates {X : ℕ → Type} {B0 : ℚ}
    (hB0pos : (0 : ℝ) < ((B0 - 1 / 100000 : ℚ) : ℝ))
    (s : ∀ N, X N → MainLevelTapeNumbersCm.Input)
    (hsN : ∀ N x, (s N x).N = N)
    (hsB : ∀ N x, MainLevelTapeNumbersCm.B (s N x) = B0)
    (haR : Rate 0 (fun N x => (s N x).a.size))
    (hbR : Rate 0 (fun N x => (s N x).b.size))
    {fieldM keyW : Cost X}
    (hFieldM : Rate 0 fieldM) (hKeyW : Rate 0 keyW) :
    Rate 0 (fun N x => stage2S (s N x) (fieldM N x) (keyW N x)) ∧
    Rate 0 (fun N x => stage2U (s N x) (fieldM N x) (keyW N x)) ∧
    Rate 0 (fun N x => stage2W (s N x) (fieldM N x) (keyW N x)) := by
  have hP := planParamCap_rate hB0pos s hsN hsB haR hbR
  have hS : Rate 0 (fun N x => stage2S (s N x) (fieldM N x) (keyW N x)) :=
    ((hP.add hFieldM).add hKeyW).add (Rate.c 50)
  have hMf : Rate 0 (fun N x => stage2S (s N x) (fieldM N x) (keyW N x) + 16 * N.size + 200) :=
    (hS.add ((Rate.c 16).left Rate.bits)).add (Rate.c 200)
  have hSpS := Setting.space_rate accessor ScreenReport.exponent hS
  have hSpanMf := Setting.span_rate hMf
  have hU : Rate 0 (fun N x => stage2U (s N x) (fieldM N x) (keyW N x)) := by
    refine ((hSpS.add hSpanMf).add (Rate.c 100)).mono (Eventually.of_forall fun N x => ?_)
    have heq : stage2U (s N x) (fieldM N x) (keyW N x) =
        Setting.space accessor ScreenReport.exponent N (stage2S (s N x) (fieldM N x) (keyW N x)) +
        span N (stage2S (s N x) (fieldM N x) (keyW N x) + 16 * N.size + 200) + 100 := by
      unfold stage2U; rw [hsN N x]
    exact le_of_eq heq
  have hTag : Rate 0 (fun N x => maxTagFare (s N x)) := by
    have hval : Rate (X := X) 0 (fun N _ => TenScreenNumericCm.valuePrice N) :=
      ((Rate.bits.add (Rate.c 2)).pow _).add (Rate.c 2)
    have htf := tableFee_rate s hsN haR hbR
    have hpow := powCost_two_rate (cap_rate0 (X := X))
    have hall := (((((hval.add ((Rate.c 10).left (((Rate.c 152).left Rate.bits).add (Rate.c 350)))).add
      (Rate.c 100)).add (Rate.c MainMarkedRootTagSelectorCm.routeFare)).add htf).add
      (((Rate.c 2).left hpow).add (Rate.c 100))).add (Rate.c 80)
    refine hall.mono (Eventually.of_forall fun N x => ?_)
    have heq : maxTagFare (s N x) =
        TenScreenNumericCm.valuePrice N + 10 * (152 * N.size + 350) + 100 +
        MainMarkedRootTagSelectorCm.routeFare + MainMarkedLevelTapeCm.tableFee (s N x) +
        (2 * BitYArithmetic.powCost 2 (cap N) + 100) + 80 := by
      unfold maxTagFare; rw [hsN N x]
    exact le_of_eq heq
  have ⟨hBoot, hChild⟩ := Setting.cost_rate hS
  have hRootFee : Rate 0 (fun N x =>
      MainResidentDispatchCm.rootFee N (stage2S (s N x) (fieldM N x) (keyW N x)) (maxTagFare (s N x)) + 70) := by
    refine ((hBoot.add hTag).add (Rate.c 570)).mono (Eventually.of_forall fun N x => ?_)
    unfold MainResidentDispatchCm.rootFee Setting.bootCost
    omega
  have hFloorOv : Rate (X := X) 0 (fun N _ => MainResidentFloorDispatchCm.overhead B0 N) := by
    have hBpos : (0 : ℝ) < (B0 : ℝ) := by push_cast at hB0pos; norm_num at hB0pos; linarith
    have hu : Rate (X := X) 0 (fun N _ => (LatePrivateCutoffs.units B0 N).size) :=
      (RetimedMainFloorSharpRateCm.units_rate hBpos).size
    unfold MainResidentFloorDispatchCm.overhead
    exact ((Rate.c 76).left hu).add (Rate.c 780)
  have hChildFee : Rate 0 (fun N x =>
      MainResidentDispatchCm.childFee N (stage2S (s N x) (fieldM N x) (keyW N x)) +
      MainResidentFloorDispatchCm.overhead B0 N + 50) := by
    refine (((hChild.add (Rate.c 100)).add hFloorOv).add (Rate.c 50)).mono (Eventually.of_forall fun N x => ?_)
    unfold MainResidentDispatchCm.childFee
    omega
  have hDesk : Rate 0 (fun N x => desk N (stage2U (s N x) (fieldM N x) (keyW N x))) := by
    unfold desk trialSpace BitTape.Trial.Auxiliary.space
    exact ((((Rate.bits.add hU).add (Rate.c 2)).pow _).add hU).add (Rate.c 200)
  have hOut : Rate 0 (fun N x =>
      BitTape.Private.Source.output N (desk N (stage2U (s N x) (fieldM N x) (keyW N x))) (fuel N)) :=
    BitTape.Private.Source.private_output hDesk
  have hW : Rate 0 (fun N x => stage2W (s N x) (fieldM N x) (keyW N x)) := by
    refine (((((hSpanMf.add hRootFee).add hChildFee).add (Rate.bits.add (Rate.c 1))).add hOut).add
      (Rate.c 100)).mono (Eventually.of_forall fun N x => ?_)
    have heq : stage2W (s N x) (fieldM N x) (keyW N x) =
        span N (stage2S (s N x) (fieldM N x) (keyW N x) + 16 * N.size + 200) +
        (MainResidentDispatchCm.rootFee N (stage2S (s N x) (fieldM N x) (keyW N x)) (maxTagFare (s N x)) + 70) +
        (MainResidentDispatchCm.childFee N (stage2S (s N x) (fieldM N x) (keyW N x)) +
          MainResidentFloorDispatchCm.overhead B0 N + 50) +
        (N.size + 1) +
        BitTape.Private.Source.output N (desk N (stage2U (s N x) (fieldM N x) (keyW N x))) (fuel N) + 100 := by
      unfold stage2W
      rw [hsN N x, hsB N x]
    exact le_of_eq heq
  exact ⟨hS, hU, hW⟩

private theorem hybrid_line_le {N y alg fare fl next power : ℕ} (b : Limits)
    (room : MainQuotaRecurrenceCm.localFee y alg b ≤ fare)
    (cand : b.cand ≤ 1024 * (N.size + 1))
    (positive : 1 ≤ power)
    (child : next ≤ power * (MainQuotaRecurrenceCm.base N fare + fl)) :
    MainRecursiveFareCm.line N y alg next b ≤
      MainQuotaRecurrenceCm.expansion N * (power * (MainQuotaRecurrenceCm.base N fare + fl)) := by
  let U := power * (MainQuotaRecurrenceCm.base N fare + fl)
  have large : MainQuotaRecurrenceCm.base N fare + fl ≤ U := Nat.le_mul_of_pos_left _ positive
  have count := Nat.mul_le_mul_right (N.size + 1) cand
  have mult : b.cand * (N.size + 1) ≤ 1024 * (N.size + 1) ^ 2 := by
    simpa only [pow_two, Nat.mul_assoc] using count
  have accumulated : b.cand * ((N.size + 1) * (toll N 0 + next)) ≤ (1024 * (N.size + 1) ^ 2) * (2 * U) := by
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul mult
    unfold MainQuotaRecurrenceCm.base at large
    change next ≤ U at child
    omega
  have first : 1 + b.raw * genus y + b.alg * alg ≤ U := by
    unfold MainQuotaRecurrenceCm.localFee at room
    unfold MainQuotaRecurrenceCm.base at large
    omega
  change (1 + b.raw * genus y + b.alg * alg) + b.cand * ((N.size + 1) * (toll N 0 + next)) ≤
    (2048 * (N.size + 1) ^ 2 + 1) * U
  rw [show (1024 * (N.size + 1) ^ 2) * (2 * U) = (2048 * (N.size + 1) ^ 2) * U by ring] at accumulated
  simpa only [Nat.add_mul, Nat.one_mul] using
    (Nat.add_le_add first accumulated).trans_eq (Nat.add_comm _ _)

private theorem hybridLargest_le {N fare fl : ℕ} (c : Plan N)
    (paid : MainQuotaRecurrenceCm.Paid c fare) :
    hybridLargest c fl ≤
      MainQuotaRecurrenceCm.expansion N ^ (N.size.size + 1) *
        (MainQuotaRecurrenceCm.base N fare + fl) := by
  have pos : 0 < MainQuotaRecurrenceCm.expansion N := by
    unfold MainQuotaRecurrenceCm.expansion; positivity
  have hwithin : ∀ h j, h + j ≤ N.size.size + 5 →
      hybridInternal c fl h j ≤
        MainQuotaRecurrenceCm.expansion N ^ h * (MainQuotaRecurrenceCm.base N fare + fl) := by
    intro h
    induction h with
    | zero =>
      intro j _
      simp only [hybridInternal, pow_zero, one_mul, MainQuotaRecurrenceCm.base]
      omega
    | succ h ih =>
      intro j hj
      have recur := ih (j + 1) (by omega)
      have next := paid.inner (j + 1) (by omega)
      have pay := hybrid_line_le (c.cut (j + 1)).limits next.1 next.2 (Nat.pow_pos pos) recur
      rw [hybridInternal, pow_succ', Nat.mul_assoc]
      exact max_le (recur.trans (Nat.le_mul_of_pos_left _ pos)) pay
  apply Finset.sup_le
  intro i _
  have limits := paid.root i
  have routed := RetimedMainWidthCm.route_bound i
  have next := hwithin N.size.size (routes i) (by omega)
  have work := hybrid_line_le (c.root i) limits.1 limits.2 (Nat.pow_pos pos) next
  rw [pow_succ', Nat.mul_assoc]
  exact work

theorem maxFloorFare_rate {X : ℕ → Type} {B0 : ℚ}
    (hB0pos : (0 : ℝ) < ((B0 - 1 / 100000 : ℚ) : ℝ))
    {U W : Cost X} (hU : Rate 0 U) (hW : Rate 0 W) :
    Rate (((B0 - 1 / 100000 : ℚ) : ℝ)) (fun N x => maxFloorFare N B0 (U N x) (W N x)) := by
  let b := ((B0 - 1 / 100000 : ℚ) : ℝ)
  let entry := form accessor
  have floorPos : (0 : ℝ) < B0 := by push_cast at hB0pos; norm_num at hB0pos; linarith
  have hQ : Rate (X := X) b (fun N _ => quota B0 N) := RetimedMainFloorSharpRateCm.units_rate hB0pos
  have hH : Rate (X := X) 0 (fun N _ => fuel N) := BitTape.Private.Source.private_depth
  have hF : Rate 0 (fun N x => fixed (W N x) (fuel N)) := ((hW.add hH).add (Rate.c 2)).pow _
  have hOv : Rate 0 (fun N x => hybridOvCap (U N x)) :=
    (BitTape.Public.fee_rate MainFloorHybridTrialCm.select (((Rate.c 2).left hU).add (Rate.c 20))).add (Rate.c 5)
  have hDesk : Rate 0 (fun N x =>
      Trial.Auxiliary.space (Trial.Auxiliary.exponent entry ScreenReport.exponent) N (U N x)) :=
    ((((Rate.bits.add hU).add (Rate.c 2)).pow _).add hU).add (Rate.c 200)
  have hRoute := BitTape.Public.fee_rate Trial.Auxiliary.route (((Rate.c 2).left hU).add (Rate.c 20))
  have hWork := (((hRoute.add (BitTape.Public.susp_rate Trial.Auxiliary.ask (Trial.Auxiliary.close false) hDesk)).add
    (BitTape.Public.susp_rate Trial.Auxiliary.ask (Trial.Auxiliary.close true) hDesk)).add (Rate.c 5))
  have hUnit : Rate 0 (fun N x => RetimedMainFloorOrdinaryCm.unit entry N (U N x)) :=
    ((Rate.bits.add hU).add (Rate.c 2)).pow _
  have hRaw : Rate 0 (fun N x =>
      hybridOvCap (U N x) + rawFare entry N (U N x) (RetimedMainFloorOverrideCm.rational N)) :=
    hOv.add (hWork.add (hUnit.left (spread_rate0 RetimedMainFloorRateCm.rational_rate)))
  have hAlg : Rate 0 (fun N x => reportFare entry N (U N x) (LatePrivateCutoffs.units B0 N)) :=
    hUnit.left (spread_rate0 (RetimedMainFloorRateCm.algebraic_rate floorPos))
  have h3F := (Rate.c 3 : Rate (X := X) 0 (fun _ _ => 3)).left hF
  have hsum := (hF.widen hQ.sign).add (((hQ.add ((Rate.c 1).widen hQ.sign)).right hF).add
    ((hQ.right hRaw).add ((hQ.right hAlg).add (hQ.right h3F))))
  refine hsum.mono (Eventually.of_forall fun N x => ?_)
  unfold maxFloorFare bill
  dsimp only [entry]
  simp only [Nat.zero_add, Nat.one_mul]
  rw [show fixed (W N x) (fuel N) + 2 * fixed (W N x) (fuel N) =
    3 * fixed (W N x) (fuel N) by omega]
  omega

/-- Exact `Rate (B0 : ℝ)` bound on `stage2Top + fixed stage2W (fuel N)` (matching
`MainMarkedPlanRateCm.aggregate` and `MainRecursiveFareCm.total_rate`). -/
theorem stage2Top_rate {X : ℕ → Type} {B0 : ℚ}
    (hFloor : (9508 / 10000 : ℝ) ≤ B0) (hHi : B0 ≤ 24 / 25)
    (s : ∀ N, X N → MainLevelTapeNumbersCm.Input)
    (hsN : ∀ N x, (s N x).N = N)
    (hsB : ∀ N x, MainLevelTapeNumbersCm.B (s N x) = B0)
    (haR : Rate 0 (fun N x => (s N x).a.size))
    (hbR : Rate 0 (fun N x => (s N x).b.size))
    {fieldM keyW : Cost X}
    (hFieldM : Rate 0 fieldM) (hKeyW : Rate 0 keyW) :
    Rate (B0 : ℝ) (fun N x =>
      stage2Top (s N x) (fieldM N x) (keyW N x) +
      fixed (stage2W (s N x) (fieldM N x) (keyW N x)) (fuel N)) := by
  have hB0pos : (0 : ℝ) < ((B0 - 1 / 100000 : ℚ) : ℝ) := by push_cast; linarith
  have hBnn : (0 : ℚ) ≤ B0 := by exact_mod_cast (show (0 : ℝ) ≤ B0 by linarith)
  obtain ⟨hS, hU, hW⟩ := stage2_SUW_rates hB0pos s hsN hsB haR hbR hFieldM hKeyW
  have hCaps : Rate (X := X) (B0 : ℝ) (fun N _ =>
      MainTenQuotaNumeralsCm.cutoffFee B0 MainRetimedPlanRateCm.ordinaryReport N) :=
    MainTenQuotaNumeralsCm.cutoff_rate (X := X) hB0pos hFloor MainRetimedPlanRateCm.ordinary_subexp
  have hFl : Rate (B0 : ℝ) (fun N x =>
      maxFloorFare N B0 (stage2U (s N x) (fieldM N x) (keyW N x))
        (stage2W (s N x) (fieldM N x) (keyW N x))) :=
    (maxFloorFare_rate hB0pos hU hW).widen (by push_cast; linarith)
  have hToll : Rate (X := X) 0 (fun N _ => toll N 0) := by
    unfold toll BitYSource.Climb.testMax
    simp only [Nat.zero_mul, Nat.zero_add]
    exact ((Rate.c 2).left (((Rate.c 38).left (((Rate.c 3).left Rate.bits).add (Rate.c 1))).add
      (Rate.c 56))).add (Rate.c 100)
  have hBaseFl : Rate (B0 : ℝ) (fun N x =>
      MainQuotaRecurrenceCm.base N
        (MainTenQuotaNumeralsCm.cutoffFee B0 MainRetimedPlanRateCm.ordinaryReport N) +
      maxFloorFare N B0 (stage2U (s N x) (fieldM N x) (keyW N x))
        (stage2W (s N x) (fieldM N x) (keyW N x))) :=
    ((((Rate.c 1).widen hCaps.sign).add hCaps).add (hToll.widen hCaps.sign)).add hFl
  have hLargest : Rate (B0 : ℝ) (fun N x =>
      hybridLargest (plan N B0)
        (maxFloorFare N B0 (stage2U (s N x) (fieldM N x) (keyW N x))
          (stage2W (s N x) (fieldM N x) (keyW N x)))) := by
    refine (MainQuotaRecurrenceCm.expansion_rate.left hBaseFl).mono ?_
    filter_upwards [MainMarkedPlanRateCm.bounds hBnn hHi, stock_geometry] with N costs levels
    intro x
    have fits (i : Fin 10) : MainRoutedSchedule.levelBits N (routes i + 1) ≤
        MainRoutedSchedule.levelBits N 1 :=
      (levels.2.2 (routes i + 1) (by fin_cases i <;> decide)).2 (by omega)
    exact hybridLargest_le (plan N B0)
      (MainTenQuotaNumeralsCm.paid _ MainRetimedPlanRateCm.ordinaryReport fits (fun j _ => costs j))
  have hF : Rate 0 (fun N x => fixed (stage2W (s N x) (fieldM N x) (keyW N x)) (fuel N)) :=
    ((hW.add BitTape.Private.Source.private_depth).add (Rate.c 2)).pow _
  have hOvS : Rate 0 (fun N x => hybridOvCap (span N (stage2S (s N x) (fieldM N x) (keyW N x)))) :=
    (BitTape.Public.fee_rate MainFloorHybridTrialCm.select
      (((Rate.c 2).left (Setting.span_rate hS)).add (Rate.c 20))).add (Rate.c 5)
  have hZ : Rate 0 (fun N x =>
      hybridOvCap (span N (stage2S (s N x) (fieldM N x) (keyW N x))) +
      Setting.routeTime N (stage2S (s N x) (fieldM N x) (keyW N x))) :=
    hOvS.add (Setting.route_rate hS)
  have hV : Rate 0 (fun N x =>
      Setting.space accessor ScreenReport.exponent N (stage2S (s N x) (fieldM N x) (keyW N x))) :=
    Setting.space_rate accessor ScreenReport.exponent hS
  have hDepth : Rate (X := X) 0 (fun N _ => (2 : ℕ) ^ (N.size.size + 1)) := by
    have base : Rate (X := X) 0 (fun N _ => LateInternalOverhead.multiplier N) :=
      Rate.small LateInternalOverhead.multiplierRate
    refine (base.left (Rate.c 2)).mono (Eventually.of_forall fun N _ => ?_)
    unfold LateInternalOverhead.multiplier
    rw [pow_succ]
    have hsq : 1 ≤ (N.size + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left (by omega) _)
  have hMul : Rate 0 (fun N x =>
      mul (fixed (stage2W (s N x) (fieldM N x) (keyW N x)) (fuel N))
        (hybridOvCap (span N (stage2S (s N x) (fieldM N x) (keyW N x))) +
          Setting.routeTime N (stage2S (s N x) (fieldM N x) (keyW N x)))
        (Setting.space accessor ScreenReport.exponent N (stage2S (s N x) (fieldM N x) (keyW N x)))
        (N.size.size + 1)) :=
    (((((Rate.c 2).left hF).add hZ).add hV).add (Rate.c 1)).left hDepth
  refine ((hMul.left hLargest).add (hF.widen hLargest.sign)).mono (Eventually.of_forall fun N x => ?_)
  have heq : stage2Top (s N x) (fieldM N x) (keyW N x) =
      mul (fixed (stage2W (s N x) (fieldM N x) (keyW N x)) (fuel N))
        (hybridOvCap (span N (stage2S (s N x) (fieldM N x) (keyW N x))) +
          Setting.routeTime N (stage2S (s N x) (fieldM N x) (keyW N x)))
        (Setting.space accessor ScreenReport.exponent N (stage2S (s N x) (fieldM N x) (keyW N x)))
        (N.size.size + 1) *
      hybridLargest (plan N B0)
        (maxFloorFare N B0 (stage2U (s N x) (fieldM N x) (keyW N x))
          (stage2W (s N x) (fieldM N x) (keyW N x))) := by
    unfold stage2Top
    rw [hsN N x, hsB N x]
  rw [heq]

/-- Eventually `stage2Top + fixed stage2W (fuel N) ≤ perLaunchBudget N` whenever
`9508 / 10000 ≤ B0 ≤ 24 / 25` (`24 / 25 = 0.96 < 1921 / 2000 = 0.9605`). -/
theorem stage2Top_within_launch {X : ℕ → Type} {B0 : ℚ}
    (hFloor : (9508 / 10000 : ℝ) ≤ B0) (hHi : B0 ≤ 24 / 25)
    (s : ∀ N, X N → MainLevelTapeNumbersCm.Input)
    (hsN : ∀ N x, (s N x).N = N)
    (hsB : ∀ N x, MainLevelTapeNumbersCm.B (s N x) = B0)
    (haR : Rate 0 (fun N x => (s N x).a.size))
    (hbR : Rate 0 (fun N x => (s N x).b.size))
    {fieldM keyW : Cost X}
    (hFieldM : Rate 0 fieldM) (hKeyW : Rate 0 keyW) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      stage2Top (s N x) (fieldM N x) (keyW N x) +
        fixed (stage2W (s N x) (fieldM N x) (keyW N x)) (fuel N) ≤
      BitReachedDescentCharge.perLaunchBudget N := by
  have hlt : (B0 : ℝ) < 1921 / 2000 := by
    have h24 : (B0 : ℝ) ≤ (24 / 25 : ℚ) := Rat.cast_le.mpr hHi
    push_cast at h24; linarith
  let ε := (1921 / 2000 - (B0 : ℝ)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hnom : (B0 : ℝ) + ε ≤ 1921 / 2000 := by dsimp only [ε]; linarith
  filter_upwards [(stage2Top_rate hFloor hHi s hsN hsB haR hbR hFieldM hKeyW).bound ε hε,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N hbd hpos
  intro x
  exact (Nat.cast_le (α := ℝ)).mp ((hbd x).trans
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnom hpos)).trans (Nat.le_ceil _)))

end Stage2ReadyPaid

/-! ### Section 2. Full `MainPaidSignedLedgerCm.work_bound` & Stage-2 Work Rate -/

section Stage2FullWorkRate

private theorem size_le_width_num (n : ℕ) : n.size ≤ width (num n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; decide
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      have hd : n / 2 < n := Nat.div_lt_self hpos (by decide)
      have hsub := ih (n / 2) hd
      have hnum : num n = .pair (.bit (decide (n % 2 = 1))) (num (n / 2)) :=
        BitXCode.num_pos hpos
      have hsz : n.size ≤ (n / 2).size + 1 := by
        rw [Nat.size_le, pow_succ]
        have hlt := Nat.lt_size_self (n / 2)
        omega
      rw [hnum, TreeIO.pair_width]
      have hb : 1 ≤ width (.bit (decide (n % 2 = 1))) := by
        cases decide (n % 2 = 1) <;> decide
      omega

private theorem width_pair_num_one (p : ℕ) :
    width (num (Nat.pair 1 p)) ≤ 8 * p.size + 40 := by
  have hwn := Genus.width_num (Nat.pair 1 p)
  have hle : Nat.pair 1 p ≤ (p + 2) * (p + 2) := by
    unfold Nat.pair
    split <;> nlinarith
  have hsz1 : (Nat.pair 1 p).size ≤ ((p + 2) * (p + 2)).size := Nat.size_le_size hle
  have hsz2 : ((p + 2) * (p + 2)).size ≤ (p + 2).size + (p + 2).size := BitYArithmetic.size_mul _ _
  have hsz3 : (p + 2).size ≤ p.size + 3 := by
    have h := BitYArithmetic.size_add p 2
    have h2 : (2 : ℕ).size = 2 := by decide
    omega
  omega

private theorem width_signed_factors (e : ℕ) (fs : SmallPart.Factors) :
    width (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
      (InitialMainSignedRowCm.factors e fs)) ≤
      width (BitTape.Private.Log.factorsTree fs) * (4 * e.size + 60) + 1 := by
  induction fs with
  | nil =>
    change 1 ≤ 1 * (4 * e.size + 60) + 1; omega
  | cons f fs ih =>
    rcases f with ⟨p, m⟩
    have hp : p.size ≤ width (num p) := size_le_width_num p
    have hm : m.size ≤ width (num m) := size_le_width_num m
    have hwn := Genus.width_num p
    have hpair := width_pair_num_one p
    have hint : width (integer ((e : ℤ) * (-(m : ℤ)))) ≤ 4 * e.size + 4 * m.size + 12 := by
      have h := BitTape.Private.Class.width_int ((e : ℤ) * (-(m : ℤ)))
      have habs : ((e : ℤ) * (-(m : ℤ))).natAbs = e * m := by
        rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]
      have hsz := BitYArithmetic.size_mul e m
      rw [habs] at h
      omega
    have hlbl : width (PhysicalSignedPeelingCm.label PhysicalSignedPeelingCm.atomTree
        (.inl (.prime p))) ≤ 12 * p.size + 50 := by
      unfold PhysicalSignedPeelingCm.label LiteralPublicRational.code RetainedColumnCodes.rational
        BitYReconstruct.keyTree
      simp only [TreeIO.pair_width]
      have hb : width (.bit false) ≤ 3 := by decide
      have ht : width (T.tag 1) ≤ 3 := by decide
      omega
    have hent : width (PhysicalSignedPeelingCm.entryTree PhysicalSignedPeelingCm.atomTree
        (.inl (.prime p), (e : ℤ) * (-(m : ℤ)))) ≤
        (width (num p) + width (num m) + 1) * (4 * e.size + 60) := by
      unfold PhysicalSignedPeelingCm.entryTree
      dsimp only
      rw [TreeIO.pair_width]
      have hwp : 1 ≤ width (num p) := by
        cases p with | zero => decide | succ p' => rw [BitXCode.num_pos (Nat.succ_pos _), TreeIO.pair_width]; omega
      have hwm : 1 ≤ width (num m) := by
        cases m with | zero => decide | succ m' => rw [BitXCode.num_pos (Nat.succ_pos _), TreeIO.pair_width]; omega
      nlinarith
    change width (.pair
      (PhysicalSignedPeelingCm.entryTree PhysicalSignedPeelingCm.atomTree
        (.inl (.prime p), (e : ℤ) * (-(m : ℤ))))
      (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
        (InitialMainSignedRowCm.factors e fs))) ≤
      width (.pair (.pair (num p) (num m)) (BitTape.Private.Log.factorsTree fs)) * (4 * e.size + 60) + 1
    simp only [TreeIO.pair_width]
    rw [Nat.add_mul, Nat.add_mul]
    have hge : 1 ≤ 4 * e.size + 60 := by omega
    omega

private theorem wordTree_append_width {Atom : Type} (enc : Atom → T)
    (xs ys : List (SignedPeelingSubstitutionCm.Entry Atom)) :
    width (PhysicalSignedPeelingCm.wordTree enc (xs ++ ys)) ≤
      width (PhysicalSignedPeelingCm.wordTree enc xs) +
      width (PhysicalSignedPeelingCm.wordTree enc ys) := by
  induction xs with
  | nil =>
    change width (PhysicalSignedPeelingCm.wordTree enc ys) ≤
      1 + width (PhysicalSignedPeelingCm.wordTree enc ys)
    omega
  | cons x xs ih =>
    change width (.pair (PhysicalSignedPeelingCm.entryTree enc x)
      (PhysicalSignedPeelingCm.wordTree enc (xs ++ ys))) ≤
      width (.pair (PhysicalSignedPeelingCm.entryTree enc x)
        (PhysicalSignedPeelingCm.wordTree enc xs)) +
      width (PhysicalSignedPeelingCm.wordTree enc ys)
    simp only [TreeIO.pair_width]
    omega

private theorem width_signed_words (i e : ℕ) (w : MainInternalRequestLoop.Word) :
    width (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
      (InitialMainSignedRowCm.words 0 i e w)) ≤
      width (BitTape.Private.Log.wordTree w) * (16 * e.size + 4 * i.size + 260) + 1 := by
  induction w with
  | nil =>
    change 1 ≤ 1 * (16 * e.size + 4 * i.size + 260) + 1; omega
  | cons a w ih =>
    have h1 := wordTree_append_width PhysicalSignedPeelingCm.atomTree
      (InitialMainSignedRowCm.terms 0 i e a) (InitialMainSignedRowCm.words 0 i e w)
    have hfac := width_signed_factors e a.rational
    have hrat_le : width (BitTape.Private.Log.factorsTree a.rational) ≤
        width (BitTape.Private.Log.atomTree a) := by
      unfold BitTape.Private.Log.atomTree
      simp only [TreeIO.pair_width]; omega
    have hent_e : width (integer (e : ℤ)) ≤ 4 * e.size + 10 := by
      have h := BitTape.Private.Class.width_int (e : ℤ)
      rw [Int.natAbs_natCast] at h; omega
    have hsign : width (PhysicalSignedPeelingCm.label PhysicalSignedPeelingCm.atomTree (.inl .sign)) ≤ 40 := by
      decide
    have hden : width (PhysicalSignedPeelingCm.label PhysicalSignedPeelingCm.atomTree (.inl (.denominator 0))) ≤ 50 := by
      decide
    have hiw := Genus.width_num i
    have h0w : width (num 0) = 1 := rfl
    have hatom : width (PhysicalSignedPeelingCm.label PhysicalSignedPeelingCm.atomTree
        (.inr ⟨0, i, a⟩)) ≤ 4 * i.size + width (BitTape.Private.Log.atomTree a) + 15 := by
      unfold PhysicalSignedPeelingCm.label PhysicalSignedPeelingCm.atomTree
      simp only [TreeIO.pair_width, h0w]
      have hb : width (.bit true) ≤ 3 := by decide
      omega
    have hterm : width (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
        (InitialMainSignedRowCm.terms 0 i e a)) ≤
        (width (BitTape.Private.Log.atomTree a) + 1) * (16 * e.size + 4 * i.size + 260) := by
      unfold InitialMainSignedRowCm.terms
      change width (.pair _ (.pair _ (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
        (InitialMainSignedRowCm.factors e a.rational ++ [(.inr ⟨0, i, a⟩, (e : ℤ))])))) ≤ _
      have happ := wordTree_append_width PhysicalSignedPeelingCm.atomTree
        (InitialMainSignedRowCm.factors e a.rational) [(.inr ⟨0, i, a⟩, (e : ℤ))]
      simp only [TreeIO.pair_width]
      change width (PhysicalSignedPeelingCm.entryTree PhysicalSignedPeelingCm.atomTree (.inl .sign, (e : ℤ))) +
        (width (PhysicalSignedPeelingCm.entryTree PhysicalSignedPeelingCm.atomTree (.inl (.denominator 0), (e : ℤ))) +
          width (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
            (InitialMainSignedRowCm.factors e a.rational ++ [(.inr ⟨0, i, a⟩, (e : ℤ))])) + 1) + 1 ≤ _
      have hs1 : width (PhysicalSignedPeelingCm.entryTree PhysicalSignedPeelingCm.atomTree (.inl .sign, (e : ℤ))) ≤
          4 * e.size + 52 := by
        unfold PhysicalSignedPeelingCm.entryTree; dsimp only; rw [TreeIO.pair_width]; omega
      have hs2 : width (PhysicalSignedPeelingCm.entryTree PhysicalSignedPeelingCm.atomTree (.inl (.denominator 0), (e : ℤ))) ≤
          4 * e.size + 62 := by
        unfold PhysicalSignedPeelingCm.entryTree; dsimp only; rw [TreeIO.pair_width]; omega
      have hs3 : width (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
          [(.inr ⟨0, i, a⟩, (e : ℤ))]) ≤ 4 * i.size + width (BitTape.Private.Log.atomTree a) + 4 * e.size + 30 := by
        change width (.pair (.pair _ _) .nil) ≤ _
        simp only [TreeIO.pair_width, TreeIO.nil_width]; omega
      have hA : 1 ≤ width (BitTape.Private.Log.atomTree a) := by
        unfold BitTape.Private.Log.atomTree; rw [TreeIO.pair_width]; omega
      nlinarith
    have hcons : width (BitTape.Private.Log.wordTree (a :: w)) =
        width (BitTape.Private.Log.atomTree a) + width (BitTape.Private.Log.wordTree w) + 1 :=
      TreeIO.pair_width _ _
    change width (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
      (InitialMainSignedRowCm.terms 0 i e a ++ InitialMainSignedRowCm.words 0 i e w)) ≤ _
    rw [hcons, show width (BitTape.Private.Log.atomTree a) + width (BitTape.Private.Log.wordTree w) + 1 =
      (width (BitTape.Private.Log.atomTree a) + 1) + width (BitTape.Private.Log.wordTree w) by omega,
      Nat.add_mul]
    omega

private theorem width_signed_entries (i R : ℕ) (rs : PrivateWordProduct.Records)
    (hR : width (BitTape.Private.Log.recordsTree rs) ≤ R) :
    width (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
      (InitialMainSignedRowCm.entries 0 i rs)) ≤
      width (BitTape.Private.Log.recordsTree rs) * (16 * R + 4 * i.size + 260) + 1 := by
  induction rs with
  | nil =>
    change 1 ≤ 1 * (16 * R + 4 * i.size + 260) + 1; omega
  | cons r rs ih =>
    have hcons : width (BitTape.Private.Log.recordsTree (r :: rs)) =
        width (BitTape.Private.Log.recordTree r) + width (BitTape.Private.Log.recordsTree rs) + 1 :=
      TreeIO.pair_width _ _
    have htail : width (BitTape.Private.Log.recordsTree rs) ≤ R := by omega
    have hih := ih htail
    have hrec : width (BitTape.Private.Log.recordTree r) =
        width (num r.1.1) + width (num r.1.2) + 1 + width (BitTape.Private.Log.wordTree r.2) + 1 := by
      change width (.pair (.pair (num r.1.1) (num r.1.2)) (BitTape.Private.Log.wordTree r.2)) = _
      simp only [TreeIO.pair_width]
    have he : r.1.2.size ≤ R := (size_le_width_num r.1.2).trans (by omega)
    have hwords := width_signed_words i r.1.2 r.2
    have hmul : width (BitTape.Private.Log.wordTree r.2) * (16 * r.1.2.size + 4 * i.size + 260) ≤
        width (BitTape.Private.Log.wordTree r.2) * (16 * R + 4 * i.size + 260) :=
      Nat.mul_le_mul_left _ (by omega)
    have h1 := wordTree_append_width PhysicalSignedPeelingCm.atomTree
      (InitialMainSignedRowCm.words 0 i r.1.2 r.2) (InitialMainSignedRowCm.entries 0 i rs)
    change width (PhysicalSignedPeelingCm.wordTree PhysicalSignedPeelingCm.atomTree
      (InitialMainSignedRowCm.words 0 i r.1.2 r.2 ++ InitialMainSignedRowCm.entries 0 i rs)) ≤ _
    rw [hcons, show width (BitTape.Private.Log.recordTree r) + width (BitTape.Private.Log.recordsTree rs) + 1 =
      (width (BitTape.Private.Log.recordTree r) + 1) + width (BitTape.Private.Log.recordsTree rs) by omega,
      Nat.add_mul]
    have hwr : width (BitTape.Private.Log.wordTree r.2) + 1 ≤ width (BitTape.Private.Log.recordTree r) + 1 := by
      omega
    have hstep : width (BitTape.Private.Log.wordTree r.2) * (16 * R + 4 * i.size + 260) + 1 ≤
        (width (BitTape.Private.Log.recordTree r) + 1) * (16 * R + 4 * i.size + 260) := by
      nlinarith
    omega

/-- Uniform quadratic bound on `width (InitialMainSignedRowCm.signed 0 i o)` in terms of
`R ≥ width (FactorScan.tree o)` and `i.size`. -/
@[expose] def signedWidthCap (R idxBits : ℕ) : ℕ :=
  R * (16 * R + 4 * idxBits + 260) + 8 * idxBits + 20

theorem signed_width_le {N : ℕ} (i R idxBits : ℕ) (o : MainInternalChildLoop.Outcome N PrivateWordProduct.Records)
    (hR : width (BitTape.Private.FactorScan.tree o) ≤ R) (hi : i.size ≤ idxBits) :
    width (InitialMainSignedRowCm.signed 0 i o) ≤ signedWidthCap R idxBits := by
  cases o with
  | failed => change 1 ≤ signedWidthCap R idxBits; unfold signedWidthCap; omega
  | factor d prop => change 1 ≤ signedWidthCap R idxBits; unfold signedWidthCap; omega
  | row rs =>
    have hrec : width (BitTape.Private.Log.recordsTree rs) ≤ R :=
      (BitTape.Private.Source.width_right (BitTape.Private.FactorScan.tree (.row rs : MainInternalChildLoop.Outcome N PrivateWordProduct.Records))).trans hR
    have hent := width_signed_entries i R rs hrec
    have hiw := Genus.width_num i
    have hmul : width (BitTape.Private.Log.recordsTree rs) * (16 * R + 4 * i.size + 260) ≤
        R * (16 * R + 4 * idxBits + 260) :=
      Nat.mul_le_mul hrec (by omega)
    unfold InitialMainSignedRowCm.signed PhysicalSignedPeelingCm.Row.tree
      PhysicalSignedPeelingCm.Row.identity InitialMainSignedRowCm.signedRow signedWidthCap
    simp only [TreeIO.pair_width, TreeIO.nil_width]
    omega

private theorem arith_mono {a b : ℕ} (h : a ≤ b) :
    BitYReconstructEncounter.arith a ≤ BitYReconstructEncounter.arith b := by
  unfold BitYReconstructEncounter.arith
  have h1 := Nat.mul_le_mul (show a + 2 ≤ b + 2 by omega) (show 64 * (a + 2) + 60 ≤ 64 * (b + 2) + 60 by omega)
  omega

private theorem primeFee_le (e R : ℕ) (fs : SmallPart.Factors)
    (he : e.size ≤ R) (hfs : width (BitTape.Private.Log.factorsTree fs) ≤ R) :
    InitialMainSignedRowCm.primeFee e fs ≤
      width (BitTape.Private.Log.factorsTree fs) * (2 * BitYReconstructEncounter.arith R + 100) := by
  induction fs with
  | nil =>
    change 8 ≤ 1 * (2 * BitYReconstructEncounter.arith R + 100); omega
  | cons f fs ih =>
    have hcons : width (BitTape.Private.Log.factorsTree (f :: fs)) =
        width (num f.1) + width (num f.2) + 1 + width (BitTape.Private.Log.factorsTree fs) + 1 := by
      change width (.pair (.pair (num f.1) (num f.2)) (BitTape.Private.Log.factorsTree fs)) = _
      simp only [TreeIO.pair_width]
    have hih := ih (by omega)
    have hf1 : f.1.size ≤ R := (size_le_width_num f.1).trans (by omega)
    have hf2 : f.2.size ≤ R := (size_le_width_num f.2).trans (by omega)
    have ha1 := arith_mono hf1
    have ha2 := arith_mono (max_le he hf2)
    simp only [InitialMainSignedRowCm.primeFee]
    rw [hcons, show width (num f.1) + width (num f.2) + 1 + width (BitTape.Private.Log.factorsTree fs) + 1 =
      (width (num f.1) + width (num f.2) + 2) + width (BitTape.Private.Log.factorsTree fs) by omega,
      Nat.add_mul]
    have hpos : 1 ≤ width (num f.1) + width (num f.2) + 2 := by omega
    nlinarith

private theorem wordFee_le (e R : ℕ) (w : MainInternalRequestLoop.Word)
    (he : e.size ≤ R) (hw : width (BitTape.Private.Log.wordTree w) ≤ R) :
    InitialMainSignedRowCm.wordFee 0 e w ≤
      width (BitTape.Private.Log.wordTree w) * (2 * BitYReconstructEncounter.arith R + 2500) := by
  induction w with
  | nil =>
    change 8 ≤ 1 * (2 * BitYReconstructEncounter.arith R + 2500); omega
  | cons a w ih =>
    have hcons : width (BitTape.Private.Log.wordTree (a :: w)) =
        width (BitTape.Private.Log.atomTree a) + width (BitTape.Private.Log.wordTree w) + 1 :=
      TreeIO.pair_width _ _
    have hih := ih (by omega)
    have hrat_le : width (BitTape.Private.Log.factorsTree a.rational) ≤
        width (BitTape.Private.Log.atomTree a) := by
      unfold BitTape.Private.Log.atomTree; simp only [TreeIO.pair_width]; omega
    have hpf := primeFee_le e R a.rational he (hrat_le.trans (by omega))
    have ha0 : BitYReconstructEncounter.arith (0 : ℕ).size = 1376 := by decide
    simp only [InitialMainSignedRowCm.wordFee, ha0]
    rw [hcons, show width (BitTape.Private.Log.atomTree a) + width (BitTape.Private.Log.wordTree w) + 1 =
      (width (BitTape.Private.Log.atomTree a) + 1) + width (BitTape.Private.Log.wordTree w) by omega,
      Nat.add_mul]
    have hpf' : InitialMainSignedRowCm.primeFee e a.rational ≤
        width (BitTape.Private.Log.atomTree a) * (2 * BitYReconstructEncounter.arith R + 100) :=
      hpf.trans (Nat.mul_le_mul_right _ hrat_le)
    nlinarith

theorem entriesFee_le (R : ℕ) (rs : PrivateWordProduct.Records)
    (hR : width (BitTape.Private.Log.recordsTree rs) ≤ R) :
    InitialMainSignedRowCm.entriesFee 0 rs ≤ R * (2 * BitYReconstructEncounter.arith R + 2600) + 10 := by
  have hgo : ∀ xs, width (BitTape.Private.Log.recordsTree xs) ≤ R →
      InitialMainSignedRowCm.entriesFee 0 xs ≤
        width (BitTape.Private.Log.recordsTree xs) * (2 * BitYReconstructEncounter.arith R + 2600) := by
    intro xs
    induction xs with
    | nil => intro _; change 8 ≤ 1 * (2 * BitYReconstructEncounter.arith R + 2600); omega
    | cons r xs ih =>
      intro hxs
      have hcons : width (BitTape.Private.Log.recordsTree (r :: xs)) =
          width (BitTape.Private.Log.recordTree r) + width (BitTape.Private.Log.recordsTree xs) + 1 :=
        TreeIO.pair_width _ _
      have hih := ih (by omega)
      have hrec : width (BitTape.Private.Log.recordTree r) =
          width (num r.1.1) + width (num r.1.2) + 1 + width (BitTape.Private.Log.wordTree r.2) + 1 := by
        change width (.pair (.pair (num r.1.1) (num r.1.2)) (BitTape.Private.Log.wordTree r.2)) = _
        simp only [TreeIO.pair_width]
      have he : r.1.2.size ≤ R := (size_le_width_num r.1.2).trans (by omega)
      have hwf := wordFee_le r.1.2 R r.2 he (by omega)
      simp only [InitialMainSignedRowCm.entriesFee]
      rw [hcons, show width (BitTape.Private.Log.recordTree r) + width (BitTape.Private.Log.recordsTree xs) + 1 =
        (width (BitTape.Private.Log.recordTree r) + 1) + width (BitTape.Private.Log.recordsTree xs) by omega,
        Nat.add_mul]
      have hwr : width (BitTape.Private.Log.wordTree r.2) ≤ width (BitTape.Private.Log.recordTree r) := by omega
      have hwf' := hwf.trans (Nat.mul_le_mul_right _ hwr)
      nlinarith
  exact (hgo rs hR).trans (by
    have hmul := Nat.mul_le_mul_right (2 * BitYReconstructEncounter.arith R + 2600) hR
    omega)

theorem rowTree_le_archive {N : ℕ} (row : Row N) :
    width (BitYPrivate.rowTree row.original) ≤ width row.archive := by
  unfold CappedPrivateDescendantSlotCm.Row.archive PrivateCompletionMaskCm.record
    CorrectedPrivateSurveyCm.input TenScreenPrivateParityCm.result FullPrivateParityCm.augmented
    CappedPrivateDescendantSlotCm.Row.retained
  simp only [TreeIO.pair_width]; omega

private theorem factorsTree_le_archive {N : ℕ} (row : Row N) :
    width (BitTape.Private.Log.factorsTree row.factors) ≤ width row.archive := by
  have heq : ∀ fs : SmallPart.Factors, BitYPrivate.factorsTree fs = BitTape.Private.Log.factorsTree fs := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      change T.pair (T.pair (num f.1) (num f.2)) (BitYPrivate.factorsTree fs) =
        T.pair (T.pair (num f.1) (num f.2)) (BitTape.Private.Log.factorsTree fs)
      rw [ih]
  rw [← heq]
  unfold CappedPrivateDescendantSlotCm.Row.archive PrivateCompletionMaskCm.record
    CorrectedPrivateSurveyCm.input TenScreenPrivateParityCm.result FullPrivateParityCm.augmented
    CappedPrivateDescendantSlotCm.Row.retained
  simp only [TreeIO.pair_width]; omega

/-- Uniform `Rate 0` local-work envelope bounding `MainPaidSignedLedgerCm.lapPrice 0 ... 0 row o + 2`
for every reached row with `index ≤ maxIdx`, `width row.archive ≤ archW`, and
`width (FactorScan.tree o) ≤ FactorScan.bound N W`. -/
def lapOverheadCap (field : T) (N W ctxW archW lo hi maxIdx Q r C : ℕ) : ℕ :=
  let R := BitTape.Private.FactorScan.bound N W
  let idxB := maxIdx.size
  let ctxB := 4 * N.size + 4 * idxB + ctxW + 4 * (lo.size + hi.size) + 40
  let inB := 4 * N.size + 4 * idxB + ctxW + archW + 4 * (lo.size + hi.size) + 60
  let tagW := 2 * R + 4 * idxB + 20
  let signedW := signedWidthCap R idxB
  let outW := archW + tagW + signedW + 10
  let verifyB := C + BitTape.Private.FactorScan.testPrice N Q r N R + 160
  let commitB := R * CofinalMainSurveyWidthCm.traffic lo hi + 80 +
    (R * (2 * BitYReconstructEncounter.arith R + 2600) + 120) + 75
  let mSlot := inB + ctxW + archW + R + 4 * idxB + verifyB + 50
  let mRow := inB + outW + R + 4 * idxB + commitB + 50
  (2 * archW + 2 * ctxB + 4) + 1 +
  TreeIO.fee (LapPriv.ledgerPrepare 0) (ctxB + archW + 1 + inB + 45) + 1 +
  Suspend.price RowPriv.rowPrepare RowPriv.rowCommit mRow +
  Suspend.price SlotPriv.slotPrepare (SlotPriv.slotCommit field) mSlot +
  (N.size + W + ctxW + 2) ^ BitTape.Private.FactorScan.exponent + 1 +
  (outW + 1) + 1 +
  (2 + TreeIO.fee tick (2 * ctxB + 15 * idxB + 50)) + 2

private theorem testPrice_mono_a {N Q r a₁ a₂ W : ℕ} (h : a₁ ≤ a₂) :
    BitTape.Private.FactorScan.testPrice N Q r a₁ W ≤
      BitTape.Private.FactorScan.testPrice N Q r a₂ W := by
  unfold BitTape.Private.FactorScan.testPrice
  have hs := Nat.size_le_size h
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) 50

theorem lap_localFits_of_served {N W Q r C lo hi maxIdx archW : ℕ}
    {P : Draw.Block Pair.Port} {field ctx : T} {src : BitDirectPrivateSlots.Trial N}
    (serve : Served P ctx N W src)
    (row : Row N) (i : ℕ) (hfits : row.original.endpoint.a ≤ N)
    (hiLe : i ≤ maxIdx) (harch : width row.archive ≤ archW)
    {answer : MainInternalChildLoop.Outcome N PrivateWordProduct.Records}
    {coins tail : List Bool}
    (hit : BitDirectPrivateSlots.primes src row.factors coins = some (answer, tail)) :
    MainPaidSignedLedgerCm.lapPrice 0 field ctx lo hi i Q r C W 0 row answer + 2 ≤
      lapOverheadCap field N W (width ctx) archW lo hi maxIdx Q r C := by
  let R := BitTape.Private.FactorScan.bound N W
  let idxB := maxIdx.size
  let ctxB := 4 * N.size + 4 * idxB + width ctx + 4 * (lo.size + hi.size) + 40
  let inB := 4 * N.size + 4 * idxB + width ctx + archW + 4 * (lo.size + hi.size) + 60
  let tagW := 2 * R + 4 * idxB + 20
  let signedW := signedWidthCap R idxB
  let outW := archW + tagW + signedW + 10
  let verifyB := C + BitTape.Private.FactorScan.testPrice N Q r N R + 160
  let commitB := R * CofinalMainSurveyWidthCm.traffic lo hi + 80 +
    (R * (2 * BitYReconstructEncounter.arith R + 2600) + 120) + 75
  let mSlot := inB + width ctx + archW + R + 4 * idxB + verifyB + 50
  let mRow := inB + outW + R + 4 * idxB + commitB + 50
  have norm : SmallPart.value row.factors ≤ N := row.norm.symm ▸ hfits
  obtain ⟨_, _, hScanW, _⟩ := BitTape.Private.FactorScan.exec serve row.legal norm hit
  let reply := result Q r row answer
  have hRepW : width (BitTape.Private.FactorScan.tree reply) ≤ R :=
    CofinalReachedMainSurveyWidthCm.returned serve row hfits hit
  have hisz : i.size ≤ idxB := Nat.size_le_size hiLe
  have hi1sz : (i + 1).size ≤ idxB + 2 := by
    have h1 := BitYArithmetic.size_add i 1
    have h2 : (1 : ℕ).size = 1 := by decide
    omega
  have hNw := Genus.width_num N
  have hiw := Genus.width_num i
  have hi1w := Genus.width_num (i + 1)
  have hbw := CofinalMainSurveyWidthCm.context_width lo hi
  have hctxW : width (CappedPrivateDescendantWalkCm.context N lo hi ctx i) ≤ ctxB := by
    unfold CappedPrivateDescendantWalkCm.context
    simp only [TreeIO.pair_width]; omega
  have hctx1W : width (CappedPrivateDescendantWalkCm.context N lo hi ctx (i + 1)) ≤ ctxB + 8 := by
    unfold CappedPrivateDescendantWalkCm.context
    simp only [TreeIO.pair_width]; omega
  have hslotInW : width (CappedPrivateDescendantSlotCm.input ctx i row) ≤ inB := by
    unfold CappedPrivateDescendantSlotCm.input
    simp only [TreeIO.pair_width]; omega
  have hrowInW : width (InitialMainSignedReachedCm.input 0 lo hi ctx i row) ≤ inB := by
    unfold InitialMainSignedReachedCm.input CappedPrivateDescendantSlotCm.input
    have h0w : width (num 0) = 1 := rfl
    simp only [TreeIO.pair_width, h0w]; omega
  have hfacInW : width (BitTape.Private.FactorScan.input ctx row.factors) ≤ width ctx + archW + 1 := by
    unfold BitTape.Private.FactorScan.input
    rw [TreeIO.pair_width]
    have hf := factorsTree_le_archive row
    omega
  have hslotOutW : width (CappedPrivateDescendantSlotCm.output i reply) ≤ 4 * idxB + R + 5 := by
    unfold CappedPrivateDescendantSlotCm.output
    rw [TreeIO.pair_width]; omega
  have htagW : width (PrivateDescendantTagsCm.output lo hi i reply) ≤ tagW := by
    have hfw := CofinalMainSurveyWidthCm.frame_width (i, reply) lo hi
    dsimp only at hfw
    change width (PrivateDescendantTagsCm.output lo hi i reply) ≤
      2 * width (BitTape.Private.FactorScan.tree reply) + 4 * i.size + 3 at hfw
    omega
  have hsgnW : width (InitialMainSignedRowCm.signed 0 i reply) ≤ signedW :=
    signed_width_le i R idxB reply hRepW hisz
  have hrowOutW : width (InitialMainSignedRowCm.output 0 lo hi i row reply) ≤ outW := by
    unfold InitialMainSignedRowCm.output
    have hrt := (rowTree_le_archive row).trans harch
    simp only [TreeIO.pair_width]; omega
  have hverW : CappedPrivateDescendantSlotCm.verifyPrice N Q r row.original.endpoint.a C R ≤ verifyB := by
    unfold CappedPrivateDescendantSlotCm.verifyPrice
    have htp := testPrice_mono_a (N := N) (Q := Q) (r := r) (W := R) hfits
    omega
  have hcomW : InitialMainSignedReachedCm.commitFee 0 lo hi reply ≤ commitB := by
    unfold InitialMainSignedReachedCm.commitFee
    have htagFee : PrivateDescendantTagsCm.cost lo hi reply ≤
        R * CofinalMainSurveyWidthCm.traffic lo hi + 80 := by
      have h1 := CofinalMainSurveyWidthCm.main_fee (i, reply) lo hi
      unfold HistoryDemandSurveyCm.mainFee at h1
      dsimp only at h1
      have hmul := Nat.mul_le_mul_right (CofinalMainSurveyWidthCm.traffic lo hi) hRepW
      omega
    have hsteps : InitialMainSignedRowCm.steps 0 reply ≤
        R * (2 * BitYReconstructEncounter.arith R + 2600) + 120 := by
      cases hrep : reply with
      | failed => simp [InitialMainSignedRowCm.steps]
      | factor d prop => simp [InitialMainSignedRowCm.steps]
      | row rs =>
        rw [hrep] at hRepW
        have hrec := (BitTape.Private.Source.width_right
          (BitTape.Private.FactorScan.tree (.row rs : MainInternalChildLoop.Outcome N PrivateWordProduct.Records))).trans hRepW
        have hef := entriesFee_le R rs hrec
        simp only [InitialMainSignedRowCm.steps]; omega
    omega
  have hprepBill : TreeIO.bill (LapPriv.ledgerPrepare 0)
      (.pair (CappedPrivateDescendantWalkCm.context N lo hi ctx i) row.archive)
      (InitialMainSignedReachedCm.input 0 lo hi ctx i row) true 45 ≤
      TreeIO.fee (LapPriv.ledgerPrepare 0) (ctxB + archW + 1 + inB + 45) :=
    treeIO_bill_le_fee _ _ _ true 45 _ (by rw [TreeIO.pair_width]; omega)
  have hslotFee : MainPaidSignedRowCm.Slot.price ctx field Q r C W 0 i row answer ≤
      Suspend.price SlotPriv.slotPrepare (SlotPriv.slotCommit field) mSlot +
      (N.size + W + width ctx + 2) ^ BitTape.Private.FactorScan.exponent := by
    have hfit := Suspend.fits SlotPriv.slotPrepare (SlotPriv.slotCommit field)
      true false (MainPaidFactorScanCm.price N W (width ctx) 0 row.factors.length)
      (m := mSlot) (x := CappedPrivateDescendantSlotCm.input ctx i row)
      (y := BitTape.Private.FactorScan.input ctx row.factors)
      (z := BitTape.Private.FactorScan.tree answer)
      (t := CappedPrivateDescendantSlotCm.output i reply)
      (u := 35) (v := CappedPrivateDescendantSlotCm.verifyPrice N Q r row.original.endpoint.a C R)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold MainPaidSignedRowCm.Slot.price MainPaidFactorScanCm.price at *
    dsimp only [reply, R, SlotPriv.slotPrepare, SlotPriv.slotCommit] at hfit ⊢
    simp only [Nat.mul_zero, Nat.add_zero] at hfit ⊢
    omega
  have hrowFee : MainPaidSignedRowCm.price ctx field 0 lo hi Q r C W 0 i row answer ≤
      Suspend.price RowPriv.rowPrepare RowPriv.rowCommit mRow +
      Suspend.price SlotPriv.slotPrepare (SlotPriv.slotCommit field) mSlot +
      (N.size + W + width ctx + 2) ^ BitTape.Private.FactorScan.exponent := by
    have hfit := Suspend.fits RowPriv.rowPrepare RowPriv.rowCommit
      true false (MainPaidSignedRowCm.Slot.price ctx field Q r C W 0 i row answer)
      (m := mRow) (x := InitialMainSignedReachedCm.input 0 lo hi ctx i row)
      (y := CappedPrivateDescendantSlotCm.input ctx i row)
      (z := CappedPrivateDescendantSlotCm.output i reply)
      (t := InitialMainSignedRowCm.output 0 lo hi i row reply)
      (u := 12) (v := InitialMainSignedReachedCm.commitFee 0 lo hi reply)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold MainPaidSignedRowCm.price at *
    dsimp only [reply, RowPriv.rowPrepare, RowPriv.rowCommit] at hfit ⊢
    omega
  have htickFee : tickPrice lo hi N i ctx ≤
      2 + TreeIO.fee tick (2 * ctxB + 15 * idxB + 50) := by
    unfold tickPrice
    have hb := treeIO_bill_le_fee tick
      (CappedPrivateDescendantWalkCm.context N lo hi ctx i)
      (CappedPrivateDescendantWalkCm.context N lo hi ctx (i + 1)) false (15 * i.size + 40)
      (2 * ctxB + 15 * idxB + 50) (by omega)
    omega
  unfold MainPaidSignedLedgerCm.lapPrice lapOverheadCap
  dsimp only [R, idxB, ctxB, inB, tagW, signedW, outW, verifyB, commitB, mSlot, mRow, reply,
    LapPriv.ledgerPrepare, SlotPriv.slotPrepare, SlotPriv.slotCommit,
    RowPriv.rowPrepare, RowPriv.rowCommit] at *
  omega

theorem lapOverheadCap_rate {X : ℕ → Type} (field : T)
    {W ctxW archW lo hi maxIdx Q r C : Cost X} {loR hiR idxR qR rR : ℝ}
    (hW : Rate 0 W) (hCtx : Rate 0 ctxW) (hArch : Rate 0 archW)
    (hLo : Rate loR lo) (hHi : Rate hiR hi) (hIdx : Rate idxR maxIdx)
    (hQ : Rate qR Q) (hr : Rate rR r) (hC : Rate 0 C) :
    Rate 0 (fun N x => lapOverheadCap field N (W N x) (ctxW N x) (archW N x)
      (lo N x) (hi N x) (maxIdx N x) (Q N x) (r N x) (C N x)) := by
  have hR : Rate 0 (fun N x => BitTape.Private.FactorScan.bound N (W N x)) :=
    BitTape.Private.FactorScan.bound_rate hW
  have hIdxB : Rate 0 (fun N x => (maxIdx N x).size) := hIdx.size
  have hLim : Rate 0 (fun N x => (lo N x).size + (hi N x).size) := hLo.size.add hHi.size
  have hCtxB : Rate 0 (fun N x =>
      4 * N.size + 4 * (maxIdx N x).size + ctxW N x + 4 * ((lo N x).size + (hi N x).size) + 40) :=
    (((((Rate.c 4).left Rate.bits).add ((Rate.c 4).left hIdxB)).add hCtx).add
      ((Rate.c 4).left hLim)).add (Rate.c 40)
  have hInB : Rate 0 (fun N x =>
      4 * N.size + 4 * (maxIdx N x).size + ctxW N x + archW N x + 4 * ((lo N x).size + (hi N x).size) + 60) :=
    ((((((Rate.c 4).left Rate.bits).add ((Rate.c 4).left hIdxB)).add hCtx).add hArch).add
      ((Rate.c 4).left hLim)).add (Rate.c 60)
  have hTagW : Rate 0 (fun N x =>
      2 * BitTape.Private.FactorScan.bound N (W N x) + 4 * (maxIdx N x).size + 20) :=
    (((Rate.c 2).left hR).add ((Rate.c 4).left hIdxB)).add (Rate.c 20)
  have hSgnW : Rate 0 (fun N x =>
      signedWidthCap (BitTape.Private.FactorScan.bound N (W N x)) (maxIdx N x).size) := by
    unfold signedWidthCap
    exact ((hR.left ((((Rate.c 16).left hR).add ((Rate.c 4).left hIdxB)).add (Rate.c 260))).add
      ((Rate.c 8).left hIdxB)).add (Rate.c 20)
  have hOutW : Rate 0 (fun N x =>
      archW N x + (2 * BitTape.Private.FactorScan.bound N (W N x) + 4 * (maxIdx N x).size + 20) +
      signedWidthCap (BitTape.Private.FactorScan.bound N (W N x)) (maxIdx N x).size + 10) :=
    ((hArch.add hTagW).add hSgnW).add (Rate.c 10)
  have hTest : Rate 0 (fun N x =>
      BitTape.Private.FactorScan.testPrice N (Q N x) (r N x) N (BitTape.Private.FactorScan.bound N (W N x))) := by
    unfold BitTape.Private.FactorScan.testPrice
    exact ((((((Rate.bits.add hQ.size).add hr.size).add Rate.bits).add hR).add (Rate.c 2)).pow _).add
      (Rate.c 50)
  have hVerB : Rate 0 (fun N x =>
      C N x + BitTape.Private.FactorScan.testPrice N (Q N x) (r N x) N
        (BitTape.Private.FactorScan.bound N (W N x)) + 160) :=
    (hC.add hTest).add (Rate.c 160)
  have hTraf : Rate 0 (fun N x => CofinalMainSurveyWidthCm.traffic (lo N x) (hi N x)) := by
    unfold CofinalMainSurveyWidthCm.traffic
    have hrf : Rate 0 (fun N x => rowFee (lo N x) (hi N x)) := by
      unfold rowFee
      exact (((Rate.c 38).left hLim).add (Rate.c 170))
    exact hrf.add (Rate.c 165)
  have hArith : Rate 0 (fun N x =>
      BitYReconstructEncounter.arith (BitTape.Private.FactorScan.bound N (W N x))) := by
    unfold BitYReconstructEncounter.arith
    exact ((((hR.add (Rate.c 2)).left (((Rate.c 64).left (hR.add (Rate.c 2))).add (Rate.c 60))).add
      ((Rate.c 500).left hR)).add (Rate.c 1000))
  have hComB : Rate 0 (fun N x =>
      BitTape.Private.FactorScan.bound N (W N x) * CofinalMainSurveyWidthCm.traffic (lo N x) (hi N x) + 80 +
      (BitTape.Private.FactorScan.bound N (W N x) *
        (2 * BitYReconstructEncounter.arith (BitTape.Private.FactorScan.bound N (W N x)) + 2600) + 120) + 75) :=
    (((hR.left hTraf).add (Rate.c 80)).add
      ((hR.left (((Rate.c 2).left hArith).add (Rate.c 2600))).add (Rate.c 120))).add (Rate.c 75)
  have hMSlot := (((((hInB.add hCtx).add hArch).add hR).add ((Rate.c 4).left hIdxB)).add hVerB).add (Rate.c 50)
  have hMRow := ((((hInB.add hOutW).add hR).add ((Rate.c 4).left hIdxB)).add hComB).add (Rate.c 50)
  have hPrepFee := BitTape.Public.fee_rate (LapPriv.ledgerPrepare 0)
    ((((hCtxB.add hArch).add (Rate.c 1)).add hInB).add (Rate.c 45))
  have hRowSusp := BitTape.Public.susp_rate RowPriv.rowPrepare
    RowPriv.rowCommit hMRow
  have hSlotSusp := BitTape.Public.susp_rate SlotPriv.slotPrepare
    (SlotPriv.slotCommit field) hMSlot
  have hScanExp : Rate 0 (fun N x => (N.size + W N x + ctxW N x + 2) ^ BitTape.Private.FactorScan.exponent) :=
    (((Rate.bits.add hW).add hCtx).add (Rate.c 2)).pow _
  have hTickFee := (Rate.c 2).add (BitTape.Public.fee_rate tick
    ((((Rate.c 2).left hCtxB).add ((Rate.c 15).left hIdxB)).add (Rate.c 50)))
  unfold lapOverheadCap
  exact (((((((((((((Rate.c 2).left hArch).add ((Rate.c 2).left hCtxB)).add (Rate.c 4)).add
    (Rate.c 1)).add hPrepFee).add (Rate.c 1)).add hRowSusp).add hSlotSusp).add hScanExp).add
    (Rate.c 1)).add (hOutW.add (Rate.c 1))).add (Rate.c 1)).add hTickFee |>.add (Rate.c 2)

/-- Plug `lap_localFits_of_served` + `CofinalMainCallbackOutputRateCm.served` directly into
`MainPaidSignedLedgerCm.work_bound`. -/
theorem stage2_row_work_sum_le {k N S U W top lo hi maxIdx archW : ℕ}
    {c : Plan N} {a : Setting k N} {cost : ℕ → ℕ → ℕ}
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size + 1 ≤ W)
    (outputFits : CofinalMainCallbackOutputRateCm.returnedRoom N U ≤ W)
    (budget : top + fixed W (fuel N) ≤ BitReachedDescentCharge.perLaunchBudget N)
    (completed : List (ReachedRow N))
    (logged : ∀ data ∈ completed,
      MainPaidSignedLedgerCm.PaidRow 0 MainSettledSettingCm.coordinates a.key lo hi
        a.s.Q a.s.r 20 W (top + fixed W (fuel N)) (MainHybridReaderCm.source c a) data)
    (hIdx : ∀ data ∈ completed, data.index ≤ maxIdx)
    (hArch : ∀ data ∈ completed, width data.row.archive ≤ archW) :
    (completed.map ReachedRow.work).sum ≤
      completed.length *
        (lapOverheadCap MainSettledSettingCm.coordinates N W (width a.key) archW lo hi maxIdx
          a.s.Q a.s.r 20 + N.size * (top + fixed W (fuel N))) := by
  have hserv := CofinalMainCallbackOutputRateCm.served ready paid inputFits outputFits budget
  have hservW : Served engine a.key N W (MainHybridReaderCm.source c a) := by
    intro p prime small coins tail o hit
    obtain ⟨u, hcut, hwo, hrun⟩ := hserv p prime small hit
    exact ⟨u, hcut, hwo.trans outputFits, hrun⟩
  apply MainPaidSignedLedgerCm.work_bound 0 MainSettledSettingCm.coordinates a.key lo hi
    a.s.Q a.s.r 20 W (top + fixed W (fuel N))
    (lapOverheadCap MainSettledSettingCm.coordinates N W (width a.key) archW lo hi maxIdx
      a.s.Q a.s.r 20)
    (MainHybridReaderCm.source c a) completed logged
  intro data hmem answer coins tail hhit
  obtain ⟨_, _, _, _, hfits, _, _⟩ := logged data hmem
  exact lap_localFits_of_served hservW data.row data.index hfits (hIdx data hmem) (hArch data hmem) hhit

/-- Full Stage-2 work-rate bound using the ACTUAL `MainPaidSignedLedgerCm.work_bound`
expression `completed.length * (overhead + N.size * (top + fixed W (fuel N)))` at
`Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2)` (`< CofinalScheduledWinsCm.coefficient k`),
plugging directly into `hEarlyBillFits` and Stage 4's `hStage123Rate`! -/
theorem stage2_total_work_rate_oversampled_full {X : ℕ → Type} {target : ℝ} {g : ℕ}
    (room : Room target g) (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : ScheduledNativeClockCm.gen k = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    {resident context load rowCount rowSum overheadCost topFare : Cost X}
    (residentRate : Rate 0 resident)
    (contextRate : Rate 0 context)
    (loadRate : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) load)
    (countBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      rowCount N x ≤ CofinalPrivateFullQuotaOversampleCm.ceiling N (B privateRates) (ζ privateRates))
    (overheadRate : Rate 0 overheadCost)
    (topFareRate : Rate (B column : ℝ) topFare)
    (sumBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      rowSum N x ≤ rowCount N x * (overheadCost N x + N.size * topFare N x))
    (wRec wScan wDiv wPrep : Cost X)
    (rRec : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wRec)
    (rScan : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wScan)
    (rDiv : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wDiv)
    (rPrep : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wPrep) :
    2 * (B privateRates : ℝ) + (z : ℝ) / 2 < CofinalScheduledWinsCm.coefficient k ∧
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N x =>
      Wave3GConcreteStages23ExecCm.mainRestWork (resident N x) (context N x)
        (load N x) (rowSum N x) + wRec N x + wScan N x + wDiv N x + wPrep N x) := by
  obtain ⟨_, hPrivHalfLt, _, _⟩ :=
    Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds room column privateRates z margin k
      zp mp mr genEq colEq hclock
  obtain ⟨hlow, _, _, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hTar0 : (0 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by linarith
  have hZ : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hCeilPos : (0 : ℝ) < ((B privateRates + ζ privateRates / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  have hCountR : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) rowCount := by
    have h1 : Rate (((B privateRates + ζ privateRates / 2 : ℚ) : ℝ)) rowCount :=
      (RetimedMainFloorSharpRateCm.units_rate hCeilPos).mono countBound
    refine h1.widen ?_
    push_cast; rw [hZ]
  have hTopPriv : Rate (B privateRates : ℝ) topFare :=
    topFareRate.widen (by
      change (value column.base : ℝ) ≤ (value privateRates.base : ℝ)
      linarith [marginBase])
  have hPerRow : Rate (B privateRates : ℝ) (fun N x => overheadCost N x + N.size * topFare N x) :=
    (overheadRate.widen hTopPriv.sign).add (Rate.bits.left hTopPriv)
  have hRowSum : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) rowSum := by
    have hmul := (hCountR.mul hPerRow).mono sumBound
    have heq : (B privateRates : ℝ) + (z : ℝ) / 2 + (B privateRates : ℝ) =
        2 * (B privateRates : ℝ) + (z : ℝ) / 2 := by ring
    rwa [heq] at hmul
  have hMain : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N x =>
      Wave3GConcreteStages23ExecCm.mainRestWork (resident N x) (context N x)
        (load N x) (rowSum N x)) := by
    have hSched := CofinalPaidMainSchedulerCm.rate
      (opening := fun _ _ => 0)
      ((Rate.c 0).widen hTar0) (residentRate.widen hTar0) (contextRate.widen hTar0)
      (loadRate.widen (by linarith)) hRowSum
    exact hSched.mono (Eventually.of_forall fun N x => by
      unfold Wave3GConcreteStages23ExecCm.mainRestWork CofinalPaidMainSchedulerCm.price; omega)
  exact ⟨hPrivHalfLt, (((hMain.add rRec).add rScan).add rDiv).add rPrep⟩

end Stage2FullWorkRate

end Wave3GConcreteGoldenStage2ReadyCm

#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_hybrid_ready_paid
#print axioms Wave3GConcreteGoldenStage2ReadyCm.cap_rate0
#print axioms Wave3GConcreteGoldenStage2ReadyCm.planParamCap_rate
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_SUW_rates
#print axioms Wave3GConcreteGoldenStage2ReadyCm.maxFloorFare_rate
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2Top_rate
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2Top_within_launch
#print axioms Wave3GConcreteGoldenStage2ReadyCm.signed_width_le
#print axioms Wave3GConcreteGoldenStage2ReadyCm.entriesFee_le
#print axioms Wave3GConcreteGoldenStage2ReadyCm.lap_localFits_of_served
#print axioms Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap_rate
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_row_work_sum_le
#print axioms Wave3GConcreteGoldenStage2ReadyCm.stage2_total_work_rate_oversampled_full
