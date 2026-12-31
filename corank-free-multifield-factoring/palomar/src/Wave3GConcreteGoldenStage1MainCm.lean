/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1ExecCm
public import PrivateThenSetupCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all BitSeedSelection
import all AddressPoolCm
public import FreshAuxAfterMainCm
import all Wave3GConcreteGoldenStage1PoolsCm
import all RetimedMainSigmaNumbersCm

@[expose] public section

/-! Golden Witness Part 1 — Unified Stage-1 Opening Theorem.
Re-exports all Stage-1 declarations from `Wave3GConcreteGoldenStage1BaseCm` and
`Wave3GConcreteGoldenStage1PoolsCm` in `namespace Wave3GConcreteGoldenStage1Cm`,
and proves `stage1_golden_opening` with `#print axioms` verification. -/
noncomputable section
namespace Wave3GConcreteGoldenStage1Cm

open Filter Real IntegerInputScales BitTape BitXCode BitYCost BitYBackend
open BitTape.TreeIO (tape state width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitYSetup.Field (InitR Strong OutcomeR baseForm allBits)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open NativeProbeRejectionTable (Bad)
open KalaiCompositeRow (Classes classEquiv)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass suffix_mass)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (prob prob_prod prob_equiv indicator)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off drawSub)
open Wave3GConcreteOpeningWiringCm (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups
  probeFuel rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe
  tailMainProbe tailGroupedPool tailGroupedProbe tailWidePool tailWideProbe
  pfxScreens pfxOfTail badMainProbe badGroupedProbe badWideProbe
  eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe
  setupBad setupCoinsCap SetupScales setup_scales_eventual
  MainStageOpened GroupedPoolOpened GroupedProbeOpened WideStageOpened SetupOpened
  groupedAcceptedFields wideAcceptedField)
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open private stopped from GroupedAuxAfterMainCm
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart privateStart firstRest groupedRest preludeRest)
open private mainTime_eq from BitSeedSelection
open private flag stop from AddressPoolCm
open FreshAuxAfterMainCm (restore)
open private preparePrice_mono_bound from Wave3GConcreteGoldenStage1PoolsCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 178000
set_option linter.style.haveILetI false

theorem splitQuery_mainRates (column privateRates : Parameters) (margin : ℚ)
    (N : ℕ) (pos : 0 < N) :
    (splitQuery column privateRates margin N pos).tail.right.left =
      .pair (num column.base.numerator) (.pair (num column.base.denominator)
        (.pair .nil (WideEnumeratedContextPlanCm.table (WideEnumeratedCofinalPlanCm.rates column margin)).tree)) :=
  by rfl

theorem splitQuery_mainFixed (column privateRates : Parameters) (margin : ℚ)
    (N : ℕ) (pos : 0 < N) :
    PlannedCompactSetupCm.schedulePlan (splitQuery column privateRates margin N pos) =
      CofinalSplitPrivateColumnPlanCm.literal column privateRates margin :=
  by rfl

theorem splitQuery_index (column privateRates : Parameters) (margin : ℚ)
    (padding N : ℕ) (pos : 0 < N) :
    PlannedCompactSetupCm.index (splitQuery column privateRates margin N pos) padding =
      CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding :=
  by rfl

theorem splitQuery_saved (column privateRates : Parameters) (margin : ℚ)
    (N : ℕ) (pos : 0 < N) :
    ProbePlanNumbersCm.saved (splitQuery column privateRates margin N pos) =
      EnumeratedScheduleCm.packet N (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) :=
  by rfl

theorem stockAuxPlan_input (column : Parameters) (margin : ℚ)
    (N : ℕ) (pos : 0 < N) :
    CofinalAuxInputCm.input (stockAuxPlan column margin N pos) =
      EnumeratedScheduleCm.packet N (WideEnumeratedCofinalPlanCm.plan column margin) :=
  by rfl

theorem closure_width_le_payload (N n M : ℕ) (u : T) :
    width u ≤ width (FreshSetupPacketCm.payload N n M 1 u) := by
  let pay := FreshSetupPacketCm.payload N n M 1 u
  have hu : u = pay.right.left.right.right.right.right := rfl
  rw [hu]
  exact (width_right_le _).trans ((width_right_le _).trans ((width_right_le _).trans
    ((width_right_le _).trans ((width_left_le _).trans (width_right_le pay)))))

attribute [local irreducible] CofinalSplitPrivateColumnPlanCm.literal WideEnumeratedCofinalPlanCm.plan
  WideLiteralFreshSeedCm.actual BitYBaseCalls.initBody
  Wave3GCompactProbeMount.encoded FreshAddressTapeCm.header SharedSlotTapeCm.header
  RetimedMainNoiseSlotCm.header AddressPoolCm.seed
  groupedStepCap LiveSharedPoolCm.price

/-! #### 4.4 Shared Helpers and Modular Stage-1 Bundles -/

theorem floor_rpow_inv_le (m d : ℕ) (hd : 0 < d) :
    ⌊(m : ℝ) ^ (1 / (d : ℝ))⌋₊ ≤ m := by
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfl : (⌊(m : ℝ) ^ (1 / (d : ℝ))⌋₊ : ℝ) ≤ (m : ℝ) ^ (1 / (d : ℝ)) :=
    Nat.floor_le (Real.rpow_nonneg h0 _)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl d
  have hRHS : ((m : ℝ) ^ (1 / (d : ℝ))) ^ d = (m : ℝ) := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul h0,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  rw [hRHS] at hp
  have hpow : ⌊(m : ℝ) ^ (1 / (d : ℝ))⌋₊ ^ d ≤ m := by exact_mod_cast hp
  by_cases hz : ⌊(m : ℝ) ^ (1 / (d : ℝ))⌋₊ = 0
  · rw [hz]; exact Nat.zero_le m
  · exact (Nat.le_self_pow hd.ne' _).trans hpow

def castFamily {N d1 d2 : ℕ} (h : d1 = d2) (P : FieldSlot 0 → Proposal N d1) :
    FieldSlot 0 → Proposal N d2 :=
  h ▸ P

def castFamilyND {N1 N2 d1 d2 : ℕ} (hN : N1 = N2) (hd : d1 = d2)
    (P : FieldSlot 0 → Proposal N1 d1) : FieldSlot 0 → Proposal N2 d2 :=
  hN ▸ hd ▸ P

def castTuple {N d1 d2 : ℕ} (h : d1 = d2) (P : FieldSlot 0 → Proposal N d1)
    (t : LateUniformProbeFamily.Tuple (n := fun _ => d1) P) :
    LateUniformProbeFamily.Tuple (n := fun _ => d2) (castFamily h P) := by
  subst h; exact t

def castTupleND {N1 N2 d1 d2 : ℕ} (hN : N1 = N2) (hd : d1 = d2)
    (P : FieldSlot 0 → Proposal N1 d1) (t : LateUniformProbeFamily.Tuple (n := fun _ => d1) P) :
    LateUniformProbeFamily.Tuple (n := fun _ => d2) (castFamilyND hN hd P) := by
  subst hN; subst hd; exact t

theorem castTupleND_read {N d1 d2 : ℕ} (hd : d1 = d2) (P : FieldSlot 0 → Proposal N d1)
    (t : LateUniformProbeFamily.Tuple (n := fun _ => d1) P) (ok : Correct) (bs tl : List Bool)
    (hRead : (FreshProbeTapeCm.reader (n := fun _ => d1) P ok).read bs = some (some t, tl)) :
    (FreshProbeTapeCm.reader (n := fun _ => d2) (castFamilyND rfl hd P) ok).read bs =
      some (some (castTupleND rfl hd P t), tl) := by
  subst hd; exact hRead

theorem castTuple_read {N d1 d2 : ℕ} (h : d1 = d2) (P : FieldSlot 0 → Proposal N d1)
    (t : LateUniformProbeFamily.Tuple (n := fun _ => d1) P) (ok : Correct) (bs tl : List Bool)
    (hRead : (FreshProbeTapeCm.reader (n := fun _ => d1) P ok).read bs = some (some t, tl)) :
    (FreshProbeTapeCm.reader (n := fun _ => d2) (castFamily h P) ok).read bs =
      some (some (castTuple h P t), tl) := by
  subst h; exact hRead

theorem transport_degree {N d1 d2 : ℕ} (h : d1 = d2)
    (P : FieldSlot 0 → Proposal N d1) (lf : Accepted d1)
    (Q : ∀ d, (FieldSlot 0 → Proposal N d) → Accepted d → Prop)
    (hQ : Q d1 P lf) :
    Q d2 (castFamily h P) (h ▸ lf) := by
  subst h; exact hQ

theorem sigma_size_rate_stage1 {X : ℕ → Type} (a b : ℕ) (positive : 0 < b)
    (B : ℚ) (floor : B = ScheduledThresholdCm.coefficient a b) :
    Rate (X := X) 0 (fun N _ => (RetimedMainExactSetupCm.sigma N B).size) := by
  have hTimeBits : Rate (X := X) 0 (fun N _ => FifthWindowCase.timeBits N) := by
    apply (Rate.bits.pow 2).mono
    filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := 83 / 100) (by norm_num)] with N deg _
    unfold FifthWindowCase.timeBits FifthWindowCase.mainDegree
    rw [pow_two]
    have bits : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
    exact Nat.mul_le_mul (by omega) bits
  have fRate : Rate (X := X) 0 (fun N _ => RetimedMainNumeralsCm.floorBits N B) := by
    apply (((Rate.c (100 * a + 1)).left hTimeBits).add (Rate.c 1)).mono
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N pos _
    unfold RetimedMainNumeralsCm.floorBits
    rw [mainTime_eq pos, floor, ← ScheduledThresholdCm.exponent_eq N a b positive]
    unfold ScheduledThresholdCm.exponent
    have hdiv : (100 * a * FifthWindowCase.timeBits N + 83 * b - 1) / (83 * b) ≤
        100 * a * FifthWindowCase.timeBits N + 1 := by
      apply Nat.div_le_of_le_mul
      have h1 : 100 * a * FifthWindowCase.timeBits N ≤
          83 * b * (100 * a * FifthWindowCase.timeBits N) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h2 : 100 * a * FifthWindowCase.timeBits N ≤ (100 * a + 1) * FifthWindowCase.timeBits N :=
      Nat.mul_le_mul_right (FifthWindowCase.timeBits N) (Nat.le_add_right _ _)
    omega
  have tRate : Rate (X := X) 0 (fun N _ => BitSeedSelection.IntegerSchedule.mainTop N) :=
    Rate.bits.mono (Eventually.of_forall fun N _ => by
      unfold BitSeedSelection.IntegerSchedule.mainTop
      exact (Nat.sub_le _ 1).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ 5)))
  have boxRate : Rate (X := X) 0 (fun N _ =>
      FifthWindowCase.boxBits (BitSeedSelection.IntegerSchedule.mainTop N)
        (RetimedMainNumeralsCm.floorBits N B)) := by
    apply ((((Rate.c 5001).left tRate).add ((Rate.c 5099).left fRate)).add (Rate.c 9999)).mono
    exact Eventually.of_forall fun N _ => Nat.div_le_self _ _
  have powSize : Rate (X := X) 0 (fun N _ => (N.size ^ 10).size) := (Rate.bits.pow 10).size
  apply ((((Rate.c 2).left boxRate).add powSize).add (Rate.c 3)).mono
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N pos _
  unfold RetimedMainExactSetupCm.sigma
  rw [← RetimedMainSigmaNumbersCm.sigma_exact pos B]
  unfold RetimedMainSigmaNumbersCm.sigma RetimedMainSigmaNumbersCm.printed
  dsimp only
  rw [← pow_mul]
  have hmul := BitYArithmetic.size_mul (2 ^ (FifthWindowCase.boxBits
    (BitSeedSelection.IntegerSchedule.mainTop N) (RetimedMainNumeralsCm.floorBits N B) * 2))
    (N.size ^ 10)
  rw [Nat.size_pow] at hmul
  omega

def qFam (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) : ProbePlanNumbersCm.Query :=
  splitQuery column privateRates margin N (pt.huv ▸ pt.pos)

def pFam (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) : CofinalAuxInputCm.Plan :=
  stockAuxPlan column margin N (pt.huv ▸ pt.pos)

theorem qFam_N (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    (qFam rh grh column privateRates margin k N pt).N = N :=
  by rfl

theorem pFam_N (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    (pFam rh grh column privateRates margin k N pt).N = N :=
  by rfl

theorem hMainDeg_eq (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    RetimedMainCofinalResumeCm.degree (qFam rh grh column privateRates margin k N pt) = nMain N := by
  have hpos : 0 < N := pt.huv ▸ pt.pos
  change Stage3NumericMountCm.degree (ProbePlanNumbersCm.geometry (qFam rh grh column privateRates margin k N pt)) - 2 = nMain N
  have h1 : Stage3NumericMountCm.degree (ProbePlanNumbersCm.geometry (qFam rh grh column privateRates margin k N pt)) =
      RetimedMainNumeralsCm.fieldDegree N := rfl
  rw [h1, RetimedMainNumeralsCm.degree_eq hpos]

theorem hMainHeight_eq (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    RetimedMainCofinalResumeCm.height (qFam rh grh column privateRates margin k N pt) = MMain N := by
  have hpos : 0 < N := pt.huv ▸ pt.pos
  have h1 : RetimedMainCofinalResumeCm.height (qFam rh grh column privateRates margin k N pt) =
      RetimedMainNumeralsCm.fieldHeight N := rfl
  rw [h1, RetimedMainNumeralsCm.height_eq hpos]

theorem hMainFields_eq (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    RetimedMainCofinalResumeCm.fields (qFam rh grh column privateRates margin k N pt) = 1 := by
  change ScheduledThresholdCm.cutoff N 0 1 = 1
  unfold ScheduledThresholdCm.cutoff ScheduledThresholdCm.exponent; simp

theorem hGrpHeight_eq (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    CofinalGroupedAuxCm.height (pFam rh grh column privateRates margin k N pt) = MGrp N :=
  (ExactAuxDegreeMountCm.exact (pFam rh grh column privateRates margin k N pt).numeric).2

theorem hGrpFields_eq (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    CofinalGroupedAuxCm.fields (pFam rh grh column privateRates margin k N pt) = auxCount column N := by
  change ScheduledThresholdCm.cutoff N column.auxiliaryCount.numerator column.auxiliaryCount.denominator =
    LatePrivateCutoffs.units (value column.auxiliaryCount) N
  exact ScheduledThresholdCm.cutoff_eq N _ _ column.auxiliaryCount.positive

theorem hWideGeom_eq (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    CofinalWideNumericCm.level (qFam rh grh column privateRates margin k N pt) = nWide (B column) N ∧
    CofinalWideNumericCm.height (qFam rh grh column privateRates margin k N pt) = MWide (B column) N := by
  have hpos : 0 < N := pt.huv ▸ pt.pos
  have hwg := WideEnumeratedCofinalPlanCm.wide_geometry column margin N hpos
  have hqc := CofinalSplitPrivateColumnPlanCm.query_columns column privateRates margin N hpos
  have hBase : (WideEnumeratedCofinalPlanCm.rates column margin).base = B column := rfl
  have hDegEq : CofinalWideNumericCm.degree (qFam rh grh column privateRates margin k N pt) =
      ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N := by
    have hSame : CofinalWideNumericCm.degree (qFam rh grh column privateRates margin k N pt) =
        CofinalWideNumericCm.degree (WideEnumeratedCofinalPlanCm.query column margin N hpos).main := by
      unfold CofinalWideNumericCm.degree qFam splitQuery
      rw [hqc.1, hqc.2.1]; rfl
    rw [hSame, hwg.1, hBase]
  have hHtEq : CofinalWideNumericCm.height (qFam rh grh column privateRates margin k N pt) =
      AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate (B column)) N := by
    have hSame : CofinalWideNumericCm.height (qFam rh grh column privateRates margin k N pt) =
        CofinalWideNumericCm.height (WideEnumeratedCofinalPlanCm.query column margin N hpos).main := by
      unfold CofinalWideNumericCm.height qFam splitQuery
      rw [hqc.1, hqc.2.1]; rfl
    rw [hSame, hwg.2.1, hBase]
  exact ⟨congrArg (· - 2) hDegEq, hHtEq⟩

theorem exactBits_split (m : ℕ) (bs word rem : List Bool)
    (h : (Wave3GAuxOneSlotAndProbeCm.exactBits m).read bs = some (word, rem)) :
    word.length = m ∧ bs = word ++ rem := by
  induction m generalizing bs word rem with
  | zero =>
    simp only [Wave3GAuxOneSlotAndProbeCm.exactBits, Reader.read, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    cases bs with
    | nil => simp [Wave3GAuxOneSlotAndProbeCm.exactBits, Reader.read] at h
    | cons b bs' =>
      rw [Wave3GAuxOneSlotAndProbeCm.exactBits] at h
      cases b <;> (
        simp only [Reader.read, Reader.execute_bind] at h
        cases h2 : (Wave3GAuxOneSlotAndProbeCm.exactBits k).read bs' with
        | none => simp [h2] at h
        | some p =>
          obtain ⟨w', r'⟩ := p
          rw [h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hl, hs⟩ := ih bs' w' r' h2
          exact ⟨by simp [hl], by simp [hs]⟩)

theorem readPrefix_streamOfList (a b c : List Bool) :
    BitZFair.readPrefix b.length (Fair.drop a.length (streamOfList (a ++ b ++ c))) = b := by
  apply List.ext_getElem
  · simp [BitZFair.readPrefix]
  · intro i hi1 hi2
    have hlt : a.length + i < (a ++ b ++ c).length := by
      simp only [List.length_append]; omega
    simp only [BitZFair.readPrefix, BitZFair.cut, List.getElem_ofFn, Fair.drop, streamOfList,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]

theorem hMMainLe_aux (m : ℕ) : MMain m ≤ m := by
  unfold MMain Wave3GPrivateTenMainInputs.fieldHeight AuxiliaryPrintedScales.height
  exact floor_rpow_inv_le m _ ((show 0 < 3 by decide).trans_le (ActualFieldDegree.rounding _).2.1)

theorem hMWideLe_aux (column : Parameters) (m : ℕ) : MWide (B column) m ≤ m := by
  unfold MWide AuxiliaryPrintedScales.height
  exact floor_rpow_inv_le m _ ((show 0 < 3 by decide).trans_le (ActualFieldDegree.rounding _).2.1)

theorem privateOut_minimum_eq
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (pos : 0 < u * v) (seed : KalaiClassLaw.Reduced (u * v))
    (h : CofinalPrivateHistoryPlanCm.History) :
    CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos seed h
        (CofinalMainSignedMountCm.capPrivate (.inr .minimum)) =
      Compact.bin (Wave3GPrivateTenRows32.target (u * v)
        (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))) := by
  unfold CofinalOversampleProductionObservedCm.privateOut NumericPrivateOversamplePaidHistoryCm.result
    NumericPrivateOversampleEntryCm.output NumericPrivateOversampleEntryCm.archiveBank
    CofinalMainSignedMountCm.capPrivate
  cases h.last <;> exact congrArg Compact.bin (PrivateQuotaPortsCm.retained_eq _)

/-! ##### Bundle 1a: Main Planned Setup (`Rate (15 / 8)`) + Canonical Archive Row -/

private theorem stage1_main_setup_bundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k padding : ℕ)
    (hMainBudgets :
      let X := Stage1Point rh grh column privateRates k
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      Stage1ProbeBudgets (X := X)
        (fun N pt => RetimedMainCofinalResumeCm.probes
          (splitQuery column privateRates margin N (pt.huv ▸ pt.pos)))
        (fun N _ => nMain N)
        (fun _ _ => 0)
        (fun N pt =>
          letI : Fact (2 < pt.u) := pt.hu
          letI : Fact (2 < pt.v) := pt.hv
          letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
          letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
          pt.huv ▸ pt.opened.main.PMain)
        ok
        (fun N pt =>
          letI : Fact (2 < pt.u) := pt.hu
          letI : Fact (2 < pt.v) := pt.hv
          letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
          letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
          [.row (pt.huv ▸ pt.opened.main.leafMain)])) :
    let X := Stage1Point rh grh column privateRates k
    ∃ (wMainSetup : Cost X)
      (cMainFn : ∀ N, X N → List Bool)
      (yMainFn : ∀ N, X N → T),
      Rate (15 / 8) wMainSetup ∧
      Rate 0 (fun N pt => width (AcceptedFieldArchiveCm.cells ([yMainFn N pt]).reverse)) ∧
      ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        let q := qFam rh grh column privateRates margin k N pt
        let n := RetimedMainCofinalResumeCm.degree q
        let h := RetimedMainCofinalResumeCm.height q
        let kIdx := PlannedCompactSetupCm.index q padding
        let j := ScheduledNativeClockCm.packedIndex kIdx N
        let cut := ScheduledNativeClockCm.cutoff kIdx N
        let uMain := T.pair (.lam BitYBaseCalls.initBody)
          (FreshSeedMountCm.config n (WideLiteralFreshSeedCm.actual N n h))
        let publicDone := FreshSetupBootCm.configured N j cut (FreshSetupPacketCm.payload N n h 1 uMain) false
        let mid := tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
          (AddressPoolCm.seed N n uMain))
        let PMain := castFamilyND pt.huv ((congrArg nMain pt.huv).trans
          (hMainDeg_eq rh grh column privateRates margin k N pt).symm) pt.opened.main.PMain
        let bookMain := castTupleND pt.huv ((congrArg nMain pt.huv).trans
          (hMainDeg_eq rh grh column privateRates margin k N pt).symm) pt.opened.main.PMain pt.opened.main.bookMain
        let phase := FreshSetupPhaseCm.output
          (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma N (B column)) N n
            pt.opened.main.QMain pt.opened.main.rMain uMain)
          (ScanReader.state pt.opened.main.wordMain
            (Wave3GCompactProbeMount.encoded PMain (some bookMain)) false)
          (LiveSharedPoolCm.archiveRows [yMainFn N pt] [])
        let outSetup := PlannedCompactSetupCm.store
          (FreshSetupEntryCm.bank publicDone phase mid (Compact.bin 1))
          (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q)
        RetimedMainPlannedSetupCm.block.Exec (ScheduledCompactSetupCm.begin q padding)
          outSetup (cMainFn N pt) (wMainSetup N pt) ∧
        pt.afterA = cMainFn N pt ++ pt.opened.main.afterMainProbe ∧
        OutcomeR N (Strong (RetimedMainCofinalResumeCm.degree (qFam rh grh column privateRates margin k N pt)))
          (.row ((hMainDeg_eq rh grh column privateRates margin k N pt).symm ▸ (pt.huv ▸ pt.opened.main.leafMain)))
          (yMainFn N pt) := by
  intro X
  have hBcolEq : B column = ScheduledThresholdCm.coefficient column.base.numerator column.base.denominator := by
    unfold CofinalPrivateSizeRatesCm.B ScheduledThresholdCm.coefficient; rfl
  let qF := qFam rh grh column privateRates margin k
  have hqN := qFam_N rh grh column privateRates margin k
  have hMainDeg := hMainDeg_eq rh grh column privateRates margin k
  have hMainHeight := hMainHeight_eq rh grh column privateRates margin k
  have hMainFields := hMainFields_eq rh grh column privateRates margin k
  let wMainStream : ∀ N, X N → Stream := fun _ pt => streamOfList pt.afterA
  let QMain : Cost X := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.main.QMain
  let rMain : Cost X := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.main.rMain
  let σMain : Cost X := fun N _ => RetimedMainExactSetupCm.sigma N (B column)
  let WMain : Cost X := fun N pt =>
    retimedMainRoom (σMain N pt) N (RetimedMainCofinalResumeCm.degree (qF N pt)) (QMain N pt) (rMain N pt)
  have hQMainSize : Rate 0 (fun N pt => (QMain N pt).size) := by
    apply Rate.bits.mono
    filter_upwards [eventually_gt_atTop 0] with N _ pt
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    have hQR := WideSetupArchiveWidthRateCm.accepted_addresses (hMMainLe_aux (pt.u * pt.v)) pt.opened.main.hMainAddr
    exact (Nat.size_le_size hQR.1).trans (by rw [pt.huv])
  have hrMainSize : Rate 0 (fun N pt => (rMain N pt).size) := by
    apply Rate.bits.mono
    filter_upwards [eventually_gt_atTop 0] with N _ pt
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    have hQR := WideSetupArchiveWidthRateCm.accepted_addresses (hMMainLe_aux (pt.u * pt.v)) pt.opened.main.hMainAddr
    exact (Nat.size_le_size hQR.2).trans (by rw [pt.huv])
  have hSigMain : Rate 0 (fun N pt => (σMain N pt).size) :=
    sigma_size_rate_stage1 column.base.numerator column.base.denominator column.base.positive (B column) hBcolEq
  have hDegMainRate : Rate 0 (fun N pt => RetimedMainCofinalResumeCm.degree (qF N pt)) := by
    apply Rate.bits.mono
    filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
      (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num)] with N hHalf pt
    rw [hMainDeg N pt]
    unfold nMain Wave3GPrivateTenMainInputs.degree
    omega
  have hWMainRate : Rate 0 WMain :=
    retimedMainRoom_rate σMain (fun N pt => RetimedMainCofinalResumeCm.degree (qF N pt))
      QMain rMain hSigMain hDegMainRate hQMainSize hrMainSize
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  let PMainFam : ∀ N (pt : X N), FieldSlot 0 → Proposal (qF N pt).N (RetimedMainCofinalResumeCm.degree (qF N pt)) :=
    fun N pt =>
      letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      castFamilyND pt.huv ((congrArg nMain pt.huv).trans (hMainDeg N pt).symm) pt.opened.main.PMain
  let outsMainFam : ∀ N (pt : X N), List (Outcome (qF N pt).N (Accepted (RetimedMainCofinalResumeCm.degree (qF N pt)))) :=
    fun N pt =>
      letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      let lf : Accepted (nMain N) := pt.huv ▸ pt.opened.main.leafMain
      [.row ((hMainDeg N pt).symm ▸ lf)]
  let restPlanMain : T := .pair .nil
    (WideEnumeratedContextPlanCm.table (WideEnumeratedCofinalPlanCm.rates column margin)).tree
  have hMainRates : ∀ N (pt : X N),
      (qF N pt).tail.right.left =
        .pair (num column.base.numerator) (.pair (num column.base.denominator) restPlanMain) :=
    fun N pt => splitQuery_mainRates column privateRates margin N (pt.huv ▸ pt.pos)
  have hMainFixed : ∀ N (pt : X N),
      PlannedCompactSetupCm.schedulePlan (qF N pt) =
        CofinalSplitPrivateColumnPlanCm.literal column privateRates margin :=
    fun N pt => splitQuery_mainFixed column privateRates margin N (pt.huv ▸ pt.pos)
  have hMainEnough := FixedCompactProbeBudgetCm.enough
    (Wave3GConcreteAuxWideSetupBoundsCm.cap_rate_62 ((Rate.c 0).widen (by norm_num))
      hMainBudgets.hL hMainBudgets.hB hMainBudgets.hH)
  obtain ⟨wMainSetup, hWMainSetupRate, hMainExecEv⟩ :=
    @Wave3GConcreteMainSetupBoundsCm.main_planned_setup_rate_bounded X
      qF (fun N pt => ⟨(pt.huv ▸ pt.pos).ne'⟩)
      padding column.base.numerator column.base.denominator column.base.positive
      (B column) hBcolEq restPlanMain
      (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin)
      hqN hMainRates hMainFixed hMainFields
      QMain rMain WMain hMainBudgets.L hMainBudgets.V hMainBudgets.B hMainBudgets.H (fun _ _ => 0)
      wMainStream PMainFam (fun N pt i => (PMainFam N pt i).form) (fun _ _ _ => rfl)
      (fun N pt i => numbers (PMainFam N pt i) (LateUniformProbeFamily.width (qF N pt).N))
      (fun _ _ _ => rfl) ok
      (fun _ pt => pt.afterA)
      (fun _ pt => letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv; pt.opened.main.midMain)
      (fun _ pt => letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv; pt.opened.main.afterMainPool)
      outsMainFam
      hWMainRate hMainBudgets.hL hMainBudgets.hB hMainBudgets.hH
      (by filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N h64 _; exact h64)
      (by
        filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
          (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num)] with N hH pt
        rw [hMainDeg N pt, hqN N pt]
        have h3 : 3 ≤ Wave3GPrivateTenMainInputs.degree N := (ActualFieldDegree.rounding _).2.1
        unfold nMain Wave3GPrivateTenMainInputs.degree at h3 ⊢; omega)
      (by
        exact Eventually.of_forall fun N pt => by
          rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
          letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
          let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
          exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
            (fun _ P _ => ∀ i j, ((P i).form j).natAbs ≤ u * v) (fun i j => opened.main.hPMainCoeff i j))
      (by
        exact Eventually.of_forall fun N pt built hBuilt => by
          haveI : NeZero (qF N pt).N := ⟨(pt.huv ▸ pt.pos).ne'⟩
          obtain ⟨_, middle, base, hQcall, hRcall, hBcall⟩ :=
            FreshSeedMountCm.callbacks hBuilt (QMain N pt) (rMain N pt)
          have h1 : 1 ≤ RetimedMainCofinalResumeCm.probes (qF N pt) := le_rfl
          exact retimedMain_replyFits (hQcall.mono h1) hRcall hBcall)
      (Eventually.of_forall fun _ pt => covers_streamOfList pt.afterA)
      (by
        exact Eventually.of_forall fun N pt => by
          rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
          letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
          rw [hMainHeight (u * v) ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩]
          exact opened.main.hMainAddr)
      (by
        exact Eventually.of_forall fun N pt => by
          rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
          letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
          let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
          have hPool1 : RetimedMainNoisePoolCm.poolRun (RetimedMainExactSetupCm.sigma (u * v) (B column))
              (baseForm (u * v) (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')))
              opened.main.QMain opened.main.rMain 1 opened.main.midMain =
              some ([.row ((hMainDeg (u * v) pt').symm ▸ opened.main.leafMain)], opened.main.afterMainPool) :=
            transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
              (fun d _ lf => RetimedMainNoisePoolCm.poolRun (RetimedMainExactSetupCm.sigma (u * v) (B column))
                (baseForm (u * v) d) opened.main.QMain opened.main.rMain 1 opened.main.midMain =
                some ([.row lf], opened.main.afterMainPool))
              (by
                unfold RetimedMainNoisePoolCm.poolRun
                have hS := opened.main.hMainSlot
                rw [RetimedMainNoiseSlotCm.reader_read] at hS
                rw [hS]; rfl)
          rw [hMainFields (u * v) pt']
          exact hPool1)
      (Eventually.of_forall fun N pt => by
        simp only [outsMainFam, List.reverse_singleton, AcceptedFieldArchiveCm.accepted,
          List.filterMap_cons, List.filterMap_nil, List.length_singleton])
      (by
        filter_upwards [hMainBudgets.hTables] with N hT pt
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
          (fun d P lf => ∀ payload,
            RL (BitYSetup.PricedRow d (BitYProbeCount.access (d + 3) + 20))
              (AcceptedFieldArchiveCm.accepted ([Outcome.row lf] : List (Outcome (u * v) (Accepted d))).reverse) payload →
            Resident P (fun i => (P i).form) (fun _ => rfl)
              (fun i => numbers (P i) (LateUniformProbeFamily.width (u * v))) (fun _ => rfl) ok
              (RetimedMainCofinalResumeCm.probes (qF (u * v) pt'))
              (SharedProbeTablesCm.degrees (u * v) d payload)
              (SharedProbeTablesCm.proposals (u * v) d payload)
              (SharedProbeTablesCm.coeffs (u * v) d payload)
              (SharedProbeTablesCm.sizes (u * v) d payload)
              (hMainBudgets.L (u * v) pt') (hMainBudgets.V (u * v) pt'))
          (hT pt'))
      (by
        filter_upwards [hMainBudgets.hFees] with N hF pt
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
          (fun d P _ => ∀ i,
            BitYProbeCount.fieldPrice (u * v) d (RetimedMainCofinalResumeCm.probes (qF (u * v) pt'))
              (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) 220 (hMainBudgets.V (u * v) pt') ≤
            hMainBudgets.B (u * v) pt')
          (hF pt'))
      (by
        filter_upwards [hMainBudgets.hSource] with N hS pt
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
          (fun _ P _ => ∀ i,
            BitProbePaidCursor.fieldCap (RetimedMainCofinalResumeCm.probes (qF (u * v) pt')) (u * v)
              (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) ≤ hMainBudgets.H (u * v) pt')
          (hS pt'))
      (by filter_upwards [hMainEnough] with N hE pt; exact hE pt)
  -- Canonical Main execution + `draw_exec_unique` + `main_settled_read_rate0`
  let builtMainFn : ∀ N, X N → T := fun N pt =>
    WideLiteralFreshSeedCm.actual N (RetimedMainCofinalResumeCm.degree (qF N pt))
      (RetimedMainCofinalResumeCm.height (qF N pt))
  let uMainFn : ∀ N, X N → T := fun N pt =>
    T.pair (.lam BitYBaseCalls.initBody)
      (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree (qF N pt)) (builtMainFn N pt))
  let mainCanonProp (N : ℕ) (pt : X N) : Prop :=
    letI : Fact (2 < pt.u) := pt.hu
    letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    let q := qF N pt
    let h := RetimedMainCofinalResumeCm.height q
    let kIdx := PlannedCompactSetupCm.index q padding
    let j := ScheduledNativeClockCm.packedIndex kIdx N
    let cut := ScheduledNativeClockCm.cutoff kIdx N
    let publicDone := FreshSetupBootCm.configured N j cut
      (FreshSetupPacketCm.payload N (RetimedMainCofinalResumeCm.degree q) h 1 (uMainFn N pt)) false
    let mid := tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
      (AddressPoolCm.seed N (RetimedMainCofinalResumeCm.degree q) (uMainFn N pt)))
    ∃ (used probeBits : List Bool) (book : Option (LateUniformProbeFamily.Tuple (PMainFam N pt)))
      (probeTail : List Bool) (y : T) (work : ℕ),
      BitYBaseCalls.Coefficients N (RetimedMainCofinalResumeCm.degree q) (builtMainFn N pt) ∧
      pt.afterA = used ++ pt.opened.main.afterMainPool ∧
      probeBits = BitZFair.readPrefix (RetimedMainCofinalResumeCm.fuel q)
        (Fair.drop used.length (wMainStream N pt)) ∧
      (FreshProbeTapeCm.reader (PMainFam N pt) ok).read probeBits = some (book, probeTail) ∧
      OutcomeR N (Strong (RetimedMainCofinalResumeCm.degree (qF N pt)))
        (.row ((hMainDeg N pt).symm ▸ (pt.huv ▸ pt.opened.main.leafMain))) y ∧
      width y ≤ WMain N pt ∧
      Draw.Covers (wMainStream N pt) 0 (used ++ probeBits) ∧
      let phase := FreshSetupPhaseCm.output
        (RetimedMainNoiseSlotCm.header (σMain N pt) N (RetimedMainCofinalResumeCm.degree q)
          (QMain N pt) (rMain N pt) (uMainFn N pt))
        (ScanReader.state probeBits (Wave3GCompactProbeMount.encoded (PMainFam N pt) book) false)
        (LiveSharedPoolCm.archiveRows [y] [])
      RetimedMainPlannedSetupCm.block.Exec (ScheduledCompactSetupCm.begin q padding)
        (PlannedCompactSetupCm.store
          (FreshSetupEntryCm.bank publicDone phase mid (Compact.bin 1))
          (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q))
        (used ++ probeBits) work
  have hMainCanonEv : ∀ᶠ N : ℕ in atTop, ∀ pt : X N, mainCanonProp N pt := by
    filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64,
      NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
        (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num),
      hMainBudgets.hTables, hMainBudgets.hFees, hMainBudgets.hSource, hMainEnough] with
      N h64 hHalf hTab hFe hSrc hEn
    intro pt
    rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
    letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
    let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
    letI : NeZero (qF (u * v) pt').N := ⟨(hqN (u * v) pt' ▸ pos).ne'⟩
    have hD := hMainDeg (u * v) pt'
    have hDeg2 : 2 * (RetimedMainCofinalResumeCm.degree (qF (u * v) pt') + 2) ≤ (u * v).size := by
      rw [hD]
      have h3 : 3 ≤ Wave3GPrivateTenMainInputs.degree (u * v) := (ActualFieldDegree.rounding _).2.1
      unfold nMain Wave3GPrivateTenMainInputs.degree at h3 ⊢; omega
    have hCoeff : ∀ i j, ((PMainFam (u * v) pt' i).form j).natAbs ≤ u * v :=
      transport_degree hD.symm opened.main.PMain opened.main.leafMain
        (fun _ P _ => ∀ i j, ((P i).form j).natAbs ≤ u * v) (fun i j => opened.main.hPMainCoeff i j)
    have hAddr : (FreshAddressTapeCm.reader (qF (u * v) pt').N (RetimedMainCofinalResumeCm.height (qF (u * v) pt'))).read afterA =
        some (.row (QMain (u * v) pt', rMain (u * v) pt'), opened.main.midMain) := by
      rw [hMainHeight (u * v) pt']
      exact opened.main.hMainAddr
    have hSlot : (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma (qF (u * v) pt').N (B column))
        (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) (QMain (u * v) pt') (rMain (u * v) pt')).read
        opened.main.midMain =
        some (.row (hD.symm ▸ opened.main.leafMain), opened.main.afterMainPool) :=
      transport_degree hD.symm opened.main.PMain opened.main.leafMain
        (fun d _ lf => (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma (u * v) (B column))
          (u * v) d opened.main.QMain opened.main.rMain).read opened.main.midMain =
          some (.row lf, opened.main.afterMainPool))
        opened.main.hMainSlot
    have hFit : ∀ built, BitYBaseCalls.Coefficients (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) built →
        RetimedMainNoiseSlotCm.ReplyFits (RetimedMainExactSetupCm.sigma (qF (u * v) pt').N (B column))
          (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) (QMain (u * v) pt') (rMain (u * v) pt') 1
          (BitYBaseCalls.initCost (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) (QMain (u * v) pt') (rMain (u * v) pt'))
          (BitYBaseCalls.fee (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) (QMain (u * v) pt') (rMain (u * v) pt') + 60)
          (.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) built))
          (WMain (u * v) pt') := by
      intro built hB
      obtain ⟨_, middle, base, hQcall, hRcall, hBcall⟩ :=
        FreshSeedMountCm.callbacks hB (QMain (u * v) pt') (rMain (u * v) pt')
      exact retimedMain_replyFits hQcall hRcall hBcall
    have hTab' : ∀ payload,
        RL (BitYSetup.PricedRow (RetimedMainCofinalResumeCm.degree (qF (u * v) pt'))
            (BitYProbeCount.access (RetimedMainCofinalResumeCm.degree (qF (u * v) pt') + 3) + 20))
          [hD.symm ▸ opened.main.leafMain] payload →
        Resident (PMainFam (u * v) pt') (fun i => (PMainFam (u * v) pt' i).form) (fun _ => rfl)
          (fun i => numbers (PMainFam (u * v) pt' i) (LateUniformProbeFamily.width (qF (u * v) pt').N)) (fun _ => rfl) ok
          (RetimedMainCofinalResumeCm.probes (qF (u * v) pt'))
          (SharedProbeTablesCm.degrees (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) payload)
          (SharedProbeTablesCm.proposals (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) payload)
          (SharedProbeTablesCm.coeffs (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) payload)
          (SharedProbeTablesCm.sizes (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) payload)
          (hMainBudgets.L (u * v) pt') (hMainBudgets.V (u * v) pt') :=
      transport_degree hD.symm opened.main.PMain opened.main.leafMain
        (fun d P lf => ∀ payload,
          RL (BitYSetup.PricedRow d (BitYProbeCount.access (d + 3) + 20)) [lf] payload →
          Resident P (fun i => (P i).form) (fun _ => rfl)
            (fun i => numbers (P i) (LateUniformProbeFamily.width (u * v))) (fun _ => rfl) ok
            (RetimedMainCofinalResumeCm.probes (qF (u * v) pt'))
            (SharedProbeTablesCm.degrees (u * v) d payload)
            (SharedProbeTablesCm.proposals (u * v) d payload)
            (SharedProbeTablesCm.coeffs (u * v) d payload)
            (SharedProbeTablesCm.sizes (u * v) d payload)
            (hMainBudgets.L (u * v) pt') (hMainBudgets.V (u * v) pt'))
        (hTab pt')
    have hFe' : ∀ i, BitYProbeCount.fieldPrice (qF (u * v) pt').N (RetimedMainCofinalResumeCm.degree (qF (u * v) pt'))
        (RetimedMainCofinalResumeCm.probes (qF (u * v) pt')) (PMainFam (u * v) pt' i).form
        (numbers (PMainFam (u * v) pt' i) (LateUniformProbeFamily.width (qF (u * v) pt').N)) 220 (hMainBudgets.V (u * v) pt') ≤
        hMainBudgets.B (u * v) pt' :=
      transport_degree hD.symm opened.main.PMain opened.main.leafMain
        (fun d P _ => ∀ i,
          BitYProbeCount.fieldPrice (u * v) d (RetimedMainCofinalResumeCm.probes (qF (u * v) pt'))
            (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) 220 (hMainBudgets.V (u * v) pt') ≤
          hMainBudgets.B (u * v) pt')
        (hFe pt')
    have hSrc' : ∀ i, BitProbePaidCursor.fieldCap (RetimedMainCofinalResumeCm.probes (qF (u * v) pt'))
        (qF (u * v) pt').N (PMainFam (u * v) pt' i).form
        (numbers (PMainFam (u * v) pt' i) (LateUniformProbeFamily.width (qF (u * v) pt').N)) ≤ hMainBudgets.H (u * v) pt' :=
      transport_degree hD.symm opened.main.PMain opened.main.leafMain
        (fun _ P _ => ∀ i,
          BitProbePaidCursor.fieldCap (RetimedMainCofinalResumeCm.probes (qF (u * v) pt')) (u * v)
            (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) ≤ hMainBudgets.H (u * v) pt')
        (hSrc pt')
    exact retimed_main_canonical_exec (qF (u * v) pt') padding column.base.numerator column.base.denominator
      column.base.positive (B column) hBcolEq restPlanMain (hMainRates (u * v) pt') (hMainFields (u * v) pt')
      (wMainStream (u * v) pt') (PMainFam (u * v) pt') ok h64 hDeg2 hCoeff hFit (covers_streamOfList afterA)
      hAddr hSlot hTab' hFe' hSrc' (hEn pt')
  let yMainFn : ∀ N, X N → T := fun N pt =>
    if h : mainCanonProp N pt then h.choose_spec.choose_spec.choose_spec.choose_spec.choose else .nil
  let probeBitsMainFn : ∀ N, X N → List Bool := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.main.wordMain
  let bookMainFam : ∀ N (pt : X N), LateUniformProbeFamily.Tuple (PMainFam N pt) := fun N pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    castTupleND pt.huv ((congrArg nMain pt.huv).trans (hMainDeg N pt).symm) pt.opened.main.PMain pt.opened.main.bookMain
  let leafMainFam : ∀ N (pt : X N), Accepted (RetimedMainCofinalResumeCm.degree (qF N pt)) := fun N pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    (hMainDeg N pt).symm ▸ (pt.huv ▸ pt.opened.main.leafMain)
  let publicDoneFn : ∀ N, X N → Store Compact.Stack Cell := fun N pt =>
    let q := qF N pt
    let n := RetimedMainCofinalResumeCm.degree q
    let h := RetimedMainCofinalResumeCm.height q
    let kIdx := PlannedCompactSetupCm.index q padding
    let j := ScheduledNativeClockCm.packedIndex kIdx N
    let cut := ScheduledNativeClockCm.cutoff kIdx N
    FreshSetupBootCm.configured N j cut (FreshSetupPacketCm.payload N n h 1 (uMainFn N pt)) false
  let midMainFn : ∀ N, X N → List Cell := fun N pt =>
    let q := qF N pt
    let n := RetimedMainCofinalResumeCm.degree q
    let h := RetimedMainCofinalResumeCm.height q
    tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header N h) []) (AddressPoolCm.seed N n (uMainFn N pt)))
  have hMainHtRate : Rate 0 (fun N pt => (RetimedMainCofinalResumeCm.height (qF N pt)).size) :=
    Rate.bits.mono (Eventually.of_forall fun N pt => by
      rw [hMainHeight N pt]; exact Nat.size_le_size (hMMainLe_aux N))
  have hBuiltMainW : Rate 0 (fun N pt => width (uMainFn N pt)) := by
    have hP := WideActualFreshSetupGeometryCm.rate hDegMainRate hMainHtRate
    exact hP.mono (Eventually.of_forall fun N pt =>
      closure_width_le_payload N (RetimedMainCofinalResumeCm.degree (qF N pt))
        (RetimedMainCofinalResumeCm.height (qF N pt)) _)
  have hRowsMainW : Rate 0 (fun N pt => width (AcceptedFieldArchiveCm.cells ([yMainFn N pt]).reverse)) := by
    apply (hWMainRate.add (Rate.c 10)).mono
    exact Eventually.of_forall fun N pt => by
      simp only [List.reverse_singleton]
      change width (.pair (.pair (yMainFn N pt) .nil) .nil) ≤ WMain N pt + 10
      simp only [TreeIO.pair_width, TreeIO.nil_width]
      dsimp only [yMainFn]
      split_ifs with hC
      · have hW : width hC.choose_spec.choose_spec.choose_spec.choose_spec.choose ≤ WMain N pt :=
          hC.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
        omega
      · simp [TreeIO.nil_width]
  let cMainFn : ∀ N, X N → List Bool := fun N pt =>
    if h : mainCanonProp N pt then h.choose ++ probeBitsMainFn N pt else []
  refine ⟨wMainSetup, cMainFn, yMainFn, hWMainSetupRate, hRowsMainW, ?_⟩
  filter_upwards [hMainExecEv, hMainCanonEv] with N hME hMC pt
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  have hMP : mainCanonProp (u * v) pt' := hMC pt'
  obtain ⟨st1, ph1, cMain1, hEx1, _, hCov1, _⟩ := hME pt'
  let hUsedMain := hMP.choose
  let hPBMain := hMP.choose_spec.choose
  let hBkMain := hMP.choose_spec.choose_spec.choose
  let hYMain := hMP.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hMCspec := hMP.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hYeq : yMainFn (u * v) pt' = hYMain := dif_pos hMP
  have hcEq : cMainFn (u * v) pt' = hUsedMain ++ opened.main.wordMain := dif_pos hMP
  obtain ⟨hWordMainLen, hAfterPoolSplit⟩ := exactBits_split (probeFuel (u * v))
    opened.main.afterMainPool opened.main.wordMain opened.main.afterMainProbe opened.main.hMainExact
  have hPBEq : hPBMain = opened.main.wordMain := by
    have hSp : afterA = hUsedMain ++ opened.main.wordMain ++ opened.main.afterMainProbe :=
      hMCspec.2.1.trans ((congrArg (hUsedMain ++ ·) hAfterPoolSplit).trans (List.append_assoc _ _ _).symm)
    have hLen : RetimedMainCofinalResumeCm.fuel (qF (u * v) pt') = opened.main.wordMain.length := by
      rw [hWordMainLen]; rfl
    refine hMCspec.2.2.1.trans ?_
    exact (congrArg (fun bs => BitZFair.readPrefix (RetimedMainCofinalResumeCm.fuel (qF (u * v) pt'))
      (Fair.drop hUsedMain.length (streamOfList bs))) hSp).trans
      (by rw [hLen]; exact readPrefix_streamOfList hUsedMain opened.main.wordMain opened.main.afterMainProbe)
  have hBkEq : hBkMain = some (bookMainFam (u * v) pt') := by
    have hR1 := (congrArg (FreshProbeTapeCm.reader (PMainFam (u * v) pt') ok).read hPBEq).symm.trans hMCspec.2.2.2.1
    have hR2 : (FreshProbeTapeCm.reader (PMainFam (u * v) pt') ok).read opened.main.wordMain =
        some (some (bookMainFam (u * v) pt'), opened.main.tailProbeMain) :=
      castTupleND_read (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.bookMain ok _ _ opened.main.hMainProbeRead
    exact congrArg Prod.fst (Option.some.inj (hR1.symm.trans hR2))
  have hCanonExec : RetimedMainPlannedSetupCm.block.Exec (ScheduledCompactSetupCm.begin (qF (u * v) pt') padding)
      (PlannedCompactSetupCm.store
        (FreshSetupEntryCm.bank (publicDoneFn (u * v) pt')
          (FreshSetupPhaseCm.output
            (RetimedMainNoiseSlotCm.header (σMain (u * v) pt') (u * v) (RetimedMainCofinalResumeCm.degree (qF (u * v) pt'))
              (QMain (u * v) pt') (rMain (u * v) pt') (uMainFn (u * v) pt'))
            (ScanReader.state (probeBitsMainFn (u * v) pt')
              (Wave3GCompactProbeMount.encoded (PMainFam (u * v) pt') (some (bookMainFam (u * v) pt'))) false)
            (LiveSharedPoolCm.archiveRows [yMainFn (u * v) pt'] []))
          (midMainFn (u * v) pt') (Compact.bin 1))
        (ProbeSourceMountCm.saved (qF (u * v) pt')) (ProbeSourceMountCm.finish (qF (u * v) pt')))
      (hUsedMain ++ opened.main.wordMain)
      hMP.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose := by
    change RetimedMainPlannedSetupCm.block.Exec _
      (PlannedCompactSetupCm.store
        (FreshSetupEntryCm.bank (publicDoneFn (u * v) pt')
          (FreshSetupPhaseCm.output _
            (ScanReader.state opened.main.wordMain
              (Wave3GCompactProbeMount.encoded (PMainFam (u * v) pt') (some (bookMainFam (u * v) pt'))) false)
            (LiveSharedPoolCm.archiveRows [yMainFn (u * v) pt'] []))
          _ _) _ _) (hUsedMain ++ opened.main.wordMain) _
    rw [← hPBEq, ← hBkEq, hYeq]
    exact hMCspec.2.2.2.2.2.2.2
  have hCovCanon : Draw.Covers (wMainStream (u * v) pt') 0 (hUsedMain ++ opened.main.wordMain) := by
    rw [← hPBEq]; exact hMCspec.2.2.2.2.2.2.1
  obtain ⟨hOutEq, hCoinsEq⟩ := draw_exec_unique hEx1 hCanonExec hCov1 hCovCanon
  have hAfterMainSplit : afterA = cMainFn (u * v) pt' ++ opened.main.afterMainProbe :=
    hMCspec.2.1.trans ((congrArg (hUsedMain ++ ·) hAfterPoolSplit).trans
      ((List.append_assoc _ _ _).symm.trans (congrArg (· ++ opened.main.afterMainProbe) hcEq.symm)))
  refine ⟨?_, hAfterMainSplit, by rw [hYeq]; exact hMCspec.2.2.2.2.1⟩
  rw [hOutEq, hCoinsEq] at hEx1
  rw [hcEq]
  exact hEx1

/-! ##### Bundle 1b: Main Settled Resident Read (`Rate 0`) -/

theorem stage1_main_bundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k padding : ℕ)
    (hMainBudgets :
      let X := Stage1Point rh grh column privateRates k
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      Stage1ProbeBudgets (X := X)
        (fun N pt => RetimedMainCofinalResumeCm.probes
          (splitQuery column privateRates margin N (pt.huv ▸ pt.pos)))
        (fun N _ => nMain N)
        (fun _ _ => 0)
        (fun N pt =>
          letI : Fact (2 < pt.u) := pt.hu
          letI : Fact (2 < pt.v) := pt.hv
          letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
          letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
          pt.huv ▸ pt.opened.main.PMain)
        ok
        (fun N pt =>
          letI : Fact (2 < pt.u) := pt.hu
          letI : Fact (2 < pt.v) := pt.hv
          letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
          letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
          [.row (pt.huv ▸ pt.opened.main.leafMain)])) :
    let X := Stage1Point rh grh column privateRates k
    ∃ (wMainSetup readPrice : Cost X)
      (cMainFn : ∀ N, X N → List Bool)
      (outSetupFn : ∀ N, X N → Store PrivateThenSetupCm.Setup Cell)
      (mainPhaseFn : ∀ N, X N → Store FreshSetupPhaseCm.Tape Cell)
      (fieldFn : ∀ N, X N → BitTape.Private.Entry.Setting k N)
      (probesMainFn : ∀ N, X N → T)
      (yMainFn : ∀ N, X N → T),
      Rate (15 / 8) wMainSetup ∧
      Rate 0 readPrice ∧
      Rate 0 (fun N pt => width (fieldFn N pt).key) ∧
      ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        let q := qFam rh grh column privateRates margin k N pt
        let n := RetimedMainCofinalResumeCm.degree q
        let h := RetimedMainCofinalResumeCm.height q
        let kIdx := PlannedCompactSetupCm.index q padding
        let j := ScheduledNativeClockCm.packedIndex kIdx N
        let cut := ScheduledNativeClockCm.cutoff kIdx N
        let uMain := T.pair (.lam BitYBaseCalls.initBody)
          (FreshSeedMountCm.config n (WideLiteralFreshSeedCm.actual N n h))
        let publicDone := FreshSetupBootCm.configured N j cut (FreshSetupPacketCm.payload N n h 1 uMain) false
        let mid := tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
          (AddressPoolCm.seed N n uMain))
        let settled := FreshSetupEntryCm.bank publicDone (mainPhaseFn N pt) mid (Compact.bin 1)
        outSetupFn N pt = PlannedCompactSetupCm.store settled
          (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q) ∧
        RetimedMainPlannedSetupCm.block.Exec (ScheduledCompactSetupCm.begin q padding)
          (outSetupFn N pt) (cMainFn N pt) (wMainSetup N pt) ∧
        pt.afterA = cMainFn N pt ++ pt.opened.main.afterMainProbe ∧
        (fieldFn N pt).key = MainSettledSettingCm.carry (fieldFn N pt).data .nil (probesMainFn N pt) ∧
        (fieldFn N pt).s.N = 1 ∧
        (fieldFn N pt).s.Q = pt.opened.main.QMain ∧
        (fieldFn N pt).s.r = pt.opened.main.rMain ∧
        (∃ hn : (fieldFn N pt).s.n = nMain (pt.u * pt.v),
          hn ▸ BitYSetup.Field.Guard.F (fieldFn N pt).s = pt.opened.main.leafMain.field) ∧
        (fieldFn N pt).s.xs = pt.opened.main.leafMain.coefficients ∧
        (fieldFn N pt).bad = MainSettledSettingCm.discriminant (pt.u * pt.v) pt.opened.main.leafMain ∧
        MainSettledAccessorCm.block.Exec
          (CompactSourcePlanCm.bank settled [] [] (tape (MainSettledSettingCm.options k .nil)) [])
          (CompactSourcePlanCm.bank settled (tape (fieldFn N pt).key) [] [] [.bit true])
          (readPrice N pt) ∧
        OutcomeR (pt.u * pt.v) (Strong (nMain (pt.u * pt.v)))
          (.row pt.opened.main.leafMain) (yMainFn N pt) ∧
        mainPhaseFn N pt (.inl (.inr (some false))) =
          tape (RetimedMainNoiseResidentCm.header
            (RetimedMainExactSetupCm.sigma (pt.u * pt.v) (B column)) (pt.u * pt.v)
            (nMain (pt.u * pt.v)) pt.opened.main.QMain pt.opened.main.rMain
            (WideActualFreshSetupGeometryCm.closure (pt.u * pt.v)
              (nMain (pt.u * pt.v)) (MMain (pt.u * pt.v)))) ∧
        mainPhaseFn N pt (.inr none) =
          FieldArchiveDecodeCm.archive ([yMainFn N pt].map fun y => .pair y .nil) ∧
        (∀ i, mainPhaseFn N pt (.inl (.inl i)) =
          ScanReader.state pt.opened.main.wordMain
            (Wave3GCompactProbeMount.encoded pt.opened.main.PMain
              (some pt.opened.main.bookMain)) false i) := by
  intro X
  obtain ⟨wMainSetup, cMainFn, yMainFn, hWMainSetupRate, hRowsMainW, hSetupEv⟩ :=
    stage1_main_setup_bundle rh grh column privateRates margin k padding hMainBudgets
  have hBcolEq : B column = ScheduledThresholdCm.coefficient column.base.numerator column.base.denominator := by
    unfold CofinalPrivateSizeRatesCm.B ScheduledThresholdCm.coefficient; rfl
  let qF := qFam rh grh column privateRates margin k
  have hMainDeg := hMainDeg_eq rh grh column privateRates margin k
  have hMainHeight := hMainHeight_eq rh grh column privateRates margin k
  let QMain : Cost X := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.main.QMain
  let rMain : Cost X := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.main.rMain
  let σMain : Cost X := fun N _ => RetimedMainExactSetupCm.sigma N (B column)
  have hQMainSize : Rate 0 (fun N pt => (QMain N pt).size) := by
    apply Rate.bits.mono
    filter_upwards [eventually_gt_atTop 0] with N _ pt
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    have hQR := WideSetupArchiveWidthRateCm.accepted_addresses (hMMainLe_aux (pt.u * pt.v)) pt.opened.main.hMainAddr
    exact (Nat.size_le_size hQR.1).trans (by rw [pt.huv])
  have hrMainSize : Rate 0 (fun N pt => (rMain N pt).size) := by
    apply Rate.bits.mono
    filter_upwards [eventually_gt_atTop 0] with N _ pt
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    have hQR := WideSetupArchiveWidthRateCm.accepted_addresses (hMMainLe_aux (pt.u * pt.v)) pt.opened.main.hMainAddr
    exact (Nat.size_le_size hQR.2).trans (by rw [pt.huv])
  have hSigMain : Rate 0 (fun N pt => (σMain N pt).size) :=
    sigma_size_rate_stage1 column.base.numerator column.base.denominator column.base.positive (B column) hBcolEq
  have hDegMainRate : Rate 0 (fun N pt => RetimedMainCofinalResumeCm.degree (qF N pt)) := by
    apply Rate.bits.mono
    filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
      (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num)] with N hHalf pt
    rw [hMainDeg N pt]; unfold nMain Wave3GPrivateTenMainInputs.degree; omega
  have hMainHtRate : Rate 0 (fun N pt => (RetimedMainCofinalResumeCm.height (qF N pt)).size) :=
    Rate.bits.mono (Eventually.of_forall fun N pt => by
      rw [hMainHeight N pt]; exact Nat.size_le_size (hMMainLe_aux N))
  let builtMainFn : ∀ N, X N → T := fun N pt =>
    WideLiteralFreshSeedCm.actual N (RetimedMainCofinalResumeCm.degree (qF N pt))
      (RetimedMainCofinalResumeCm.height (qF N pt))
  let uMainFn : ∀ N, X N → T := fun N pt =>
    T.pair (.lam BitYBaseCalls.initBody)
      (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree (qF N pt)) (builtMainFn N pt))
  have hBuiltMainW : Rate 0 (fun N pt => width (uMainFn N pt)) := by
    have hP := WideActualFreshSetupGeometryCm.rate hDegMainRate hMainHtRate
    exact hP.mono (Eventually.of_forall fun N pt =>
      closure_width_le_payload N (RetimedMainCofinalResumeCm.degree (qF N pt))
        (RetimedMainCofinalResumeCm.height (qF N pt)) _)
  let PMainFam : ∀ N (pt : X N), FieldSlot 0 → Proposal N (RetimedMainCofinalResumeCm.degree (qF N pt)) :=
    fun N pt =>
      letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      castFamilyND pt.huv ((congrArg nMain pt.huv).trans (hMainDeg N pt).symm) pt.opened.main.PMain
  let bookMainFam : ∀ N (pt : X N), LateUniformProbeFamily.Tuple (PMainFam N pt) := fun N pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    castTupleND pt.huv ((congrArg nMain pt.huv).trans (hMainDeg N pt).symm) pt.opened.main.PMain pt.opened.main.bookMain
  let leafMainFam : ∀ N (pt : X N), Accepted (RetimedMainCofinalResumeCm.degree (qF N pt)) := fun N pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    (hMainDeg N pt).symm ▸ (pt.huv ▸ pt.opened.main.leafMain)
  let outsMainFam : ∀ N (pt : X N), List (Outcome N (Accepted (RetimedMainCofinalResumeCm.degree (qF N pt)))) :=
    fun N pt => [.row (leafMainFam N pt)]
  let probeBitsMainFn : ∀ N, X N → List Bool := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.main.wordMain
  let publicDoneFn : ∀ N, X N → Store Compact.Stack Cell := fun N pt =>
    let q := qF N pt
    let n := RetimedMainCofinalResumeCm.degree q
    let h := RetimedMainCofinalResumeCm.height q
    let kIdx := PlannedCompactSetupCm.index q padding
    let j := ScheduledNativeClockCm.packedIndex kIdx N
    let cut := ScheduledNativeClockCm.cutoff kIdx N
    FreshSetupBootCm.configured N j cut (FreshSetupPacketCm.payload N n h 1 (uMainFn N pt)) false
  let midMainFn : ∀ N, X N → List Cell := fun N pt =>
    let q := qF N pt
    let n := RetimedMainCofinalResumeCm.degree q
    let h := RetimedMainCofinalResumeCm.height q
    tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header N h) []) (AddressPoolCm.seed N n (uMainFn N pt)))
  obtain ⟨readPrice, fieldFn, hReadPriceRate, hFieldKeyRate, hReadEv⟩ :=
    main_settled_read_rate0 rh grh k σMain
      (fun N pt => RetimedMainCofinalResumeCm.degree (qF N pt)) QMain rMain
      hSigMain hDegMainRate hQMainSize hrMainSize (fun N pt => pt.huv ▸ pt.pos)
      PMainFam bookMainFam leafMainFam builtMainFn (fun N pt => [yMainFn N pt]) probeBitsMainFn
      publicDoneFn midMainFn (fun _ _ => Compact.bin 1) outsMainFam
      (fun _ pt => letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv; pt.opened.main.midMain)
      (fun _ pt => letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv; pt.opened.main.afterMainPool)
      (Eventually.of_forall fun N pt => (WideLiteralFreshSeedCm.build N _ _).1)
      hBuiltMainW
      (Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
          (fun d _ lf => RetimedMainNoisePoolCm.poolRun (σMain (u * v) pt') (baseForm (u * v) d)
            (QMain (u * v) pt') (rMain (u * v) pt') 1 opened.main.midMain =
            some ([.row lf], opened.main.afterMainPool))
          (by
            unfold RetimedMainNoisePoolCm.poolRun
            have hS := opened.main.hMainSlot
            rw [RetimedMainNoiseSlotCm.reader_read] at hS
            rw [hS]; rfl))
      (by
        filter_upwards [hSetupEv] with N hS pt
        exact List.Forall₂.cons (hS pt).2.2 List.Forall₂.nil)
      (Eventually.of_forall fun N pt => by
        simp only [outsMainFam, leafMainFam, List.reverse_singleton, AcceptedFieldArchiveCm.accepted,
          List.filterMap_cons, List.filterMap_nil])
      (Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
          (fun _ P lf => lf.field = (P none).form) (opened.main.hPMainForm none).symm)
      hRowsMainW
      (Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
          (fun d _ lf => ∀ i, (BitYSetup.Field.Guard.read lf.coefficients i).natAbs.size ≤
            allBits (u * v) d (QMain (u * v) pt') (rMain (u * v) pt') (σMain (u * v) pt'))
          (fun i => by
            have hSlot := opened.main.hMainSlot
            rw [RetimedMainNoiseSlotCm.reader_read] at hSlot
            unfold RetimedMainNoiseSlotCm.slotRun at hSlot
            cases hVec : RoughDyadicCoefficientCursor.run (RetimedMainExactSetupCm.sigma (u * v) (B column))
                (u * v).size (nMain (u * v) + 2) opened.main.midMain with
            | none => simp [hVec] at hSlot
            | some p =>
              obtain ⟨xs, tl⟩ := p
              rw [hVec] at hSlot
              simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hSlot
              have hFin := hSlot.1
              unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at hFin
              cases hG : PhysicalFieldSetup.run (N := u * v) opened.main.QMain opened.main.rMain
                  (baseForm (u * v) (nMain (u * v)) opened.main.QMain opened.main.rMain) xs with
              | failed => simp [hG] at hFin
              | factor _ _ => simp [hG] at hFin
              | row F =>
                simp only [hG, Outcome.row.injEq] at hFin
                rw [← hFin]
                obtain ⟨_, _, hLim⟩ := BitYGaussian.vector_out hVec
                exact (hLim i).trans (Nat.le_add_left _ _)))
      (Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
          (fun _ _ lf => ∀ i, (lf.field i).natAbs.size ≤ (u * v).size)
          (fun i => by
            have hC := opened.main.hPMainCoeff none i
            rw [opened.main.hPMainForm none] at hC
            exact Nat.size_le_size hC))
      (by
        filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
          (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num)] with N hH pt
        rw [hMainDeg N pt]
        have h3 : 3 ≤ Wave3GPrivateTenMainInputs.degree N := (ActualFieldDegree.rounding _).2.1
        unfold nMain Wave3GPrivateTenMainInputs.degree at h3 ⊢; omega)
      (Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hMainDeg (u * v) pt').symm opened.main.PMain opened.main.leafMain
          (fun _ P _ => ∀ i j, ((P i).form j).natAbs ≤ u * v) (fun i j => opened.main.hPMainCoeff i j))
  let mainPhaseFn : ∀ N, X N → Store FreshSetupPhaseCm.Tape Cell := fun N pt =>
    FreshSetupPhaseCm.output
      (RetimedMainNoiseSlotCm.header (σMain N pt) N (RetimedMainCofinalResumeCm.degree (qF N pt))
        (QMain N pt) (rMain N pt) (uMainFn N pt))
      (ScanReader.state (probeBitsMainFn N pt)
        (Wave3GCompactProbeMount.encoded (PMainFam N pt) (some (bookMainFam N pt))) false)
      (LiveSharedPoolCm.archiveRows [yMainFn N pt] [])
  let outSetupFn : ∀ N, X N → Store PrivateThenSetupCm.Setup Cell := fun N pt =>
    PlannedCompactSetupCm.store
      (FreshSetupEntryCm.bank (publicDoneFn N pt) (mainPhaseFn N pt) (midMainFn N pt) (Compact.bin 1))
      (ProbeSourceMountCm.saved (qF N pt)) (ProbeSourceMountCm.finish (qF N pt))
  let probesMainFn : ∀ N, X N → T := fun N pt =>
    MainSettledProbeCountCm.countPacket
      (MainSettledProbeCountCm.raw (PMainFam N pt) (bookMainFam N pt))
      (MainSettledProbeCountCm.count (PMainFam N pt))
  refine ⟨wMainSetup, readPrice, cMainFn, outSetupFn, mainPhaseFn, fieldFn, probesMainFn, yMainFn,
    hWMainSetupRate, hReadPriceRate, hFieldKeyRate, ?_⟩
  filter_upwards [hSetupEv, hReadEv] with N hSE hRE pt
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  have hSEp := hSE pt'
  have hREp := hRE pt'
  have hFieldF : ∃ hn : (fieldFn (u * v) pt').s.n = nMain (u * v),
      hn ▸ BitYSetup.Field.Guard.F (fieldFn (u * v) pt').s = opened.main.leafMain.field := by
    obtain ⟨hn0, hF0⟩ := hREp.2.2.2.2.1
    dsimp only [leafMainFam] at hF0
    have hTmp : ∀ d (hd : d = nMain (u * v)) (hn : (fieldFn (u * v) pt').s.n = d),
        hn ▸ BitYSetup.Field.Guard.F (fieldFn (u * v) pt').s = (hd.symm ▸ opened.main.leafMain).field →
        ∃ hn' : (fieldFn (u * v) pt').s.n = nMain (u * v),
          hn' ▸ BitYSetup.Field.Guard.F (fieldFn (u * v) pt').s = opened.main.leafMain.field := by
      rintro _ rfl hn hF; exact ⟨hn, hF⟩
    exact hTmp _ (hMainDeg (u * v) pt') hn0 hF0
  have hFieldXs : (fieldFn (u * v) pt').s.xs = opened.main.leafMain.coefficients := by
    have h0 := hREp.2.2.2.2.2.1
    dsimp only [leafMainFam] at h0
    have hTmp : ∀ d (hd : d = nMain (u * v)),
        (fieldFn (u * v) pt').s.xs = (hd.symm ▸ opened.main.leafMain).coefficients →
        (fieldFn (u * v) pt').s.xs = opened.main.leafMain.coefficients := by
      rintro _ rfl h; exact h
    exact hTmp _ (hMainDeg (u * v) pt') h0
  have hFieldBad : (fieldFn (u * v) pt').bad = MainSettledSettingCm.discriminant (u * v) opened.main.leafMain := by
    have h0 := hREp.2.2.2.2.2.2.1
    dsimp only [leafMainFam] at h0
    have hTmp : ∀ d (hd : d = nMain (u * v)),
        (fieldFn (u * v) pt').bad = MainSettledSettingCm.discriminant (u * v) (hd.symm ▸ opened.main.leafMain) →
        (fieldFn (u * v) pt').bad = MainSettledSettingCm.discriminant (u * v) opened.main.leafMain := by
      rintro _ rfl h; exact h
    exact hTmp _ (hMainDeg (u * v) pt') h0
  have hYMainRel : OutcomeR (u * v) (Strong (nMain (u * v))) (.row opened.main.leafMain) (yMainFn (u * v) pt') := by
    have h0 := hSEp.2.2
    have hTmp : ∀ d (hd : d = nMain (u * v)),
        OutcomeR (u * v) (Strong d) (.row (hd.symm ▸ opened.main.leafMain)) (yMainFn (u * v) pt') →
        OutcomeR (u * v) (Strong (nMain (u * v))) (.row opened.main.leafMain) (yMainFn (u * v) pt') := by
      rintro _ rfl h; exact h
    exact hTmp _ (hMainDeg (u * v) pt') h0
  have hMainHdr : mainPhaseFn (u * v) pt' (.inl (.inr (some false))) =
      tape (RetimedMainNoiseResidentCm.header
        (RetimedMainExactSetupCm.sigma (u * v) (B column)) (u * v)
        (nMain (u * v)) opened.main.QMain opened.main.rMain
        (WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) (MMain (u * v)))) := by
    change tape (RetimedMainNoiseResidentCm.header
      (RetimedMainExactSetupCm.sigma (u * v) (B column)) (u * v)
      (RetimedMainCofinalResumeCm.degree (qF (u * v) pt')) opened.main.QMain opened.main.rMain
      (WideActualFreshSetupGeometryCm.closure (u * v)
        (RetimedMainCofinalResumeCm.degree (qF (u * v) pt'))
        (RetimedMainCofinalResumeCm.height (qF (u * v) pt')))) = _
    rw [hMainDeg (u * v) pt', hMainHeight (u * v) pt']
  have hMainArch : mainPhaseFn (u * v) pt' (.inr none) =
      FieldArchiveDecodeCm.archive ([yMainFn (u * v) pt'].map fun y => .pair y .nil) := by
    change LiveSharedPoolCm.archiveRows [yMainFn (u * v) pt'] [] = _
    simp [LiveSharedPoolCm.archiveRows, LiveSharedPoolCm.entry, FieldArchiveDecodeCm.archive]
  have hMainScan : ∀ i, mainPhaseFn (u * v) pt' (.inl (.inl i)) =
      ScanReader.state opened.main.wordMain
        (Wave3GCompactProbeMount.encoded opened.main.PMain (some opened.main.bookMain)) false i := by
    intro i
    change ScanReader.state opened.main.wordMain
      (Wave3GCompactProbeMount.encoded (PMainFam (u * v) pt') (some (bookMainFam (u * v) pt'))) false i = _
    have hEncEq : ∀ d (hd : d = nMain (u * v)),
        Wave3GCompactProbeMount.encoded (castFamilyND rfl hd.symm opened.main.PMain)
          (some (castTupleND rfl hd.symm opened.main.PMain opened.main.bookMain)) =
        Wave3GCompactProbeMount.encoded opened.main.PMain (some opened.main.bookMain) := by
      rintro _ rfl; rfl
    exact congrArg (fun enc => ScanReader.state opened.main.wordMain enc false i)
      (hEncEq _ (hMainDeg (u * v) pt'))
  exact ⟨rfl, hSEp.1, hSEp.2.1, hREp.1, hREp.2.1, hREp.2.2.1, hREp.2.2.2.1,
    hFieldF, hFieldXs, hFieldBad, hREp.2.2.2.2.2.2.2, hYMainRel, hMainHdr, hMainArch, hMainScan⟩


end Wave3GConcreteGoldenStage1Cm
