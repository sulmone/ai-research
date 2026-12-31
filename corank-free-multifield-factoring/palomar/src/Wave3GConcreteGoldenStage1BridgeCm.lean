/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1Cm
public import Wave3GConcreteGoldenStage2ReadyCm
public import Wave3GConcreteAdmittedUnpackCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all CofinalMainSourcePortsCm
import all PrivateThenSetupCm
import all PrivateStationMountCm
import all PlannedPrivateEntryCm
import all NumericPrivateOversampleEntryCm
import all PrivateSharedBootCm

public section

/-! Pure Stage-1 bridge module packaging `Wave3GConcreteGoldenStage1Cm.stage1_golden_opening`
for direct consumption by `Stage1ClearDBundle`, `Stage34ExecInstBundle`, `concreteBodyOfOpened`,
and `Stage12ToStage3Bridge` — with zero external hypotheses (`SplitPlan` + `A = 1` + `clearSourceD`). -/
noncomputable section
namespace Wave3GConcreteGoldenStage1BridgeCm

open Filter Real IntegerInputScales BitTape BitXCode BitYCost BitYBackend
open BitTape.TreeIO (tape state width)
open BitTape.Private.Entry (Setting)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR baseForm)
open KalaiCompositeRow (Classes classEquiv)
open CofinalIdealWinningFloorCm (Seeded)
open Wave3GPrivateTenCenteredVisit (raw)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off)
open CofinalOversampleProductionObservedCm (source privateOut)
open Wave3GConcreteOpeningWiringCm (nMain MMain nGrp MGrp nWide MWide groupOutcomes
  SetupScales SetupOpened)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan Stage1Point stage1_golden_opening)
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 178000
set_option linter.style.haveILetI false

/-- Exact non-`.d` stack identity bridging Stage 1's `FreshSetupBootCm.configured` directly to
Stage 2's `compactIn_of_outPrelude_clearD` and `stage2_concrete_exec_from_prelude_clearD`. -/
theorem stage1_configured_nonD_eq_setup (N idx cut : ℕ) (payload : T) :
    ∀ p : Compact.Stack, p ≠ .d →
      FreshSetupBootCm.configured N idx cut payload false p =
        Compact.setup (Compact.bin N) (Compact.bin idx) (Compact.bin cut) [] [] [] p := by
  intro p hp
  have hFlag0 : Compact.bin 0 = [] := by
    have hs := Compact.bin_len 0
    rw [Nat.size_zero] at hs
    exact List.length_eq_zero_iff.mp hs
  cases p with
  | d => exact (hp rfl).elim
  | x => rfl
  | j => rfl
  | f => rfl
  | clock => rfl
  | flag =>
    change Compact.bin (Bool.toNat false) = []
    exact hFlag0

/-- Direct `OutcomeR N (Strong n)` witness for any single accepted field `leaf : Accepted n`
via `WideLiteralSetupArchiveCm.rowTree`. -/
theorem stage1_outcomeR_row_of_accepted (N : ℕ) {n : ℕ} (leaf : Accepted n) :
    OutcomeR N (Strong n) (.row leaf)
      (WideLiteralSetupArchiveCm.rowTree leaf.Q leaf.r leaf.coefficients leaf.field) := by
  have hTree : ∀ xs : List (Option ℤ), RL (RO RI) xs (BitYSetup.Field.Guard.tree xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      cases a with
      | none => exact ⟨.nil, BitYSetup.Field.Guard.tree tl, rfl, rfl, ih⟩
      | some z => exact ⟨.pair (integer z) .nil, BitYSetup.Field.Guard.tree tl, rfl, ⟨integer z, rfl, rfl⟩, ih⟩
  exact ⟨rfl, ⟨⟨rfl, rfl, hTree leaf.coefficients, BitYSetup.Field.value leaf.field, trivial⟩,
    BitYSetup.Field.read leaf.field⟩, trivial⟩

/-- `MainParentChildIncidences.tapeForm Q r f xs` is a pure additive shift of `f`, hence
injective in the base form `f`. -/
theorem tapeForm_injective_base {n : ℕ} (Q r : ℕ) (xs : List (Option ℤ))
    {f₁ f₂ : FieldIncidences.Form (n + 2)}
    (h : MainParentChildIncidences.tapeForm Q r f₁ xs =
      MainParentChildIncidences.tapeForm Q r f₂ xs) : f₁ = f₂ := by
  funext i
  have hi := congrFun h i
  unfold MainParentChildIncidences.tapeForm FifthIncoming.sampledForm at hi
  linarith

/-- From `RetimedMainNoiseSlotCm.reader ... = some (.row leaf, _)`, `leaf.field` equals
`MainParentChildIncidences.tapeForm leaf.Q leaf.r (baseForm N n leaf.Q leaf.r) leaf.coefficients`. -/
private theorem main_leaf_field_eq_tapeForm {N n Q r σ : ℕ} [NeZero N]
    {leaf : Accepted n} {mid tail : List Bool}
    (hSlot : (RetimedMainNoiseSlotCm.reader σ N n Q r).read mid = some (.row leaf, tail)) :
    leaf.Q = Q ∧ leaf.r = r ∧
      leaf.field = MainParentChildIncidences.tapeForm leaf.Q leaf.r
        (baseForm N n leaf.Q leaf.r) leaf.coefficients := by
  have hPool : RetimedMainNoisePoolCm.poolRun (N := N) σ (baseForm N n) Q r 1 mid = some ([.row leaf], tail) := by
    unfold RetimedMainNoisePoolCm.poolRun
    rw [RetimedMainNoiseSlotCm.reader_read] at hSlot
    rw [hSlot]; rfl
  obtain ⟨hQ, hR, hValid⟩ := RetimedMainNoisePoolCm.pool_rows hPool leaf List.mem_cons_self
  refine ⟨hQ, hR, ?_⟩
  rw [hQ, hR]
  exact hValid.coefficients

/-- Eventually `16 ≤ Wave3GPrivateTenMainInputs.fieldHeight N`. -/
private theorem main_fieldHeight_eventually_ge_16 :
    ∀ᶠ N : ℕ in atTop, 16 ≤ Wave3GPrivateTenMainInputs.fieldHeight N := by
  have hPos : (0 : ℝ) < Wave3GPrivateTenMainInputs.δ := by
    unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num
  have hScale := AuxiliaryPrintedScales.heightScale Wave3GPrivateTenMainInputs.δ hPos
  have hHalf : (0 : ℝ) < (1 / Wave3GPrivateTenMainInputs.δ) / 2 := by positivity
  have hEv1 := hScale.eventually (lt_mem_nhds (half_lt_self (one_div_pos.mpr hPos)))
  have hEv2 := FifthOwnRationalPopulation.workTop.eventually_gt_atTop
    (Real.log 16 / ((1 / Wave3GPrivateTenMainInputs.δ) / 2))
  have hEv3 := FifthOwnRationalPopulation.workTop.eventually_gt_atTop 0
  filter_upwards [hEv1, hEv2, hEv3] with N h1 h2 hW
  have hLogGt : Real.log 16 < Real.log (AuxiliaryPrintedScales.height Wave3GPrivateTenMainInputs.δ N : ℝ) := by
    have hA : Real.log 16 < ((1 / Wave3GPrivateTenMainInputs.δ) / 2) * FifthOwnRationalPopulation.workScale N := by
      have := (div_lt_iff₀ hHalf).mp h2
      linarith
    have hB : ((1 / Wave3GPrivateTenMainInputs.δ) / 2) * FifthOwnRationalPopulation.workScale N <
        Real.log (AuxiliaryPrintedScales.height Wave3GPrivateTenMainInputs.δ N : ℝ) :=
      (lt_div_iff₀ hW).mp h1
    linarith
  have hLog16Pos : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  have hHPos : 0 < AuxiliaryPrintedScales.height Wave3GPrivateTenMainInputs.δ N := by
    by_contra h0
    have hEq0 : AuxiliaryPrintedScales.height Wave3GPrivateTenMainInputs.δ N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hEq0, Nat.cast_zero, Real.log_zero] at hLogGt
    linarith
  have hCast : (16 : ℝ) < (AuxiliaryPrintedScales.height Wave3GPrivateTenMainInputs.δ N : ℝ) := by
    have hExp := Real.exp_lt_exp.mpr hLogGt
    rwa [Real.exp_log (by norm_num), Real.exp_log (Nat.cast_pos.mpr hHPos)] at hExp
  change 16 ≤ AuxiliaryPrintedScales.height Wave3GPrivateTenMainInputs.δ N
  exact Nat.le_of_lt (Nat.cast_lt.mp hCast)

/-- Complete Stage-1 bridge bundle exposing:
1. All fields of `Stage1ClearDBundle` (with `SameMainField` components against
   `CofinalMainTotalSampleSettingCm.total` and `clearSourceD` feed + `hWideSourcesIndep`),
2. All Stage-1 archive `OutcomeR` witnesses for `Stage34ExecInstBundle` / `concreteBodyOfOpened`
   (`MMainSeed, MWideSeed, MGrpSeed, outsMain, rowsMain, outsWide, rowsWide, outsGrp, rowsGrp`),
3. All Stage-1 stage tapes (`mainPhase, grpTape, wideTape, outWide`) and port equations on
   `outPreludeOf h` for Stage 3 (`Stage12ToStage3Bridge`). -/
structure Stage1BridgeData
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (wFirst wGrouped wPrelude wFeed : ℕ) where
  -- Stage-1 ClearD core fields (matching `Stage1ClearDBundle`)
  qSplit : ProbePlanNumbersCm.Query
  hqN : qSplit.N = u * v
  pStock : CofinalAuxInputCm.Plan
  headBand : ScaleBandJobCm.Spec
  restBands : List ScaleBandJobCm.Spec
  hDesc : column.descending = headBand :: restBands
  firstJob : CorrectedRuntimeBandQueueCm.Job
  restJobs : List CorrectedRuntimeBandQueueCm.Job
  hJobs : ExactAuxJobListCm.jobs pStock.numeric pStock.bands = firstJob :: restJobs
  cFirst : List Bool
  cGrouped : List Bool
  cPrelude : List Bool
  hAfterSplit : letI : NeZero (u * v) := ⟨pos.ne'⟩
    afterA = (cFirst ++ cGrouped ++ cPrelude) ++ setupOut.wide.afterWideProbe
  cPlan : RetimedMainCallbackCm.Plan qSplit.N
  aKey : Setting k qSplit.N
  tag : T
  levels : T
  probes : T
  mounted : MainActualResidentDispatchCm.Bound cPlan aKey tag levels probes
  geom : MainHybridParityCm.Geometry aKey
  -- Exact 6 components of `SameMainField (hqN ▸ aKey) (CofinalMainTotalSampleSettingCm.total ...)`
  aKey_n_eq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    (hqN ▸ aKey).s.n =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.n
  aKey_Q_eq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    (hqN ▸ aKey).s.Q =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.Q
  aKey_r_eq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    (hqN ▸ aKey).s.r =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.r
  aKey_f_eq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    aKey_n_eq ▸ (hqN ▸ aKey).s.f =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.f
  aKey_xs_eq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    (hqN ▸ aKey).s.xs =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.xs
  aKey_bad_eq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    (hqN ▸ aKey).bad =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).bad
  hPlanEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    (hqN ▸ cPlan) = MainRetimedMarkedReserveCm.plan (u * v) (B column)
  -- History-indexed Stage-1 stores
  outSetup : Store PrivateThenSetupCm.Setup Cell
  outAux : Store GroupedAuxAfterMainCm.Aux Cell
  outWide : Store CofinalGroupedAndWideCm.Wide Cell
  mainPhase : Store FreshSetupPhaseCm.Tape Cell
  grpTape : Store GroupedAuxProbeMountCm.Tape Cell
  wideTape : Store FreshAuxProbeMountCm.Tape Cell
  outFirstOf : CofinalPrivateHistoryPlanCm.History → Store PrivateThenSetupCm.Tape Cell
  outGroupedOf : CofinalPrivateHistoryPlanCm.History → Store GroupedAuxAfterMainCm.Tape Cell
  outPreludeOf : CofinalPrivateHistoryPlanCm.History → Store CofinalGroupedAndWideCm.Tape Cell
  hWideSourcesIndep : ∀ h : CofinalPrivateHistoryPlanCm.History,
    let mA := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore
        (CofinalMainResidentFeedCm.clearSourceD (outPreludeOf hA))
        qSplit.N firstJob.lower firstJob.upper 0 aKey.key [])
      (tape aKey.key) (tape (BandLowerDependenciesCm.bounds firstJob.lower firstJob.upper))
    let mH := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore
        (CofinalMainResidentFeedCm.clearSourceD (outPreludeOf h))
        qSplit.N firstJob.lower firstJob.upper 0 aKey.key [])
      (tape aKey.key) (tape (BandLowerDependenciesCm.bounds firstJob.lower firstJob.upper))
    let sA := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) mA
    let sH := overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) mH
    sH (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
      sA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
    sH (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
      sA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
    sH CofinalWidePortsMountCm.savedAt = sA CofinalWidePortsMountCm.savedAt
  hExecH : ∀ h : CofinalPrivateHistoryPlanCm.History,
    let start := source privateRates k pos
    let outPriv := privateOut column privateRates margin k pos (classEquiv.symm x.1) h
    let outFirst := outFirstOf h
    let outGrouped := outGroupedOf h
    let outPrelude := outPreludeOf h
    firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst ∧
    groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped ∧
    preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude ∧
    CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start) outPrelude)) = true ∧
    CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart start) outPrelude)
      (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD outPrelude)
        aKey.key firstJob.lower firstJob.upper []) wFeed ∧
    outPrelude CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved qSplit) ∧
    outPrelude (.inl (GroupedAuxAfterMainCm.entryPort CofinalHistoryJobsMountCm.groupBands)) =
      tape (CofinalAuxInputCm.output pStock).left ∧
    outPrelude (CofinalMainSignedMountCm.capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream
        (h.rows.take (PrivateOversamplePortsCm.ceiling
          (privateQuery privateRates (u * v) pos)))).reverse ∧
    outPrelude (CofinalMainSignedMountCm.capPort (.inr .minimum)) =
      Compact.bin (Wave3GPrivateTenRows32.target (u * v)
        (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))) ∧
    (∀ p : Compact.Stack, p ≠ .d →
      outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p)) =
        Compact.setup (Compact.bin (u * v))
          (Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
          (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))) [] [] [] p)
  -- Additional Stage-3 tape & geometry equalities on `outPreludeOf h`
  hOutWideGeom : outWide WideDirectContextWireCm.geometryAt =
    tape (FreshSetupPacketCm.payload (u * v) (CofinalWideNumericCm.level qSplit)
      (CofinalWideNumericCm.height qSplit) 1
      (WideEnumeratedSetupReceiptCm.closure (CofinalWideNumericCm.level qSplit)
        (WideLiteralFreshSeedCm.actual (u * v)
          (CofinalWideNumericCm.level qSplit) (CofinalWideNumericCm.height qSplit))))
  hPhasePortH : ∀ h i, outPreludeOf h (CofinalMainSignedMountCm.phasePort i) = mainPhase i
  hGrpTapePortH : ∀ h i, outPreludeOf h (.inl (GroupedAuxAfterMainCm.entryPort
    (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)))) = grpTape i
  hWideTapePortH : ∀ h i, outPreludeOf h (CofinalGroupedAndWideCm.widePort
    (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))) = wideTape i
  -- Stage-1 archive `OutcomeR` witnesses (for `Stage34ExecInstBundle` & `concreteBodyOfOpened`)
  MMainSeed : ℕ
  MWideSeed : ℕ
  MGrpSeed : ℕ
  outsMain : List (Outcome (u * v) (Accepted (nMain (u * v))))
  rowsMain : List T
  outsWide : List (Outcome (u * v) (Accepted (nWide (B column) (u * v))))
  rowsWide : List T
  outsGrp : List (Outcome (u * v) (Accepted (nGrp (u * v))))
  rowsGrp : List T
  hTypedMain : List.Forall₂ (OutcomeR (u * v) (Strong (nMain (u * v)))) outsMain rowsMain
  hAccMain : letI : NeZero (u * v) := ⟨pos.ne'⟩
    AcceptedFieldArchiveCm.accepted outsMain = [setupOut.main.leafMain]
  hTypedWide : List.Forall₂ (OutcomeR (u * v) (Strong (nWide (B column) (u * v)))) outsWide rowsWide
  hAccWide : letI : NeZero (u * v) := ⟨pos.ne'⟩
    AcceptedFieldArchiveCm.accepted outsWide = [setupOut.wide.leafWide]
  hWideArchiveTape : wideTape (.inl (.inr none)) = FieldArchiveDecodeCm.archive (rowsWide.map fun y => .pair y .nil)
  hWideScanTape : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ i, wideTape (.inl (.inl (.inl i))) =
      ScanReader.state setupOut.wide.wordWide
        (Wave3GCompactProbeMount.encoded setupOut.wide.PWide (some setupOut.wide.bookWide)) false i
  hTypedGrp : List.Forall₂ (OutcomeR (u * v) (Strong (nGrp (u * v)))) outsGrp rowsGrp
  hAccGrp : letI : NeZero (u * v) := ⟨pos.ne'⟩
    AcceptedFieldArchiveCm.accepted outsGrp =
      setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp
  hGrpArchiveTape : grpTape (GroupedAuxProbeMountCm.basePort (.inr none)) =
    FieldArchiveDecodeCm.archive (rowsGrp.map fun y => .pair y .nil)
  hGrpScanTape : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ i, grpTape (GroupedAuxProbeMountCm.basePort (.inl (.inl i))) =
      ScanReader.state setupOut.groupedProbe.wordGrp
        (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)) false i
  -- Appended Stage-1 header, Main archive/scan, Wide geometry port, and Private shared-boot port equalities
  hMainHdr : mainPhase (.inl (.inr (some false))) =
    tape (RetimedMainNoiseResidentCm.header
      (RetimedMainExactSetupCm.sigma (u * v) (B column)) (u * v)
      (nMain (u * v)) setupOut.main.QMain setupOut.main.rMain
      (WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) (MMain (u * v))))
  hMainArch : mainPhase (.inr none) =
    FieldArchiveDecodeCm.archive (rowsMain.map fun y => .pair y .nil)
  hMainScanTape : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ i, mainPhase (.inl (.inl i)) =
      ScanReader.state setupOut.main.wordMain
        (Wave3GCompactProbeMount.encoded setupOut.main.PMain (some setupOut.main.bookMain)) false i
  QN : ℕ
  rN : ℕ
  hGrpHdr : grpTape (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
    tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) QN rN
      (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v))))
  QW : ℕ
  rW : ℕ
  hWideHdr : wideTape (.inl (.inl (.inr (some false)))) =
    tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nWide (B column) (u * v)) QW rW
      (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v))))
  hWideGeomPortH : ∀ h : CofinalPrivateHistoryPlanCm.History,
    outPreludeOf h (CofinalGroupedAndWideCm.widePort WideDirectContextWireCm.geometryAt) =
      outWide WideDirectContextWireCm.geometryAt
  hBootPortH : ∀ h : CofinalPrivateHistoryPlanCm.History,
    outPreludeOf h (CofinalMainSignedMountCm.capPort (.inl (.inl (.inl .boot)))) =
      tape (PrivateSharedBootCm.model
        (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw (privateQuery privateRates (u * v) pos)))
        PrivatePlanInputCm.caps (classEquiv.symm x.1))

/-- Ready-to-plug Stage-1 eventual bridge: under the `IdealFloorData` room hypotheses, produces
`Rate (15 / 8)` setup work bounds `wFirst, wGrouped, wPrelude` and `Rate 0` feed bound `wFeed`
on `Stage1Point`, and eventually constructs a complete `Stage1BridgeData` for every concrete
`SetupOpened` instance `(u, v, odd, pos, s, hSc, x, hA, afterA, setupOut)` with `u * v = N`. -/
theorem stage1_clearD_and_archives_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k padding : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve) (mSmall : (margin : ℝ) ≤ 1 / 10000)
    (k15 : 15 ≤ k)
    (hk : k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding)
    (hgen : gen k = g)
    (colEq : value column.base = room.common)
    (colSlack : value column.slack = z)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (descEq : column.descending = room.parameters.descending)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (algColEq : column.algebraic = room.parameters.algebraic)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < CofinalScheduledWinsCm.coefficient k) :
    let X := Stage1Point rh grh column privateRates k
    ∃ (wFirst wGrouped wPrelude wFeed : Cost X),
      Rate (15 / 8) wFirst ∧
      Rate (15 / 8) wGrouped ∧
      Rate (15 / 8) wPrelude ∧
      Rate 0 wFeed ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] (huv : u * v = N)
          (odd : Odd (u * v)) (pos : 0 < u * v)
          (s : ConcreteSetup rh grh column privateRates margin k odd pos)
          (hSc : SetupScales rh grh column k (u * v))
          (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
            (s.toAdmitted.before + s.toAdmitted.fresh))
          (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
          (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA),
          let pt : X N := ⟨u, v, ‹_›, ‹_›, huv, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
            hSc, x, hA, afterA, setupOut⟩
          Nonempty (Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
            (wFirst N pt) (wGrouped N pt) (wPrelude N pt) (wFeed N pt)) := by
  intro X
  obtain ⟨headBand, restBands, wFirst, wGrouped, wPrelude, wFeed, hDesc,
      hWFirst, hWGrouped, hWPrelude, hWFeed, hEv⟩ :=
    stage1_golden_opening rh grh room column privateRates z margin k padding
      zp zSmall mp mr mSmall k15 hk hgen colEq colSlack privateSlack marginBase
      descEq auxColEq algColEq hclock
  refine ⟨wFirst, wGrouped, wPrelude, wFeed, hWFirst, hWGrouped, hWPrelude, hWFeed, ?_⟩
  filter_upwards [hEv, main_fieldHeight_eventually_ge_16] with N hStage1 hHt16
  intro u v hu hv huv odd pos s hSc x hA afterA setupOut
  subst huv
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
    hSc, x, hA, afterA, setupOut⟩
  obtain ⟨cFirst, cGrouped, cPrelude, outSetup, outAux, outWide, mainPhase, grpTape, wideTape,
      field, probes, hAfterSplit, hFieldKey, hFieldSN, hFieldQ, hFieldR, ⟨hnField, hFieldGuardF⟩,
      hFieldXs, hFieldBad, hAuxBands, ⟨yMain, hYMainRel, hMainHdr, hMainArch, hMainScan⟩,
      ⟨grpRows, hGrpRows, hGrpArch, hGrpScan, hGrpHdr⟩,
      ⟨wideRaw, hWideRaw, hWideArch, hWideScan, hWideHdr⟩, hWideGeom, hBound, hWideIndep, hExecAll⟩ :=
    hStage1 pt
  let qSplit := splitQuery column privateRates margin (u * v) pos
  let pStock := stockAuxPlan column margin (u * v) pos
  let firstJob := ExactAuxJobCodecCm.job pStock.numeric headBand
  let restJobs := restBands.map (ExactAuxJobCodecCm.job pStock.numeric)
  have hJobs : ExactAuxJobListCm.jobs pStock.numeric pStock.bands = firstJob :: restJobs := by
    change (column.descending).map (ExactAuxJobCodecCm.job pStock.numeric) = _
    rw [hDesc]; rfl
  let sLvl := MainCofinalLevelMountCm.query qSplit
    column.base.numerator column.base.denominator column.base.positive column.baseBound
  let cPlan := MainRetimedMarkedReserveCm.plan qSplit.N (MainLevelTapeNumbersCm.B sLvl)
  let aKey := CofinalMainCorrectedKeyCm.installed qSplit
    column.base.numerator column.base.denominator column.base.positive column.baseBound field probes
  let drivers := CofinalMainCorrectedKeyCm.selectors qSplit
    column.base.numerator column.base.denominator column.base.positive column.baseBound
  have hGeom : MainHybridParityCm.Geometry aKey := by
    refine ⟨?_, ?_, hHt16⟩
    · change field.s.Q ∈ FifthIncoming.fieldPrimes (Wave3GPrivateTenMainInputs.fieldHeight (u * v))
      rw [hFieldQ]; exact setupOut.main.hQMain
    · change field.s.r ∈ FifthIncoming.offsets (Wave3GPrivateTenMainInputs.fieldHeight (u * v))
      rw [hFieldR]; exact setupOut.main.hrMain
  -- Prove the 6 `SameMainField` equalities against `CofinalMainTotalSampleSettingCm.total`
  obtain ⟨hLeafQ, hLeafR, hLeafField⟩ := main_leaf_field_eq_tapeForm setupOut.main.hMainSlot
  have haKeyN : aKey.s.n =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.n := hnField
  have haKeyQ : aKey.s.Q =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.Q := by
    change field.s.Q = setupOut.main.leafMain.Q
    rw [hFieldQ, hLeafQ]
  have haKeyR : aKey.s.r =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.r := by
    change field.s.r = setupOut.main.leafMain.r
    rw [hFieldR, hLeafR]
  have haKeyXs : aKey.s.xs =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.xs := hFieldXs
  have haKeyF : haKeyN ▸ aKey.s.f =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).s.f := by
    change hnField ▸ field.s.f = baseForm (u * v) (nMain (u * v)) setupOut.main.leafMain.Q setupOut.main.leafMain.r
    apply tapeForm_injective_base setupOut.main.leafMain.Q setupOut.main.leafMain.r setupOut.main.leafMain.coefficients
    rw [← hLeafField]
    have hGuardEq : MainParentChildIncidences.tapeForm setupOut.main.leafMain.Q setupOut.main.leafMain.r
        (hnField ▸ field.s.f) setupOut.main.leafMain.coefficients =
        hnField ▸ BitYSetup.Field.Guard.F field.s := by
      have hQ1 : setupOut.main.leafMain.Q = field.s.Q := by rw [hFieldQ, hLeafQ]
      have hR1 : setupOut.main.leafMain.r = field.s.r := by rw [hFieldR, hLeafR]
      rw [hQ1, hR1, ← hFieldXs]
      rcases field with ⟨_, _, ⟨_, fn, fQ, fr, ff, _, fxs, _, _, _, _, _, _⟩, _, _⟩
      dsimp only at hnField ⊢
      subst hnField
      rfl
    rw [hGuardEq]
    exact hFieldGuardF
  have haKeyBad : aKey.bad =
      (CofinalMainTotalSampleSettingCm.total (k := k) rh
        (Link1AcceptedClosure.production_character_grh grh) s.hgood .nil .nil
        ⟨(CofinalMainPoolLawCm.raw setupOut.main.leafMain).1,
         (CofinalMainPoolLawCm.raw setupOut.main.leafMain).2⟩).bad := by
    change field.bad = MainSettledSettingCm.discriminant (u * v)
      (CofinalMainTotalSampleSettingCm.leafFor (u * v) (nMain (u * v))
        setupOut.main.leafMain.Q setupOut.main.leafMain.r setupOut.main.leafMain.coefficients)
    have hLeafEq : CofinalMainTotalSampleSettingCm.leafFor (u * v) (nMain (u * v))
        setupOut.main.leafMain.Q setupOut.main.leafMain.r setupOut.main.leafMain.coefficients =
        setupOut.main.leafMain := by
      cases lf : setupOut.main.leafMain with
      | mk lQ lr lxs lfld =>
        have hF' := hLeafField
        rw [lf] at hF'
        unfold CofinalMainTotalSampleSettingCm.leafFor
        exact congrArg (RoughInitializedSetupPacket.Accepted.mk lQ lr lxs) hF'.symm
    rw [hLeafEq]
    exact hFieldBad
  let outFirstOf : CofinalPrivateHistoryPlanCm.History → Store PrivateThenSetupCm.Tape Cell := fun h =>
    overlay setupLink (PrivateThenSetupCm.bank
      (privateOut column privateRates margin k pos (classEquiv.symm x.1) h) (fun _ => [])) outSetup
  let outGroupedOf : CofinalPrivateHistoryPlanCm.History → Store GroupedAuxAfterMainCm.Tape Cell := fun h =>
    overlay aux (GroupedAuxAfterMainCm.bank (outFirstOf h)) outAux
  let outPreludeOf : CofinalPrivateHistoryPlanCm.History → Store CofinalGroupedAndWideCm.Tape Cell := fun h =>
    overlay wide (CofinalGroupedAndWideCm.bank (outGroupedOf h)) outWide
  exact ⟨{
    qSplit := qSplit
    hqN := rfl
    pStock := pStock
    headBand := headBand
    restBands := restBands
    hDesc := hDesc
    firstJob := firstJob
    restJobs := restJobs
    hJobs := hJobs
    cFirst := cFirst
    cGrouped := cGrouped
    cPrelude := cPrelude
    hAfterSplit := hAfterSplit
    cPlan := cPlan
    aKey := aKey
    tag := drivers.1
    levels := drivers.2
    probes := MainResidentFloorDispatchCm.stored
      (MainRetimedMarkedReserveCm.plan qSplit.N (MainLevelTapeNumbersCm.B sLvl)) probes
    mounted := hBound
    geom := hGeom
    aKey_n_eq := haKeyN
    aKey_Q_eq := haKeyQ
    aKey_r_eq := haKeyR
    aKey_f_eq := haKeyF
    aKey_xs_eq := haKeyXs
    aKey_bad_eq := haKeyBad
    hPlanEq := rfl
    outSetup := outSetup
    outAux := outAux
    outWide := outWide
    mainPhase := mainPhase
    grpTape := grpTape
    wideTape := wideTape
    outFirstOf := outFirstOf
    outGroupedOf := outGroupedOf
    outPreludeOf := outPreludeOf
    hWideSourcesIndep := hWideIndep
    hExecH := fun h => by
      have hh := hExecAll h
      refine ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
        hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.1, ?_⟩
      intro p hp
      exact (hh.2.2.2.2.2.2.2.2.2.1 p).trans (stage1_configured_nonD_eq_setup _ _ _ _ p hp)
    hOutWideGeom := hWideGeom
    hPhasePortH := fun h => (hExecAll h).2.2.2.2.2.2.2.2.2.2.1
    hGrpTapePortH := fun h => (hExecAll h).2.2.2.2.2.2.2.2.2.2.2.1
    hWideTapePortH := fun h => (hExecAll h).2.2.2.2.2.2.2.2.2.2.2.2
    MMainSeed := MMain (u * v)
    MWideSeed := MWide (B column) (u * v)
    MGrpSeed := MGrp (u * v)
    outsMain := [.row setupOut.main.leafMain]
    rowsMain := [yMain]
    outsWide := [.row setupOut.wide.leafWide]
    rowsWide := [wideRaw]
    outsGrp := (setupOut.groupedPool.gs.flatMap (groupOutcomes (u * v) (nGrp (u * v)))).reverse
    rowsGrp := grpRows
    hTypedMain := List.Forall₂.cons hYMainRel List.Forall₂.nil
    hAccMain := rfl
    hTypedWide := List.Forall₂.cons hWideRaw List.Forall₂.nil
    hAccWide := rfl
    hWideArchiveTape := hWideArch
    hWideScanTape := hWideScan
    hTypedGrp := hGrpRows
    hAccGrp := setupOut.groupedPool.hGroupedFields
    hGrpArchiveTape := hGrpArch
    hGrpScanTape := hGrpScan
    hMainHdr := hMainHdr
    hMainArch := hMainArch
    hMainScanTape := hMainScan
    QN := 0
    rN := 0
    hGrpHdr := hGrpHdr
    QW := 0
    rW := 0
    hWideHdr := hWideHdr
    hWideGeomPortH := fun h =>
      overlay_at wide (CofinalGroupedAndWideCm.bank (outGroupedOf h)) outWide
        (i := WideDirectContextWireCm.geometryAt) rfl
    hBootPortH := fun h => by
      dsimp only [outPreludeOf, outGroupedOf, outFirstOf]
      rw [(CofinalMainSourcePortsCm.both
        (overlay setupLink (PrivateThenSetupCm.bank (privateOut column privateRates margin k pos (classEquiv.symm x.1) h) (fun _ => [])) outSetup)
        outAux outWide).1 (.inl (.inl (.inl .boot)))]
      have hOffS : setupLink.fromSlot (CofinalMainSourcePortsCm.capInMain (.inl (.inl (.inl .boot)))) = none := rfl
      rw [overlay_off setupLink _ _ hOffS]
      rfl
  }⟩

end Wave3GConcreteGoldenStage1BridgeCm

#print axioms Wave3GConcreteGoldenStage1BridgeCm.stage1_configured_nonD_eq_setup
#print axioms Wave3GConcreteGoldenStage1BridgeCm.stage1_outcomeR_row_of_accepted
#print axioms Wave3GConcreteGoldenStage1BridgeCm.tapeForm_injective_base
#print axioms Wave3GConcreteGoldenStage1BridgeCm.stage1_clearD_and_archives_eventual
