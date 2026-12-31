/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1GrpCm
public import Wave3GConcreteGoldenStage1WideCm
public import PrivateThenSetupCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all BitSeedSelection
import all AddressPoolCm
public import FreshAuxAfterMainCm
import all Wave3GConcreteGoldenStage1PoolsCm
import all CofinalWinningDriverCm
import all CofinalMainResidentFeedCm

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

attribute [local irreducible] CofinalSplitPrivateColumnPlanCm.literal WideEnumeratedCofinalPlanCm.plan
  WideLiteralFreshSeedCm.actual BitYBaseCalls.initBody
  Wave3GCompactProbeMount.encoded FreshAddressTapeCm.header SharedSlotTapeCm.header
  RetimedMainNoiseSlotCm.header AddressPoolCm.seed
  groupedStepCap LiveSharedPoolCm.price Wave3GExactAuxDegree.degree
  PlannedCompactSetupCm.index CofinalMainResidentFeedCm.block
  CofinalWideSetupCm.block CofinalGroupedAuxCm.block CofinalAuxInputCm.output


private theorem wide_fromSlot_bands_none :
    wide.fromSlot (.inl (.inl (.inr (.inl (.inl (.inl .bands)))))) = none := by
  apply injection_off; rintro i h
  unfold CofinalGroupedAndWideCm.widePort at h
  cases hE : FreshAuxAfterMainCm.entryPort i <;> rw [hE] at h <;> cases h

private theorem wide_fromSlot_grpAux_none (i : GroupedAuxProbeMountCm.Tape) :
    wide.fromSlot (.inl (GroupedAuxAfterMainCm.entryPort
      (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)))) = none := by
  apply injection_off; rintro j hEq
  unfold CofinalGroupedAndWideCm.widePort at hEq
  rcases i with (((a | b) | s) | u)
  · cases hEJ : FreshAuxAfterMainCm.entryPort j <;> rw [hEJ] at hEq <;> cases hEq
  · rcases b with (_ | (_ | _)) <;> cases hEJ : FreshAuxAfterMainCm.entryPort j <;> rw [hEJ] at hEq <;> cases hEq
  · cases hEJ : FreshAuxAfterMainCm.entryPort j <;> rw [hEJ] at hEq <;> cases hEq
  · cases u; cases hEJ : FreshAuxAfterMainCm.entryPort j <;> rw [hEJ] at hEq <;> cases hEq

private theorem stage1_core_eq
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    (outSetup : Store PlannedCompactSetupCm.Tape Cell)
    (outAux : Store GroupedAuxAfterMainCm.Aux Cell)
    (outWide : Store CofinalGroupedAndWideCm.Wide Cell)
    (mainPhase : Store FreshSetupPhaseCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query) (k padding N : ℕ)
    (hkIdx : PlannedCompactSetupCm.index q padding = k)
    (hSetupEq : outSetup = PlannedCompactSetupCm.store
      (FreshSetupEntryCm.bank
        (FreshSetupBootCm.configured N
          (ScheduledNativeClockCm.packedIndex (PlannedCompactSetupCm.index q padding) N)
          (ScheduledNativeClockCm.cutoff (PlannedCompactSetupCm.index q padding) N)
          (FreshSetupPacketCm.payload N (RetimedMainCofinalResumeCm.degree q)
            (RetimedMainCofinalResumeCm.height q) 1
            (T.pair (.lam BitYBaseCalls.initBody)
              (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree q)
                (WideLiteralFreshSeedCm.actual N (RetimedMainCofinalResumeCm.degree q)
                  (RetimedMainCofinalResumeCm.height q))))) false)
        mainPhase
        (tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header N (RetimedMainCofinalResumeCm.height q)) [])
          (AddressPoolCm.seed N (RetimedMainCofinalResumeCm.degree q)
            (T.pair (.lam BitYBaseCalls.initBody)
              (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree q)
                (WideLiteralFreshSeedCm.actual N (RetimedMainCofinalResumeCm.degree q)
                  (RetimedMainCofinalResumeCm.height q)))))))
        (Compact.bin 1))
      (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q))
    (hWideX : outWide (FreshAuxAfterMainCm.auxPublic .x) = Compact.bin N)
    (hWideJ : outWide (FreshAuxAfterMainCm.auxPublic .j) = Compact.bin (ScheduledNativeClockCm.packedIndex k N))
    (hWideF : outWide (FreshAuxAfterMainCm.auxPublic .f) = Compact.bin (ScheduledNativeClockCm.cutoff k N)) :
    let outFirst := overlay setupLink (PrivateThenSetupCm.bank outPriv (fun _ => [])) outSetup
    let outGrouped := overlay aux (GroupedAuxAfterMainCm.bank outFirst) outAux
    let outPrelude := overlay wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
    CofinalMainResidentReadCm.core
        (CofinalMainResidentStageCm.residentBank outPrelude [] [] []
          (tape (MainSettledSettingCm.options k .nil)) []) =
      FreshSetupEntryCm.bank
        (FreshSetupBootCm.configured N
          (ScheduledNativeClockCm.packedIndex (PlannedCompactSetupCm.index q padding) N)
          (ScheduledNativeClockCm.cutoff (PlannedCompactSetupCm.index q padding) N)
          (FreshSetupPacketCm.payload N (RetimedMainCofinalResumeCm.degree q)
            (RetimedMainCofinalResumeCm.height q) 1
            (T.pair (.lam BitYBaseCalls.initBody)
              (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree q)
                (WideLiteralFreshSeedCm.actual N (RetimedMainCofinalResumeCm.degree q)
                  (RetimedMainCofinalResumeCm.height q))))) false)
        mainPhase
        (tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header N (RetimedMainCofinalResumeCm.height q)) [])
          (AddressPoolCm.seed N (RetimedMainCofinalResumeCm.degree q)
            (T.pair (.lam BitYBaseCalls.initBody)
              (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree q)
                (WideLiteralFreshSeedCm.actual N (RetimedMainCofinalResumeCm.degree q)
                  (RetimedMainCofinalResumeCm.height q)))))))
        (Compact.bin 1) := by
  intro outFirst outGrouped outPrelude
  funext i
  change outPrelude (CofinalMainResidentReadCm.corePort i) = _
  rcases i with ((c | ph) | extra)
  · cases c with
    | x =>
      exact (overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (i := FreshAuxAfterMainCm.auxPublic .x) rfl).trans hWideX
    | j =>
      exact ((overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (i := FreshAuxAfterMainCm.auxPublic .j) rfl).trans hWideJ).trans
        (congrArg (fun idx => Compact.bin (ScheduledNativeClockCm.packedIndex idx N)) hkIdx.symm)
    | f =>
      exact ((overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (i := FreshAuxAfterMainCm.auxPublic .f) rfl).trans hWideF).trans
        (congrArg (fun idx => Compact.bin (ScheduledNativeClockCm.cutoff idx N)) hkIdx.symm)
    | d =>
      have hRes : restore (.inl (FreshAuxAfterMainCm.original .d)) = none := rfl
      change overlay wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .d)) = _
      rw [(CofinalMainSourcePortsCm.wide_preserved outGrouped outWide _ hRes).trans
        (CofinalMainSourcePortsCm.grouped_preserved outFirst outAux _ hRes)]
      change overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inl (.inl (.inl .d)))) = _
      rw [overlay_at setupLink _ _ (i := .inl (.inl (.inl .d))) rfl, hSetupEq]; rfl
    | clock =>
      have hRes : restore (.inl (FreshAuxAfterMainCm.original .clock)) = none := rfl
      change overlay wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .clock)) = _
      rw [(CofinalMainSourcePortsCm.wide_preserved outGrouped outWide _ hRes).trans
        (CofinalMainSourcePortsCm.grouped_preserved outFirst outAux _ hRes)]
      change overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inl (.inl (.inl .clock)))) = _
      rw [overlay_at setupLink _ _ (i := .inl (.inl (.inl .clock))) rfl, hSetupEq]; rfl
    | flag =>
      have hRes : restore (.inl (FreshAuxAfterMainCm.original .flag)) = none := rfl
      change overlay wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .flag)) = _
      rw [(CofinalMainSourcePortsCm.wide_preserved outGrouped outWide _ hRes).trans
        (CofinalMainSourcePortsCm.grouped_preserved outFirst outAux _ hRes)]
      change overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inl (.inl (.inl .flag)))) = _
      rw [overlay_at setupLink _ _ (i := .inl (.inl (.inl .flag))) rfl, hSetupEq]; rfl
  · have hPh := (CofinalMainSourcePortsCm.both outFirst outAux outWide).2 ph
    change overlay wide (CofinalGroupedAndWideCm.bank (overlay aux (GroupedAuxAfterMainCm.bank outFirst) outAux))
      outWide (CofinalMainSignedMountCm.phasePort ph) = _
    rw [hPh]
    change overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inl (.inl (.inr ph)))) = _
    rw [overlay_at setupLink _ _ (i := .inl (.inl (.inr ph))) rfl, hSetupEq]; rfl
  · have hEx : outPrelude (CofinalMainResidentReadCm.corePort (.inr extra)) =
        outFirst (PrivateThenSetupCm.setupPort (.inl (.inr extra))) := by
      have hRes : restore (.inl (PrivateThenSetupCm.setupPort (.inl (.inr extra)))) = none := by
        cases extra <;> rfl
      exact (CofinalMainSourcePortsCm.wide_preserved outGrouped outWide _ hRes).trans
        (CofinalMainSourcePortsCm.grouped_preserved outFirst outAux _ hRes)
    rw [hEx]
    dsimp only [outFirst]
    rw [overlay_at setupLink _ _ (i := .inl (.inr extra)) rfl, hSetupEq]; rfl

private theorem stage1_history_step
    (column privateRates : Parameters) (margin : ℚ) (padding k : ℕ)
    (hk : k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (pos : 0 < u * v)
    (cls : KalaiClassLaw.Reduced (u * v)) (h : CofinalPrivateHistoryPlanCm.History)
    (headBand : ScaleBandJobCm.Spec)
    (outSetup : Store PlannedCompactSetupCm.Tape Cell)
    (outAux : Store GroupedAuxAfterMainCm.Aux Cell)
    (outWide : Store CofinalGroupedAndWideCm.Wide Cell)
    (mainPhase : Store FreshSetupPhaseCm.Tape Cell)
    (grpTape : Store GroupedAuxProbeMountCm.Tape Cell)
    (wideTape : Store FreshAuxProbeMountCm.Tape Cell)
    (field : BitTape.Private.Entry.Setting k (splitQuery column privateRates margin (u * v) pos).N)
    (probes : T)
    (cFirst cGrouped cPrelude : List Bool)
    (wMain wGrp wWide wFeed : ℕ)
    (hSetupEq : outSetup = PlannedCompactSetupCm.store
      (FreshSetupEntryCm.bank
        (FreshSetupBootCm.configured (u * v)
          (ScheduledNativeClockCm.packedIndex
            (PlannedCompactSetupCm.index (splitQuery column privateRates margin (u * v) pos) padding) (u * v))
          (ScheduledNativeClockCm.cutoff
            (PlannedCompactSetupCm.index (splitQuery column privateRates margin (u * v) pos) padding) (u * v))
          (FreshSetupPacketCm.payload (u * v)
            (RetimedMainCofinalResumeCm.degree (splitQuery column privateRates margin (u * v) pos))
            (RetimedMainCofinalResumeCm.height (splitQuery column privateRates margin (u * v) pos)) 1
            (T.pair (.lam BitYBaseCalls.initBody)
              (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree (splitQuery column privateRates margin (u * v) pos))
                (WideLiteralFreshSeedCm.actual (u * v)
                  (RetimedMainCofinalResumeCm.degree (splitQuery column privateRates margin (u * v) pos))
                  (RetimedMainCofinalResumeCm.height (splitQuery column privateRates margin (u * v) pos)))))) false)
        mainPhase
        (tape (.pair
          (ScanReader.buffer (FreshAddressTapeCm.header (u * v)
            (RetimedMainCofinalResumeCm.height (splitQuery column privateRates margin (u * v) pos))) [])
          (AddressPoolCm.seed (u * v)
            (RetimedMainCofinalResumeCm.degree (splitQuery column privateRates margin (u * v) pos))
            (T.pair (.lam BitYBaseCalls.initBody)
              (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree (splitQuery column privateRates margin (u * v) pos))
                (WideLiteralFreshSeedCm.actual (u * v)
                  (RetimedMainCofinalResumeCm.degree (splitQuery column privateRates margin (u * v) pos))
                  (RetimedMainCofinalResumeCm.height (splitQuery column privateRates margin (u * v) pos))))))))
        (Compact.bin 1))
      (ProbeSourceMountCm.saved (splitQuery column privateRates margin (u * v) pos))
      (ProbeSourceMountCm.finish (splitQuery column privateRates margin (u * v) pos)))
    (hMainExec : RetimedMainPlannedSetupCm.block.Exec
      (ScheduledCompactSetupCm.begin (splitQuery column privateRates margin (u * v) pos) padding)
      outSetup cFirst wMain)
    (hGrpExec0 : CofinalGroupedAuxCm.block.Exec
      (splitGroupedStart
        (ProbePlanNumbersCm.saved (splitQuery column privateRates margin (u * v) pos))
        (stockAuxPlan column margin (u * v) pos)
        (ScheduledNativeClockCm.packedIndex k (u * v))
        (ScheduledNativeClockCm.cutoff k (u * v)))
      outAux cGrouped wGrp)
    (hGrpSav : outAux (.inl FreshAuxAfterMainCm.auxSaved) =
      tape (ProbePlanNumbersCm.saved (splitQuery column privateRates margin (u * v) pos)))
    (hGrpBnd : outAux (.inl (.inl (.inl (.inl .bands)))) =
      tape (CofinalAuxInputCm.output (stockAuxPlan column margin (u * v) pos)).left)
    (hGrpX0 : outAux (.inl (FreshAuxAfterMainCm.auxPublic .x)) = Compact.bin (u * v))
    (hGrpJ0 : outAux (.inl (FreshAuxAfterMainCm.auxPublic .j)) = Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
    (hGrpF0 : outAux (.inl (FreshAuxAfterMainCm.auxPublic .f)) = Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)))
    (hGrpPort : ∀ i, outAux (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) = grpTape i)
    (hWideExec0 : CofinalWideSetupCm.block.Exec
      (CofinalWideSetupCm.initial (splitQuery column privateRates margin (u * v) pos)
        (ScheduledNativeClockCm.packedIndex k (u * v))
        (ScheduledNativeClockCm.cutoff k (u * v)))
      outWide cPrelude wWide)
    (hWideSav : outWide FreshAuxAfterMainCm.auxSaved =
      tape (ProbePlanNumbersCm.saved (splitQuery column privateRates margin (u * v) pos)))
    (hWideX : outWide (FreshAuxAfterMainCm.auxPublic .x) = Compact.bin (u * v))
    (hWideJ : outWide (FreshAuxAfterMainCm.auxPublic .j) = Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)))
    (hWideF : outWide (FreshAuxAfterMainCm.auxPublic .f) = Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)))
    (hWidePort : ∀ i, outWide (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) = wideTape i)
    (hFeed0 :
      let qSplit := splitQuery column privateRates margin (u * v) pos
      let pStock := stockAuxPlan column margin (u * v) pos
      let outPriv := CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos cls h
      let outFirst := overlay setupLink (PrivateThenSetupCm.bank outPriv (fun _ => [])) outSetup
      let outGrouped := overlay aux (GroupedAuxAfterMainCm.bank outFirst) outAux
      let outPrelude := overlay wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
      let key := CofinalMainCorrectedKeyCm.installed qSplit
        column.base.numerator column.base.denominator column.base.positive column.baseBound field probes
      let firstJob := ExactAuxJobCodecCm.job pStock.numeric headBand
      CofinalMainResidentFeedCm.block.Exec
        (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [])
        (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD outPrelude)
          key.key firstJob.lower firstJob.upper []) wFeed) :
    let qSplit := splitQuery column privateRates margin (u * v) pos
    let pStock := stockAuxPlan column margin (u * v) pos
    let start := CofinalOversampleProductionObservedCm.source privateRates k pos
    let outPriv := CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos cls h
    let outFirst := overlay setupLink (PrivateThenSetupCm.bank outPriv (fun _ => [])) outSetup
    let outGrouped := overlay aux (GroupedAuxAfterMainCm.bank outFirst) outAux
    let outPrelude := overlay wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
    let key := CofinalMainCorrectedKeyCm.installed qSplit
      column.base.numerator column.base.denominator column.base.positive column.baseBound field probes
    let firstJob := ExactAuxJobCodecCm.job pStock.numeric headBand
    firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst (wMain + 2) ∧
    groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped (wGrp + 2) ∧
    preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude (wWide + 2) ∧
    CofinalMainSignedSchedulerCm.admitted (peek (overlay link (mainStart start) outPrelude)) = true ∧
    CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart start) outPrelude)
      (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD outPrelude)
        key.key firstJob.lower firstJob.upper []) wFeed ∧
    outPrelude CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved qSplit) ∧
    outPrelude (.inl (GroupedAuxAfterMainCm.entryPort (.inl (.inl (.inl (.inl .bands)))))) =
      tape (CofinalAuxInputCm.output pStock).left ∧
    outPrelude (CofinalMainSignedMountCm.capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream
        (h.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos)))).reverse ∧
    outPrelude (CofinalMainSignedMountCm.capPort (.inr .minimum)) =
      Compact.bin (Wave3GPrivateTenRows32.target (u * v)
        (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))) ∧
    (∀ c : Compact.Stack,
      outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original c)) =
        FreshSetupBootCm.configured (u * v)
          (ScheduledNativeClockCm.packedIndex k (u * v))
          (ScheduledNativeClockCm.cutoff k (u * v))
          (FreshSetupPacketCm.payload (u * v)
            (RetimedMainCofinalResumeCm.degree qSplit)
            (RetimedMainCofinalResumeCm.height qSplit) 1
            (T.pair (.lam BitYBaseCalls.initBody)
              (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree qSplit)
                (WideLiteralFreshSeedCm.actual (u * v)
                  (RetimedMainCofinalResumeCm.degree qSplit)
                  (RetimedMainCofinalResumeCm.height qSplit))))) false c) ∧
    (∀ i, outPrelude (CofinalMainSignedMountCm.phasePort i) = mainPhase i) ∧
    (∀ i, outPrelude (.inl (GroupedAuxAfterMainCm.entryPort
      (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)))) = grpTape i) ∧
    (∀ i, outPrelude (CofinalGroupedAndWideCm.widePort
      (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))) = wideTape i) := by
  intro qSplit pStock start outPriv outFirst outGrouped outPrelude key firstJob
  have hkIdx : PlannedCompactSetupCm.index qSplit padding = k :=
    (splitQuery_index column privateRates margin padding (u * v) pos).trans hk.symm
  have hFirstExec : firstRest.Exec (overlay privateLink (firstStart start) outPriv)
      outFirst cFirst (wMain + 2) := by
    have hEqBank := afterPriv_eq_bank start outPriv
    have hReady : PrivateThenSetupCm.ready (peek (overlay privateLink (firstStart start) outPriv)) = true := by
      rw [hEqBank]
      exact Wave3GConcretePrivateSourceCm.privateOut_bank_ready column privateRates margin k pos cls h
    have hGet : setupLink.get (overlay privateLink (firstStart start) outPriv) =
        ScheduledCompactSetupCm.begin qSplit padding :=
      setupLink_get_afterPriv column privateRates margin padding k hk pos cls h
    have hRun := Wave3GStage1OpeningBridgeCm.private_choose_yes hReady (by rw [hGet]; exact hMainExec)
    simpa only [hEqBank] using hRun
  have hSavedFirst : outFirst FreshAuxAfterMainCm.saved = tape (ProbePlanNumbersCm.saved qSplit) := by
    change overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inr (.inl ()))) = _
    rw [overlay_at setupLink _ _ (i := .inr (.inl ())) rfl, hSetupEq]; rfl
  have hOrigFirst : ∀ c : Compact.Stack, outFirst (FreshAuxAfterMainCm.original c) =
      FreshSetupBootCm.configured (u * v)
        (ScheduledNativeClockCm.packedIndex k (u * v))
        (ScheduledNativeClockCm.cutoff k (u * v))
        (FreshSetupPacketCm.payload (u * v)
          (RetimedMainCofinalResumeCm.degree qSplit)
          (RetimedMainCofinalResumeCm.height qSplit) 1
          (T.pair (.lam BitYBaseCalls.initBody)
            (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree qSplit)
              (WideLiteralFreshSeedCm.actual (u * v)
                (RetimedMainCofinalResumeCm.degree qSplit)
                (RetimedMainCofinalResumeCm.height qSplit))))) false c := by
    intro c
    change overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inl (.inl (.inl c)))) = _
    rw [overlay_at setupLink _ _ (i := .inl (.inl (.inl c))) rfl, hSetupEq]
    dsimp only [qSplit] at hkIdx ⊢
    simp only [PlannedCompactSetupCm.store, FreshSetupEntryCm.bank, hkIdx]
  have hGrpAdm : GroupedAuxAfterMainCm.admitted (peek (GroupedAuxAfterMainCm.bank outFirst)) = true := by
    unfold GroupedAuxAfterMainCm.admitted FreshAuxAfterMainCm.admitted
    have h1 : peek (GroupedAuxAfterMainCm.bank outFirst) (.inl (.inl FreshAuxAfterMainCm.saved)) =
        (tape (ProbePlanNumbersCm.saved qSplit)).head? := by
      simp [peek, GroupedAuxAfterMainCm.bank, FreshAuxAfterMainCm.bank, hSavedFirst]
    have h2 : peek (GroupedAuxAfterMainCm.bank outFirst) (.inl (.inl (FreshAuxAfterMainCm.original .f))) =
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head? := by
      simp [peek, GroupedAuxAfterMainCm.bank, FreshAuxAfterMainCm.bank, hOrigFirst,
        FreshSetupBootCm.configured, Compact.setup]
    have h3 : peek (GroupedAuxAfterMainCm.bank outFirst) (.inl (.inl (FreshAuxAfterMainCm.original .flag))) = none := by
      change (outFirst (FreshAuxAfterMainCm.original .flag)).head? = none
      rw [hOrigFirst .flag]; rfl
    change (peek (GroupedAuxAfterMainCm.bank outFirst) (.inl (.inl FreshAuxAfterMainCm.saved))).isSome &&
      (peek (GroupedAuxAfterMainCm.bank outFirst) (.inl (.inl (FreshAuxAfterMainCm.original .f)))).isSome &&
      !(peek (GroupedAuxAfterMainCm.bank outFirst) (.inl (.inl (FreshAuxAfterMainCm.original .flag))) ==
        some (.bit true)) = true
    rw [h1, h2, h3]
    have hNe1 : (tape (ProbePlanNumbersCm.saved qSplit)).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by intro hn; exact tape_nonempty _ (List.head?_eq_none_iff.mp hn))
    have hNe2 : (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by
        intro hn; exact compact_bin_nonempty (ScheduledNativeClockCm.cutoff_pos k (u * v))
          (List.head?_eq_none_iff.mp hn))
    simp [hNe1, hNe2]
  have hGrpExec : groupedRest.Exec (overlay front (groupedStart start) outFirst)
      outGrouped cGrouped (wGrp + 2) := by
    rw [afterFirst_eq_bank]
    have hGet := splitGrouped_same_start (ProbePlanNumbersCm.saved qSplit) pStock
      (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v))
      outFirst hSavedFirst (hOrigFirst .x) (hOrigFirst .j) (hOrigFirst .f)
    exact Wave3GStage1OpeningBridgeCm.grouped_choose_yes hGrpAdm (by rw [hGet]; exact hGrpExec0)
  have hSavedGrp : outGrouped (.inl (.inl FreshAuxAfterMainCm.saved)) = tape (ProbePlanNumbersCm.saved qSplit) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirst) outAux
      (i := .inl FreshAuxAfterMainCm.auxSaved) rfl).trans hGrpSav
  have hGrpX : outGrouped (.inl (.inl (FreshAuxAfterMainCm.original .x))) = Compact.bin (u * v) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirst) outAux
      (i := .inl (FreshAuxAfterMainCm.auxPublic .x)) rfl).trans hGrpX0
  have hGrpJ : outGrouped (.inl (.inl (FreshAuxAfterMainCm.original .j))) =
      Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirst) outAux
      (i := .inl (FreshAuxAfterMainCm.auxPublic .j)) rfl).trans hGrpJ0
  have hGrpF : outGrouped (.inl (.inl (FreshAuxAfterMainCm.original .f))) =
      Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirst) outAux
      (i := .inl (FreshAuxAfterMainCm.auxPublic .f)) rfl).trans hGrpF0
  have hGrpFlag : outGrouped (.inl (.inl (FreshAuxAfterMainCm.original .flag))) = [] := by
    have hRes : restore (.inl (FreshAuxAfterMainCm.original .flag)) = none := rfl
    change overlay aux (GroupedAuxAfterMainCm.bank outFirst) outAux
      (GroupedAuxAfterMainCm.mainPort (FreshAuxAfterMainCm.original .flag)) = []
    rw [CofinalMainSourcePortsCm.grouped_preserved outFirst outAux _ hRes, hOrigFirst]; rfl
  have hPrelAdm : CofinalGroupedAndWideCm.admitted (peek (CofinalGroupedAndWideCm.bank outGrouped)) = true := by
    unfold CofinalGroupedAndWideCm.admitted GroupedAuxAfterMainCm.admitted FreshAuxAfterMainCm.admitted
    have h1 : peek (CofinalGroupedAndWideCm.bank outGrouped) (.inl (.inl (.inl FreshAuxAfterMainCm.saved))) =
        (tape (ProbePlanNumbersCm.saved qSplit)).head? := by
      simp [peek, CofinalGroupedAndWideCm.bank, hSavedGrp]
    have h2 : peek (CofinalGroupedAndWideCm.bank outGrouped) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f)))) =
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head? := by
      simp [peek, CofinalGroupedAndWideCm.bank, hGrpF]
    have h3 : peek (CofinalGroupedAndWideCm.bank outGrouped) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) = none := by
      simp [peek, CofinalGroupedAndWideCm.bank, hGrpFlag]
    change (peek (CofinalGroupedAndWideCm.bank outGrouped) (.inl (.inl (.inl FreshAuxAfterMainCm.saved)))).isSome &&
      (peek (CofinalGroupedAndWideCm.bank outGrouped) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f))))).isSome &&
      !(peek (CofinalGroupedAndWideCm.bank outGrouped) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) ==
        some (.bit true)) = true
    rw [h1, h2, h3]
    have hNe1 : (tape (ProbePlanNumbersCm.saved qSplit)).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by intro hn; exact tape_nonempty _ (List.head?_eq_none_iff.mp hn))
    have hNe2 : (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by
        intro hn; exact compact_bin_nonempty (ScheduledNativeClockCm.cutoff_pos k (u * v))
          (List.head?_eq_none_iff.mp hn))
    simp [hNe1, hNe2]
  have hPrelExec : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped)
      outPrelude cPrelude (wWide + 2) := by
    rw [afterGrouped_eq_bank]
    have hGet : wide.get (CofinalGroupedAndWideCm.bank outGrouped) =
        CofinalWideSetupCm.initial qSplit
          (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v)) := by
      funext i
      exact (CofinalGroupedAndWideCm.same_start qSplit
        (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v))
        outGrouped hSavedGrp hGrpX hGrpJ hGrpF i).symm
    exact Wave3GStage1OpeningBridgeCm.prelude_choose_yes hPrelAdm (by rw [hGet]; exact hWideExec0)
  have hSavedPrel : outPrelude CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved qSplit) :=
    (overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
      (i := FreshAuxAfterMainCm.auxSaved) rfl).trans hWideSav
  have hBandsPrel : outPrelude (.inl (GroupedAuxAfterMainCm.entryPort (.inl (.inl (.inl (.inl .bands)))))) =
      tape (CofinalAuxInputCm.output pStock).left := by
    change outPrelude (.inl (.inl (.inr (.inl (.inl (.inl .bands)))))) = _
    dsimp only [outPrelude]
    rw [overlay_off wide _ _ wide_fromSlot_bands_none]
    exact (overlay_at aux (GroupedAuxAfterMainCm.bank outFirst) outAux
      (i := .inl (.inl (.inl (.inl .bands)))) rfl).trans hGrpBnd
  have hPrelF : outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .f)) =
      Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)) :=
    (overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
      (i := FreshAuxAfterMainCm.auxPublic .f) rfl).trans hWideF
  have hPrelFlag : outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .flag)) = [] := by
    have hRes : restore (.inl (FreshAuxAfterMainCm.original .flag)) = none := rfl
    exact (CofinalMainSourcePortsCm.wide_preserved outGrouped outWide _ hRes).trans hGrpFlag
  have hMainAdm : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start) outPrelude)) = true := by
    rw [beforeMain_eq_residentBank]
    unfold CofinalMainSignedSchedulerCm.admitted CofinalGroupedAndWideCm.admitted
      GroupedAuxAfterMainCm.admitted FreshAuxAfterMainCm.admitted
    have h1 : peek (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [])
        (CofinalMainSignedSchedulerCm.preludePort CofinalMainSignedMountCm.savedPlanPort) =
        (tape (ProbePlanNumbersCm.saved qSplit)).head? := by
      change (outPrelude CofinalMainSignedMountCm.savedPlanPort).head? = _
      rw [hSavedPrel]
    have h2 : peek (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [])
        (CofinalMainSignedSchedulerCm.preludePort (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .f))) =
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head? := by
      change (outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .f))).head? = _
      rw [hPrelF]
    have h3 : peek (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [])
        (CofinalMainSignedSchedulerCm.preludePort (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .flag))) = none := by
      change (outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .flag))).head? = none
      rw [hPrelFlag]; rfl
    change (peek (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [])
        (CofinalMainSignedSchedulerCm.preludePort CofinalMainSignedMountCm.savedPlanPort)).isSome &&
      (peek (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [])
        (CofinalMainSignedSchedulerCm.preludePort (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .f)))).isSome &&
      !(peek (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [])
        (CofinalMainSignedSchedulerCm.preludePort (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .flag))) ==
        some (.bit true)) = true
    rw [h1, h2, h3]
    have hNe1 : (tape (ProbePlanNumbersCm.saved qSplit)).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by intro hn; exact tape_nonempty _ (List.head?_eq_none_iff.mp hn))
    have hNe2 : (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by
        intro hn; exact compact_bin_nonempty (ScheduledNativeClockCm.cutoff_pos k (u * v))
          (List.head?_eq_none_iff.mp hn))
    simp [hNe1, hNe2]
  have hFeedExec : CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart start) outPrelude)
      (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD outPrelude)
        key.key firstJob.lower firstJob.upper []) wFeed := by
    rw [beforeMain_eq_residentBank]; exact hFeed0
  have hCapPrel : outPrelude (CofinalMainSignedMountCm.capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (h.rows.take (PrivateOversamplePortsCm.ceiling
        (privateQuery privateRates (u * v) pos)))).reverse := by
    dsimp only [outPrelude, outGrouped]
    rw [(CofinalMainSourcePortsCm.both outFirst outAux outWide).1 (.inl PrivateArchiveCapMountCm.ledger)]
    have hOffS : setupLink.fromSlot (CofinalMainSourcePortsCm.capInMain (.inl PrivateArchiveCapMountCm.ledger)) = none := rfl
    dsimp only [outFirst]
    rw [overlay_off setupLink _ _ hOffS]
    exact privateOut_ledger_eq column privateRates margin k pos cls h
  have hMinPrel : outPrelude (CofinalMainSignedMountCm.capPort (.inr .minimum)) =
      Compact.bin (Wave3GPrivateTenRows32.target (u * v)
        (PrivateArrayQuotaMountCm.B (privateQuery privateRates (u * v) pos))) := by
    dsimp only [outPrelude, outGrouped]
    rw [(CofinalMainSourcePortsCm.both outFirst outAux outWide).1 (.inr .minimum)]
    have hOffS : setupLink.fromSlot (CofinalMainSourcePortsCm.capInMain (.inr .minimum)) = none := rfl
    dsimp only [outFirst]
    rw [overlay_off setupLink _ _ hOffS]
    exact privateOut_minimum_eq column privateRates margin k pos cls h
  have hCompactPrel : ∀ c : Compact.Stack,
      outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original c)) =
        FreshSetupBootCm.configured (u * v)
          (ScheduledNativeClockCm.packedIndex k (u * v))
          (ScheduledNativeClockCm.cutoff k (u * v))
          (FreshSetupPacketCm.payload (u * v)
            (RetimedMainCofinalResumeCm.degree qSplit)
            (RetimedMainCofinalResumeCm.height qSplit) 1
            (T.pair (.lam BitYBaseCalls.initBody)
              (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree qSplit)
                (WideLiteralFreshSeedCm.actual (u * v)
                  (RetimedMainCofinalResumeCm.degree qSplit)
                  (RetimedMainCofinalResumeCm.height qSplit))))) false c := by
    intro c
    cases c with
    | x =>
      exact (overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (i := FreshAuxAfterMainCm.auxPublic .x) rfl).trans hWideX
    | j =>
      exact (overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (i := FreshAuxAfterMainCm.auxPublic .j) rfl).trans hWideJ
    | f =>
      exact (overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
        (i := FreshAuxAfterMainCm.auxPublic .f) rfl).trans hWideF
    | d =>
      have hRes : restore (.inl (FreshAuxAfterMainCm.original .d)) = none := rfl
      dsimp only [outPrelude, outGrouped]
      rw [(CofinalMainSourcePortsCm.wide_preserved outGrouped outWide _ hRes).trans
        (CofinalMainSourcePortsCm.grouped_preserved outFirst outAux _ hRes)]
      exact hOrigFirst .d
    | clock =>
      have hRes : restore (.inl (FreshAuxAfterMainCm.original .clock)) = none := rfl
      dsimp only [outPrelude, outGrouped]
      rw [(CofinalMainSourcePortsCm.wide_preserved outGrouped outWide _ hRes).trans
        (CofinalMainSourcePortsCm.grouped_preserved outFirst outAux _ hRes)]
      exact hOrigFirst .clock
    | flag =>
      have hRes : restore (.inl (FreshAuxAfterMainCm.original .flag)) = none := rfl
      dsimp only [outPrelude, outGrouped]
      rw [(CofinalMainSourcePortsCm.wide_preserved outGrouped outWide _ hRes).trans
        (CofinalMainSourcePortsCm.grouped_preserved outFirst outAux _ hRes)]
      exact hOrigFirst .flag
  have hPhasePrel : ∀ i, outPrelude (CofinalMainSignedMountCm.phasePort i) = mainPhase i := by
    intro i
    dsimp only [outPrelude, outGrouped]
    rw [(CofinalMainSourcePortsCm.both outFirst outAux outWide).2 i]
    change overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inl (.inl (.inr i)))) = _
    rw [overlay_at setupLink _ _ (i := .inl (.inl (.inr i))) rfl, hSetupEq]; rfl
  have hGrpTapePrel : ∀ i, outPrelude (.inl (GroupedAuxAfterMainCm.entryPort
      (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)))) = grpTape i := by
    intro i
    dsimp only [outPrelude]
    rw [overlay_off wide _ _ (wide_fromSlot_grpAux_none i)]
    exact (overlay_at aux (GroupedAuxAfterMainCm.bank outFirst) outAux
      (i := CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) rfl).trans (hGrpPort i)
  have hWideTapePrel : ∀ i, outPrelude (CofinalGroupedAndWideCm.widePort
      (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))) = wideTape i := by
    intro i
    exact (overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
      (i := CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) rfl).trans (hWidePort i)
  exact ⟨hFirstExec, hGrpExec, hPrelExec, hMainAdm, hFeedExec, hSavedPrel, hBandsPrel, hCapPrel,
    hMinPrel, hCompactPrel, hPhasePrel, hGrpTapePrel, hWideTapePrel⟩

open private publicOrPrivate from CofinalWinningDriverCm in
private theorem wide_source_eval_eq
    (start : Store Compact.Stack Cell)
    (outGrouped : Store GroupedAuxAfterMainCm.Tape Cell)
    (outWide : Store CofinalGroupedAndWideCm.Wide Cell)
    (N lo hi : ℕ) (key : T)
    (i : WideDirectContextWireCm.Wide)
    (hNoComp : ¬ ∃ p : Compact.Stack, CofinalWinningDriverCm.mainCompact p =
      CofinalMainSignedSchedulerCm.preludePort (CofinalGroupedAndWideCm.widePort i))
    (hNotD : CofinalGroupedAndWideCm.widePort i ≠ CofinalMainResidentFeedCm.sourceDPort) :
    let outPrelude := overlay wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
    let m := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD outPrelude)
        N lo hi 0 key [])
      (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
    overlay CofinalWinningDriverCm.main (searchStart start) m (CofinalWidePortsMountCm.sourceAt i) =
      outWide i := by
  intro outPrelude m
  have hTo : CofinalWinningDriverCm.main.toSlot
      (CofinalMainSignedSchedulerCm.preludePort (CofinalGroupedAndWideCm.widePort i)) =
      some (CofinalWidePortsMountCm.sourceAt i) := by
    change some (CofinalWinningDriverCm.mainPort
      (CofinalMainSignedSchedulerCm.preludePort (CofinalGroupedAndWideCm.widePort i))) = _
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    rw [dite_eq_right hNoComp]
    rfl
  rw [overlay_at CofinalWinningDriverCm.main (searchStart start) m hTo]
  change CofinalMainResidentFeedCm.clearSourceD outPrelude (CofinalGroupedAndWideCm.widePort i) = outWide i
  rw [CofinalMainResidentFeedCm.clearSourceD_other outPrelude hNotD]
  exact overlay_at wide (CofinalGroupedAndWideCm.bank outGrouped) outWide (i := i) rfl

private theorem wide_sources_indep_step
    (start : Store Compact.Stack Cell)
    (outGroupedA outGroupedH : Store GroupedAuxAfterMainCm.Tape Cell)
    (outWide : Store CofinalGroupedAndWideCm.Wide Cell)
    (N lo hi : ℕ) (key : T) :
    let outPreludeA := overlay wide (CofinalGroupedAndWideCm.bank outGroupedA) outWide
    let outPreludeH := overlay wide (CofinalGroupedAndWideCm.bank outGroupedH) outWide
    let mA := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD outPreludeA)
        N lo hi 0 key [])
      (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mH := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD outPreludeH)
        N lo hi 0 key [])
      (tape key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let sA := overlay CofinalWinningDriverCm.main (searchStart start) mA
    let sH := overlay CofinalWinningDriverCm.main (searchStart start) mH
    sH (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
      sA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
    sH (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
      sA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
    sH CofinalWidePortsMountCm.savedAt = sA CofinalWidePortsMountCm.savedAt := by
  have hGeomC : ¬ ∃ p : Compact.Stack, CofinalWinningDriverCm.mainCompact p =
      CofinalMainSignedSchedulerCm.preludePort (CofinalGroupedAndWideCm.widePort WideDirectContextWireCm.geometryAt) := by
    rintro ⟨p, hp⟩; cases p <;> cases hp
  have hGeomD : CofinalGroupedAndWideCm.widePort WideDirectContextWireCm.geometryAt ≠
      CofinalMainResidentFeedCm.sourceDPort := by intro h; cases h
  have hRowsC : ¬ ∃ p : Compact.Stack, CofinalWinningDriverCm.mainCompact p =
      CofinalMainSignedSchedulerCm.preludePort (CofinalGroupedAndWideCm.widePort WideDirectContextWireCm.rowsAt) := by
    rintro ⟨p, hp⟩; cases p <;> cases hp
  have hRowsD : CofinalGroupedAndWideCm.widePort WideDirectContextWireCm.rowsAt ≠
      CofinalMainResidentFeedCm.sourceDPort := by intro h; cases h
  have hSavC : ¬ ∃ p : Compact.Stack, CofinalWinningDriverCm.mainCompact p =
      CofinalMainSignedSchedulerCm.preludePort (CofinalGroupedAndWideCm.widePort FreshAuxAfterMainCm.auxSaved) := by
    rintro ⟨p, hp⟩; cases p <;> cases hp
  have hSavD : CofinalGroupedAndWideCm.widePort FreshAuxAfterMainCm.auxSaved ≠
      CofinalMainResidentFeedCm.sourceDPort := by intro h; cases h
  refine ⟨?_, ?_, ?_⟩
  · exact (wide_source_eval_eq start outGroupedH outWide N lo hi key WideDirectContextWireCm.geometryAt hGeomC hGeomD).trans
      (wide_source_eval_eq start outGroupedA outWide N lo hi key WideDirectContextWireCm.geometryAt hGeomC hGeomD).symm
  · exact (wide_source_eval_eq start outGroupedH outWide N lo hi key WideDirectContextWireCm.rowsAt hRowsC hRowsD).trans
      (wide_source_eval_eq start outGroupedA outWide N lo hi key WideDirectContextWireCm.rowsAt hRowsC hRowsD).symm
  · rw [← CofinalWidePortsMountCm.saved_alias]
    exact (wide_source_eval_eq start outGroupedH outWide N lo hi key FreshAuxAfterMainCm.auxSaved hSavC hSavD).trans
      (wide_source_eval_eq start outGroupedA outWide N lo hi key FreshAuxAfterMainCm.auxSaved hSavC hSavD).symm

private def stage1_main_budgets_auto
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) :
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
        [.row (pt.huv ▸ pt.opened.main.leafMain)]) :=
  stage1ProbeBudgets_of_poly_A (δ := (409 / 500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 1 0
    _ _ _ _ _ _ ((Rate.c 0).widen (by norm_num))
    (Eventually.of_forall fun _ _ => by change 1 ≤ 1 * _; simp)
    (Eventually.of_forall fun N _ => by
      have h3 : 3 ≤ ActualFieldDegree.degree (409 / 500) N := (ActualFieldDegree.rounding _).2.1
      unfold nMain Wave3GPrivateTenMainInputs.degree Wave3GPrivateTenMainInputs.δ TenScreenSchedule.delta_10; omega)
    (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := 409 / 500) (by norm_num)] with N hH _
      have h3 : 3 ≤ ActualFieldDegree.degree (409 / 500) N := (ActualFieldDegree.rounding _).2.1
      unfold nMain Wave3GPrivateTenMainInputs.degree Wave3GPrivateTenMainInputs.δ TenScreenSchedule.delta_10; omega)
    (Eventually.of_forall fun N pt => by
      rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
      letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
      exact opened.main.hPMainCoeff)
    (Eventually.of_forall fun N pt => by
      rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
      letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
      refine ⟨opened.main.leafMain, [], rfl, rfl, fun i => ?_⟩
      cases i with
      | none => exact (opened.main.hPMainForm none).symm
      | some j => exact j.elim0)

private def stage1_grp_budgets_auto
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100) :
    let X := Stage1Point rh grh column privateRates k
    let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
    Stage1ProbeBudgets (X := X)
      (fun N pt => CofinalGroupedAuxCm.cutoff
        (stockAuxPlan column margin N (pt.huv ▸ pt.pos)))
      (fun N _ => nGrp N)
      (fun N pt =>
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        pt.opened.groupedPool.aTailGrp.length)
      (fun N pt i =>
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
        pt.huv ▸ pt.opened.groupedProbe.PGrp i)
      ok
      (fun N pt =>
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
        ((pt.opened.groupedPool.gs.flatMap
          (Wave3GConcreteOpeningWiringCm.groupOutcomes (pt.u * pt.v) (nGrp (pt.u * pt.v)))).reverse.map
          (fun o => pt.huv ▸ o))) :=
  let X := Stage1Point rh grh column privateRates k
  have hmRate : Rate (13 / 100) (fun N (pt : X N) =>
      letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
      pt.opened.groupedPool.aTailGrp.length) := by
    have hauxQ : value column.auxiliaryCount ≤ (13 / 100 : ℚ) :=
      (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hAuxLe)
    have hu13 : Rate (X := X) (13 / 100) (fun N _ => LatePrivateCutoffs.units (13 / 100) N) := by
      have h := RetimedMainFloorSharpRateCm.units_rate (X := X) (b := (13 / 100 : ℚ)) (by norm_num)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h
    have hcnt : Rate (X := X) (13 / 100) (fun N _ => auxCount column N) := by
      apply hu13.mono
      exact Eventually.of_forall fun N _ => by
        unfold auxCount LatePrivateCutoffs.units
        apply Nat.pow_le_pow_right (by decide)
        apply Nat.ceil_mono
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hauxQ (Nat.cast_nonneg _)) (by norm_num)
    have hGrps : Rate (X := X) 0 (fun N _ => auxGroups N) := (Rate.c 8).left Rate.bits
    apply (hGrps.left hcnt).mono
    exact Eventually.of_forall fun N pt => by
      rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
      letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
      exact opened.groupedPool.hmGrpBound
  stage1ProbeBudgets_of_poly_A (δ := Coppersmith.kappa_u)
    (by linarith only [Coppersmith.kappa_u_bounds.1])
    (by linarith only [Coppersmith.kappa_u_bounds.2])
    (by linarith only [Coppersmith.kappa_u_bounds.2]) 1 0
    _ _ _ _ _ _ hmRate
    (Eventually.of_forall fun _ _ => by change 1 ≤ 1 * _; simp)
    (by
      filter_upwards [eventually_gt_atTop 0] with N hpos _
      have h3 : 3 ≤ ActualFieldDegree.degree Coppersmith.kappa_u N := (ActualFieldDegree.rounding _).2.1
      change Wave3GExactAuxDegree.degree N - 2 + 2 ≤ _
      rw [Wave3GExactAuxDegree.exact N hpos]; omega)
    (by
      filter_upwards [eventually_gt_atTop 0,
        NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
          (by linarith only [Coppersmith.kappa_u_bounds.1])] with N hpos hH _
      have h3 : 3 ≤ ActualFieldDegree.degree Coppersmith.kappa_u N := (ActualFieldDegree.rounding _).2.1
      change 2 * (Wave3GExactAuxDegree.degree N - 2 + 2) ≤ N.size
      rw [Wave3GExactAuxDegree.exact N hpos]; omega)
    (Eventually.of_forall fun N pt => by
      rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
      letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
      exact opened.groupedProbe.hPGrpCoeff)
    (Eventually.of_forall fun N pt => by
      rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
      letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
      refine ⟨opened.groupedPool.a0Grp, opened.groupedPool.aTailGrp, rfl, ?_, opened.groupedProbe.hPGrpForm⟩
      simpa only [List.map_id', groupedAcceptedFields] using opened.groupedPool.hGroupedFields)

private def stage1_wide_budgets_auto
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (colEq : value column.base = room.common) :
    let X := Stage1Point rh grh column privateRates k
    let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
    Stage1ProbeBudgets (X := X)
      (fun N pt => CofinalWideNumericCm.probeWidth
        (splitQuery column privateRates margin N (pt.huv ▸ pt.pos)))
      (fun N _ => nWide (B column) N)
      (fun _ _ => 0)
      (fun N pt =>
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
        pt.huv ▸ pt.opened.wide.PWide)
      ok
      (fun N pt =>
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
        [.row (pt.huv ▸ pt.opened.wide.leafWide)]) :=
  have hBVal : (B column : ℝ) = (room.common : ℝ) := by
    unfold CofinalPrivateSizeRatesCm.B; exact_mod_cast colEq
  have hBPos : 0 < (B column : ℝ) := by
    rw [hBVal]
    exact (Coppersmith.b_copp_pos.trans room.narrowLower).trans room.wider
  have hBCap : (B column : ℝ) ≤ 24 / 25 := by
    rw [hBVal]; exact room.commonCap
  have hDegPos : 0 < RetimedWideGeometryCm.degreeRate (B column) := by
    unfold RetimedWideGeometryCm.degreeRate; linarith
  have hDegLt2 : RetimedWideGeometryCm.degreeRate (B column) < 2 := by
    unfold RetimedWideGeometryCm.degreeRate; linarith
  have hDegRoom : RetimedWideGeometryCm.degreeRate (B column) / 3 < 49 / 100 := by
    unfold RetimedWideGeometryCm.degreeRate; linarith
  stage1ProbeBudgets_of_poly_A (δ := RetimedWideGeometryCm.degreeRate (B column))
    hDegPos hDegLt2 hDegRoom 1 0
    _ _ _ _ _ _ ((Rate.c 0).widen (by norm_num))
    (Eventually.of_forall fun _ _ => by change 1 ≤ 1 * _; simp)
    (Eventually.of_forall fun N _ => by
      have h3 : 3 ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N :=
        (ActualFieldDegree.rounding _).2.1
      unfold nWide; omega)
    (by
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually hDegPos.le] with N hH _
      have h3 : 3 ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N :=
        (ActualFieldDegree.rounding _).2.1
      unfold nWide; omega)
    (Eventually.of_forall fun N pt => by
      rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
      letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
      exact opened.wide.hPWideCoeff)
    (Eventually.of_forall fun N pt => by
      rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
      letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
      refine ⟨opened.wide.leafWide, [], rfl, rfl, fun i => ?_⟩
      cases i with
      | none => exact (opened.wide.hPWideForm none).symm
      | some j => exact j.elim0)

/-! #### 4.5 Unified Stage-1 Golden Opening Theorem -/

/-- Unified Stage-1 concrete execution on the production `source` and `privateOut`:
under the `Wave3GFloorDataCm.IdealFloorData` room hypotheses, `SplitAuxDecodeHyp`, and the
three `Stage1ProbeBudgets` hypotheses (Main, GroupedAux, Wide — each discharged in 1 line by
`stage1ProbeBudgets_of_poly_A` once `A` is polynomial), produces explicit `Rate (15 / 8)`
setup fees `wFirst`, `wGrouped`, `wPrelude` and a `Rate 0` resident feed fee `wFeed` such that
eventually for every `pt : Stage1Point rh grh column privateRates k N`, there exist
**history-independent** Stage-1 coins `cFirst, cGrouped, cPrelude`, stage outputs, and
resident setting `field` / corrected key `key` such that simultaneously for EVERY
`h : CofinalPrivateHistoryPlanCm.History`:
1. `pt.afterA = cFirst ++ cGrouped ++ cPrelude ++ pt.opened.wide.afterWideProbe`,
2. `firstRest.Exec`, `groupedRest.Exec`, `preludeRest.Exec` hold on `outPriv h` with
   `wFirst`, `wGrouped`, `wPrelude`,
3. `CofinalMainSignedSchedulerCm.admitted = true` on `overlay link (mainStart start) (outPrelude h)`,
4. `CofinalMainResidentFeedCm.block.Exec` holds at `wFeed` together with
   `MainActualResidentDispatchCm.Bound`,
5. `(outPrelude h) CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved qSplit)`,
6. `(outPrelude h) (CofinalMainSignedMountCm.capPort (.inl PrivateArchiveCapMountCm.ledger))` equals
   the exact capped reverse private ledger stream for `h`,
7. All Main (`phasePort`), GroupedAux (`outAux`), and Wide (`outWide`) archive, geometry, and
   probe postconditions are exposed cleanly for Stages 2, 3, and 4. -/
theorem stage1_golden_opening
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
    ∃ (headBand : ScaleBandJobCm.Spec) (restBands : List ScaleBandJobCm.Spec)
      (wFirst wGrouped wPrelude wFeed : Cost X),
      column.descending = headBand :: restBands ∧
      Rate (15 / 8) wFirst ∧
      Rate (15 / 8) wGrouped ∧
      Rate (15 / 8) wPrelude ∧
      Rate 0 wFeed ∧
      ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        let qSplit := splitQuery column privateRates margin (pt.u * pt.v) pt.pos
        let pStock := stockAuxPlan column margin (pt.u * pt.v) pt.pos
        let start := CofinalOversampleProductionObservedCm.source privateRates k pt.pos
        let firstJob := ExactAuxJobCodecCm.job pStock.numeric headBand
        let sLvl := MainCofinalLevelMountCm.query qSplit
          column.base.numerator column.base.denominator column.base.positive column.baseBound
        let drivers := CofinalMainCorrectedKeyCm.selectors qSplit
          column.base.numerator column.base.denominator column.base.positive column.baseBound
        ∃ (cFirst cGrouped cPrelude : List Bool)
          (outSetup : Store PrivateThenSetupCm.Setup Cell)
          (outAux : Store GroupedAuxAfterMainCm.Aux Cell)
          (outWide : Store CofinalGroupedAndWideCm.Wide Cell)
          (mainPhase : Store FreshSetupPhaseCm.Tape Cell)
          (grpTape : Store GroupedAuxProbeMountCm.Tape Cell)
          (wideTape : Store FreshAuxProbeMountCm.Tape Cell)
          (field : BitTape.Private.Entry.Setting k qSplit.N)
          (probes : T),
          let key := CofinalMainCorrectedKeyCm.installed qSplit
            column.base.numerator column.base.denominator column.base.positive column.baseBound
            field probes
          pt.afterA = cFirst ++ cGrouped ++ cPrelude ++ pt.opened.wide.afterWideProbe ∧
          field.key = MainSettledSettingCm.carry field.data .nil probes ∧
          field.s.N = 1 ∧
          field.s.Q = pt.opened.main.QMain ∧
          field.s.r = pt.opened.main.rMain ∧
          (∃ hn : field.s.n = nMain (pt.u * pt.v),
            hn ▸ BitYSetup.Field.Guard.F field.s = pt.opened.main.leafMain.field) ∧
          field.s.xs = pt.opened.main.leafMain.coefficients ∧
          field.bad = MainSettledSettingCm.discriminant (pt.u * pt.v) pt.opened.main.leafMain ∧
          outAux (.inl (.inl (.inl (.inl .bands)))) = tape (CofinalAuxInputCm.output pStock).left ∧
          (∃ yMain : T,
            OutcomeR (pt.u * pt.v) (Strong (nMain (pt.u * pt.v)))
              (.row pt.opened.main.leafMain) yMain ∧
            mainPhase (.inl (.inr (some false))) =
              tape (RetimedMainNoiseResidentCm.header
                (RetimedMainExactSetupCm.sigma (pt.u * pt.v) (B column)) (pt.u * pt.v)
                (nMain (pt.u * pt.v)) pt.opened.main.QMain pt.opened.main.rMain
                (WideActualFreshSetupGeometryCm.closure (pt.u * pt.v)
                  (nMain (pt.u * pt.v)) (MMain (pt.u * pt.v)))) ∧
            mainPhase (.inr none) =
              FieldArchiveDecodeCm.archive ([yMain].map fun y => .pair y .nil) ∧
            (∀ i, mainPhase (.inl (.inl i)) =
              ScanReader.state pt.opened.main.wordMain
                (Wave3GCompactProbeMount.encoded pt.opened.main.PMain
                  (some pt.opened.main.bookMain)) false i)) ∧
          (∃ grpRows : List T,
            List.Forall₂ (OutcomeR (pt.u * pt.v) (Strong (nGrp (pt.u * pt.v))))
              (pt.opened.groupedPool.gs.flatMap
                (Wave3GConcreteOpeningWiringCm.groupOutcomes (pt.u * pt.v) (nGrp (pt.u * pt.v)))).reverse
              grpRows ∧
            grpTape (GroupedAuxProbeMountCm.basePort (.inr none)) =
              FieldArchiveDecodeCm.archive (grpRows.map fun y => .pair y .nil) ∧
            (∀ i, grpTape (GroupedAuxProbeMountCm.basePort (.inl (.inl i))) =
              ScanReader.state pt.opened.groupedProbe.wordGrp
                (Wave3GCompactProbeMount.encoded pt.opened.groupedProbe.PGrp
                  (some pt.opened.groupedProbe.bookGrp)) false i) ∧
            grpTape (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
              tape (CompactSourceArchivePlanCm.savedHeader (pt.u * pt.v) (nGrp (pt.u * pt.v)) 0 0
                (WideActualFreshSetupGeometryCm.closure (pt.u * pt.v)
                  (nGrp (pt.u * pt.v)) (MGrp (pt.u * pt.v))))) ∧
          (∃ wideRaw : T,
            OutcomeR (pt.u * pt.v) (Strong (nWide (B column) (pt.u * pt.v)))
              (.row pt.opened.wide.leafWide) wideRaw ∧
            wideTape (.inl (.inr none)) = FieldArchiveDecodeCm.archive ([wideRaw].map fun y => .pair y .nil) ∧
            (∀ i, wideTape (.inl (.inl (.inl i))) =
              ScanReader.state pt.opened.wide.wordWide
                (Wave3GCompactProbeMount.encoded pt.opened.wide.PWide
                  (some pt.opened.wide.bookWide)) false i) ∧
            wideTape (.inl (.inl (.inr (some false)))) =
              tape (CompactSourceArchivePlanCm.savedHeader (pt.u * pt.v)
                (nWide (B column) (pt.u * pt.v)) 0 0
                (WideActualFreshSetupGeometryCm.closure (pt.u * pt.v)
                  (nWide (B column) (pt.u * pt.v)) (MWide (B column) (pt.u * pt.v))))) ∧
          outWide WideDirectContextWireCm.geometryAt =
            tape (FreshSetupPacketCm.payload (pt.u * pt.v) (CofinalWideNumericCm.level qSplit)
              (CofinalWideNumericCm.height qSplit) 1
              (WideEnumeratedSetupReceiptCm.closure (CofinalWideNumericCm.level qSplit)
                (WideLiteralFreshSeedCm.actual (pt.u * pt.v)
                  (CofinalWideNumericCm.level qSplit) (CofinalWideNumericCm.height qSplit)))) ∧
          MainActualResidentDispatchCm.Bound
            (MainRetimedMarkedReserveCm.plan qSplit.N (MainLevelTapeNumbersCm.B sLvl))
            key drivers.1 drivers.2
            (MainResidentFloorDispatchCm.stored
              (MainRetimedMarkedReserveCm.plan qSplit.N (MainLevelTapeNumbersCm.B sLvl)) probes) ∧
          (∀ h : CofinalPrivateHistoryPlanCm.History,
            let outPrivA := CofinalOversampleProductionObservedCm.privateOut
              column privateRates margin k pt.pos (classEquiv.symm pt.x.1) pt.hA
            let outFirstA := overlay setupLink (PrivateThenSetupCm.bank outPrivA (fun _ => [])) outSetup
            let outGroupedA := overlay aux (GroupedAuxAfterMainCm.bank outFirstA) outAux
            let outPreludeA := overlay wide (CofinalGroupedAndWideCm.bank outGroupedA) outWide
            let outPrivH := CofinalOversampleProductionObservedCm.privateOut
              column privateRates margin k pt.pos (classEquiv.symm pt.x.1) h
            let outFirstH := overlay setupLink (PrivateThenSetupCm.bank outPrivH (fun _ => [])) outSetup
            let outGroupedH := overlay aux (GroupedAuxAfterMainCm.bank outFirstH) outAux
            let outPreludeH := overlay wide (CofinalGroupedAndWideCm.bank outGroupedH) outWide
            let mA := CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore
                (CofinalMainResidentFeedCm.clearSourceD outPreludeA)
                qSplit.N firstJob.lower firstJob.upper 0 key.key [])
              (tape key.key) (tape (BandLowerDependenciesCm.bounds firstJob.lower firstJob.upper))
            let mH := CofinalMainSignedContextCm.bank
              (CofinalMainSignedMountCm.finishStore
                (CofinalMainResidentFeedCm.clearSourceD outPreludeH)
                qSplit.N firstJob.lower firstJob.upper 0 key.key [])
              (tape key.key) (tape (BandLowerDependenciesCm.bounds firstJob.lower firstJob.upper))
            let sA := overlay CofinalWinningDriverCm.main (searchStart start) mA
            let sH := overlay CofinalWinningDriverCm.main (searchStart start) mH
            sH (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
              sA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
            sH (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
              sA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
            sH CofinalWidePortsMountCm.savedAt = sA CofinalWidePortsMountCm.savedAt) ∧
          (∀ h : CofinalPrivateHistoryPlanCm.History,
            let outPriv := CofinalOversampleProductionObservedCm.privateOut
              column privateRates margin k pt.pos (classEquiv.symm pt.x.1) h
            let outFirst := overlay setupLink (PrivateThenSetupCm.bank outPriv (fun _ => [])) outSetup
            let outGrouped := overlay aux (GroupedAuxAfterMainCm.bank outFirst) outAux
            let outPrelude := overlay wide (CofinalGroupedAndWideCm.bank outGrouped) outWide
            firstRest.Exec (overlay privateLink (firstStart start) outPriv)
              outFirst cFirst (wFirst N pt) ∧
            groupedRest.Exec (overlay front (groupedStart start) outFirst)
              outGrouped cGrouped (wGrouped N pt) ∧
            preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped)
              outPrelude cPrelude (wPrelude N pt) ∧
            CofinalMainSignedSchedulerCm.admitted
              (peek (overlay link (mainStart start) outPrelude)) = true ∧
            CofinalMainResidentFeedCm.block.Exec
              (overlay link (mainStart start) outPrelude)
              (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD outPrelude)
                key.key firstJob.lower firstJob.upper [])
              (wFeed N pt) ∧
            outPrelude CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved qSplit) ∧
            outPrelude (.inl (GroupedAuxAfterMainCm.entryPort (.inl (.inl (.inl (.inl .bands)))))) =
              tape (CofinalAuxInputCm.output pStock).left ∧
            outPrelude (CofinalMainSignedMountCm.capPort (.inl PrivateArchiveCapMountCm.ledger)) =
              (PrivateArchiveCapCm.stream
                (h.rows.take (PrivateOversamplePortsCm.ceiling
                  (privateQuery privateRates (pt.u * pt.v) pt.pos)))).reverse ∧
            outPrelude (CofinalMainSignedMountCm.capPort (.inr .minimum)) =
              Compact.bin (Wave3GPrivateTenRows32.target (pt.u * pt.v)
                (PrivateArrayQuotaMountCm.B (privateQuery privateRates (pt.u * pt.v) pt.pos))) ∧
            (∀ c : Compact.Stack,
              outPrelude (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original c)) =
                FreshSetupBootCm.configured (pt.u * pt.v)
                  (ScheduledNativeClockCm.packedIndex k (pt.u * pt.v))
                  (ScheduledNativeClockCm.cutoff k (pt.u * pt.v))
                  (FreshSetupPacketCm.payload (pt.u * pt.v)
                    (RetimedMainCofinalResumeCm.degree qSplit)
                    (RetimedMainCofinalResumeCm.height qSplit) 1
                    (T.pair (.lam BitYBaseCalls.initBody)
                      (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree qSplit)
                        (WideLiteralFreshSeedCm.actual (pt.u * pt.v)
                          (RetimedMainCofinalResumeCm.degree qSplit)
                          (RetimedMainCofinalResumeCm.height qSplit))))) false c) ∧
            (∀ i, outPrelude (CofinalMainSignedMountCm.phasePort i) = mainPhase i) ∧
            (∀ i, outPrelude (.inl (GroupedAuxAfterMainCm.entryPort
              (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)))) = grpTape i) ∧
            (∀ i, outPrelude (CofinalGroupedAndWideCm.widePort
              (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))) = wideTape i)) := by
  intro X
  obtain ⟨headBand, restBands, hDesc⟩ := descending_nonempty room column descEq
  have hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxColEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  let qF := qFam rh grh column privateRates margin k
  let pF := pFam rh grh column privateRates margin k
  have hqN := qFam_N rh grh column privateRates margin k
  have hpN := pFam_N rh grh column privateRates margin k
  let restPlanMain : T := .pair .nil
    (WideEnumeratedContextPlanCm.table (WideEnumeratedCofinalPlanCm.rates column margin)).tree
  have hMainRates : ∀ N (pt : X N),
      (qF N pt).tail.right.left =
        .pair (num column.base.numerator) (.pair (num column.base.denominator) restPlanMain) :=
    fun N pt => splitQuery_mainRates column privateRates margin N (pt.huv ▸ pt.pos)
  -- Invoke the three modular Stage-1 bundles with unconditional `SplitPlan` & `A = 1` budgets!
  obtain ⟨wMainSetup, readPrice, cMainFn, outSetupFn, mainPhaseFn, fieldFn, probesMainFn, yMainFn,
      hWMainSetupRate, hReadPriceRate, hFieldKeyRate, hMainEv⟩ :=
    stage1_main_bundle rh grh column privateRates margin k padding
      (stage1_main_budgets_auto rh grh column privateRates margin k)
  obtain ⟨wGrpSetup, cGrpFn, outAuxFn, grpTapeFn, grpRowsFn, hWGrpSetupRate, hGrpEv⟩ :=
    stage1_grouped_bundle rh grh column privateRates margin k hAuxLe
      (splitAuxDecodeHyp_of_splitPlan column privateRates margin)
      (stage1_grp_budgets_auto rh grh column privateRates margin k hAuxLe)
  obtain ⟨wWideSetup, cWideFn, outWideFn, wideTapeFn, wideRawFn, hWWideSetupRate, hWideEv⟩ :=
    stage1_wide_bundle rh grh room column privateRates margin k colEq
      (stage1_wide_budgets_auto rh grh room column privateRates margin k colEq)
  -- Resident Feed (`Rate 0`) uniformly over `Y N := X N × History`
  let Y : ℕ → Type := fun N => X N × CofinalPrivateHistoryPlanCm.History
  let outPrivFn : ∀ N, Y N → Store PlannedPrivateEntryCm.Tape Cell := fun _ y =>
    letI : Fact (2 < y.1.u) := y.1.hu; letI : Fact (2 < y.1.v) := y.1.hv
    CofinalOversampleProductionObservedCm.privateOut column privateRates margin k y.1.pos
      (classEquiv.symm y.1.x.1) y.2
  let outFirstFn : ∀ N, Y N → Store PrivateThenSetupCm.Tape Cell := fun N y =>
    overlay setupLink (PrivateThenSetupCm.bank (outPrivFn N y) (fun _ => [])) (outSetupFn N y.1)
  let outGroupedFn : ∀ N, Y N → Store GroupedAuxAfterMainCm.Tape Cell := fun N y =>
    overlay aux (GroupedAuxAfterMainCm.bank (outFirstFn N y)) (outAuxFn N y.1)
  let outPreludeFn : ∀ N, Y N → Store CofinalGroupedAndWideCm.Tape Cell := fun N y =>
    overlay wide (CofinalGroupedAndWideCm.bank (outGroupedFn N y)) (outWideFn N y.1)
  have hLimitRateY : Rate (X := Y) 0 (fun N _ => (ScheduledNativeClockCm.cutoff k N).size) := by
    let S := {N : ℕ // 0 < N}
    have hCutFast := ScheduledNativeClockCm.cutoff_fast
      (S := S) (e := fun s => num s.1) (w := fun s => s.1.size + k.size + 2)
      (k := fun _ => k) (N := fun s => s.1)
      ⟨BitYFeasible.Small.scale.mono (fun _ => by omega), BitYFeasible.Fast.const (num k)⟩
      ⟨BitYFeasible.Small.scale.mono (fun _ => by omega), BitYFeasible.Fast.input⟩
      (fun s => s.2)
    obtain ⟨eC, hEC⟩ := hCutFast.width
    apply (((Rate.bits.add (Rate.c (k.size + 4))).pow eC)).mono
    filter_upwards [eventually_gt_atTop 0] with N hpos _
    exact hEC ⟨N, hpos⟩
  have hSpecsRateY : Rate (X := Y) 0 (fun N y => width (ScaleBandPlanCm.specs (pF N y.1).bands)) :=
    Rate.c (width (ScaleBandPlanCm.specs column.descending))
  have hSavedRateY : Rate (X := Y) 0 (fun N y => width (ProbePlanNumbersCm.saved (qF N y.1))) := by
    have hLit : ∀ N (y : Y N), ProbePlanNumbersCm.saved (qF N y.1) =
        EnumeratedScheduleCm.packet N (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) :=
      fun N y => splitQuery_saved column privateRates margin N (y.1.huv ▸ y.1.pos)
    apply (((Rate.c 4).left Rate.bits).add
      (Rate.c (width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) + 20))).mono
    exact Eventually.of_forall fun N y => by
      rw [hLit N y]; unfold EnumeratedScheduleCm.packet; rw [TreeIO.pair_width]
      have := Genus.width_num N; omega
  have hReadRateY : Rate (X := Y) 0 (fun N y => readPrice N y.1) :=
    ⟨le_rfl, fun ε hε => by filter_upwards [hReadPriceRate.bound ε hε] with N hN y; exact hN y.1⟩
  have hFieldKeyRateY : Rate (X := Y) 0 (fun N y => width (fieldFn N y.1).key) :=
    ⟨le_rfl, fun ε hε => by filter_upwards [hFieldKeyRate.bound ε hε] with N hN y; exact hN y.1⟩
  have hDLenY : Rate (X := Y) 0 (fun N y => (outPreludeFn N y CofinalMainResidentFeedCm.sourceDPort).length) := by
    have hMainDegY : Rate (X := Y) 0 (fun N y => RetimedMainCofinalResumeCm.degree (qF N y.1)) := by
      apply Rate.bits.mono
      filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := 409 / 500) (by norm_num)] with N hH y
      have hD := hMainDeg_eq rh grh column privateRates margin k N y.1
      rw [hD]
      have h3 : 3 ≤ ActualFieldDegree.degree (409 / 500) N := (ActualFieldDegree.rounding _).2.1
      unfold nMain Wave3GPrivateTenMainInputs.degree Wave3GPrivateTenMainInputs.δ TenScreenSchedule.delta_10; omega
    have hMainHtY : Rate (X := Y) 0 (fun N y => (RetimedMainCofinalResumeCm.height (qF N y.1)).size) := by
      apply Rate.bits.mono
      exact Eventually.of_forall fun N y => by
        have hHt := hMainHeight_eq rh grh column privateRates margin k N y.1
        rw [hHt]
        apply Nat.size_le_size
        unfold MMain Wave3GPrivateTenMainInputs.fieldHeight AuxiliaryPrintedScales.height
          Wave3GPrivateTenMainInputs.δ TenScreenSchedule.delta_10
        exact floor_rpow_inv_le N _ (by have h3 : 3 ≤ ActualFieldDegree.degree (409 / 500) N := (ActualFieldDegree.rounding _).2.1; omega)
    apply (WideActualFreshSetupGeometryCm.rate hMainDegY hMainHtY).mono
    filter_upwards [hMainEv] with N hM y
    have hRes : restore (.inl (FreshAuxAfterMainCm.original .d)) = none := rfl
    change (overlay wide (CofinalGroupedAndWideCm.bank (outGroupedFn N y)) (outWideFn N y.1)
      (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .d))).length ≤ _
    rw [(CofinalMainSourcePortsCm.wide_preserved (outGroupedFn N y) (outWideFn N y.1) _ hRes).trans
      (CofinalMainSourcePortsCm.grouped_preserved (outFirstFn N y) (outAuxFn N y.1) _ hRes)]
    change (overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inl (.inl (.inl .d))))).length ≤ _
    rw [overlay_at setupLink _ _ (i := .inl (.inl (.inl .d))) rfl, (hM y.1).1]
    change (tape (FreshSetupPacketCm.payload N (RetimedMainCofinalResumeCm.degree (qF N y.1))
      (RetimedMainCofinalResumeCm.height (qF N y.1)) 1
      (WideActualFreshSetupGeometryCm.closure N (RetimedMainCofinalResumeCm.degree (qF N y.1))
        (RetimedMainCofinalResumeCm.height (qF N y.1))))).length ≤ _
    rw [TreeIO.tape_len]
  obtain ⟨feedFeeY, hFeedFeeYRate, hFeedEvY⟩ :=
    Wave3GConcreteMainSetupBoundsCm.resident_feed_rate_bounded (X := Y) (k := k)
      (fun N y => CofinalMainResidentStageCm.residentBank (outPreludeFn N y) [] [] [] [] [])
      outPreludeFn (fun _ _ => []) (fun N y => pF N y.1)
      (fun _ _ => headBand) (fun _ _ => restBands)
      (fun N _ => ScheduledNativeClockCm.cutoff k N)
      (fun N y => qF N y.1)
      column.base.numerator column.base.denominator column.base.positive column.baseBound
      (fun _ _ => restPlanMain) (fun N y => probesMainFn N y.1)
      (fun N y => fieldFn N y.1) (fun N y => readPrice N y.1)
      (fun N y => hpN N y.1) (fun N y => hqN N y.1)
      (fun _ _ => hDesc)
      hLimitRateY hSpecsRateY hSavedRateY hReadRateY hFieldKeyRateY hDLenY
      (Eventually.of_forall fun _ _ => rfl)
      (by
        filter_upwards [hGrpEv] with N hG y
        change outPreludeFn N y (.inl (.inl (.inr (.inl (.inl (.inl .bands)))))) = _
        dsimp only [outPreludeFn]
        rw [overlay_off wide _ _ wide_fromSlot_bands_none]
        exact (overlay_at aux (GroupedAuxAfterMainCm.bank (outFirstFn N y)) (outAuxFn N y.1)
          (i := .inl (.inl (.inl (.inl .bands)))) rfl).trans (hG y.1).2.2.2.1)
      (by
        filter_upwards [hWideEv] with N hW y
        change outPreludeFn N y (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .x)) = Compact.bin N
        exact (overlay_at wide (CofinalGroupedAndWideCm.bank (outGroupedFn N y)) (outWideFn N y.1)
          (i := FreshAuxAfterMainCm.auxPublic .x) rfl).trans (hW y.1).2.2.2.2.1)
      (by
        filter_upwards [hWideEv] with N hW y
        change outPreludeFn N y (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original .j)) =
          Compact.bin (BitYBatch.pack k (ScheduledNativeClockCm.cutoff k N))
        exact (overlay_at wide (CofinalGroupedAndWideCm.bank (outGroupedFn N y)) (outWideFn N y.1)
          (i := FreshAuxAfterMainCm.auxPublic .j) rfl).trans (hW y.1).2.2.2.2.2.1)
      (by filter_upwards [hMainEv] with N hM y; exact (hM y.1).2.2.2.1)
      (Eventually.of_forall fun N y => hMainRates N y.1)
      (by
        filter_upwards [hWideEv] with N hW y
        exact (overlay_at wide (CofinalGroupedAndWideCm.bank (outGroupedFn N y)) (outWideFn N y.1)
          (i := FreshAuxAfterMainCm.auxSaved) rfl).trans (hW y.1).2.2.1)
      (by
        filter_upwards [hMainEv, hWideEv] with N hM hW y
        have hMp := hM y.1
        have hWp := hW y.1
        have hCoreEq := stage1_core_eq (outPrivFn N y) (outSetupFn N y.1) (outAuxFn N y.1)
          (outWideFn N y.1) (mainPhaseFn N y.1) (qF N y.1) k padding N
          ((splitQuery_index column privateRates margin padding N (y.1.huv ▸ y.1.pos)).trans hk.symm)
          hMp.1 hWp.2.2.2.2.1 hWp.2.2.2.2.2.1 hWp.2.2.2.2.2.2.1
        have hExec := hMp.2.2.2.2.2.2.2.2.2.2.1
        rw [← hCoreEq] at hExec
        exact hExec)
  -- Collapse `feedFeeY : Cost Y` to `h`-independent `wFeed : Cost X` preserving `Rate 0`
  let wFeed : Cost X := fun N _ =>
    if hB : BddAbove (Set.range (feedFeeY N)) then sSup (Set.range (feedFeeY N)) else 0
  have hWFeedRate : Rate 0 wFeed := by
    refine ⟨le_rfl, fun ε hε => ?_⟩
    filter_upwards [hFeedFeeYRate.bound ε hε] with N hN pt
    have hB : BddAbove (Set.range (feedFeeY N)) := by
      refine ⟨Nat.ceil (Real.exp ((0 + ε) * H N)), ?_⟩
      rintro _ ⟨y, rfl⟩
      exact (Nat.cast_le (α := ℝ)).mp ((hN y).trans (Nat.le_ceil _))
    rw [show wFeed N pt = sSup (Set.range (feedFeeY N)) from dite_eq_left_of_eq_true (eq_true hB)]
    by_cases hNE : (Set.range (feedFeeY N)).Nonempty
    · obtain ⟨yMax, hyMax⟩ := Nat.sSup_mem hNE hB
      rw [← hyMax]; exact hN yMax
    · rw [Set.not_nonempty_iff_eq_empty.mp hNE, csSup_empty]
      simp only [Nat.bot_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le
  have hWFeedGe : ∀ᶠ N : ℕ in atTop, ∀ (pt : X N) (h : CofinalPrivateHistoryPlanCm.History),
      feedFeeY N (pt, h) ≤ wFeed N pt := by
    filter_upwards [hFeedFeeYRate.bound 1 one_pos] with N hN pt h
    have hB : BddAbove (Set.range (feedFeeY N)) := by
      refine ⟨Nat.ceil (Real.exp ((0 + 1) * H N)), ?_⟩
      rintro _ ⟨y, rfl⟩
      exact (Nat.cast_le (α := ℝ)).mp ((hN y).trans (Nat.le_ceil _))
    rw [show wFeed N pt = sSup (Set.range (feedFeeY N)) from dite_eq_left_of_eq_true (eq_true hB)]
    exact le_csSup hB ⟨(pt, h), rfl⟩
  -- Final assembly
  let wFirst : Cost X := fun N pt => wMainSetup N pt + 2
  let wGrouped : Cost X := fun N pt => wGrpSetup N pt + 2
  let wPrelude : Cost X := fun N pt => wWideSetup N pt + 2
  refine ⟨headBand, restBands, wFirst, wGrouped, wPrelude, wFeed, hDesc,
    hWMainSetupRate.add ((Rate.c 2).widen (by norm_num)),
    hWGrpSetupRate.add ((Rate.c 2).widen (by norm_num)),
    hWWideSetupRate.add ((Rate.c 2).widen (by norm_num)),
    hWFeedRate, ?_⟩
  filter_upwards [hMainEv, hGrpEv, hWideEv, hFeedEvY, hWFeedGe] with N hME hGE hWE hFE hFG
  intro pt
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  have hMp := hME pt'
  have hGp := hGE pt'
  have hWp := hWE pt'
  have hAfterSplitAll : afterA = cMainFn (u * v) pt' ++ cGrpFn (u * v) pt' ++ cWideFn (u * v) pt' ++ opened.wide.afterWideProbe :=
    hMp.2.2.1.trans
      ((congrArg (cMainFn (u * v) pt' ++ ·) (hGp.1.trans (congrArg (cGrpFn (u * v) pt' ++ ·) hWp.1))).trans
        (by rw [List.append_assoc, List.append_assoc]))
  refine ⟨cMainFn (u * v) pt', cGrpFn (u * v) pt', cWideFn (u * v) pt',
    outSetupFn (u * v) pt', outAuxFn (u * v) pt', outWideFn (u * v) pt',
    mainPhaseFn (u * v) pt', grpTapeFn (u * v) pt', wideTapeFn (u * v) pt',
    fieldFn (u * v) pt', probesMainFn (u * v) pt',
    hAfterSplitAll, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
    hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1,
    hGp.2.2.2.1,
    ⟨yMainFn (u * v) pt', hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨grpRowsFn (u * v) pt', hGp.2.2.2.2.2.2.2.2.1, hGp.2.2.2.2.2.2.2.2.2.1,
      hGp.2.2.2.2.2.2.2.2.2.2.1, hGp.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨wideRawFn (u * v) pt', hWp.2.2.2.2.2.2.2.2.1, hWp.2.2.2.2.2.2.2.2.2.1,
      hWp.2.2.2.2.2.2.2.2.2.2.1, hWp.2.2.2.2.2.2.2.2.2.2.2⟩,
    hWp.2.2.2.1,
    (hFE (pt', CofinalPrivateHistoryPlanCm.empty)).2,
    fun h => wide_sources_indep_step
      (CofinalOversampleProductionObservedCm.source privateRates k pos)
      (outGroupedFn (u * v) (pt', hA)) (outGroupedFn (u * v) (pt', h))
      (outWideFn (u * v) pt') (qF (u * v) pt').N
      (ExactAuxJobCodecCm.job (pF (u * v) pt').numeric headBand).lower
      (ExactAuxJobCodecCm.job (pF (u * v) pt').numeric headBand).upper
      (CofinalMainCorrectedKeyCm.installed (qF (u * v) pt')
        column.base.numerator column.base.denominator column.base.positive column.baseBound
        (fieldFn (u * v) pt') (probesMainFn (u * v) pt')).key,
    fun h => stage1_history_step column privateRates margin padding k hk pos (classEquiv.symm x.1) h headBand
      (outSetupFn (u * v) pt') (outAuxFn (u * v) pt') (outWideFn (u * v) pt')
      (mainPhaseFn (u * v) pt') (grpTapeFn (u * v) pt') (wideTapeFn (u * v) pt')
      (fieldFn (u * v) pt') (probesMainFn (u * v) pt')
      (cMainFn (u * v) pt') (cGrpFn (u * v) pt') (cWideFn (u * v) pt')
      (wMainSetup (u * v) pt') (wGrpSetup (u * v) pt') (wWideSetup (u * v) pt') (wFeed (u * v) pt')
      hMp.1 hMp.2.1 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 hGp.2.2.2.2.1 hGp.2.2.2.2.2.1 hGp.2.2.2.2.2.2.1
      hGp.2.2.2.2.2.2.2.1 hWp.2.1 hWp.2.2.1 hWp.2.2.2.2.1 hWp.2.2.2.2.2.1 hWp.2.2.2.2.2.2.1
      hWp.2.2.2.2.2.2.2.1 (((hFE (pt', h)).1).mono (hFG pt' h))⟩

end Wave3GConcreteGoldenStage1Cm

#print axioms Wave3GConcreteGoldenStage1Cm.mainOneSlotNonRow_mean
#print axioms Wave3GConcreteGoldenStage1Cm.setupBadStrict_eventual
#print axioms Wave3GConcreteGoldenStage1Cm.setupBadStrict_room_eventual
#print axioms Wave3GConcreteGoldenStage1Cm.not_setupBadStrict_concrete_unpack
#print axioms Wave3GConcreteGoldenStage1Cm.stage1ProbeBudgets_of_poly_A
#print axioms Wave3GConcreteGoldenStage1Cm.retimedMain_replyFits
#print axioms Wave3GConcreteGoldenStage1Cm.retimedMainRoom_rate
#print axioms Wave3GConcreteGoldenStage1Cm.split_auxFromPlan_exec
#print axioms Wave3GConcreteGoldenStage1Cm.split_grouped_setup_rate_bounded
#print axioms Wave3GConcreteGoldenStage1Cm.main_settled_read_rate0
#print axioms Wave3GConcreteGoldenStage1Cm.draw_exec_unique
#print axioms Wave3GConcreteGoldenStage1Cm.splitAuxDecodeHyp_of_splitPlan
#print axioms Wave3GConcreteGoldenStage1Cm.stage1_golden_opening
