/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1BridgeCm
public import Wave3GConcreteGoldenStage2ReadyCm
public import Wave3GConcreteGoldenOddNarrowReachCm
public import Wave3GConcreteGoldenWideExecBridgeCm
public import Wave3GConcreteGoldenStage3ExecPackCm_draft
public import Wave3GConcreteGoldenStage4ExecPackCm_draft
public import Wave3GConcreteGoldenExecInstCm_draft
public import Wave3GConcreteCRTDepositRootCm
public import Wave3GConcreteMixedWorkBoundsCm
public import Wave3GConcreteGoldenDriverWorkCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWinningDriverCm
import all CofinalDriverLayoutCm
public import PrivateMixedErasureDriverCm
public import CofinalNativeResumeCm
public import CofinalOddNarrowRunCm
public import CofinalNarrowWideStageCm
import all CofinalPostNarrowRecipeSlotsCm
import all CofinalWideFirstHistoryCm
import all CofinalNativeMixedReachedCm
import all CofinalOddNarrowRunCm
import all CorrectedBandTargetQueueCm
import all Wave3GConcreteGoldenOddNarrowReachCm
import all PrivateThenSetupCm
import all RelaxedTerminalReaderCm
import all CompactFactorReturnCm
import all BandPointCm
import all NarrowBulkJoinInputCm

@[expose] public section

/-! Stage-3-to-Stage-4 Post-`scan2` Port Preservation, `viewEqExact` Alignment, and
Concrete `ReachedNarrowDriverCm` Execution (`Wave3GConcreteGoldenStage4ViewBridgeCm` — Blocker 4):

1. **Stage-1/2 Tape Survival Across Stage 3 & Post-Narrow onto `mirrored (afterNarrowRecipes mNar ...)`**:
   - Proves `finishPort_ne_inr_inl`, `finishPort_directPort_ne_compact`, `historyPort_ne_compact`,
     `narrowPort_ne_compact`.
   - `stage3_postNarrow_preserves_inr_inl`: EVERY `.inr (.inl q)` port on `mPrep` survives
     `mWideOfPrep` -> `mirrorMain` -> `install` -> `CofinalOddNarrowRunCm.returned` ->
     `afterNarrowRules` -> `afterNarrowRecipes` -> `CofinalNativeMixedReachedCm.mirrored`!
   - `stage3_postNarrow_preserves_compact`: EVERY `Compact.Stack` port `.inl p` (including
     `CofinalWinningRecoveryBootCm.original = .inl .x`) survives untouched!
   - `stage3_postNarrow_preserves_past_front`: preserves `pastAt` and `frontAt` from
     `returned_oddNarrow_stage4_ports` onto `mirrored (afterNarrowRecipes mNar ...)`.
   - `stage3_postNarrow_preserves_stage1_ports`: specializes preservation to all 10 Stage-1
     family/archive/probe ports (`CofinalLiveFieldFamilyCm.source (.main/.wide/.narrow) _`,
     `CofinalPostNarrowProbeBooksCm.{mainAt, wideAt, narrowAt}`,
     `CofinalPostNarrowRecipeSlotsCm.groupedArchive`)!
2. **Concrete Post-`scan2` `multiRulesAndRecipes`, `Snapshot`, `SurveyFit`, and `FieldTrace`**:
   - `multiRulesAndRecipes_exec_from_oddNarrow`: executes `multiRulesAndRecipes` on `mNar` using
     `returned_oddNarrow_stage4_ports`, `CofinalPostNarrowMultiRulesCm.reached`, and
     `CofinalPostNarrowRecipeSlotsCm.reached`.
   - `buildPostScan2SnapshotAndTraces`: assembles `(snap, sized, ma, wi, na)` directly on
     `CofinalNativeMixedReachedCm.mirrored (afterNarrowRecipes mNar ...)`!
3. **Canonical `viewEqExact` Alignment (`CofinalNativeResumeCm.view mMix = bank (preResumeBase ...) scanScratch`)**:
   - Defines canonical projections `scanScratchOfMix`, `nStoreOfMix`, `wideStoreOfMix`,
     `oldBandOfMix`, `maskStoreOfMix` (with `sameBand := fun _ => rfl`!), and `requestsStoreOfMix`.
   - `viewEqExact_of_port_checks`: proves full `viewEqExact` from just the 4 clean port checks
     (`hMaskBandZero`, `hGateBlank`, `hErasureScratch`, `hDriverMatch`).
   - `nStoreOfMix_eq_mNar`: proves `nStoreOfMix mMix i = mNar (narrowPort i)` whenever `mMix`
     agrees with `mNar` on `narrowPort i`, directly delivering `clearMiss`, `readFirstCerts`,
     and `readLaterCerts` from `returned_oddNarrow_stage4_ports`!
4. **Concrete `ReachedNarrowDriverCm.fixedBlock` Execution (`hDriverExec`, `hDriverCov`,
   `hDriverCompact`, `hDriverSafe`) & Stage-4 Work-Rate Helpers**:
   - `driverExec_of_wire` & `driverExec_irrel_common`: directly discharges `hDriverExec`
     (uniformly across `hCommon : Common reference ledgerT`!), `hDriverCov`, `hDriverCompact`,
     and `hDriverSafe` via `ReachedNarrowDriverCm.continued` + `block_fixed`!
   - `stage4_post_scan2_work_rates`: provides `Rate a` bounds for `wideFirstMixedWorkBound` and
     `copyWorkBound + 1 + driverWork` ready for `concrete_stage4_room_ready_eventual_at_bFull`. -/
noncomputable section
namespace Wave3GConcreteGoldenStage4ViewBridgeCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (tape width)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open PrivateMixedDriverTailCm (Ledger chosen drawBits)
open NativeMixedLedger (Family)
open ReachedNarrowMultiRuleFramesCm (Multi certificates)
open ReachedNarrowCRTPublicCm (Common)
open LaterBandTargetLatchCm (latch)
open CofinalWinningDriverCm (Tape finishPort)
open CofinalOddNarrowRunCm (historyPort narrowPort returned)
open NarrowHistoryResultTransferCm (target)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit)
open CofinalWinningMixedCm (FieldTrace)
open ReachedBandPrivateDriverCm (Bands bandFailure erasureBand compactAt tagAt)
open Wave3GConcreteGoldenStage3InstCm (afterNarrowRules afterNarrowRecipes)
open Wave3GConcreteGoldenOddNarrowReachCm
  (TwoPassOddNarrowData buildOddNarrowReach returned_oddNarrow_stage4_ports
   buildPostNarrowSnapshot postNarrowSurveyLimit buildPostNarrowSurveyFit
   buildPostNarrowFieldTrace)
open Wave3GConcreteGoldenWideExecBridgeCm (mWideOfPrep mWideOfPrep_other)
open Wave3GConcreteCRTDepositRootCm (wireOfMixedStore preResumeBase)
open private publicOrPrivate from CofinalWinningDriverCm
open private shared from CofinalDriverLayoutCm
open PrivateMixedErasureDriverCm (start)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 180000

local instance : DecidableEq Tape := Classical.decEq _

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 1. Stage-3 & Post-Narrow Port Preservation (`mPrep → ... → mirrored`) -/

/-- `CofinalWinningDriverCm.finishPort p` never lands on any Stage-1 `.inr (.inl q)` port. -/
theorem finishPort_ne_inr_inl (p : CofinalWinningDriverCm.Finish) (q : CofinalWinningDriverCm.Main) :
    finishPort p ≠ .inr (.inl q) := by
  unfold finishPort publicOrPrivate
  split_ifs <;> nofun

/-- `finishPort (.inr (directPort i))` never lands on any public `Compact.Stack` port `.inl p`. -/
theorem finishPort_directPort_ne_compact (i : NarrowWideDirectRecoveryCm.Direct) (p : Compact.Stack) :
    finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i)) ≠ .inl p := by
  unfold finishPort publicOrPrivate
  have hMiss : ¬ ∃ c : Compact.Stack,
      CofinalNarrowWideStageCm.compactAt c = .inr (NarrowWideDirectRecoveryCm.directPort i) := by
    rintro ⟨c, hc⟩
    cases i with
    | inl _ => cases hc
    | inr _ => cases hc
  rw [dite_eq_right hMiss]
  nofun

/-- `CofinalOddNarrowRunCm.historyPort p` never lands on any `Compact.Stack` port `.inl c`. -/
theorem historyPort_ne_compact (p : CofinalOddNarrowRunCm.History) (c : Compact.Stack) :
    historyPort p ≠ .inl c := by
  unfold historyPort finishPort publicOrPrivate
  have hMiss : ¬ ∃ c' : Compact.Stack, CofinalNarrowWideStageCm.compactAt c' = .inl p := by
    rintro ⟨c', hc'⟩; cases hc'
  rw [dite_eq_right hMiss]
  nofun

/-- `CofinalOddNarrowRunCm.narrowPort p` never lands on any `Compact.Stack` port `.inl c`. -/
theorem narrowPort_ne_compact (p : CofinalOddNarrowRunCm.Narrow) (c : Compact.Stack) :
    narrowPort p ≠ .inl c := by
  unfold narrowPort finishPort publicOrPrivate
  have hMiss : ¬ ∃ c' : Compact.Stack,
      CofinalNarrowWideStageCm.compactAt c' = .inr (CofinalNarrowWideStageCm.narrowAt p) := by
    rintro ⟨c', hc'⟩; cases hc'
  rw [dite_eq_right hMiss]
  nofun

/-- Helper: `CofinalOddNarrowRunCm.returned m done p = m p` whenever `p` is neither a `historyPort`
nor a `narrowPort`! -/
theorem returned_other (m : Store Tape Cell) (done : Store CofinalOddNarrowRunCm.History Cell)
    (p : Tape)
    (hHist : ∀ i, historyPort i ≠ p)
    (hNar : ∀ i, narrowPort i ≠ p) :
    returned m done p = m p := by
  unfold returned CofinalOddNarrowRunCm.afterHistory CofinalOddNarrowRunCm.update
  have hT : CofinalOddNarrowRunCm.transfer.fromSlot p = none := by
    cases h : CofinalOddNarrowRunCm.transfer.fromSlot p with
    | none => rfl
    | some q =>
      have hb := CofinalOddNarrowRunCm.transfer.backward p q h
      rcases q with i | i
      · exact (hHist i (Option.some.inj hb)).elim
      · exact (hNar i (Option.some.inj hb)).elim
  have hH : CofinalOddNarrowRunCm.history.fromSlot p = none := by
    cases h : CofinalOddNarrowRunCm.history.fromSlot p with
    | none => rfl
    | some i =>
      have hb := CofinalOddNarrowRunCm.history.backward p i h
      exact (hHist i (Option.some.inj hb)).elim
  simp only [hT, hH]

/-- Helper: `CofinalNativeMixedReachedCm.mirrored m` only writes `CofinalPostNarrowRulesCm.wideAt`. -/
theorem mirrored_other (m : Store Tape Cell) (p : Tape)
    (hp : p ≠ CofinalPostNarrowRulesCm.wideAt) :
    CofinalNativeMixedReachedCm.mirrored m p = m p := by
  change CofinalWidePortsMountCm.write m CofinalPostNarrowRulesCm.wideAt
    (m CofinalPostNarrowRulesCm.wideSource) p = m p
  unfold CofinalWidePortsMountCm.write
  exact ite_eq_right hp

/-- Master Stage-3 + post-Narrow preservation lemma for EVERY Stage-1/2 `.inr (.inl q)` port! -/
theorem stage3_postNarrow_preserves_inr_inl
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) {N : ℕ} (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (doneNarrow : Store CofinalOddNarrowRunCm.History Cell)
    (base accCount : ℕ) (firstM laterM : List Multi)
    (q : CofinalWinningDriverCm.Main) :
    let mWide := mWideOfPrep mPrep wideDone
    let mMir := CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
      (mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let mNar := returned mInst doneNarrow
    let mSrc := afterNarrowRecipes mNar base firstM laterM accCount
    CofinalNativeMixedReachedCm.mirrored mSrc (.inr (.inl q)) = mPrep (.inr (.inl q)) := by
  intro mWide mMir mInst mNar mSrc
  have h1 : CofinalNativeMixedReachedCm.mirrored mSrc (.inr (.inl q)) = mSrc (.inr (.inl q)) :=
    mirrored_other mSrc (.inr (.inl q)) (by nofun)
  have h2 : mSrc (.inr (.inl q)) = afterNarrowRules mNar base firstM laterM (.inr (.inl q)) := by
    unfold mSrc afterNarrowRecipes CofinalWidePortsMountCm.write
    exact ite_eq_right (by nofun)
  have h3 : afterNarrowRules mNar base firstM laterM (.inr (.inl q)) = mNar (.inr (.inl q)) := by
    unfold afterNarrowRules CofinalWidePortsMountCm.write
    exact ite_eq_right (by nofun)
  have h4 : mNar (.inr (.inl q)) = mInst (.inr (.inl q)) :=
    returned_other mInst doneNarrow (.inr (.inl q))
      (fun i => finishPort_ne_inr_inl (.inl i) q)
      (fun i => finishPort_ne_inr_inl (.inr (CofinalNarrowWideStageCm.narrowAt i)) q)
  have h5 : mInst (.inr (.inl q)) = mMir (.inr (.inl q)) := by
    unfold mInst CofinalWideUniformDemandAppendCm.write
    exact ite_eq_right (by nofun)
  have h6 : mMir (.inr (.inl q)) = mWide (.inr (.inl q)) := by
    unfold mMir CofinalWidePortsMountCm.write
    exact ite_eq_right (by nofun)
  have h7 : mWide (.inr (.inl q)) = mPrep (.inr (.inl q)) :=
    (mWideOfPrep_other mPrep wideDone (.inr (.inl q))
      (fun i => (finishPort_ne_inr_inl (.inr (NarrowWideDirectRecoveryCm.directPort i)) q).symm)).symm
  rw [h1, h2, h3, h4, h5, h6, h7]

/-- Master Stage-3 + post-Narrow preservation lemma for EVERY public `Compact.Stack` port `.inl p`
(in particular `CofinalWinningRecoveryBootCm.original = .inl .x`)! -/
theorem stage3_postNarrow_preserves_compact
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) {N : ℕ} (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (doneNarrow : Store CofinalOddNarrowRunCm.History Cell)
    (base accCount : ℕ) (firstM laterM : List Multi)
    (p : Compact.Stack) :
    let mWide := mWideOfPrep mPrep wideDone
    let mMir := CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
      (mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let mNar := returned mInst doneNarrow
    let mSrc := afterNarrowRecipes mNar base firstM laterM accCount
    CofinalNativeMixedReachedCm.mirrored mSrc (.inl p) = mPrep (.inl p) := by
  intro mWide mMir mInst mNar mSrc
  have h1 : CofinalNativeMixedReachedCm.mirrored mSrc (.inl p) = mSrc (.inl p) :=
    mirrored_other mSrc (.inl p) (by nofun)
  have h2 : mSrc (.inl p) = afterNarrowRules mNar base firstM laterM (.inl p) := by
    unfold mSrc afterNarrowRecipes CofinalWidePortsMountCm.write
    exact ite_eq_right (by nofun)
  have h3 : afterNarrowRules mNar base firstM laterM (.inl p) = mNar (.inl p) := by
    unfold afterNarrowRules CofinalWidePortsMountCm.write
    exact ite_eq_right (by nofun)
  have h4 : mNar (.inl p) = mInst (.inl p) :=
    returned_other mInst doneNarrow (.inl p)
      (fun i => historyPort_ne_compact i p)
      (fun i => narrowPort_ne_compact i p)
  have h5 : mInst (.inl p) = mMir (.inl p) := by
    unfold mInst CofinalWideUniformDemandAppendCm.write
    exact ite_eq_right (by nofun)
  have h6 : mMir (.inl p) = mWide (.inl p) := by
    unfold mMir CofinalWidePortsMountCm.write
    exact ite_eq_right (by nofun)
  have h7 : mWide (.inl p) = mPrep (.inl p) :=
    (mWideOfPrep_other mPrep wideDone (.inl p)
      (fun i => (finishPort_directPort_ne_compact i p).symm)).symm
  rw [h1, h2, h3, h4, h5, h6, h7]

/-- Post-Narrow `pastAt` and `frontAt` survival from `mNar` through `afterNarrowRules` ->
`afterNarrowRecipes` -> `CofinalNativeMixedReachedCm.mirrored`! -/
theorem postNarrow_mirrored_preserves_past_front
    (mNar : Store Tape Cell) (base accCount : ℕ) (firstM laterM : List Multi) :
    let mSrc := afterNarrowRecipes mNar base firstM laterM accCount
    CofinalNativeMixedReachedCm.mirrored mSrc CofinalPostNarrowArchiveCm.pastAt =
      mNar CofinalPostNarrowArchiveCm.pastAt ∧
    CofinalNativeMixedReachedCm.mirrored mSrc CofinalPostNarrowArchiveCm.frontAt =
      mNar CofinalPostNarrowArchiveCm.frontAt := by
  intro mSrc
  constructor
  · have h1 := mirrored_other mSrc CofinalPostNarrowArchiveCm.pastAt (by nofun)
    have h2 : mSrc CofinalPostNarrowArchiveCm.pastAt =
        afterNarrowRules mNar base firstM laterM CofinalPostNarrowArchiveCm.pastAt := by
      unfold mSrc afterNarrowRecipes CofinalWidePortsMountCm.write
      exact ite_eq_right (by nofun)
    have h3 : afterNarrowRules mNar base firstM laterM CofinalPostNarrowArchiveCm.pastAt =
        mNar CofinalPostNarrowArchiveCm.pastAt := by
      unfold afterNarrowRules CofinalWidePortsMountCm.write
      exact ite_eq_right (by nofun)
    rw [h1, h2, h3]
  · have h1 := mirrored_other mSrc CofinalPostNarrowArchiveCm.frontAt (by nofun)
    have h2 : mSrc CofinalPostNarrowArchiveCm.frontAt =
        afterNarrowRules mNar base firstM laterM CofinalPostNarrowArchiveCm.frontAt := by
      unfold mSrc afterNarrowRecipes CofinalWidePortsMountCm.write
      exact ite_eq_right (by nofun)
    have h3 : afterNarrowRules mNar base firstM laterM CofinalPostNarrowArchiveCm.frontAt =
        mNar CofinalPostNarrowArchiveCm.frontAt := by
      unfold afterNarrowRules CofinalWidePortsMountCm.write
      exact ite_eq_right (by nofun)
    rw [h1, h2, h3]

private theorem stage3_postNarrow_preserves_mainPort
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) {N : ℕ} (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (doneNarrow : Store CofinalOddNarrowRunCm.History Cell)
    (base accCount : ℕ) (firstM laterM : List Multi)
    (q : CofinalWinningDriverCm.Main) :
    let mWide := mWideOfPrep mPrep wideDone
    let mMir := CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
      (mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let mNar := returned mInst doneNarrow
    let mSrc := afterNarrowRecipes mNar base firstM laterM accCount
    CofinalNativeMixedReachedCm.mirrored mSrc (CofinalWinningDriverCm.mainPort q) =
      mPrep (CofinalWinningDriverCm.mainPort q) := by
  unfold CofinalWinningDriverCm.mainPort publicOrPrivate
  split_ifs
  · exact stage3_postNarrow_preserves_compact mPrep wideDone loInst hiInst rsInst
      doneNarrow base accCount firstM laterM _
  · exact stage3_postNarrow_preserves_inr_inl mPrep wideDone loInst hiInst rsInst
      doneNarrow base accCount firstM laterM q

private theorem stage3_postNarrow_preserves_driverMainPort
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) {N : ℕ} (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (doneNarrow : Store CofinalOddNarrowRunCm.History Cell)
    (base accCount : ℕ) (firstM laterM : List Multi)
    (q : CofinalWinningDriverCm.Main) :
    let mWide := mWideOfPrep mPrep wideDone
    let mMir := CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
      (mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let mNar := returned mInst doneNarrow
    let mSrc := afterNarrowRecipes mNar base firstM laterM accCount
    CofinalNativeMixedReachedCm.mirrored mSrc (CofinalDriverLayoutCm.mainPort q) =
      mPrep (CofinalDriverLayoutCm.mainPort q) := by
  unfold CofinalDriverLayoutCm.mainPort shared
  split_ifs
  · exact stage3_postNarrow_preserves_compact mPrep wideDone loInst hiInst rsInst
      doneNarrow base accCount firstM laterM _
  · exact stage3_postNarrow_preserves_inr_inl mPrep wideDone loInst hiInst rsInst
      doneNarrow base accCount firstM laterM q

/-- All 3 Stage-1 family port families (`CofinalLiveFieldFamilyCm.source (.main/.wide/.narrow) p`),
all 3 probe book ports (`CofinalPostNarrowProbeBooksCm.{mainAt, wideAt, narrowAt}`), and
`CofinalPostNarrowRecipeSlotsCm.groupedArchive` survive Stage 3 + post-Narrow identically to `mPrep`! -/
theorem stage3_postNarrow_preserves_stage1_ports
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) {N : ℕ} (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (doneNarrow : Store CofinalOddNarrowRunCm.History Cell)
    (base accCount : ℕ) (firstM laterM : List Multi) :
    let mWide := mWideOfPrep mPrep wideDone
    let mMir := CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
      (mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let mNar := returned mInst doneNarrow
    let mSrc := afterNarrowRecipes mNar base firstM laterM accCount
    let mFinal := CofinalNativeMixedReachedCm.mirrored mSrc
    (∀ k : CofinalLiveFieldFamilyCm.Kind, ∀ p : FreshSetupEntryCm.Tape,
      mFinal (CofinalLiveFieldFamilyCm.source k p) = mPrep (CofinalLiveFieldFamilyCm.source k p)) ∧
    mFinal CofinalPostNarrowProbeBooksCm.mainAt = mPrep CofinalPostNarrowProbeBooksCm.mainAt ∧
    mFinal CofinalPostNarrowProbeBooksCm.wideAt = mPrep CofinalPostNarrowProbeBooksCm.wideAt ∧
    mFinal CofinalPostNarrowProbeBooksCm.narrowAt = mPrep CofinalPostNarrowProbeBooksCm.narrowAt ∧
    afterNarrowRules mNar base firstM laterM CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      mPrep CofinalPostNarrowRecipeSlotsCm.groupedArchive := by
  intro mWide mMir mInst mNar mSrc mFinal
  have hMain : ∀ p, mFinal (CofinalLiveFieldFamilyCm.source .main p) =
      mPrep (CofinalLiveFieldFamilyCm.source .main p) := fun p =>
    stage3_postNarrow_preserves_mainPort mPrep wideDone loInst hiInst rsInst
      doneNarrow base accCount firstM laterM _
  have hWide : ∀ p, mFinal (CofinalLiveFieldFamilyCm.source .wide p) =
      mPrep (CofinalLiveFieldFamilyCm.source .wide p) := fun p =>
    stage3_postNarrow_preserves_inr_inl mPrep wideDone loInst hiInst rsInst
      doneNarrow base accCount firstM laterM _
  have hNar : ∀ p, mFinal (CofinalLiveFieldFamilyCm.source .narrow p) =
      mPrep (CofinalLiveFieldFamilyCm.source .narrow p) := fun p =>
    stage3_postNarrow_preserves_driverMainPort mPrep wideDone loInst hiInst rsInst
      doneNarrow base accCount firstM laterM _
  refine ⟨fun k p => by cases k with | main => exact hMain p | wide => exact hWide p | narrow => exact hNar p,
    hMain CompactSourcePlanCm.bookPort,
    hWide CompactSourcePlanCm.bookPort,
    hNar CompactSourcePlanCm.bookPort, ?_⟩
  have hNeWide : CofinalPostNarrowRecipeSlotsCm.groupedArchive ≠ CofinalPostNarrowRulesCm.wideAt := by
    unfold CofinalPostNarrowRecipeSlotsCm.groupedArchive CofinalHistoryResidentMountCm.source
      CofinalDriverLayoutCm.mainPort shared
    split_ifs <;> nofun
  have hNeRec : CofinalPostNarrowRecipeSlotsCm.groupedArchive ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource := by
    unfold CofinalPostNarrowRecipeSlotsCm.groupedArchive CofinalHistoryResidentMountCm.source
      CofinalDriverLayoutCm.mainPort shared
    split_ifs <;> nofun
  have hGrpNar : mFinal CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      afterNarrowRules mNar base firstM laterM CofinalPostNarrowRecipeSlotsCm.groupedArchive := by
    have h1 := mirrored_other mSrc CofinalPostNarrowRecipeSlotsCm.groupedArchive hNeWide
    have h2 : mSrc CofinalPostNarrowRecipeSlotsCm.groupedArchive =
        afterNarrowRules mNar base firstM laterM CofinalPostNarrowRecipeSlotsCm.groupedArchive := by
      unfold mSrc afterNarrowRecipes CofinalWidePortsMountCm.write
      exact ite_eq_right hNeRec
    exact h1.trans h2
  exact hGrpNar.symm.trans (hNar CompactSourcePlanCm.archivePort)

/-! ### Section 2. Post-`scan2` `multiRulesAndRecipes`, `Snapshot`, `SurveyFit`, and `FieldTrace` -/

/-- Execute `Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes` on `mNar := returned d.mInst (done r)`
directly from `TwoPassOddNarrowData` (`returned_oddNarrow_stage4_ports`)! -/
theorem multiRulesAndRecipes_exec_from_oddNarrow {N n : ℕ}
    (d : TwoPassOddNarrowData N)
    (lo hi base room : ℕ) (key : T)
    {outs : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted n))}
    {rows : List T}
    (hCursor : returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
      CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (hFitRules : ReachedNarrowMultiRuleFramesCm.Fits room base (d.firstMulti ++ d.laterMulti))
    (hRulesFree : returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
      CofinalPostNarrowRulesCm.narrowAt = [])
    (hAccepted : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong n)) outs rows)
    (hArchiveRead : afterNarrowRules
        (returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)))
        base d.firstMulti d.laterMulti CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (hRecipeFree : afterNarrowRules
        (returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)))
        base d.firstMulti d.laterMulti CofinalPostNarrowRecipeSlotsCm.recipeSource = [])
    (hWidths : ∀ r ∈ rows, width (NarrowAcceptedOrdinalCm.raw r) ≤ room)
    (hFitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted outs).length →
      CofinalRecipeSlotFramesCm.numeric room j) :
    let mNar := returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
    ∃ firstWork,
      Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec mNar
        (afterNarrowRecipes mNar base d.firstMulti d.laterMulti
          (AcceptedFieldArchiveCm.accepted outs).length)
        firstWork := by
  intro mNar
  have hPorts := returned_oddNarrow_stage4_ports d
  obtain ⟨wRules, hRules⟩ :=
    CofinalPostNarrowMultiRulesCm.reached mNar N lo hi base room key d.firstMulti d.laterMulti
      hCursor hPorts.2.2.1 hPorts.2.2.2.1 hFitRules hRulesFree
  obtain ⟨wSlots, hSlots⟩ :=
    CofinalPostNarrowRecipeSlotsCm.reached (afterNarrowRules mNar base d.firstMulti d.laterMulti) room
      hAccepted hArchiveRead hRecipeFree hWidths hFitSlots
  exact ⟨wRules + 1 + wSlots, hRules.seq hSlots⟩

/-- Mirrored post-Narrow driver store entering `CofinalWinningMixedCm`. -/
def postScan2MirroredStore {N : ℕ} (d : TwoPassOddNarrowData N) (base accCount : ℕ) :
    Store Tape Cell :=
  CofinalNativeMixedReachedCm.mirrored
    (afterNarrowRecipes
      (returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)))
      base d.firstMulti d.laterMulti accCount)

/-- Packaged Stage-4 `(snap, sized, ma, wi, na)` bundle on `postScan2MirroredStore d base accCount`. -/
structure PostScan2SnapshotBundle {N : ℕ} (m : Store Tape Cell) where
  snap : Snapshot N m
  sized : SurveyFit snap (postNarrowSurveyLimit snap)
  ma : FieldTrace N m .main
  wi : FieldTrace N m .wide
  na : FieldTrace N m .narrow

/-- Assemble `(snap, sized, ma, wi, na)` on `postScan2MirroredStore d base accCount`
directly from `TwoPassOddNarrowData` and preserved Stage-1/2 ports on `mPrep`! -/
def buildPostScan2SnapshotAndTraces {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger))
    (base accCount privateCount firstLo firstHi commonLo countCall : ℕ)
    (key M W A : T) (records : List (Record N))
    (hMainBookPrep : mPrep CofinalPostNarrowProbeBooksCm.mainAt = tape M)
    (hWideBookPrep : mPrep CofinalPostNarrowProbeBooksCm.wideAt = tape W)
    (hNarBookPrep : mPrep CofinalPostNarrowProbeBooksCm.narrowAt = tape A)
    (hOrigPrep : mPrep CofinalWinningRecoveryBootCm.original = Compact.bin N)
    (hRecipeFree : postScan2MirroredStore d base accCount CofinalPostNarrowRecipeSlotsCm.recipeContext = [])
    (hRationalFree : postScan2MirroredStore d base accCount CofinalCRTResidentContextsCm.rationalHeader = [])
    (hStockHeader : postScan2MirroredStore d base accCount CofinalWinningSurveyMountCm.maskAt =
      tape (Survey.state
        (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0))
    (hStockRows : postScan2MirroredStore d base accCount CofinalPrepareReceiptsCm.stockReceipt =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) records).reverse)
    (hBootFree : CofinalRecoveryBootExecCm.Blank (postScan2MirroredStore d base accCount))
    (hCursor : postScan2MirroredStore d base accCount CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N firstLo firstHi key privateCount))
    (hStamp : postScan2MirroredStore d base accCount CofinalWidePortsMountCm.stampAt =
      tape (.pair (num 1) (num (WideAuxJobInputCm.origin privateCount N))))
    (hParityFree : postScan2MirroredStore d base accCount CofinalPostNarrowRulesCm.mixedAt = [])
    (seedModel : T) (seedA : ℕ) (seedFit : seedA < N)
    (seedPath : RunBandPlanCm.follow [false, true, false, false] seedModel = num seedA)
    (hSeedPrep : mPrep CofinalWinningMeasuredBootCm.seedSource = tape seedModel)
    -- Stage-1 family descriptors (read on `mPrep`, automatically preserved onto `postScan2MirroredStore`!)
    (degM QM rM capM : ℕ) (seedM : T)
    (outsM : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted degM)))
    (rowsM : List T)
    (typedM : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong degM)) outsM rowsM)
    (fitM : rowsM.length ≤ capM)
    (hdrM : ∃ sigmaM : ℕ, mPrep (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header sigmaM N degM QM rM seedM))
    (archM : mPrep (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (rowsM.map fun y => T.pair y .nil))
    (degW QW rW capW : ℕ) (seedW : T)
    (outsW : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted degW)))
    (rowsW : List T)
    (typedW : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong degW)) outsW rowsW)
    (fitW : rowsW.length ≤ capW)
    (hdrW : ∃ sigmaW : ℕ, mPrep (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header sigmaW N degW QW rW seedW))
    (archW : mPrep (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (rowsW.map fun y => T.pair y .nil))
    (degN QN rN capN : ℕ) (seedN : T)
    (outsN : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted degN)))
    (rowsN : List T)
    (typedN : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong degN)) outsN rowsN)
    (fitN : rowsN.length ≤ capN)
    (hdrN : ∃ sigmaN : ℕ, mPrep (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header sigmaN N degN QN rN seedN))
    (archN : mPrep (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (rowsN.map fun y => T.pair y .nil)) :
    PostScan2SnapshotBundle (N := N) (postScan2MirroredStore d base accCount) :=
  let hPorts := returned_oddNarrow_stage4_ports d
  let hPastFront := postNarrow_mirrored_preserves_past_front
    (returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)))
    base accCount d.firstMulti d.laterMulti
  have hSt1 :
      (∀ k : CofinalLiveFieldFamilyCm.Kind, ∀ p : FreshSetupEntryCm.Tape,
        postScan2MirroredStore d base accCount (CofinalLiveFieldFamilyCm.source k p) =
          mPrep (CofinalLiveFieldFamilyCm.source k p)) ∧
      postScan2MirroredStore d base accCount CofinalPostNarrowProbeBooksCm.mainAt =
        mPrep CofinalPostNarrowProbeBooksCm.mainAt ∧
      postScan2MirroredStore d base accCount CofinalPostNarrowProbeBooksCm.wideAt =
        mPrep CofinalPostNarrowProbeBooksCm.wideAt ∧
      postScan2MirroredStore d base accCount CofinalPostNarrowProbeBooksCm.narrowAt =
        mPrep CofinalPostNarrowProbeBooksCm.narrowAt := by
    have hRaw := stage3_postNarrow_preserves_stage1_ports mPrep wideDone loInst hiInst rsInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
      base accCount d.firstMulti d.laterMulti
    unfold postScan2MirroredStore
    rw [hMInst]
    exact ⟨hRaw.1, hRaw.2.1, hRaw.2.2.1, hRaw.2.2.2.1⟩
  have hOrig : postScan2MirroredStore d base accCount CofinalWinningRecoveryBootCm.original =
      Compact.bin N := by
    have hRaw := stage3_postNarrow_preserves_compact mPrep wideDone loInst hiInst rsInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
      base accCount d.firstMulti d.laterMulti .x
    have hEq : postScan2MirroredStore d base accCount CofinalWinningRecoveryBootCm.original =
        mPrep CofinalWinningRecoveryBootCm.original := by
      unfold postScan2MirroredStore
      rw [hMInst]
      exact hRaw
    exact hEq.trans hOrigPrep
  have hSeedRead : postScan2MirroredStore d base accCount CofinalWinningMeasuredBootCm.seedSource =
      tape seedModel := by
    have hRaw := stage3_postNarrow_preserves_inr_inl mPrep wideDone loInst hiInst rsInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
      base accCount d.firstMulti d.laterMulti
      (.inl (.inl (CofinalMainSignedMountCm.capPort (.inl (.inl (.inl .boot))))))
    have hEq : postScan2MirroredStore d base accCount CofinalWinningMeasuredBootCm.seedSource =
        mPrep CofinalWinningMeasuredBootCm.seedSource := by
      unfold postScan2MirroredStore
      rw [hMInst]
      exact hRaw
    exact hEq.trans hSeedPrep
  let snap := buildPostNarrowSnapshot (postScan2MirroredStore d base accCount)
    privateCount firstLo firstHi commonLo countCall
    key M W A d.pastEnd d.frontEnd records
    (hPastFront.1.trans hPorts.1) (hPastFront.2.trans hPorts.2.1)
    (hSt1.2.1.trans hMainBookPrep) (hSt1.2.2.1.trans hWideBookPrep) (hSt1.2.2.2.trans hNarBookPrep)
    hRecipeFree hRationalFree hStockHeader hStockRows hOrig hBootFree hCursor hStamp hParityFree
    seedModel seedA seedFit seedPath hSeedRead
  let ma := buildPostNarrowFieldTrace (postScan2MirroredStore d base accCount)
    .main degM QM rM capM seedM outsM rowsM typedM fitM
    (let ⟨sM, hsM⟩ := hdrM; ⟨sM, (hSt1.1 .main CompactSourcePlanCm.headerPort).trans hsM⟩)
    ((hSt1.1 .main CompactSourcePlanCm.archivePort).trans archM)
  let wi := buildPostNarrowFieldTrace (postScan2MirroredStore d base accCount)
    .wide degW QW rW capW seedW outsW rowsW typedW fitW
    (let ⟨sW, hsW⟩ := hdrW; ⟨sW, (hSt1.1 .wide CompactSourcePlanCm.headerPort).trans hsW⟩)
    ((hSt1.1 .wide CompactSourcePlanCm.archivePort).trans archW)
  let na := buildPostNarrowFieldTrace (postScan2MirroredStore d base accCount)
    .narrow degN QN rN capN seedN outsN rowsN typedN fitN
    (let ⟨sN, hsN⟩ := hdrN; ⟨sN, (hSt1.1 .narrow CompactSourcePlanCm.headerPort).trans hsN⟩)
    ((hSt1.1 .narrow CompactSourcePlanCm.archivePort).trans archN)
  ⟨snap, buildPostNarrowSurveyFit snap, ma, wi, na⟩

/-! ### Section 3. Canonical `viewEqExact` Alignment (`CofinalNativeResumeCm.view mMix`) -/

/-- Canonical `Walk.Port` scratch projection from `CofinalNativeResumeCm.view mMix`. -/
def scanScratchOfMix (mMix : Store Tape Cell) : Store Walk.Port Cell :=
  fun i => CofinalNativeResumeCm.view mMix (.inr i)

/-- Canonical `NarrowErasureInputsCm.Narrow` projection from `CofinalNativeResumeCm.view mMix`. -/
def nStoreOfMix (mMix : Store Tape Cell) : Store NarrowErasureInputsCm.Narrow Cell :=
  fun i => CofinalNativeResumeCm.view mMix (.inl (.inl i))

/-- Canonical `NarrowWideFactorMountCm.Wide` projection from `CofinalNativeResumeCm.view mMix`. -/
def wideStoreOfMix (mMix : Store Tape Cell) : Store NarrowWideFactorMountCm.Wide Cell :=
  fun i => CofinalNativeResumeCm.view mMix (.inl (.inr (.inl i)))

/-- Canonical `Bands` projection from `CofinalNativeResumeCm.view mMix`. -/
def oldBandOfMix (mMix : Store Tape Cell) : Store Bands Cell :=
  fun i => CofinalNativeResumeCm.view mMix (.inl (.inr (.inr (.inl i))))

/-- Canonical `WideQualifiedMaskCm.Mask` projection from `CofinalNativeResumeCm.view mMix`,
wired so `sameBand` holds definitionally (`rfl`) on `.inl (.inl i)`! -/
def maskStoreOfMix (mMix : Store Tape Cell) : Store WideQualifiedMaskCm.Mask Cell
  | .inl (.inl i) => NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i)
  | p => CofinalNativeResumeCm.view mMix (.inl (.inr (.inr (.inr (.inl (.inl p))))))

/-- Canonical `WideQualifiedMaskCm.Demand` projection from `CofinalNativeResumeCm.view mMix`. -/
def requestsStoreOfMix (mMix : Store Tape Cell) : Store WideQualifiedMaskCm.Demand Cell :=
  fun i => CofinalNativeResumeCm.view mMix (.inl (.inr (.inr (.inr (.inl (.inr (.inl i)))))))

/-- `sameBand` for `maskStoreOfMix` holds by `rfl`! -/
theorem maskStoreOfMix_sameBand (mMix : Store Tape Cell) :
    ∀ i, maskStoreOfMix mMix (.inl (.inl i)) =
      NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i) :=
  fun _ => rfl

/-- Exact `viewEqExact` theorem: `CofinalNativeResumeCm.view mMix` equals
`NarrowWideFactorMountCm.bank (preResumeBase ...) (scanScratchOfMix mMix)` from JUST the 4
clean remaining port checks (`hMaskBandZero`, `hGateBlank`, `hErasureScratch`, `hDriverMatch`)! -/
theorem viewEqExact_of_port_checks {N k : ℕ} [NeZero N]
    {F : Family N k} {body : T}
    (mMix : Store Tape Cell)
    (l : Ledger N) (caps : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F body))
    (scratch : ReachedRecoverStageCm.Scratch)
    (seed : ZMod N) (qQuota : ℕ)
    (hMaskBandZero : ∀ j,
      CofinalNativeResumeCm.view mMix (.inl (.inr (.inr (.inr (.inl (.inl (.inl (.inl j)))))))) = [])
    (hGateBlank : ∀ p : WideCompletionGateCm.Port,
      CofinalNativeResumeCm.view mMix (.inl (.inr (.inr (.inr (.inl (.inr (.inr (.inl p)))))))) = [])
    (hErasureScratch :
      CofinalNativeResumeCm.view mMix (.inl (.inr (.inr (.inr (.inl (.inr (.inr (.inr ())))))))) = [])
    (hDriverMatch : ∀ p : PrivateMixedDriverTailCm.Tape,
      CofinalNativeResumeCm.view mMix (.inl (.inr (.inr (.inr (.inr p))))) =
        start l (PrivateMixedLiveEchoCm.waiting caps scratch seed slots) qQuota
          (fun _ => []) (fun _ => []) p) :
    CofinalNativeResumeCm.view mMix =
      NarrowWideFactorMountCm.bank
        (preResumeBase l caps slots scratch
          (nStoreOfMix mMix) (wideStoreOfMix mMix) (oldBandOfMix mMix)
          (maskStoreOfMix mMix) (requestsStoreOfMix mMix) seed qQuota)
        (scanScratchOfMix mMix) := by
  funext p
  rcases p with ((n | (w | (b | (e | d)))) | s)
  · rfl
  · rfl
  · rfl
  · rcases e with (m | (req | (g | u)))
    · rcases m with ((mb | mr) | mo)
      · exact hMaskBandZero mb
      · rfl
      · rfl
    · rfl
    · cases g <;> exact hGateBlank _
    · cases u; exact hErasureScratch
  · exact hDriverMatch d
  · rfl

/-- `nStoreOfMix mMix i` is definitionally `mMix (narrowPort i)`, so whenever `mMix` preserves
`narrowPort i` from `mNar`, `nStoreOfMix` directly inherits `firstKeys`, `laterKeys`, `firstMiss`,
and `laterMiss` from `returned_oddNarrow_stage4_ports`! -/
theorem nStoreOfMix_eq_narrowPort (mMix : Store Tape Cell) (i : NarrowErasureInputsCm.Narrow) :
    nStoreOfMix mMix i = mMix (narrowPort i) := by
  rfl

/-- Extract `clearMiss`, `readFirstCerts`, and `readLaterCerts` on `nStoreOfMix mMix` directly
from `TwoPassOddNarrowData` (`d.endBad = false`) whenever `mMix` preserves `narrowPort` from `mNar`! -/
theorem nStoreOfMix_certs_of_oddNarrow {N : ℕ}
    (d : TwoPassOddNarrowData N) (mMix : Store Tape Cell)
    (hNarKeep : ∀ i : NarrowErasureInputsCm.Narrow,
      mMix (narrowPort i) =
        returned d.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) (narrowPort i))
    (hNoLaterMiss : d.endBad = false) :
    nStoreOfMix mMix NarrowTwoPassCommitCm.laterMiss = [] ∧
    nStoreOfMix mMix NarrowTwoPassCommitCm.firstKeys =
      (PrivateCompletionDictionaryCm.frames (d.firstMulti.map Multi.certificate)).reverse ∧
    nStoreOfMix mMix NarrowTwoPassCommitCm.laterKeys =
      (PrivateCompletionDictionaryCm.frames (d.laterMulti.map Multi.certificate)).reverse ∧
    nStoreOfMix mMix NarrowTwoPassCommitCm.firstMiss = latch d.firstBad := by
  let r := buildOddNarrowReach d
  let hFin := (Wave3GConcreteGoldenOddNarrowReachCm.twoPass_oddNarrow_exec_and_finished d).2.2
  have hRet := fun item => CofinalOddNarrowRunCm.returned_on d.mInst (CofinalOddNarrowReachedClockCm.done r) item
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nStoreOfMix_eq_narrowPort, hNarKeep,
      show NarrowTwoPassCommitCm.laterMiss = target .laterMiss from rfl, hRet .laterMiss]
    change latch d.endBad = []
    rw [hNoLaterMiss]; rfl
  · rw [nStoreOfMix_eq_narrowPort, hNarKeep,
      show NarrowTwoPassCommitCm.firstKeys = target .firstKeys from rfl, hRet .firstKeys]
    exact hFin.firstLog
  · rw [nStoreOfMix_eq_narrowPort, hNarKeep,
      show NarrowTwoPassCommitCm.laterKeys = target .laterKeys from rfl, hRet .laterKeys]
    exact hFin.laterLog
  · rw [nStoreOfMix_eq_narrowPort, hNarKeep,
      show NarrowTwoPassCommitCm.firstMiss = target .firstMiss from rfl, hRet .firstMiss]
    rfl

/-! ### Section 4. Concrete `ReachedNarrowDriverCm.fixedBlock` Execution & Stage-4 Work Rates -/

/-- Execute `ReachedNarrowDriverCm.fixedBlock` directly from `wireOfMixedStore` via
`ReachedNarrowDriverCm.continued` + `block_fixed`, producing `(outDriver, driverWork)`
uniformly across `hCommon : Common reference ledgerT` (matching `FibreReplayMemberInputs.hDriverExec`,
`hDriverCov`, `hDriverCompact`, and `hDriverSafe`)! -/
theorem driverExec_of_wire_uniform {N k : ℕ} [NeZero N]
    (F : Family N k) (body : T) (big : 1 < N)
    (reference ledgerT : Ledger N)
    (caps : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F body))
    (scratch : ReachedRecoverStageCm.Scratch)
    (nStore : Store NarrowErasureInputsCm.Narrow Cell)
    (oldBand : Store Bands Cell)
    (maskStore : Store WideQualifiedMaskCm.Mask Cell)
    (requestsStore : Store WideQualifiedMaskCm.Demand Cell)
    (wideStore : Store NarrowWideFactorMountCm.Wide Cell)
    (firstCerts laterCerts : List PrivateCompletionMaskCm.Certificate)
    (eraseCost columns solverLimit recoveryLimit budget qQuota : ℕ)
    (positive : 0 < qQuota) (seed : ZMod N) (midS : List Bool)
    (clearMiss : nStore NarrowTwoPassCommitCm.laterMiss = [])
    (readFirstCerts : nStore NarrowTwoPassCommitCm.firstKeys =
      (PrivateCompletionDictionaryCm.frames firstCerts).reverse)
    (readLaterCerts : nStore NarrowTwoPassCommitCm.laterKeys =
      (PrivateCompletionDictionaryCm.frames laterCerts).reverse)
    (sameBand : ∀ i, maskStore (.inl (.inl i)) = NarrowErasureRunCm.bandOf nStore oldBand (.inl i))
    (keptBand : ∀ i, ledgerT.resident.erasure (erasureBand i) =
      NarrowErasureRunCm.bandOf nStore oldBand (.inl i))
    (erased : WideErasureUseCm.block.Exec
      (WideQualifiedMaskCm.bank maskStore requestsStore
        (WideCompletionGateCm.bank
          (wideStore WideReachedMainErasureCm.certPort)
          (PrivateCompletionDictionaryCm.frames (firstCerts ++ laterCerts)).reverse
          (nStore NarrowTwoPassCommitCm.firstMiss) [] []) [])
      ledgerT.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F body columns)
    (solveFits : PrivateMixedDriverTailCm.SolveFit ledgerT solverLimit)
    (recoverFitsOf : Common reference ledgerT →
      PrivateMixedDriverTailCm.RecoverFit ledgerT caps slots big recoveryLimit)
    (hCommon0 : Common reference ledgerT) :
    let fair := Wave3GSparseFiniteLossCm.streamOfBits midS
    let outcome := chosen ledgerT caps budget qQuota positive seed slots fair 0
    ∃ (outDriver : Store ReachedBandPrivateDriverCm.Tape Cell) (driverWork : ℕ),
      (∀ (hCommon : Common reference ledgerT),
        ReachedNarrowDriverCm.fixedBlock.Exec
          ((wireOfMixedStore F body big ledgerT caps slots scratch nStore oldBand maskStore
            requestsStore wideStore firstCerts laterCerts eraseCost columns solverLimit
            recoveryLimit clearMiss readFirstCerts readLaterCerts sameBand keptBand erased
            ready solveFits (recoverFitsOf hCommon)).input seed qQuota)
          outDriver (drawBits ledgerT qQuota fair 0) driverWork) ∧
      Draw.Covers fair 0 (drawBits ledgerT qQuota fair 0) ∧
      outDriver tagAt = [outcome.tag] ∧
      (∀ i, outDriver (compactAt i) = Compact.output N outcome.answer i) ∧
      (∀ fac, outcome.answer = some fac → BitXHeap.Safe N fac) := by
  intro fair outcome
  let w0 := wireOfMixedStore F body big ledgerT caps slots scratch nStore oldBand maskStore
    requestsStore wideStore firstCerts laterCerts eraseCost columns solverLimit
    recoveryLimit clearMiss readFirstCerts readLaterCerts sameBand keptBand erased
    ready solveFits (recoverFitsOf hCommon0)
  obtain ⟨outDriver, driverWork, hRan, hCov, hTag, hComp, _, hSafe⟩ :=
    ReachedNarrowDriverCm.continued big F body ledgerT caps seed w0.scratch slots budget qQuota
      w0.solverLimit w0.recoveryLimit positive fair 0 w0.band w0.mask w0.requests
      w0.wide w0.firstMiss w0.first w0.later w0.clear w0.readFirst w0.readLater
      w0.sameBand w0.keptBand w0.erased w0.ready w0.solveFits w0.recoverFits
  refine ⟨outDriver, driverWork, fun _ => hRan, hCov, hTag, hComp, hSafe⟩

/-- Bounded upgrade of `driverExec_of_wire_uniform` calling
`Wave3GConcreteGoldenDriverWorkCm.continued_bounded`, returning
`driverWork ≤ Wave3GConcreteGoldenDriverWorkCm.driverWorkCap k ledgerT D`! -/
theorem driverExec_of_wire_uniform_bounded {N k : ℕ} [NeZero N]
    (F : Family N k) (body : T) (big : 1 < N)
    (reference ledgerT : Ledger N)
    (caps : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F body))
    (scratch : ReachedRecoverStageCm.Scratch)
    (nStore : Store NarrowErasureInputsCm.Narrow Cell)
    (oldBand : Store Bands Cell)
    (maskStore : Store WideQualifiedMaskCm.Mask Cell)
    (requestsStore : Store WideQualifiedMaskCm.Demand Cell)
    (wideStore : Store NarrowWideFactorMountCm.Wide Cell)
    (firstCerts laterCerts : List PrivateCompletionMaskCm.Certificate)
    (eraseCost columns solverLimit recoveryLimit budget qQuota : ℕ)
    (positive : 0 < qQuota) (seed : ZMod N) (midS : List Bool)
    (clearMiss : nStore NarrowTwoPassCommitCm.laterMiss = [])
    (readFirstCerts : nStore NarrowTwoPassCommitCm.firstKeys =
      (PrivateCompletionDictionaryCm.frames firstCerts).reverse)
    (readLaterCerts : nStore NarrowTwoPassCommitCm.laterKeys =
      (PrivateCompletionDictionaryCm.frames laterCerts).reverse)
    (sameBand : ∀ i, maskStore (.inl (.inl i)) = NarrowErasureRunCm.bandOf nStore oldBand (.inl i))
    (keptBand : ∀ i, ledgerT.resident.erasure (erasureBand i) =
      NarrowErasureRunCm.bandOf nStore oldBand (.inl i))
    (erased : WideErasureUseCm.block.Exec
      (WideQualifiedMaskCm.bank maskStore requestsStore
        (WideCompletionGateCm.bank
          (wideStore WideReachedMainErasureCm.certPort)
          (PrivateCompletionDictionaryCm.frames (firstCerts ++ laterCerts)).reverse
          (nStore NarrowTwoPassCommitCm.firstMiss) [] []) [])
      ledgerT.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F body columns)
    (solveFits : PrivateMixedDriverTailCm.SolveFit ledgerT solverLimit)
    (recoverFitsOf : Common reference ledgerT →
      PrivateMixedDriverTailCm.RecoverFit ledgerT caps slots big recoveryLimit)
    (hCommon0 : Common reference ledgerT)
    (D : Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds)
    (hDriverFit : Wave3GConcreteGoldenDriverWorkCm.DriverWorkFit columns big F body ledgerT caps
      scratch slots budget qQuota solverLimit positive
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 firstCerts laterCerts eraseCost D) :
    let fair := Wave3GSparseFiniteLossCm.streamOfBits midS
    let outcome := chosen ledgerT caps budget qQuota positive seed slots fair 0
    ∃ (outDriver : Store ReachedBandPrivateDriverCm.Tape Cell) (driverWork : ℕ),
      driverWork ≤ Wave3GConcreteGoldenDriverWorkCm.driverWorkCap k ledgerT D ∧
      (∀ (hCommon : Common reference ledgerT),
        ReachedNarrowDriverCm.fixedBlock.Exec
          ((wireOfMixedStore F body big ledgerT caps slots scratch nStore oldBand maskStore
            requestsStore wideStore firstCerts laterCerts eraseCost columns solverLimit
            recoveryLimit clearMiss readFirstCerts readLaterCerts sameBand keptBand erased
            ready solveFits (recoverFitsOf hCommon)).input seed qQuota)
          outDriver (drawBits ledgerT qQuota fair 0) driverWork) ∧
      Draw.Covers fair 0 (drawBits ledgerT qQuota fair 0) ∧
      outDriver tagAt = [outcome.tag] ∧
      (∀ i, outDriver (compactAt i) = Compact.output N outcome.answer i) ∧
      (∀ fac, outcome.answer = some fac → BitXHeap.Safe N fac) := by
  intro fair outcome
  let w0 := wireOfMixedStore F body big ledgerT caps slots scratch nStore oldBand maskStore
    requestsStore wideStore firstCerts laterCerts eraseCost columns solverLimit
    recoveryLimit clearMiss readFirstCerts readLaterCerts sameBand keptBand erased
    ready solveFits (recoverFitsOf hCommon0)
  obtain ⟨outDriver, driverWork, hRan, hWorkLe, hCov, hTag, hComp, _, hSafe⟩ :=
    Wave3GConcreteGoldenDriverWorkCm.continued_bounded big F body ledgerT caps seed w0.scratch slots
      budget qQuota w0.solverLimit w0.recoveryLimit positive fair 0 w0.band w0.mask w0.requests
      w0.wide w0.firstMiss w0.first w0.later w0.clear w0.readFirst w0.readLater
      w0.sameBand w0.keptBand w0.erased w0.ready w0.solveFits w0.recoverFits D hDriverFit
  refine ⟨outDriver, driverWork, hWorkLe, fun _ => hRan, hCov, hTag, hComp, hSafe⟩

/-- Stage-4 post-`scan2` work-rate combination helper: combines `wideFirstMixedWorkBound` and
`copyWorkBound + 1 + driverWork` at any rate `a ≥ 0` ready for
`concrete_stage4_room_ready_eventual_at_bFull`! -/
theorem stage4_post_scan2_work_rates {X : ℕ → Type} {a : ℝ}
    (src : ∀ N, X N → Store Tape Cell)
    (b : ∀ N, X N → Store NarrowWideFactorMountCm.Base Cell)
    (firstWork mixWork driverWork copyCap : Cost X)
    (hFirst : Rate a firstWork)
    (hMix : Rate a mixWork)
    (hMirror : Rate a (fun N x => (src N x CofinalPostNarrowRulesCm.wideSource).length))
    (hCopyCap : Rate a copyCap)
    (hDriver : Rate a driverWork)
    (hCopies : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (b N x (.inl NarrowTwoPassCommitCm.firstKeys)).length ≤ copyCap N x ∧
      (b N x (.inl NarrowTwoPassCommitCm.laterKeys)).length ≤ copyCap N x ∧
      (b N x (.inl NarrowTwoPassCommitCm.firstMiss)).length ≤ copyCap N x ∧
      (b N x (.inl NarrowTwoPassCommitCm.laterMiss)).length ≤ copyCap N x ∧
      (b N x (.inr (.inl WideReachedMainErasureCm.certPort))).length ≤ copyCap N x) :
    Rate a (fun N x =>
      Wave3GConcreteMixedWorkBoundsCm.wideFirstMixedWorkBound (src N x) (firstWork N x) (mixWork N x)) ∧
    Rate a (fun N x =>
      Wave3GConcreteMixedWorkBoundsCm.copyWorkBound WideReachedMainErasureCm.certPort (b N x) +
        1 + driverWork N x) := by
  have hOne : Rate (X := X) a (fun _ _ => (1 : ℕ)) := (Rate.c (X := X) 1).widen hFirst.sign
  have hThree : Rate (X := X) 0 (fun _ _ => (3 : ℕ)) := Rate.c (X := X) 3
  have hFour : Rate (X := X) a (fun _ _ => (4 : ℕ)) := (Rate.c (X := X) 4).widen hFirst.sign
  have hTwo : Rate (X := X) 0 (fun _ _ => (2 : ℕ)) := Rate.c (X := X) 2
  have hTwoA : Rate (X := X) a (fun _ _ => (2 : ℕ)) := (Rate.c (X := X) 2).widen hFirst.sign
  have hMirRate : Rate a (fun N x => Wave3GConcreteMixedWorkBoundsCm.mirrorWorkBound (src N x)) :=
    ((hThree.left hMirror).add hFour)
  have hMixB : Rate a (fun N x => Wave3GConcreteMixedWorkBoundsCm.mixedWorkBound (mixWork N x)) :=
    (hTwo.left hMix).add hTwoA
  have hWF : Rate a (fun N x =>
      Wave3GConcreteMixedWorkBoundsCm.wideFirstMixedWorkBound (src N x) (firstWork N x) (mixWork N x)) :=
    (((hFirst.add hOne).add hMirRate).add hOne).add hMixB
  have hRes := Wave3GConcreteCRTDepositRootCm.resume_work_rate b hCopyCap hDriver hCopies
  exact ⟨hWF, hRes⟩

end Wave3GConcreteGoldenStage4ViewBridgeCm

#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.finishPort_ne_inr_inl
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.finishPort_directPort_ne_compact
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.historyPort_ne_compact
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.narrowPort_ne_compact
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.returned_other
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.mirrored_other
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.stage3_postNarrow_preserves_inr_inl
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.stage3_postNarrow_preserves_compact
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.stage3_postNarrow_preserves_mainPort
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.stage3_postNarrow_preserves_driverMainPort
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.postNarrow_mirrored_preserves_past_front
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.stage3_postNarrow_preserves_stage1_ports
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.multiRulesAndRecipes_exec_from_oddNarrow
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.buildPostScan2SnapshotAndTraces
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.maskStoreOfMix_sameBand
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.viewEqExact_of_port_checks
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.nStoreOfMix_eq_narrowPort
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.nStoreOfMix_certs_of_oddNarrow
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.driverExec_of_wire_uniform
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.driverExec_of_wire_uniform_bounded
#print axioms Wave3GConcreteGoldenStage4ViewBridgeCm.stage4_post_scan2_work_rates
