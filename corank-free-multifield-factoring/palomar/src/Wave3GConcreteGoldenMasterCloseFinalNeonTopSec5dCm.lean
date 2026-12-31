/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5cCm
public import Batteries.Tactic.OpenPrivate
public import CofinalNativePrivateLandingCm
public import MainTerminalSurveyFormatCm
import all MainTerminalSurveyFormatCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
import all CofinalPostNarrowRecipeSlotsCm
import all CofinalWideFirstHistoryCm
import all CofinalNativeMixedReachedCm
import all CofinalCRTResidentContextsCm
import all CofinalPostNarrowArchiveCm
import all PrivateMixedDriverTailCm
import all WideActualFreshSetupGeometryCm
import all WideLiteralFreshSeedCm
import all WideEnumeratedSetupReceiptCm
import all FreshSeedMountCm
import all Wave3GConcreteGoldenExecInstCm_draft
import all CofinalOddNarrowRunCm
import all Wave3GConcreteGoldenOddNarrowReachCm
import all NarrowWideFactorMountCm
import all CorrectedBandTargetQueueCm

public section

/-! Section 5d of `TopHelperCm`:
`buildFibreReplayAndMemberPackage` — constructs per-fibre `ConcreteFibreReplayDataFixedSplit`
and `FibreBillWitness`, discharges `hBillFits` via the eventual `publicBudget` theorem, proves
`ledgerT = ref` on `selfFibre`, and returns `buildMemberOfAndAnchorEqFixedSplit`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5dCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (coefficient)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open PrivateChronological (canonPair)
open RamifiedTranslation
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GRealizedCRTViewCm (selfFibre)
open CofinalIdealWinningFloorCm (Seeded)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (source privateOut failed)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open CorrectedRuntimeBandQueueCm (Job)
open LaterBandTargetLatchCm (missed latch)
open ReachedNarrowMultiRuleFramesCm (Multi)
open PrivateMixedDriverTailCm (Ledger Exit chosen drawBits)
open ReachedBandPrivateDriverCm (Bands compactAt bandFailure erasureBand)
open ReachedNarrowCRTPublicCm (Common)
open MainHybridRunCm (Ready Paid desk fuel)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalMainResidentFeedCm (clearSourceD)
open CofinalWinningDriverCm (Tape finishPort receipt)
open NativeMixedLedger (Family FieldSlot slotID)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups SetupScales SetupOpened)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData)
open Wave3GConcreteGoldenStage1LiteralCm (literalOutcomeTree)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost)
open Wave3GConcreteGoldenStage2ReadyCm
  (stage2FrameCap stage2_frameCap_ge_30 preludeSetupBank initialSeedFirst)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns PostStage2Stage3Inputs
   afterNarrowRules afterNarrowRecipes)
open Wave3GConcreteGoldenWideExecBridgeCm
  (bookOfAfterMain mWideOfPrep mWideOfPrep_end mWideOfPrep_other
   widePickCap widePickCap_fits receiptOfWideItem wideNarrowRoomCap wideNarrowRoomCap_fits
   wideDemandCap wideDemandCap_fits WideErasureConcreteResult buildWideErasureConcrete)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut TwoPassOddNarrowData buildOddNarrowReach
   historyPort_inl_eq_historyAt)
open Wave3GConcreteGoldenStage4InstCm
  (SetupProposalsMatched concreteFamilyOfOpened concreteRecipeSlots concreteMergedBook)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs projectedPayload concreteBodyOfOpened concreteCaps concreteSolverLimit)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   concreteCountCall concretePeelLimit concretePeelLimit_fits concreteWindowsLimit_fits
   buildStage4ConcreteLedger)
open Wave3GConcreteGoldenFibreMemberCm (narrowScan2Store stage4TotalStagesWorkCap)
open Wave3GConcreteGoldenStage4ViewBridgeCm
  (postScan2MirroredStore buildPostScan2SnapshotAndTraces
   nStoreOfMix wideStoreOfMix oldBandOfMix maskStoreOfMix requestsStoreOfMix)
open Wave3GConcreteGoldenFibreCloseBridgeCm
  (stage1_seed_properties installedWrittenPorts signedTapePort resumeCopyWorkCap wideCertPort)
open Wave3GConcreteGoldenNarrowPlanBridgeCm (BandCertEvidence)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseWorkCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm
open Wave3GConcreteGoldenMasterCloseFinalMid1Cm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open Wave3GConcreteGoldenMasterCloseFinalMidCm
open Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec3Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec4Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5bCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5cCm

open CofinalNativePrivateLandingCm (searchStart)
open private frameFast from MainTerminalSurveyFormatCm
open private publicOrPrivate from CofinalWinningDriverCm

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

private theorem stage4_signedTape_match {N : ℕ}
    (start : Store Compact.Stack Cell)
    (outMain : Store CofinalMainSignedSchedulerCm.Tape Cell)
    (recTape : List Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N))
    (d : TwoPassOddNarrowData N)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (base accCount : ℕ)
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write
          (mWideOfPrep (mPrepExplicit
            (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
              (CofinalMainReceiptMountCm.installed
                (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
            outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
          CofinalPostNarrowRulesCm.maskReceipt
          ((mWideOfPrep (mPrepExplicit
            (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
              (CofinalMainReceiptMountCm.installed
                (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
            outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
            CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          (CofinalWidePortsMountCm.write
            (mWideOfPrep (mPrepExplicit
              (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
                (CofinalMainReceiptMountCm.installed
                  (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
              outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
            CofinalPostNarrowRulesCm.maskReceipt
            ((mWideOfPrep (mPrepExplicit
              (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
                (CofinalMainReceiptMountCm.installed
                  (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
              outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed) wideDone)
              CofinalPostNarrowRulesCm.historyReceipt))
            CofinalWideFirstHistoryCm.ledger))
    (orig : List (ReachedRow N))
    (hSignedEq :
      (mPrepExplicit
        (overlay receipt (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
          (CofinalMainReceiptMountCm.installed
            (fun p => (overlay CofinalWinningDriverCm.main (searchStart start) outMain) (.inr p)) recTape))
        outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed)
      CofinalPrepareReceiptsCm.solverSigned = (batch (ReachedRow.output 0 lo hi) orig).reverse) :
    ∀ sp : InitialMainSignedLedgerCm.Port,
      postScan2MirroredStore d base accCount (signedTapePort sp) =
        if sp = CappedPrivateDescendantBatchCm.descendantPort then
          (batch (ReachedRow.output 0 lo hi) orig).reverse
        else [] := by
  let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
  let mRec := overlay receipt mS (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p)) recTape)
  let mPrep := mPrepExplicit mRec outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed
  intro sp
  by_cases hSp : sp = CappedPrivateDescendantBatchCm.descendantPort
  · subst hSp
    rw [ite_eq_left rfl]
    have hPort : signedTapePort CappedPrivateDescendantBatchCm.descendantPort =
        CofinalPrepareReceiptsCm.solverSigned := rfl
    rw [hPort]
    exact ((postScan2MirroredStore_nonblank_ports d mPrep wideDone loInst hiInst rsInst
      base accCount hMInst).1).trans hSignedEq
  · rw [ite_eq_right hSp]
    have hNe : signedTapePort sp ≠ CofinalPrepareReceiptsCm.solverSigned := by
      intro hEq
      unfold signedTapePort CofinalPrepareReceiptsCm.solverSigned
        CofinalPrepareReceiptsCm.recoveryAt CofinalPrepareReceiptsCm.signedEntry
        NarrowWideFactorMountCm.tailAt PrivateMixedDriverTailCm.liveAt at hEq
      exact hSp (by cases hEq; rfl)
    have hPres : postScan2MirroredStore d base accCount (signedTapePort sp) = mPrep (signedTapePort sp) := by
      unfold postScan2MirroredStore
      rw [hMInst]
      exact stage3_postNarrow_preserves_recovery_inr mPrep wideDone loInst hiInst rsInst
        (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) base accCount
        d.firstMulti d.laterMulti (.inr (PrivateMixedDriverTailCm.liveAt (.inl (.inl (.inl (.inl (.inr sp)))))))
        (by nofun) (by nofun) (by nofun)
    rw [hPres]
    exact mPrepExplicit_blank_recovery_inr start outMain recTape outPrelude q lo hi minRows rowCount
      firstJob restJobs numbered completed
      (.inr (PrivateMixedDriverTailCm.liveAt (.inl (.inl (.inl (.inl (.inr sp)))))))
      hNe (by nofun) (by nofun) (by nofun) (by nofun)

private theorem batch_output_reconstruct_eq_picked {N : ℕ} (lo hi minRows : ℕ)
    (rows : List (Row N)) (numbered : List (Record N)) (receipts : List T)
    (hLen : rows.length = numbered.length)
    (hNumIdx : numbered.map Prod.fst = List.range' 0 rows.length)
    (hPrinted : receipts = numbered.map (frame lo hi)) :
    let completed0 := canonicalCompleted0 rows numbered
    let mainRecs := (((numbered.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let picked0 := ((completed0.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)
    (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked0).reverse =
      (batch (ReachedRow.output 0 lo hi) (reconstructOriginal rows mainRecs)).reverse := by
  intro completed0 mainRecs picked0
  obtain ⟨hRows, hIdx, hRecs⟩ := canonicalCompleted0_spec lo hi rows numbered receipts hLen hNumIdx hPrinted
  have hRecEq := reconstructOriginal_eq_picked_zeroWork lo hi minRows rows completed0 numbered
    hRows hIdx (hRecs.trans hPrinted)
  rw [hRecEq]
  have hMap : ∀ rs : List (ReachedRow N),
      batch (ReachedRow.output 0 lo hi) (rs.map zeroWorkRow) =
        batch (ReachedRow.output 0 lo hi) rs := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r tl ih =>
      simp only [List.map_cons, batch, List.flatMap_cons]
      have h0 : (zeroWorkRow r).output 0 lo hi = r.output 0 lo hi := rfl
      rw [h0]
      exact congrArg (Packing.segment (r.output 0 lo hi) ++ ·) ih
  rw [hMap]
  have hMapFst : batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked0 =
      batch (ReachedRow.output 0 lo hi) (picked0.map Prod.fst) := by
    simp [batch, List.flatMap_map]
  rw [hMapFst]

private theorem batch_receipt_picked_eq_mainFrame {N : ℕ} (lo hi minRows : ℕ)
    (rows : List (Row N)) (numbered : List (Record N)) (receipts : List T)
    (hLen : rows.length = numbered.length)
    (hNumIdx : numbered.map Prod.fst = List.range' 0 rows.length)
    (hPrinted : receipts = numbered.map (frame lo hi)) :
    let completed0 := canonicalCompleted0 rows numbered
    let mainRecs := (((numbered.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let picked0 := ((completed0.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)
    (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked0).reverse =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) mainRecs).reverse := by
  intro completed0 mainRecs picked0
  obtain ⟨_, _, hRecs⟩ := canonicalCompleted0_spec lo hi rows numbered receipts hLen hNumIdx hPrinted
  have hRecsEq : completed0.map (ReachedRow.receipt lo hi) = numbered.map (frame lo hi) :=
    hRecs.trans hPrinted
  have hZip : (picked0.map (ReachedRow.receipt lo hi ∘ Prod.fst)) =
      mainRecs.map (HistoryDemandSurveyCm.mainFrame lo hi) := by
    have hLenC : completed0.length = numbered.length := by
      have := congrArg List.length hRecsEq; simpa only [List.length_map] using this
    have hEach : ∀ i (hi1 : i < completed0.length) (hi2 : i < numbered.length),
        (completed0[i]'hi1).receipt lo hi = HistoryDemandSurveyCm.mainFrame lo hi (numbered[i]'hi2) := by
      intro i hi1 hi2
      have h1 := List.getElem_of_eq hRecsEq (i := i) (by simp [hi1])
      change (completed0[i]'hi1).receipt lo hi = frame lo hi (numbered[i]'hi2)
      simpa only [List.getElem_map] using h1
    have hGen : ∀ (cs : List (ReachedRow N)) (ns : List (Record N)) (fs : List Bool) (k : ℕ),
        cs.length = ns.length →
        (∀ i (h1 : i < cs.length) (h2 : i < ns.length),
          (cs[i]'h1).receipt lo hi = HistoryDemandSurveyCm.mainFrame lo hi (ns[i]'h2)) →
        ((((cs.zip fs).filter Prod.snd).take k).map (ReachedRow.receipt lo hi ∘ Prod.fst)) =
        (((((ns.zip fs).filter Prod.snd).take k).map Prod.fst).map (HistoryDemandSurveyCm.mainFrame lo hi)) := by
      intro cs
      induction cs with
      | nil =>
        intro ns fs k hL _
        cases ns with
        | nil => simp
        | cons _ _ => simp at hL
      | cons c ctl ih =>
        intro ns fs k hL hE
        cases ns with
        | nil => simp at hL
        | cons n ntl =>
          cases fs with
          | nil => simp
          | cons f ftl =>
            have h0 := hE 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            have hSub : ∀ i (h1 : i < ctl.length) (h2 : i < ntl.length),
                (ctl[i]'h1).receipt lo hi = HistoryDemandSurveyCm.mainFrame lo hi (ntl[i]'h2) :=
              fun i h1 h2 => hE (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
            cases f with
            | false =>
              simpa [List.zip_cons_cons, List.filter_cons] using ih ntl ftl k (by simpa using hL) hSub
            | true =>
              cases k with
              | zero => simp
              | succ k' =>
                simp only [List.zip_cons_cons, List.filter_cons, ↓reduceIte, List.take_succ_cons,
                  List.map_cons, Function.comp_apply]
                dsimp only [List.getElem_cons_zero] at h0
                rw [h0]
                exact congrArg (HistoryDemandSurveyCm.mainFrame lo hi n :: ·)
                  (ih ntl ftl k' (by simpa using hL) hSub)
    exact hGen completed0 numbered (MainOutcomeBitsCm.flags numbered) (2 * minRows) hLenC hEach
  have hBatch : ∀ {α β : Type} (f : α → T) (g : β → T) (xs : List α) (ys : List β),
      xs.map f = ys.map g → batch f xs = batch g ys := by
    intro α β f g xs ys hM
    simp only [batch]
    rw [show xs.flatMap (fun x => Packing.segment (f x)) = (xs.map f).flatMap Packing.segment by
          simp [List.flatMap_map],
        show ys.flatMap (fun x => Packing.segment (g x)) = (ys.map g).flatMap Packing.segment by
          simp [List.flatMap_map], hM]
  exact congrArg List.reverse (hBatch _ _ _ _ hZip)

private theorem erasure_exec_transport {N : ℕ} {valid : ℕ → T → Prop}
    {b1 b2 : Store LiveDescendantRadixMaskCm.Live Cell}
    {s1 s2 : Store WideMainDemandCm.Base Cell}
    (hb : b1 = b2) (hs : s1 = s2)
    {main : List (Record N)} {wide narrow : List (PrivateCompletionDictionaryCm.ReachedTag valid)}
    {firstReport : List Bool} {lower firstLo firstHi w M : ℕ}
    {r1 r2 ctx count fitRaw time rowW numW keyFit tktFit certFit}
    {r1' r2' ctx' count' fitRaw' time' rowW' numW' keyFit' tktFit' certFit'} :
    (buildWideErasureConcrete b1 s1 main wide narrow firstReport lower firstLo firstHi w M
      r1 r2 ctx count fitRaw time rowW numW keyFit tktFit certFit).erasure =
    (buildWideErasureConcrete b2 s2 main wide narrow firstReport lower firstLo firstHi w M
      r1' r2' ctx' count' fitRaw' time' rowW' numW' keyFit' tktFit' certFit').erasure ∧
    (buildWideErasureConcrete b1 s1 main wide narrow firstReport lower firstLo firstHi w M
      r1 r2 ctx count fitRaw time rowW numW keyFit tktFit certFit).eraseCost =
    (buildWideErasureConcrete b2 s2 main wide narrow firstReport lower firstLo firstHi w M
      r1' r2' ctx' count' fitRaw' time' rowW' numW' keyFit' tktFit' certFit').eraseCost := by
  subst hb; subst hs; exact ⟨rfl, rfl⟩

private theorem mkTag_records_eq (ls : List PrivateCompletionMaskCm.Certificate) :
    PrivateCompletionDictionaryCm.records
      (ls.map fun c => (⟨c.1, c.2, trivial⟩ : PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True))) =
    ls := by
  induction ls with
  | nil => rfl
  | cons hd tl ih =>
    change (hd.1, hd.2) :: PrivateCompletionDictionaryCm.records _ = hd :: tl
    rw [ih]

/-- Canonical Stage-4 `WideErasureConcreteResult` derived from `FibreAnchorData`. -/
def anchorErasureRes
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {column privateRates : Parameters} {z margin : ℚ} {kClock : ℕ}
    {wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock)}
    {wideWordCap : ℕ → ℕ}
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {odd : Odd (u * v)} {pos : 0 < u * v} {big : 1 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin kClock odd pos}
    {hSc : SetupScales rh grh column kClock (u * v)}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : SetupOpened rh grh column x hA afterA}
    {hMatch : SetupProposalsMatched setupOut}
    {st1 :
      let pt : Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock (u * v) :=
        ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
          hSc, x, hA, afterA, setupOut⟩
      Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
        (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt)}
    (A : FibreAnchorData (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh room column privateRates z margin kClock
      wFirst wGrouped wPrelude wFeed wideWordCap odd pos big s hSc x hA afterA setupOut hMatch st1) :=
  let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
  let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
    (2 * A.minRows)).map Prod.fst
  let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin A.rowCount (u * v))
    (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
    (A.hXWideProps.1 ▸ A.wideOuts)
  let mkTag : PrivateCompletionMaskCm.Certificate → PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True) :=
    fun c => ⟨c.1, c.2, trivial⟩
  let wRad := CofinalMeasuredRadixWidthCm.chosen
    ⟨WideMainDemandCm.info (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0,
      (u * v).size⟩
  let M_er := erasureMCap (wideLower column (u * v)) A.lo A.hi wRad mainRecs0
    (WideReachedQueueArchiveCm.certificates wideItems0)
    ((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate) A.narSum.report
  buildWideErasureConcrete (valid := fun _ _ => True)
    (canonicalBand0 A.lo A.hi mainRecs0 A.narSum.firstMulti A.narSum.laterMulti)
    (canonicalSource0 A.lo A.hi mainRecs0) mainRecs0
    ((WideReachedQueueArchiveCm.certificates wideItems0).map mkTag)
    (((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate).map mkTag)
    A.narSum.report (wideLower column (u * v)) A.lo A.hi wRad M_er
    rfl rfl A.hErCaps.2.1 A.hErCaps.2.2.1 A.hErCaps.2.2.2.1 A.hErCaps.2.2.2.2.1
    A.hErCaps.2.2.2.2.2.1 A.hErCaps.2.2.2.2.2.2.1 A.hErCaps.2.2.2.2.2.2.2.1
    A.hErCaps.2.2.2.2.2.2.2.2.1 (fun c hc =>
      A.hErCaps.2.2.2.2.2.2.2.2.2 c (by
        rw [WideErasureUseCm.records_qualified, mkTag_records_eq, mkTag_records_eq] at hc
        exact hc))

private theorem le_sum10 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ) :
    let B := a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10
    a10 ≤ B ∧ a9 ≤ B ∧ a8 ≤ B ∧ a7 ≤ B ∧ a6 ≤ B ∧ a3 ≤ B := by
  intro B; dsimp only [B]; omega

private theorem add_mono_mid2 {a b c1 c2 d1 d2 e f1 f2 : ℕ}
    (hc : c1 ≤ c2) (hd : d1 ≤ d2) (hf : f1 ≤ f2) :
    a + b + c1 + d1 + e + f1 ≤ a + b + c2 + d2 + e + f2 := by omega

private theorem add_mono_mid1 {a b c d e f1 f2 g h1 h2 : ℕ}
    (hf : f1 ≤ f2) (hh : h1 ≤ h2) :
    a + b + c + d + e + f1 + g + h1 ≤ a + b + c + d + e + f2 + g + h2 := by omega

/-- Master per-fibre replay & `(memberOf, anchorLedgerEq)` constructor from `FibreAnchorData`! -/
theorem buildFibreReplayAndMemberPackage
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {column privateRates : Parameters} {z margin : ℚ} {kClock : ℕ}
    {wFirst wGrouped wPrelude wFeed : Cost (Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock)}
    {wideWordCap : ℕ → ℕ}
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {odd : Odd (u * v)} {pos : 0 < u * v} {big : 1 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin kClock odd pos}
    {hSc : SetupScales rh grh column kClock (u * v)}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : SetupOpened rh grh column x hA afterA}
    {hMatch : SetupProposalsMatched setupOut}
    {st1 :
      let pt : Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock (u * v) :=
        ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
          hSc, x, hA, afterA, setupOut⟩
      Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
        (wFirst (u * v) pt) (wGrouped (u * v) pt) (wPrelude (u * v) pt) (wFeed (u * v) pt)}
    (A : FibreAnchorData (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh room column privateRates z margin kClock
      wFirst wGrouped wPrelude wFeed wideWordCap odd pos big s hSc x hA afterA setupOut hMatch st1)
    (hQuotaLe : ∀ (big' : 1 < u * v) (q : ℕ),
      q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
      let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
        (2 * A.minRows)).map Prod.fst
      let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin A.rowCount (u * v))
        (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
        (A.hXWideProps.1 ▸ A.wideOuts)
      let res := anchorErasureRes A
      let rowsA0 : List (Row (u * v)) := st1.hqN ▸ A.rowsA
      let origA := reconstructOriginal rowsA0 mainRecs0
      let allRules := WideCompletionGateCm.eligible A.narSum.report
        (WideReachedQueueArchiveCm.rules wideItems0) ++
        ReachedNarrowMultiRuleFramesCm.rules A.rowCount (A.narSum.firstMulti ++ A.narSum.laterMulti)
      let peelLimA := concretePeelLimit allRules (DescendantExpandedSparseCm.selected origA res.mask)
      let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
      ∀ (hShapeA : origA.length = res.mask.length)
        (mcA : ConcreteMainOriginCert setupOut A.rowCount origA res.mask),
      let ref := buildStage4ConcreteLedger big' setupOut body A.colsRef A.countCall A.readyRef
        A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
        A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
        (fun _ hr _ hSp => concretePeelLimit_fits allRules
          (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
        mcA A.wideCert A.narrowCert
      q ≤ ref.count ∧ Wave3GSparseFiniteLossCm.sparsePacketLen ref.records ref.count ≤ A.midS.length) :
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * A.minRows)).map Prod.fst
    let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin A.rowCount (u * v))
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
      (A.hXWideProps.1 ▸ A.wideOuts)
    let res := anchorErasureRes A
    let rowsA0 : List (Row (u * v)) := st1.hqN ▸ A.rowsA
    let origA := reconstructOriginal rowsA0 mainRecs0
    let allRules := WideCompletionGateCm.eligible A.narSum.report
      (WideReachedQueueArchiveCm.rules wideItems0) ++
      ReachedNarrowMultiRuleFramesCm.rules A.rowCount (A.narSum.firstMulti ++ A.narSum.laterMulti)
    let peelLimA := concretePeelLimit allRules (DescendantExpandedSparseCm.selected origA res.mask)
    let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
      st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
    let flags := screenFlags rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) (List.ofFn x.2.2)
    ∃ (hShapeA : origA.length = res.mask.length)
      (mcA : ConcreteMainOriginCert setupOut A.rowCount origA res.mask),
      Nonempty { memberOf :
          ∀ (big' : 1 < u * v) (columns : ℕ)
            (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
            (q : ℕ) (positive : 0 < q),
            q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
            let ref := buildStage4ConcreteLedger big' setupOut body A.colsRef A.countCall A.readyRef
              A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
              A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
              A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
              (fun _ hr _ hSp => concretePeelLimit_fits allRules
                (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
              mcA A.wideCert A.narrowCert
            ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
              ExactMemberStage4Inputs column privateRates margin kClock
                setupOut.groupedPool.aTailGrp.length pos big'
                rh (Link1AcceptedClosure.production_character_grh grh)
                x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
                (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) ref
                (concreteFamilyOfOpened setupOut) body
                (concreteCaps (concreteFamilyOfOpened setupOut) ref) q positive
                (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
                (Wave3GSparseFiniteLossCm.streamOfBits A.midS) 0 //
        ∀ (big' : 1 < u * v) (columns : ℕ)
          (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
          (q : ℕ) (positive : 0 < q) (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v)),
          (memberOf big' columns ready q positive hq (selfFibre x.1 x.2.1)).ledger =
            buildStage4ConcreteLedger big' setupOut body A.colsRef A.countCall A.readyRef
              A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
              A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
              A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
              (fun _ hr _ hSp => concretePeelLimit_fits allRules
                (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
              mcA A.wideCert A.narrowCert } := by
  let numberedA0 : List (Record (u * v)) := st1.hqN ▸ A.numberedA
  let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
    (2 * A.minRows)).map Prod.fst
  let wideItems0 := WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin A.rowCount (u * v))
    (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0)
    (A.hXWideProps.1 ▸ A.wideOuts)
  let mkTag : PrivateCompletionMaskCm.Certificate → PrivateCompletionDictionaryCm.ReachedTag (fun _ _ => True) :=
    fun c => ⟨c.1, c.2, trivial⟩
  let wRad := CofinalMeasuredRadixWidthCm.chosen
    ⟨WideMainDemandCm.info (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0,
      (u * v).size⟩
  let M_er := erasureMCap (wideLower column (u * v)) A.lo A.hi wRad mainRecs0
    (WideReachedQueueArchiveCm.certificates wideItems0)
    ((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate) A.narSum.report
  have hMapTag : ∀ ls : List PrivateCompletionMaskCm.Certificate,
      PrivateCompletionDictionaryCm.records (ls.map mkTag) = ls := mkTag_records_eq
  let res := anchorErasureRes A
  let rowsA0 : List (Row (u * v)) := st1.hqN ▸ A.rowsA
  let origA := reconstructOriginal rowsA0 mainRecs0
  let allRules := WideCompletionGateCm.eligible A.narSum.report
    (WideReachedQueueArchiveCm.rules wideItems0) ++
    ReachedNarrowMultiRuleFramesCm.rules A.rowCount (A.narSum.firstMulti ++ A.narSum.laterMulti)
  let peelLimA := concretePeelLimit allRules (DescendantExpandedSparseCm.selected origA res.mask)
  let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
    st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
  let flags := screenFlags rh (Link1AcceptedClosure.production_character_grh grh)
    (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) (List.ofFn x.2.2)
  have hNumIdxA0 : numberedA0.map Prod.fst = List.range' 0 rowsA0.length := by
    have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Row N')) (ns : List (Record N')),
        ns.map Prod.fst = List.range' 0 rs.length →
        (hN ▸ ns : List (Record (u * v))).map Prod.fst =
          List.range' 0 (hN ▸ rs : List (Row (u * v))).length := by
      intro N' hN rs ns h; subst hN; exact h
    exact hGo st1.hqN A.rowsA A.numberedA A.hNumIdxA
  have hPrintedA0 : A.receipts = numberedA0.map (frame A.lo A.hi) := by
    have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (ns : List (Record N')),
        A.receipts = ns.map (frame A.lo A.hi) →
        A.receipts = (hN ▸ ns : List (Record (u * v))).map (frame A.lo A.hi) := by
      intro N' hN ns h; subst hN; exact h
    exact hGo st1.hqN A.numberedA A.hPrintedA
  have hMainRecsIdxLt : ∀ rec ∈ mainRecs0, rec.1 < rowsA0.length := by
    intro rec hrec
    have hSub : mainRecs0.Sublist numberedA0 :=
      Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist numberedA0
        (MainOutcomeBitsCm.flags numberedA0) (2 * A.minRows)
    have hIn : rec.1 ∈ numberedA0.map Prod.fst := List.mem_map_of_mem (hSub.subset hrec)
    rw [hNumIdxA0, List.mem_range'] at hIn
    omega
  have hMaskLenEq : res.mask.length = mainRecs0.length := res.hMaskLen
  have hShapeA : origA.length = res.mask.length :=
    (reconstructOriginal_length_eq rowsA0 mainRecs0 hMainRecsIdxLt).trans hMaskLenEq.symm
  -- Build anchor coupled source & `mcA`
  have hCoupled := fibre_stage12_coupled_source rh grh x.1 x.2.1 (List.ofFn x.2.2) afterA hA
    A.hreadA A.hunit A.hnoEarlySlot cap A.lo A.hi A.minRows rowsA0 A.hCapA numberedA0 A.receipts
    hNumIdxA0 hPrintedA0
  have hSelfCoup := hCoupled (selfFibre x.1 x.2.1)
  obtain ⟨_, rowsSelf0, _, _, _, _, _, _, hBndSelf0, _, _, hSelfRowsEq⟩ := hSelfCoup
  have hFitA : ∀ row ∈ A.rowsA, row.original.endpoint.a ≤ st1.qSplit.N := by
    have hEq0 : rowsSelf0 = rowsA0 := hSelfRowsEq rfl
    have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Row N')),
        (∀ row ∈ (hN ▸ rs : List (Row (u * v))), row.original.endpoint.a ≤ u * v) →
        ∀ row ∈ rs, row.original.endpoint.a ≤ N' := by
      intro N' hN rs h; subst hN; exact h
    exact hGo st1.hqN A.rowsA (fun r hr => (hBndSelf0 r (hEq0.symm ▸ hr)).1)
  have hSavedA : (st1.outPreludeOf hA) (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (A.rowsA.map fun row => FullPrivateParityCm.augmented row.retained)).reverse := by
    have h1 := (st1.hExecH hA).2.2.2.2.2.2.2.1
    rw [← A.hCapEq] at h1
    have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Row N')),
        (hN ▸ rs : List (Row (u * v))).map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap →
        rs.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap := by
      intro N' hN rs h; subst hN; exact h
    rw [hGo st1.hqN A.rowsA A.hCapA]
    exact h1
  have hMainA := fibre_mainCert_and_origRow odd pos s x hA afterA setupOut st1
    A.readyRun A.paidRun A.inputFits A.outputFits A.hGeo A.hFloorCut A.hTopV A.hLaterV A.hFloorV
    A.hSameMain A.hRoughCut A.hRLeN A.lo A.hi A.M A.minRows A.rowCount A.rowsA A.numberedA
    A.receipts A.afterWideProbe A.tailMain A.hRowCntEq hFitA A.hFrameW A.hPrintedA hA hSavedA A.hObsA res.mask
  let mcA : ConcreteMainOriginCert setupOut A.rowCount origA res.mask := Classical.choice hMainA.1
  -- Anchor `mRecA` (exact formula from `buildMemberOfAndAnchorEqFixedSplit` / `fibre_stage2_mPrep_exec_bounded`)
  let outPreludeA' := clearSourceD (st1.outPreludeOf hA)
  let outMainA := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPreludeA' st1.qSplit.N A.lo A.hi A.rowsA.length
      st1.aKey.key (batch (ReachedRow.output 0 A.lo A.hi) A.completedA).reverse)
    (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds A.lo A.hi))
  let mSA := overlay CofinalWinningDriverCm.main (searchStart (source privateRates kClock pos)) outMainA
  let mRecA := overlay receipt mSA
    (CofinalMainReceiptMountCm.installed (fun p => mSA (.inr p))
      (batch (ReachedRow.receipt A.lo A.hi) A.completedA).reverse)
  -- Per-fibre builder `cfdOf`
  let scratch : ReachedRecoverStageCm.Scratch :=
    ⟨Compact.bin (ScheduledNativeClockCm.packedIndex kClock (u * v)),
     Compact.bin (ScheduledNativeClockCm.cutoff kClock (u * v)), []⟩
  have hMinEqQuota : A.minRows = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) := by
    rw [A.hMinEq]; rfl
  let Ucap := st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width y)) 0
  let narArchCap := oddNarrowItemArchWCap column margin (u * v) pos setupOut.groupedPool.aTailGrp.length Ucap
  let narFrmCap := oddNarrowItemFrameWCap column margin (u * v) pos setupOut.groupedPool.aTailGrp.length Ucap
  let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
  let roomRules := concreteRoomRules st1.rowsGrp accCount A.rowCount (A.narSum.firstMulti ++ A.narSum.laterMulti)
  have hRoomRulesPack := concreteRoomRules_fits_and_le st1.rowsGrp accCount A.rowCount
    (A.narSum.firstMulti ++ A.narSum.laterMulti)
  -- Helper: build `ConcreteFibreReplayDataFixedSplit` for any `big'`, `q`, `t`
  have hCfd : ∀ (big' : 1 < u * v) (q : ℕ) (positive : 0 < q)
      (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v))
      (t : Fibre x.1 (endpointClasses x.1 x.2.1)),
      let ref := buildStage4ConcreteLedger big' setupOut body A.colsRef A.countCall A.readyRef
        A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
        A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
        (fun _ hr _ hSp => concretePeelLimit_fits allRules
          (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
        mcA A.wideCert A.narrowCert
      Nonempty { cfd : ConcreteFibreReplayDataFixedSplit (S := S) (U := U) (W := W) (top := top) (cap := cap)
          rh grh column privateRates margin kClock odd pos big' s x hA afterA setupOut
          _ _ _ _ st1 A.lo A.hi A.M A.minRows A.rowCount A.countCall A.receipts mRecA
          ref body q positive A.cols0 A.K_prop A.ready0 A.readySplit flags
          A.cMainRef A.cWideRef A.cNarRef A.midS t //
        t = selfFibre x.1 x.2.1 → cfd.ledgerT = ref } := fun big' q positive hq t => by
    intro ref
    obtain ⟨hT, rowsT0, ssT, srcT, hReadT, _, hCapT0, hRowsLenEq0, hBndT0, hSrcFlagsT, hSubT, hSelfEqT⟩ :=
      hCoupled t
    let rowsT : List (Row st1.qSplit.N) := st1.hqN.symm ▸ rowsT0
    have hRowsTTransport : (st1.hqN ▸ rowsT : List (Row (u * v))) = rowsT0 := by
      dsimp only [rowsT]
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Row (u * v))),
          (hN ▸ (hN.symm ▸ rs : List (Row N')) : List (Row (u * v))) = rs := by
        intro N' hN rs; subst hN; rfl
      exact hGo st1.hqN rowsT0
    have hRowsLenEq : rowsT.length = A.rowsA.length := by
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (r1 r2 : List (Row N')),
          (hN ▸ r1 : List (Row (u * v))).length = (hN ▸ r2 : List (Row (u * v))).length →
          r1.length = r2.length := by
        intro N' hN r1 r2 h; subst hN; exact h
      exact hGo st1.hqN rowsT A.rowsA (hRowsTTransport.symm ▸ hRowsLenEq0)
    have hRowCntT : A.rowCount = rowsT.length := A.hRowCntEq.trans hRowsLenEq.symm
    have hFitAndArchT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ st1.qSplit.N ∧ width row.archive ≤ A.archW := by
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Row N')),
          (∀ row ∈ (hN ▸ rs : List (Row (u * v))), row.original.endpoint.a ≤ u * v ∧ width row.archive ≤ A.archW) →
          ∀ row ∈ rs, row.original.endpoint.a ≤ N' ∧ width row.archive ≤ A.archW := by
        intro N' hN rs h; subst hN; exact h
      exact hGo st1.hqN rowsT (by rw [hRowsTTransport, A.hArchWEq]; exact hBndT0)
    have hMEqT : A.M = stage2FrameCap st1.qSplit.N W A.archW rowsT.length A.lo A.hi := by
      rw [hRowsLenEq]; exact A.hMEq
    -- Stage 2 bounded `mPrepT` via `fibre_stage2_mPrep_exec_bounded`
    obtain ⟨hRecFitsT, hPrepStepT⟩ :=
      fibre_stage2_mPrep_exec_bounded st1 A.hQSplitEq A.lo A.hi A.M A.minRows W A.archW
        A.hLoEq A.hHiEq A.hMinEq A.rowsA rowsT A.completedA A.numberedA A.receipts
        A.hRowsA A.hRecsA A.hPrintedA A.hNumIdxA hRowsLenEq hMEqT A.hFrameW
        (fun r hr => (hFitAndArchT r hr).2) A.hNumAns hT
    let completed0T := canonicalCompleted0 rowsT A.numberedA
    let outPreludeT := st1.outPreludeOf hT
    let outMain0T := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (clearSourceD outPreludeT) st1.qSplit.N A.lo A.hi rowsT.length
        st1.aKey.key (batch (ReachedRow.output 0 A.lo A.hi) completed0T).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds A.lo A.hi))
    let mS0T := overlay CofinalWinningDriverCm.main (searchStart (source privateRates kClock pos)) outMain0T
    let mRec0T := overlay receipt mS0T
      (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
        (batch (ReachedRow.receipt A.lo A.hi) completed0T).reverse)
    let mPrepT := mPrepExplicit mRec0T outPreludeT st1.qSplit A.lo A.hi A.minRows rowsT.length
      st1.firstJob st1.restJobs A.numberedA completed0T
    let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags A.numberedA)).filter Prod.snd).take (2 * A.minRows)
    let newReceipt0T := (batch (ReachedRow.receipt A.lo A.hi ∘ Prod.fst) picked0T).reverse
    let historyFirstT := HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state (initialSeedFirst newReceipt0T) (fun _ => [])
        (preludeSetupBank outPreludeT) [] st1.firstJob st1.restJobs [] [] [] [] [] false) [] []
    have hNumLenT : rowsT.length = A.numberedA.length := by
      have h1 := congrArg List.length A.hNumIdxA
      rw [List.length_map, List.length_range'] at h1; omega
    have hNumIdxT : A.numberedA.map Prod.fst = List.range' 0 rowsT.length := by
      rw [hRowsLenEq]; exact A.hNumIdxA
    obtain ⟨hRows0T, _, hRecs0T⟩ :=
      canonicalCompleted0_spec A.lo A.hi rowsT A.numberedA A.receipts hNumLenT hNumIdxT A.hPrintedA
    obtain ⟨_, _, _, _, _, _, hPrepPost0T⟩ :=
      hPrepStepT completed0T A.numberedA hRows0T hRecs0T A.hPrintedA
    -- Port readouts on `mPrepT`
    have hStage1PortsT := mPrepExplicit_stage1_ports st1 hT A.lo A.hi A.minRows rowsT.length A.numberedA completed0T
    have hMainPortsT := mPrepExplicit_main_and_compact_ports st1 A.hQSplitEq A.hSeedsEq hT
      A.lo A.hi A.minRows rowsT.length A.numberedA completed0T
    have hExtraPortsT := mPrepExplicit_and_mirrored_extra_ports (source privateRates kClock pos)
      outMain0T (batch (ReachedRow.receipt A.lo A.hi) completed0T).reverse outPreludeT st1.qSplit
      A.lo A.hi A.minRows rowsT.length st1.firstJob st1.restJobs A.numberedA completed0T
    -- Stage 3 Wide execution on `mPrepT`
    let wideStoreT : Store WideDirectContextWireCm.Wide Cell := fun w => mPrepT (CofinalWidePortsMountCm.fieldAt w)
    let sourceWideT : Store WideMainDemandCm.Base Cell := fun p =>
      mPrepT (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inr (.inl (.inl (.inl p)))))))
    let maskWideT : Store WideQualifiedMaskCm.Port Cell := fun p =>
      mPrepT (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inr (.inr (.inr p))))))
    let mainWide : List (Record A.xWide.row.N) := (A.hxN.trans st1.hqN) ▸ mainRecs0
    let cWide := WideDirectContextBlockCm.mounted (wideRates column margin) A.xWide
    let psWideX := WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainWide
    let bookWide := bookOfAfterMain cWide psWideX A.tailMain
    let xsWideX := WideReachedQueueArchiveCm.items A.xWide.row.occurrence A.xWide.row.ordinal psWideX
      (WideReachedQueueBookCm.outcome cWide psWideX bookWide)
    let qWide := qWideBase column privateRates margin (u * v) pos
    let uWide := WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v))
    let wideDoneT : Store NarrowWideDirectRecoveryCm.Direct Cell :=
      WideEnumeratedReachedPrefixCm.bank
        (WideEnumeratedContextWireCm.done (wideRates column margin) wideStoreT A.xWide
          (WideEnumeratedContextWireCm.saved qWide (wideRates column margin)))
        (WideReachedMainErasureCm.bank
          (WideReachedMainErasureCm.queueEnd cWide sourceWideT (wideTop (u * v))
            (FifthOwnRationalPopulation.rationalCutoff (u * v))
            A.xWide.row.occurrence A.xWide.row.ordinal mainWide xsWideX)
          (WideReachedMainErasureCm.exportEnd xsWideX) maskWideT)
    let mWideT := mWideOfPrep mPrepT wideDoneT
    have hMainRecsEqN : (batch (ReachedRow.receipt A.lo A.hi ∘ Prod.fst) picked0T).reverse =
        (batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) (st1.hqN.symm ▸ mainRecs0 : List (Record st1.qSplit.N))).reverse := by
      have h1 := batch_receipt_picked_eq_mainFrame A.lo A.hi A.minRows rowsT A.numberedA A.receipts
        hNumLenT hNumIdxT A.hPrintedA
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (ns : List (Record N')),
          (((ns.zip (MainOutcomeBitsCm.flags ns)).filter Prod.snd).take (2 * A.minRows)).map Prod.fst =
            (hN.symm ▸ ((((hN ▸ ns : List (Record (u * v))).zip
              (MainOutcomeBitsCm.flags (hN ▸ ns : List (Record (u * v))))).filter Prod.snd).take
              (2 * A.minRows)).map Prod.fst : List (Record N')) := by
        intro N' hN ns; subst hN; rfl
      dsimp only [picked0T, mainRecs0, numberedA0]
      rw [← hGo st1.hqN A.numberedA]
      exact h1
    have hBatchMain0 : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Record (u * v))),
        batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) (hN.symm ▸ rs : List (Record N')) =
          batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) rs := by
      intro N' hN rs; subst hN; rfl
    have hNewRecMain0 : newReceipt0T = (batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainRecs0).reverse := by
      dsimp only [newReceipt0T]
      rw [hMainRecsEqN, hBatchMain0 st1.hqN mainRecs0]
    have hSourceMainWideT : sourceWideT CappedPrivateDescendantBatchCm.descendantPort =
        (batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainWide).reverse := by
      have hPort : finishPort (.inr (NarrowWideDirectRecoveryCm.directPort
          (.inr (.inl (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort)))))) =
          CofinalOversampleMainTrimCm.driverWideAt := by
        unfold finishPort publicOrPrivate
        have hNot : ¬ ∃ k' : Compact.Stack,
            CofinalNarrowWideStageCm.compactAt k' =
              .inr (NarrowWideDirectRecoveryCm.directPort
                (.inr (.inl (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort))))) := by
          rintro ⟨k', hk'⟩; cases hk'
        rw [dite_eq_right hNot]; rfl
      change mPrepT (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort
          (.inr (.inl (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort))))))) = _
      rw [hPort]
      dsimp only [mPrepT, mRec0T, mS0T, outMain0T, outPreludeT]
      rw [hPrepPost0T.driver_receipts_eq.2.2, hMainRecsEqN, hBatchMain0 st1.hqN mainRecs0]
      have hW0 : batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainWide =
          batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainRecs0 := by
        dsimp only [mainWide]
        have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Record (u * v))),
            batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) (hN ▸ rs : List (Record N')) =
              batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) rs := by
          intro N' hN rs; subst hN; rfl
        exact hGo (A.hxN.trans st1.hqN) mainRecs0
      rw [hW0]
    have hGeomT : wideStoreT WideDirectContextWireCm.geometryAt =
        tape (WideDirectContextBlockCm.payload A.xWide uWide) := by
      change mPrepT (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) = _
      dsimp only [mPrepT, mRec0T, mS0T, outMain0T, outPreludeT]
      rw [hMainPortsT.2.2.2.2.1, st1.hOutWideGeom, A.hQSplitEq]
      have hWG := Wave3GConcreteGoldenStage1Cm.hWideGeom_eq rh grh column privateRates margin kClock (u * v)
        ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
          hSc, x, hA, afterA, setupOut⟩
      dsimp only [Wave3GConcreteGoldenStage1Cm.qFam] at hWG
      unfold WideDirectContextBlockCm.payload
      rw [A.hXWideProps.1, A.hXWideProps.2.2.2.2.2.2.2.2.2, A.hXWideProps.2.2.2.2.2.2.2.2.1,
        hWG.1, hWG.2]
      rfl
    have hArchWideT : wideStoreT WideDirectContextWireCm.rowsAt =
        tape (WideReachedResidentRowCm.entry A.xWide.row) := by
      change mPrepT (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) = _
      dsimp only [mPrepT, mRec0T, mS0T, outMain0T, outPreludeT]
      rw [hMainPortsT.2.2.2.2.2.1, A.hRowsWideEq]
      simp only [FieldArchiveDecodeCm.archive, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, WideReachedResidentRowCm.entry, A.hXWideProps.2.2.2.2.2.2.1]
    have hWideStartT : ∀ i,
        (WideEnumeratedReachedPrefixCm.bank
          (WideEnumeratedContextWireCm.start wideStoreT A.xWide
            (WideEnumeratedContextWireCm.saved qWide (wideRates column margin)))
          (WideEnumeratedReachedPrefixCm.vacant
            (WideReachedMainErasureCm.bank
              (WideReachedMainErasureCm.queueStart cWide sourceWideT (wideTop (u * v))
                (FifthOwnRationalPopulation.rationalCutoff (u * v))
                A.xWide.row.occurrence A.xWide.row.ordinal)
              (WideReachedMainErasureCm.exportStart []) maskWideT))) i =
        mPrepT (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) := by
      have h0 := mPrepExplicit_hWideStart (N := u * v) column margin
        (source privateRates kClock pos) outMain0T
        (batch (ReachedRow.receipt A.lo A.hi) completed0T).reverse outPreludeT
        st1.qSplit qWide A.xWide A.lo A.hi A.minRows rowsT.length st1.firstJob st1.restJobs
        A.numberedA completed0T st1.hqN A.hXWideProps.1 A.hXWideProps.2.1
        (hRowCntT ▸ A.hXWideProps.2.2.1)
        (by rw [A.hQSplitEq]; exact wideSaved_qWideBase_eq_splitQuery column privateRates margin (u * v) pos)
        A.hHiTop hMainPortsT.2.2.2.2.2.2.2.2.2.1
      simpa only [A.hXWideProps.1] using h0
    let KWide := wideDemandCap A.lo A.hi (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainWide
    have hKWideFits := wideDemandCap_fits A.lo A.hi (wideTop (u * v))
      (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainWide
    obtain ⟨cWideT, leftWideT, hSplitW, hTailSplitT, hCovBookT, hCovWT, hOutWideEq, hWideExecT⟩ :=
      wideRun_exact_split_afterMain (wideRates column margin) qWide A.xWide uWide wideStoreT
        hGeomT hArchWideT A.hWideReady A.hWidePaid sourceWideT mainWide maskWideT
        (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) A.lo A.hi KWide
        (by rw [A.hXWideProps.1]) hSourceMainWideT hKWideFits.1 hKWideFits.2.1 hKWideFits.2.2
        A.fairWide A.tailMain A.midN A.wideOuts A.hWideDepthLe A.hCovTailMain A.hWideRead
        mPrepT mWideT hWideStartT
        (fun i => mWideOfPrep_end mPrepT wideDoneT i)
        (fun p hp => mWideOfPrep_other mPrepT wideDoneT p hp)
    have hCWideTEq : cWideT = A.cWideRef := List.append_cancel_right (hTailSplitT.symm.trans A.hTailMainSplit)
    have hXsWideEq0 : (A.hXWideProps.1 ▸ xsWideX : List (WideReachedQueueArchiveCm.Item (u * v))) = wideItems0 := by
      dsimp only [xsWideX, wideItems0, psWideX, cWide, mainWide]
      rw [hOutWideEq]
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (occ ord : ℕ) (rs : List (Record (u * v)))
          (os : List (Outcome N' Word)),
          occ = 1 → ord = WideAuxJobInputCm.origin A.rowCount (u * v) →
          (hN ▸ WideReachedQueueArchiveCm.items occ ord
            (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v))
              (hN.symm ▸ rs : List (Record N'))) os : List (WideReachedQueueArchiveCm.Item (u * v))) =
          WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin A.rowCount (u * v))
            (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)) rs)
            (hN ▸ os) := by
        intro N' hN occ ord rs os h1 h2; subst hN; subst h1; subst h2; rfl
      have hCast : (A.hxN.trans st1.hqN) ▸ mainRecs0 = (A.hXWideProps.1.symm ▸ mainRecs0 : List (Record A.xWide.row.N)) := rfl
      rw [hCast]
      exact hGo A.hXWideProps.1 A.xWide.row.occurrence A.xWide.row.ordinal mainRecs0 A.wideOuts
        A.hXWideProps.2.1 A.hXWideProps.2.2.1
    -- Stage 3 Odd-Narrow execution on `mInstT`
    let xsSt1 : List (WideReachedQueueArchiveCm.Item st1.qSplit.N) := st1.hqN.symm ▸ wideItems0
    let rsInst0 := wideItems0.map receiptOfWideItem
    let rsInstSt1 : List (WideNarrowReceiptCm.Receipt st1.qSplit.N) := xsSt1.map receiptOfWideItem
    have hRsInstEq0 : (st1.hqN ▸ rsInstSt1 : List (WideNarrowReceiptCm.Receipt (u * v))) = rsInst0 := by
      dsimp only [rsInstSt1, xsSt1, rsInst0]
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item (u * v))),
          (hN ▸ ((hN.symm ▸ xs : List (WideReachedQueueArchiveCm.Item N')).map receiptOfWideItem) :
            List (WideNarrowReceiptCm.Receipt (u * v))) = xs.map receiptOfWideItem := by
        intro N' hN xs; subst hN; rfl
      exact hGo st1.hqN wideItems0
    let mMir0T := CofinalWidePortsMountCm.write mWideT CofinalPostNarrowRulesCm.maskReceipt
      (mWideT CofinalPostNarrowRulesCm.historyReceipt)
    let mInstT := CofinalWideUniformDemandAppendCm.write mMir0T CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output A.lo A.hi rsInst0).reverse ++ mMir0T CofinalWideFirstHistoryCm.ledger)
    have hMInstTBase := mInst_startOn_and_outBlank_of_mMir A.lo A.hi mainRecs0 rsInst0
      (preludeSetupBank outPreludeT) st1.firstJob st1.restJobs mPrepT wideDoneT
      (fun p => by
        dsimp only [mPrepT, mRec0T, mS0T, outMain0T, outPreludeT]
        rw [historyPort_inl_eq_historyAt, hPrepPost0T.history_eq p, hMainRecsEqN, hBatchMain0 st1.hqN mainRecs0])
      hExtraPortsT.1 hExtraPortsT.2.1
    obtain ⟨dT, outsT, hDTmInst, hDTj, hDTjs, hMidNSplitT, hDTfirst, hDTlater, hDTpast, hDTfront,
      hDTfBad, hDTeBad, hOutsItems, hOutsMultis, hF2EvT, hNarWorkLeT, hNarItemsLenT, hNarItemBoundsT⟩ :=
      A.hNarExecOf hT mInstT hMInstTBase.2.1 hMInstTBase.2.2
    have hCNarTEq : dT.front ++ dT.back = A.cNarRef :=
      List.append_cancel_right (hMidNSplitT.symm.trans A.hMidNSplit)
    -- Build `inpT : PostStage2Stage3Inputs`
    have hReplyPortT : wideDoneT (.inr WideReachedMainErasureCm.replyPort) =
        (batch WideReachedQueueArchiveCm.Item.raw xsSt1).reverse := by
      have h1 : wideDoneT (.inr WideReachedMainErasureCm.replyPort) =
          (batch WideReachedQueueArchiveCm.Item.raw xsWideX).reverse := rfl
      rw [h1]
      have hGo : ∀ {N1 N2 : ℕ} (h1 : N1 = u * v) (h2 : N2 = u * v)
          (xs1 : List (WideReachedQueueArchiveCm.Item N1)) (xs2 : List (WideReachedQueueArchiveCm.Item N2)),
          (h1 ▸ xs1 : List (WideReachedQueueArchiveCm.Item (u * v))) = (h2 ▸ xs2) →
          batch WideReachedQueueArchiveCm.Item.raw xs1 = batch WideReachedQueueArchiveCm.Item.raw xs2 := by
        intro N1 N2 h1 h2 xs1 xs2 h; subst h1; subst h2; dsimp only at h; rw [h]
      have hXsSt1 : (st1.hqN ▸ xsSt1 : List (WideReachedQueueArchiveCm.Item (u * v))) = wideItems0 := by
        dsimp only [xsSt1]
        have hG : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item (u * v))),
            (hN ▸ (hN.symm ▸ xs : List (WideReachedQueueArchiveCm.Item N')) : List (WideReachedQueueArchiveCm.Item (u * v))) = xs := by
          intro N' hN xs; subst hN; rfl
        exact hG st1.hqN wideItems0
      exact congrArg List.reverse (hGo A.hXWideProps.1 st1.hqN xsWideX xsSt1 (hXsWideEq0.trans hXsSt1.symm))
    have hRulesPortT : wideDoneT (.inr WideReachedMainErasureCm.rulesPort) =
        OrderedPhysicalPeelCm.frames atomTree (WideReachedQueueArchiveCm.rules wideItems0) := by
      have h1 : wideDoneT (.inr WideReachedMainErasureCm.rulesPort) =
          OrderedPhysicalPeelCm.frames atomTree (WideReachedQueueArchiveCm.rules xsWideX) := rfl
      rw [h1]
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item N')),
          WideReachedQueueArchiveCm.rules xs =
            WideReachedQueueArchiveCm.rules (hN ▸ xs : List (WideReachedQueueArchiveCm.Item (u * v))) := by
        intro N' hN xs; subst hN; rfl
      rw [hGo A.hXWideProps.1 xsWideX, hXsWideEq0]
    have hCertPortT : wideDoneT (.inr WideReachedMainErasureCm.certPort) =
        (PrivateCompletionDictionaryCm.frames (WideReachedQueueArchiveCm.certificates wideItems0)).reverse := by
      have h1 : wideDoneT (.inr WideReachedMainErasureCm.certPort) =
          (PrivateCompletionDictionaryCm.frames (WideReachedQueueArchiveCm.certificates xsWideX)).reverse := rfl
      rw [h1]
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item N')),
          WideReachedQueueArchiveCm.certificates xs =
            WideReachedQueueArchiveCm.certificates (hN ▸ xs : List (WideReachedQueueArchiveCm.Item (u * v))) := by
        intro N' hN xs; subst hN; rfl
      rw [hGo A.hXWideProps.1 xsWideX, hXsWideEq0]
    have hStampPortT : wideDoneT (.inl (.inl WideDirectContextWireCm.stampAt)) =
        tape (.pair (num 1) (num (WideAuxJobInputCm.origin A.rowCount (u * v)))) := by
      change tape (.pair (num A.xWide.row.occurrence) (num A.xWide.row.ordinal)) = _
      rw [A.hXWideProps.2.1, A.hXWideProps.2.2.1]
    have hMInstTSt1 : dT.mInst =
        CofinalWideUniformDemandAppendCm.write mMir0T CofinalWideFirstHistoryCm.ledger
          ((WideNarrowHistoryCm.output A.lo A.hi (st1.hqN ▸ rsInstSt1)).reverse ++
            mMir0T CofinalWideFirstHistoryCm.ledger) := by
      rw [hRsInstEq0]; exact hDTmInst
    have hS34PortsT := stage34_wide_and_narrow_ports mPrepT wideDoneT A.lo A.hi rsInst0 dT
      A.rowCount accCount hDTmInst
    let mNarT := CofinalOddNarrowRunCm.returned dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT))
    have hScan12T := build_scan12_views mPrepT wideDoneT xsSt1 hPrepPost0T.hScanCtxAt
      hExtraPortsT.2.2.1 hReplyPortT mNarT hS34PortsT.2.2.1
      (hS34PortsT.2.2.2.1.trans hReplyPortT)
    let dTSt1 : TwoPassOddNarrowData st1.qSplit.N := st1.hqN.symm ▸ dT
    have hMirStoreSt1Eq : postScan2MirroredStore dTSt1 A.rowCount accCount =
        postScan2MirroredStore dT A.rowCount accCount := by
      dsimp only [dTSt1]
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (d : TwoPassOddNarrowData (u * v)),
          postScan2MirroredStore (hN.symm ▸ d : TwoPassOddNarrowData N') A.rowCount accCount =
            postScan2MirroredStore d A.rowCount accCount := by
        intro N' hN d; subst hN; rfl
      exact hGo st1.hqN dT
    have hNarrowOutEq : WideNarrowHistoryCm.output A.lo A.hi rsInstSt1 =
        WideNarrowHistoryCm.output A.lo A.hi rsInst0 := by
      rw [← hRsInstEq0]
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (WideNarrowReceiptCm.Receipt N')),
          WideNarrowHistoryCm.output A.lo A.hi rs =
            WideNarrowHistoryCm.output A.lo A.hi (hN ▸ rs : List (WideNarrowReceiptCm.Receipt (u * v))) := by
        intro N' hN rs; subst hN; rfl
      exact hGo st1.hqN rsInstSt1
    have hDTSt1mInst : dTSt1.mInst =
        CofinalWideUniformDemandAppendCm.write mMir0T CofinalWideFirstHistoryCm.ledger
          ((WideNarrowHistoryCm.output A.lo A.hi rsInstSt1).reverse ++
            mMir0T CofinalWideFirstHistoryCm.ledger) := by
      rw [hNarrowOutEq]
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (d : TwoPassOddNarrowData (u * v)),
          (hN.symm ▸ d : TwoPassOddNarrowData N').mInst = d.mInst := by
        intro N' hN d; subst hN; rfl
      exact (hGo st1.hqN dT).trans hDTmInst
    have hDTSt1First : dTSt1.firstMulti = dT.firstMulti := by
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (d : TwoPassOddNarrowData (u * v)),
          (hN.symm ▸ d : TwoPassOddNarrowData N').firstMulti = d.firstMulti := by
        intro N' hN d; subst hN; rfl
      exact hGo st1.hqN dT
    have hDTSt1Later : dTSt1.laterMulti = dT.laterMulti := by
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (d : TwoPassOddNarrowData (u * v)),
          (hN.symm ▸ d : TwoPassOddNarrowData N').laterMulti = d.laterMulti := by
        intro N' hN d; subst hN; rfl
      exact hGo st1.hqN dT
    have hDTSt1EndBad : dTSt1.endBad = dT.endBad := by
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (d : TwoPassOddNarrowData (u * v)),
          (hN.symm ▸ d : TwoPassOddNarrowData N').endBad = d.endBad := by
        intro N' hN d; subst hN; rfl
      exact hGo st1.hqN dT
    have hOldBandT := hMirStoreSt1Eq ▸ postScan2MirroredStore_oldBand_ports (source privateRates kClock pos)
      outMain0T (batch (ReachedRow.receipt A.lo A.hi) completed0T).reverse outPreludeT st1.qSplit
      A.lo A.hi A.minRows rowsT.length st1.firstJob st1.restJobs A.numberedA completed0T
      dTSt1 wideDoneT A.lo A.hi rsInstSt1 A.rowCount accCount hDTSt1mInst
    have hRawInstT : mMir0T CofinalWideFirstHistoryCm.rawSource =
        (batch WideNarrowReceiptCm.Receipt.signed rsInstSt1).reverse := by
      dsimp only [mMir0T, mWideT]
      rw [hS34PortsT.1, hReplyPortT]
      have hGo : batch WideReachedQueueArchiveCm.Item.raw xsSt1 =
          batch WideNarrowReceiptCm.Receipt.signed (xsSt1.map receiptOfWideItem) := by
        simp only [batch, List.flatMap_map]
        congr 1
      rw [hGo]
    have hCtxInstT : mMir0T CofinalWideFirstHistoryCm.contextSource =
        tape (BandLowerDependenciesCm.bounds A.lo A.hi) := by
      dsimp only [mMir0T, mWideT]
      rw [hS34PortsT.2.1]
      change mPrepT (.inr (.inl CofinalMainSignedContextCm.boundsPort)) = _
      have h1 := mPrepExplicit_preserves_inr_inl mRec0T outPreludeT st1.qSplit
        A.lo A.hi A.minRows rowsT.length st1.firstJob st1.restJobs A.numberedA completed0T
        CofinalMainSignedContextCm.boundsPort (by nofun)
      have h2 : mRec0T (.inr (.inl CofinalMainSignedContextCm.boundsPort)) =
          mS0T (.inr (.inl CofinalMainSignedContextCm.boundsPort)) := by
        dsimp only [mRec0T]
        rw [overlay_at receipt mS0T _ (i := .inl CofinalMainSignedContextCm.boundsPort) rfl]
        unfold CofinalMainReceiptMountCm.installed
        rw [ite_eq_right (by rintro (hEq | hEq) <;> cases hEq)]
      have h3 : mS0T (.inr (.inl CofinalMainSignedContextCm.boundsPort)) =
          outMain0T CofinalMainSignedContextCm.boundsPort := by
        dsimp only [mS0T]
        have hPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.boundsPort =
            .inr (.inl CofinalMainSignedContextCm.boundsPort) := by
          unfold CofinalWinningDriverCm.mainPort publicOrPrivate
          rw [dite_eq_right (by rintro ⟨k', hk'⟩; cases hk')]
        exact overlay_at CofinalWinningDriverCm.main (searchStart (source privateRates kClock pos)) outMain0T
          (i := CofinalMainSignedContextCm.boundsPort) (congrArg some hPort)
      exact h1.trans (h2.trans h3)
    have hNoFacSt1 : WideReachedFactorPickCm.first xsSt1 = none := by
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item (u * v))),
          WideReachedFactorPickCm.first xs = none →
          WideReachedFactorPickCm.first (hN.symm ▸ xs : List (WideReachedQueueArchiveCm.Item N')) = none := by
        intro N' hN xs h; subst hN; exact h
      exact hGo st1.hqN wideItems0 A.hWideNoFac
    let inpT : PostStage2Stage3Inputs (N := st1.qSplit.N) column margin mPrepT := {
      qWide := qWide
      xWide := A.xWide
      hxN := A.hxN
      uWide := uWide
      wideStore := wideStoreT
      geometry := hGeomT
      archive := hArchWideT
      ready := A.hWideReady
      paid := A.hWidePaid
      sourceWide := sourceWideT
      mainWide := mainWide
      maskWide := maskWideT
      loWide := wideTop (u * v)
      hiWide := FifthOwnRationalPopulation.rationalCutoff (u * v)
      firstLoWide := A.lo
      firstHiWide := A.hi
      KWide := KWide
      stockWide := by rw [A.hXWideProps.1]
      sourceMainWide := hSourceMainWideT
      ctxWide := hKWideFits.1
      countWide := hKWideFits.2.1
      fitMainWide := hKWideFits.2.2
      fairWide := A.fairWide
      bookWide := bookWide
      coverWide := hCovBookT
      mWide := mWideT
      hWideStart := hWideStartT
      hWideEnd := fun i => mWideOfPrep_end mPrepT wideDoneT i
      hWideOther := fun p hp => mWideOfPrep_other mPrepT wideDoneT p hp
      b1 := fun i => mWideT (CofinalWinningMixedDriverCm.factorAt (.inl i))
      ws1 := fun i => mWideT (CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl i))))
      c1 := fun i => mWideT (.inl i)
      xs1 := xsSt1
      B1 := widePickCap wideItems0
      fits1 := by
        have h1 := widePickCap_fits wideItems0
        have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item (u * v))),
            WideReachedFactorPickCm.Fits xs (widePickCap xs) →
            WideReachedFactorPickCm.Fits (hN.symm ▸ xs : List (WideReachedQueueArchiveCm.Item N')) (widePickCap xs) := by
          intro N' hN xs h; subst hN; exact h
        exact hGo st1.hqN wideItems0 h1
      same1 := hScan12T.1
      actual1 := hScan12T.2.1
      raw1 := hScan12T.2.2.1
      none1 := hNoFacSt1
      hView1 := hScan12T.2.2.2.1
      loInst := A.lo
      hiInst := A.hi
      roomInst := wideNarrowRoomCap A.lo A.hi rsInstSt1
      rsInst := rsInstSt1
      maskFree := hOldBandT.1
      rawInst := hRawInstT
      ctxInst := hCtxInstT
      fitInst := wideNarrowRoomCap_fits A.lo A.hi rsInstSt1
      narrow := buildOddNarrowReach dT
      hNarrowIn := by
        change dT.mInst = _
        rw [hDTmInst, hNarrowOutEq]
      b2 := fun i => mNarT (CofinalWinningMixedDriverCm.factorAt (.inl i))
      ws2 := fun i => mNarT (CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl i))))
      c2 := fun i => mNarT (.inl i)
      xs2 := xsSt1
      B2 := widePickCap wideItems0
      fits2 := by
        have h1 := widePickCap_fits wideItems0
        have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item (u * v))),
            WideReachedFactorPickCm.Fits xs (widePickCap xs) →
            WideReachedFactorPickCm.Fits (hN.symm ▸ xs : List (WideReachedQueueArchiveCm.Item N')) (widePickCap xs) := by
          intro N' hN xs h; subst hN; exact h
        exact hGo st1.hqN wideItems0 h1
      same2 := hScan12T.2.2.2.2.1
      actual2 := hScan12T.2.2.2.2.2.1
      raw2 := hScan12T.2.2.2.2.2.2.1
      none2 := hNoFacSt1
      hView2 := hScan12T.2.2.2.2.2.2.2 }
    -- Per-fibre Stage-4 `ledgerT`
    let origT := reconstructOriginal rowsT0 mainRecs0
    have hShapeT : origT.length = res.mask.length :=
      (reconstructOriginal_length_eq rowsT0 mainRecs0 (fun r hr => hRowsLenEq0.symm ▸ hMainRecsIdxLt r hr)).trans hMaskLenEq.symm
    have hSavedT : outPreludeT (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
        (PrivateArchiveCapCm.stream (rowsT.map fun row => FullPrivateParityCm.augmented row.retained)).reverse := by
      have h1 := (st1.hExecH hT).2.2.2.2.2.2.2.1
      rw [← A.hCapEq] at h1
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Row N')),
          (hN ▸ rs : List (Row (u * v))).map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap →
          rs.map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap := by
        intro N' hN rs h; subst hN; exact h
      rw [hGo st1.hqN rowsT (hRowsTTransport.symm ▸ hCapT0)]
      exact h1
    have hObsT : (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey A.lo A.hi 0 rowsT).read A.afterWideProbe =
        some (A.receipts, A.tailMain) := by
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v)
          (c : RetimedMainCallbackCm.Plan N') (aKey : BitTape.Private.Entry.Setting kClock N')
          (rA rT : List (Row N')),
          (hN ▸ rA : List (Row (u * v))).map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap →
          (hN ▸ rT : List (Row (u * v))).map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap →
          (MainJoinedSignedDriverCm.readRows c aKey A.lo A.hi 0 rA).read A.afterWideProbe = some (A.receipts, A.tailMain) →
          (MainJoinedSignedDriverCm.readRows c aKey A.lo A.hi 0 rT).read A.afterWideProbe = some (A.receipts, A.tailMain) := by
        intro N' hN c aKey rA rT hCA hCT hRA
        subst hN
        obtain ⟨hT', hRT', _, _, hAgree⟩ :=
          Wave3GConcreteStages23ExecCm.stage23_fibre_main_reader_agree
            rh (Link1AcceptedClosure.production_character_grh grh) x.1 x.2.1 (List.ofFn x.2.2)
            afterA hA A.hreadA A.hunit A.hnoEarlySlot cap A.lo A.hi c aKey rA hCA t
        have hHTEq : hT' = hT :=
          CofinalIdealPrivatePrefixCm.Result.complete.inj (Prod.mk.inj (Option.some.inj (hRT'.symm.trans hReadT))).1
        rw [← hHTEq] at hCT
        rw [← (hAgree rT hCT).2]
        exact hRA
      exact hGo st1.hqN st1.cPlan st1.aKey A.rowsA rowsT A.hCapA (hRowsTTransport.symm ▸ hCapT0) A.hObsA
    have hMainT := fibre_mainCert_and_origRow odd pos s x hA afterA setupOut st1
      A.readyRun A.paidRun A.inputFits A.outputFits A.hGeo A.hFloorCut A.hTopV A.hLaterV A.hFloorV
      A.hSameMain A.hRoughCut A.hRLeN A.lo A.hi A.M A.minRows A.rowCount rowsT A.numberedA
      A.receipts A.afterWideProbe A.tailMain hRowCntT (fun r hr => (hFitAndArchT r hr).1)
      A.hFrameW A.hPrintedA hT hSavedT hObsT res.mask
    rw [hRowsTTransport] at hMainT
    let mcT : ConcreteMainOriginCert setupOut A.rowCount origT res.mask := Classical.choice hMainT.1
    let peelLimT := concretePeelLimit allRules (DescendantExpandedSparseCm.selected origT res.mask)
    let ledgerT := buildStage4ConcreteLedger big' setupOut body A.colsRef A.countCall A.readyRef
      A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
      A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimT
      A.narSum.report origT res.mask res.hLatch hShapeT res.hActualMask
      (fun _ hr _ hSp => concretePeelLimit_fits allRules
        (DescendantExpandedSparseCm.selected origT res.mask) hr hSp)
      mcT A.wideCert A.narrowCert
    have hMainRowsT : ReachedNarrowCRTMainTranscriptCm.observed ref.original =
        ReachedNarrowCRTMainTranscriptCm.observed ledgerT.original :=
      observed_reconstructOriginal_eq_of_len_eq rowsA0 rowsT0 mainRecs0 hRowsLenEq0.symm
    have hCommonT : Common ref ledgerT :=
      ReachedNarrowCRTCommonMountCm.reached rfl hMainRowsT rfl rfl rfl
    -- Peeling bands & post-peel flags on BOTH `ledgerT` (for `hDriverFit` & `FibreBillWitness.hPeelBands`)
    -- and `ref` (for `FibreBillWitness.hPostPeelFlags`)
    have hNarArchCaps := multi_archives_caps_of_forall2 narArchCap hF2EvT
      (fun it hit => (hNarItemBoundsT it (hOutsItems.symm ▸ hit)).1)
    have hNarArchCapsSplit : ∀ mu ∈ A.narSum.firstMulti ++ A.narSum.laterMulti,
        mu.archives.length ≤ narArchCap ∧ width mu.source.tree ≤ narArchCap ∧
        ∀ a ∈ mu.archives, width a.tree ≤ narArchCap := fun mu hmu =>
      hNarArchCaps mu (hOutsMultis ▸ hmu)
    have hN1 : 1 ≤ (u * v).size := Nat.size_pos.mpr pos
    have hM4 : 4 ≤ A.M := by
      have h30 := stage2_frameCap_ge_30 st1.qSplit.N W A.archW A.rowsA.length A.lo A.hi
      rw [← A.hMEq] at h30; omega
    have hWidePeelProps : ∀ it ∈ wideItems0, ∀ w, it.reply = .row w →
        wideTop (u * v) < it.prime ∧
        it.occurrence = 1 ∧
        it.ordinal ≤ WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length ∧
        it.prime ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
        TreeIO.width (BitTape.Private.Log.wordTree w) ≤ wideWordCap (u * v) ∧
        (∀ q e, (Sum.inl (.prime q), e) ∈ (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w).2 →
          q ≤ wideTop (u * v)) ∧
        ∀ a ∈ w, ∀ pe ∈ a.rational,
          pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧ pe.2 ≤ 3 * (u * v).size := by
      intro it hit w hw
      have h1 := A.hWideWordCap.2.2 it hit
      have h2 := h1.2.2.2 w hw
      exact ⟨h2.1, h1.1, h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
    obtain ⟨peelBandsT, hPBLenT, hPBFlatT, hPBBandsT, hPBOrigT⟩ :=
      hPeelBands_of_outs column A.M A.rowCount setupOut.groupedPool.aTailGrp.length narArchCap (wideWordCap (u * v))
        wideItems0 st1.firstJob st1.restJobs outsT (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.report origT res.mask hN1 hM4 A.hMExp A.hIdxM A.hWideWordCap.1 A.hJobsLen hOutsMultis
        hF2EvT A.hGrpAddr A.hSideJobs (fun it hit => (hNarItemBoundsT it (hOutsItems.symm ▸ hit)).1)
        A.hNarCountOrigin hWidePeelProps hMainT.2.1
    obtain ⟨peelBandsA, hPBLenA, hPBFlatA, hPBBandsA, hPBOrigA⟩ :=
      hPeelBands_of_outs column A.M A.rowCount setupOut.groupedPool.aTailGrp.length narArchCap (wideWordCap (u * v))
        wideItems0 st1.firstJob st1.restJobs outsT (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.report origA res.mask hN1 hM4 A.hMExp A.hIdxM A.hWideWordCap.1 A.hJobsLen hOutsMultis
        hF2EvT A.hGrpAddr A.hSideJobs (fun it hit => (hNarItemBoundsT it (hOutsItems.symm ▸ hit)).1)
        A.hNarCountOrigin hWidePeelProps hMainA.2.1
    have hPeelOutT := hPeelOut_of_peelBands_and_certs setupOut A.M A.rowCount (wideWordCap (u * v)) narArchCap
      wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti) A.narSum.pastItems A.narSum.frontItems
      A.narSum.report origT res.mask mcT A.wideCert A.narrowCert peelBandsT
      ⟨hPBLenT, hPBFlatT, hPBBandsT, hPBOrigT⟩
    have hPeelOutA := hPeelOut_of_peelBands_and_certs setupOut A.M A.rowCount (wideWordCap (u * v)) narArchCap
      wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti) A.narSum.pastItems A.narSum.frontItems
      A.narSum.report origA res.mask mcA A.wideCert A.narrowCert peelBandsA
      ⟨hPBLenA, hPBFlatA, hPBBandsA, hPBOrigA⟩
    have hPostFlagsT := hPostPeelFlags_of_concrete setupOut big' A.M A.rowCount A.colsRef A.countCall peelLimT
      (A.hSeedsEq.1 ▸ A.hSeedsEq.2.1 ▸ A.hSeedsEq.2.2.1 ▸ A.readyRef) A.hCountCallRef
      res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti) A.narSum.pastItems A.narSum.frontItems
      .nil .nil A.lo A.hi A.narSum.report origT res.mask res.hLatch hShapeT res.hActualMask
      (fun _ hr _ hSp => concretePeelLimit_fits allRules
        (DescendantExpandedSparseCm.selected origT res.mask) hr hSp)
      mcT A.wideCert A.narrowCert (wideWordCap (u * v)) narArchCap hPeelOutT.2
      A.hMainPB A.hWidePB A.hGrpPB (fun it hit => (hNarItemBoundsT it hit).1)
    have hPostFlagsA := hPostPeelFlags_of_concrete setupOut big' A.M A.rowCount A.colsRef A.countCall peelLimA
      (A.hSeedsEq.1 ▸ A.hSeedsEq.2.1 ▸ A.hSeedsEq.2.2.1 ▸ A.readyRef) A.hCountCallRef
      res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti) A.narSum.pastItems A.narSum.frontItems
      .nil .nil A.lo A.hi A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
      (fun _ hr _ hSp => concretePeelLimit_fits allRules
        (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
      mcA A.wideCert A.narrowCert (wideWordCap (u * v)) narArchCap hPeelOutA.2
      A.hMainPB A.hWidePB A.hGrpPB (fun it hit => (hNarItemBoundsT it hit).1)
    -- Erasure & input max caps on `ledgerT`
    let wideCertW :=
      (wideWordCap (u * v) + 1) * (wideWordCap (u * v) + 4) *
        (20 * wideWordCap (u * v) + 4 * (WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length).size +
          4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 81) +
        16 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + wideWordCap (u * v) +
        4 * (u * v).size + 4 * (WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length).size + 90
    let narCertW :=
      4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + (narArchCap + 2) * (narArchCap + 2) + 20
    have hWideCertRecW : ∀ c ∈ PrivateCompletionDictionaryCm.records
        ((WideReachedQueueArchiveCm.certificates wideItems0).map mkTag),
        TreeIO.width (PrivateCompletionDictionaryCm.record c) ≤ wideCertW := by
      intro c hc
      rw [hMapTag] at hc
      obtain ⟨it, hit, hItC⟩ := List.mem_filterMap.mp hc
      cases hRep : it.reply with
      | failed => simp [WideReachedQueueArchiveCm.Item.cert, hRep] at hItC
      | factor _ _ => simp [WideReachedQueueArchiveCm.Item.cert, hRep] at hItC
      | row w =>
        have hCEq : (it.prime, it.raw) = c :=
          Option.some.inj (by simpa [WideReachedQueueArchiveCm.Item.cert, hRep] using hItC)
        rw [← hCEq]
        unfold PrivateCompletionDictionaryCm.record
        rw [TreeIO.pair_width]
        have h1 := A.hWideWordCap.2.2 it hit
        have hWRR := wideItem_raw_rule_room_le it 0 0
          (WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length).size
          (FifthOwnRationalPopulation.rationalCutoff (u * v)).size (wideWordCap (u * v))
          h1.1 (Nat.size_le_size h1.2.1) (Nat.size_le_size h1.2.2.1)
          (fun w' hw' => (h1.2.2.2 w' hw').2.1)
        have hP := (BitTape.Genus.width_num it.prime).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.size_le_size h1.2.2.1)) 1)
        have hR := hWRR.2.1
        dsimp only [wideCertW]; omega
    have hNarCertRecW : ∀ c ∈ PrivateCompletionDictionaryCm.records
        (((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate).map mkTag),
        TreeIO.width (PrivateCompletionDictionaryCm.record c) ≤ narCertW := by
      intro c hc
      rw [hMapTag] at hc
      obtain ⟨mRule, hm, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hArchL, _, hEachW⟩ := hNarArchCapsSplit mRule hm
      have hParCut : mRule.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
        -- From `hF2EvT` + `hSideJobs`
        have hInOuts : mRule ∈ outsT.flatMap BandReadOut.multis := hOutsMultis ▸ hm
        have go : ∀ (js : List Job) (bs : List BandReadOut),
            List.Forall₂ (BandCertEvidence (N := u * v) (m := setupOut.groupedPool.aTailGrp.length)
              (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
              (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))) js bs →
            (∀ j ∈ js, j.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)) →
            ∀ mu ∈ bs.flatMap BandReadOut.multis, mu.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
          intro js bs hF
          induction hF with
          | nil => intro _ _ h; cases h
          | @cons j b js' bs' hEv _ ih =>
            intro hJ mu hmu
            rw [List.flatMap_cons] at hmu
            rcases List.mem_append.mp hmu with h0 | h1
            · exact (hEv.parentPrime mu h0).2.2.trans (hJ j List.mem_cons_self)
            · exact ih (fun j' hj' => hJ j' (List.mem_cons_of_mem _ hj')) mu h1
        exact go (st1.firstJob :: st1.restJobs) outsT hF2EvT (fun j hj => (A.hSideJobs j hj).2.2.2.2.2.1) mRule hInOuts
      unfold Multi.certificate PrivateCompletionDictionaryCm.record
      rw [TreeIO.pair_width]
      have hP := (BitTape.Genus.width_num mRule.source.parent).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.size_le_size hParCut)) 1)
      have hListW : TreeIO.width (BitYPrivate.listTree BandArchiveRationalParityCm.Archive.tree mRule.archives) ≤
          mRule.archives.length * (narArchCap + 1) + 1 := by
        rw [listTree_width_eq_sum]
        exact Nat.add_le_add_right (sum_list_le_mul_max _ mRule.archives (narArchCap + 1)
          (fun a ha => Nat.add_le_add_right (hEachW a ha) 1)) 1
      have hMul : mRule.archives.length * (narArchCap + 1) ≤ (narArchCap + 2) * (narArchCap + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      dsimp only [narCertW]; omega
    have hMainRecsFrameW : ∀ r ∈ mainRecs0, TreeIO.width (HistoryDemandSurveyCm.mainFrame A.lo A.hi r) ≤ A.M := by
      intro r hr
      have hSub : mainRecs0.Sublist numberedA0 :=
        Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist numberedA0
          (MainOutcomeBitsCm.flags numberedA0) (2 * A.minRows)
      have hrIn : r ∈ numberedA0 := hSub.subset hr
      have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (ns : List (Record N')),
          (∀ x ∈ ns, TreeIO.width (HistoryDemandSurveyCm.mainFrame A.lo A.hi x) ≤ A.M) →
          ∀ x ∈ (hN ▸ ns : List (Record (u * v))), TreeIO.width (HistoryDemandSurveyCm.mainFrame A.lo A.hi x) ≤ A.M := by
        intro N' hN ns h; subst hN; exact h
      exact hGo st1.hqN A.numberedA A.hFrameW r hrIn
    have hBand0Src0 := canonicalBand0_source0_len_bounds A.lo A.hi A.M narCertW mainRecs0
      A.narSum.firstMulti A.narSum.laterMulti hMainRecsFrameW
      (fun c hc => hNarCertRecW c (by rw [hMapTag]; exact hc))
    have hErMaxT := erasureMaxCap_of_exec
      (canonicalBand0 A.lo A.hi mainRecs0 A.narSum.firstMulti A.narSum.laterMulti)
      (canonicalSource0 A.lo A.hi mainRecs0) mainRecs0
      ((WideReachedQueueArchiveCm.certificates wideItems0).map mkTag)
      (((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate).map mkTag)
      A.narSum.report (wideLower column (u * v)) A.lo A.hi wRad M_er
      rfl rfl A.hErCaps.2.1 A.hErCaps.2.2.1 A.hErCaps.2.2.2.1 A.hErCaps.2.2.2.2.1
      A.hErCaps.2.2.2.2.2.1 A.hErCaps.2.2.2.2.2.2.1 A.hErCaps.2.2.2.2.2.2.2.1
      A.hErCaps.2.2.2.2.2.2.2.2.1 (by
        intro c hc; rw [WideErasureUseCm.records_qualified, hMapTag, hMapTag] at hc
        exact A.hErCaps.2.2.2.2.2.2.2.2.2 c hc)
      A.hErCaps.1 A.M wideCertW narCertW hWideCertRecW hNarCertRecW
      (by
        intro b
        simpa only [List.length_map] using hBand0Src0.1 b)
      hBand0Src0.2
    let erasureMaxCap := erasureMaxCapOf res.eraseCost mainRecs0.length A.M
      ((WideReachedQueueArchiveCm.certificates wideItems0).map mkTag).length wideCertW
      (((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate).map mkTag).length
      narCertW A.narSum.report.length
    have hOrigTOutW : ∀ r ∈ ledgerT.original, TreeIO.width (r.output 0 A.lo A.hi) ≤ A.M ∧
        (RetainedScalarViewCm.emitted ⟨u * v, pos, 0, A.lo, A.hi, r⟩).length ≤ A.M + 4 * (u * v).size + 40 := by
      intro r hr
      have hSubSS : origT.Sublist ssT := hSubT
      have hRecEq := reconstructOriginal_eq_picked_zeroWork A.lo A.hi A.minRows rowsT0
        (canonicalCompleted0 rowsT0 numberedA0) numberedA0
        (canonicalCompleted0_spec A.lo A.hi rowsT0 numberedA0 A.receipts
          (hRowsLenEq0.trans (by have := congrArg List.length hNumIdxA0; rw [List.length_map, List.length_range'] at this; exact this.symm))
          (hRowsLenEq0.symm ▸ hNumIdxA0) hPrintedA0).1
        (canonicalCompleted0_spec A.lo A.hi rowsT0 numberedA0 A.receipts
          (hRowsLenEq0.trans (by have := congrArg List.length hNumIdxA0; rw [List.length_map, List.length_range'] at this; exact this.symm))
          (hRowsLenEq0.symm ▸ hNumIdxA0) hPrintedA0).2.1
        ((canonicalCompleted0_spec A.lo A.hi rowsT0 numberedA0 A.receipts
          (hRowsLenEq0.trans (by have := congrArg List.length hNumIdxA0; rw [List.length_map, List.length_range'] at this; exact this.symm))
          (hRowsLenEq0.symm ▸ hNumIdxA0) hPrintedA0).2.2.trans hPrintedA0)
      have hOutFits : TreeIO.width (r.output 0 A.lo A.hi) ≤ A.M := by
        have hFits0 := hRecFitsT completed0T hRows0T
          (canonicalCompleted0_spec A.lo A.hi rowsT A.numberedA A.receipts hNumLenT hNumIdxT A.hPrintedA).2.1
          hRecs0T
        have hRMem : r ∈ origT := hr
        dsimp only [origT, mainRecs0] at hRMem
        rw [hRecEq] at hRMem
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hRMem
        have hr0In : r0 ∈ canonicalCompleted0 rowsT0 numberedA0 :=
          (Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist _ _ _).subset hr0
        have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Row N')) (ns : List (Record N')),
            MainReceiptProjectionCm.fits A.lo A.hi A.M (canonicalCompleted0 rs ns) →
            ∀ x ∈ canonicalCompleted0 (hN ▸ rs : List (Row (u * v))) (hN ▸ ns : List (Record (u * v))),
              TreeIO.width (x.output 0 A.lo A.hi) ≤ A.M := by
          intro N' hN rs ns hF x hx
          subst hN
          exact (hF x hx).2.1
        exact hGo st1.hqN rowsT A.numberedA hFits0 r0 (hRowsTTransport.symm ▸ hr0In)
      exact ⟨hOutFits, emitted_length_le_bound A.M ⟨u * v, pos, 0, A.lo, A.hi, r⟩⟩
    have hSignedTLe : ∀ sp, (ledgerT.signedTape sp).length ≤ ledgerT.original.length * (A.M + 1) := by
      intro sp
      change (if sp = CappedPrivateDescendantBatchCm.descendantPort then
        (batch (ReachedRow.output 0 A.lo A.hi) origT).reverse else []).length ≤ _
      split_ifs
      · rw [List.length_reverse]
        exact batch_length (ReachedRow.output 0 A.lo A.hi) origT (fun r hr => (hOrigTOutW r hr).1)
      · simp
    have hErMaxT' : ∀ i, (ledgerT.resident.erasure i).length ≤ erasureMaxCap := hErMaxT
    have hInMaxT := inputMaxCap_of_ledger ledgerT erasureMaxCap A.M narFrmCap A.rowCount
      hErMaxT' rfl rfl hSignedTLe (Nat.le_add_right _ _) le_rfl (fun pub hpub => by
        have hMap : NarrowOddCertificateSurveyCm.rows A.narSum.pastItems ++
            NarrowOddCertificateSurveyCm.rows A.narSum.frontItems =
            (A.narSum.pastItems ++ A.narSum.frontItems).map NarrowOddCertificateSurveyCm.Item.row := by
          unfold NarrowOddCertificateSurveyCm.rows; exact (List.map_append ..).symm
        change pub ∈ NarrowOddCertificateSurveyCm.rows A.narSum.pastItems ++
            NarrowOddCertificateSurveyCm.rows A.narSum.frontItems at hpub
        rw [hMap] at hpub
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hpub
        exact (public_frame_width_le_of_item it).trans (Nat.add_le_add_right (hNarItemBoundsT it hit).2 12))
    let inputMaxCap := inputMaxCapOf ledgerT erasureMaxCap A.M narFrmCap A.rowCount
    -- Extract `maxFlagCap`, `mixedStepsCap` matching `hPostPeelFlags_of_concrete`
    let atomW := 4 * max A.M (max (wideWordCap (u * v)) narArchCap) +
      8 * (WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length).size +
      8 * (setupOut.groupedPool.aTailGrp.length + 3).size + 100
    let maxExpFinal := (max (u * v).size (max (wideWordCap (u * v)) narArchCap) + (u * v).size + 4) ^
      (1 + column.descending.length) * ((u * v).size + A.M + 4)
    let probeCntCap := (u * v).size ^ 8
    let probePrimeSzCap := (20 * (u * v).size ^ 6) ^ 8 + 1
    let maxFlagCap := atomW + probeCntCap + 20
    let mixedStepsCap := BitYProbeCount.access (setupOut.groupedPool.aTailGrp.length + 3) +
      15 * (setupOut.groupedPool.aTailGrp.length + 3).size +
      ((setupOut.groupedPool.aTailGrp.length + 3).size + (16 * atomW + 60) + probeCntCap +
        probeCntCap * probePrimeSzCap + 3) ^ MainTerminalCharacterCm.selectedOutExp +
      ((16 * atomW + 60) + (setupOut.groupedPool.aTailGrp.length + 3).size + probeCntCap + 3) ^
        Wave3GConcreteGoldenMasterCloseWorkCm.mainFrameFastExp +
      525 * maxExpFinal.size + 220
    -- Build Stage-4 mirrored port invariants on `postScan2MirroredStore dT A.rowCount accCount`
    have hBlanksT := hMirStoreSt1Eq ▸ postScan2MirroredStore_all_stage4_blanks (source privateRates kClock pos)
      outMain0T (batch (ReachedRow.receipt A.lo A.hi) completed0T).reverse outPreludeT st1.qSplit
      A.lo A.hi A.minRows rowsT.length st1.firstJob st1.restJobs A.numberedA completed0T
      dTSt1 wideDoneT A.lo A.hi rsInstSt1 A.rowCount accCount hDTSt1mInst
    have hNonBlanksT := postScan2MirroredStore_nonblank_ports dT mPrepT wideDoneT A.lo A.hi rsInst0
      A.rowCount accCount hDTmInst
    have hBand0EqT := hDTSt1First ▸ hDTSt1Later ▸ hMirStoreSt1Eq ▸
      postScan2MirroredStore_band0_source0_eq (source privateRates kClock pos)
        outMain0T (batch (ReachedRow.receipt A.lo A.hi) completed0T).reverse outPreludeT st1.qSplit
        A.lo A.hi A.minRows rowsT.length st1.firstJob st1.restJobs A.numberedA completed0T
        dTSt1 wideDoneT A.lo A.hi rsInstSt1 A.rowCount accCount (st1.hqN.symm ▸ mainRecs0) hDTSt1mInst
        (hPrepPost0T.driver_receipts_eq.2.1.trans hMainRecsEqN)
        (hPrepPost0T.picked_eq.2.1.trans hMainRecsEqN)
        (hDTSt1EndBad.trans hDTeBad)
    have hMixErT := mMix_erasure_and_keptBand dT mPrepT wideDoneT A.lo A.hi rsInst0 hDTmInst
      A.rowCount accCount (wideLower column (u * v)) A.lo A.hi wRad M_er mainRecs0
      (WideReachedQueueArchiveCm.certificates wideItems0)
      ((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate)
      A.narSum.report hPrepPost0T.hMaskWalkCtxAt hMainPortsT.2.2.2.2.2.2.2.2.2.2.2
      hExtraPortsT.2.2.2.1 hExtraPortsT.2.2.2.2
      (hS34PortsT.2.2.2.2.2.2.1.trans hCertPortT)
      (hS34PortsT.2.2.2.2.2.2.2.trans (by rw [hDTfBad, A.hNoMiss]))
      (by rw [hDTfirst, hDTlater, List.map_append])
      (by
        have h1 := congrFun hBand0EqT.1 (.inl (.inl CappedPrivateFirstBandCm.ledger))
        have h2 : canonicalBand0 A.lo A.hi (st1.hqN.symm ▸ mainRecs0) dT.firstMulti dT.laterMulti
            (.inl (.inl CappedPrivateFirstBandCm.ledger)) =
            (batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainRecs0).reverse := by
          unfold canonicalBand0 HistoryDemandLiveInputCm.mainLedger
          rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl,
            hBatchMain0 st1.hqN mainRecs0]
        exact h1.trans h2)
      (by
        have h1 := congrFun hBand0EqT.2 CappedPrivateDescendantBatchCm.descendantPort
        have h2 : canonicalSource0 A.lo A.hi (st1.hqN.symm ▸ mainRecs0)
            CappedPrivateDescendantBatchCm.descendantPort =
            (batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainRecs0).reverse := by
          unfold canonicalSource0; rw [ite_eq_left rfl, hBatchMain0 st1.hqN mainRecs0]
        exact h1.trans h2)
      A.hErCaps.2.1 A.hErCaps.2.2.1 A.hErCaps.2.2.2.1 A.hErCaps.2.2.2.2.1
      A.hErCaps.2.2.2.2.2.1 A.hErCaps.2.2.2.2.2.2.1 A.hErCaps.2.2.2.2.2.2.2.1
      A.hErCaps.2.2.2.2.2.2.2.2.1 A.hErCaps.2.2.2.2.2.2.2.2.2
    -- Prove `res` inside `hMixErT` has identical `.erasure` and `.eraseCost` to `res` (because `band0 = canonicalBand0` and `source0 = canonicalSource0`)!
    have hBand0EqMain :
        (fun i => NarrowErasureRunCm.bandOf (nStoreOfMix (postScan2MirroredStore dT A.rowCount accCount))
          (oldBandOfMix (postScan2MirroredStore dT A.rowCount accCount)) (.inl i)) =
        canonicalBand0 A.lo A.hi mainRecs0 A.narSum.firstMulti A.narSum.laterMulti := by
      rw [hBand0EqT.1, hDTfirst, hDTlater]
      funext i; unfold canonicalBand0
      split_ifs <;> try rfl
      · rw [hBatchMain0 st1.hqN mainRecs0]
    have hSrc0EqMain :
        (fun i => requestsStoreOfMix (postScan2MirroredStore dT A.rowCount accCount) (.inl i)) =
        canonicalSource0 A.lo A.hi mainRecs0 := by
      rw [hBand0EqT.2]
      funext i; unfold canonicalSource0
      split_ifs <;> try rfl
      · rw [hBatchMain0 st1.hqN mainRecs0]
    have hEqErT := erasure_exec_transport (valid := fun _ _ => True) hBand0EqMain hSrc0EqMain
      (main := mainRecs0)
      (wide := (WideReachedQueueArchiveCm.certificates wideItems0).map mkTag)
      (narrow := ((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate).map mkTag)
      (firstReport := A.narSum.report) (lower := wideLower column (u * v))
      (firstLo := A.lo) (firstHi := A.hi) (w := wRad) (M := M_er)
      (r1 := by
        have h1 := congrFun hBand0EqT.1 (.inl (.inl CappedPrivateFirstBandCm.ledger))
        have h2 : canonicalBand0 A.lo A.hi (st1.hqN.symm ▸ mainRecs0) dT.firstMulti dT.laterMulti
            (.inl (.inl CappedPrivateFirstBandCm.ledger)) =
            (batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainRecs0).reverse := by
          unfold canonicalBand0 HistoryDemandLiveInputCm.mainLedger
          rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl,
            hBatchMain0 st1.hqN mainRecs0]
        exact h1.trans h2)
      (r2 := by
        have h1 := congrFun hBand0EqT.2 CappedPrivateDescendantBatchCm.descendantPort
        have h2 : canonicalSource0 A.lo A.hi (st1.hqN.symm ▸ mainRecs0)
            CappedPrivateDescendantBatchCm.descendantPort =
            (batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainRecs0).reverse := by
          unfold canonicalSource0; rw [ite_eq_left rfl, hBatchMain0 st1.hqN mainRecs0]
        exact h1.trans h2)
      (ctx := A.hErCaps.2.1) (count := A.hErCaps.2.2.1) (fitRaw := A.hErCaps.2.2.2.1)
      (time := A.hErCaps.2.2.2.2.1) (rowW := A.hErCaps.2.2.2.2.2.1) (numW := A.hErCaps.2.2.2.2.2.2.1)
      (keyFit := A.hErCaps.2.2.2.2.2.2.2.1) (tktFit := A.hErCaps.2.2.2.2.2.2.2.2.1)
      (certFit := fun c hc => A.hErCaps.2.2.2.2.2.2.2.2.2 c (by
        rw [WideErasureUseCm.records_qualified, mkTag_records_eq, mkTag_records_eq] at hc; exact hc))
      (r1' := rfl) (r2' := rfl)
      (ctx' := A.hErCaps.2.1) (count' := A.hErCaps.2.2.1) (fitRaw' := A.hErCaps.2.2.2.1)
      (time' := A.hErCaps.2.2.2.2.1) (rowW' := A.hErCaps.2.2.2.2.2.1) (numW' := A.hErCaps.2.2.2.2.2.2.1)
      (keyFit' := A.hErCaps.2.2.2.2.2.2.2.1) (tktFit' := A.hErCaps.2.2.2.2.2.2.2.2.1)
      (certFit' := fun c hc => A.hErCaps.2.2.2.2.2.2.2.2.2 c (by
        rw [WideErasureUseCm.records_qualified, mkTag_records_eq, mkTag_records_eq] at hc; exact hc))
    have hKeptBandT : ∀ (mMix : Store Tape Cell),
        (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
          mMix p = postScan2MirroredStore dT A.rowCount accCount p) →
        ∀ i, res.erasure (erasureBand i) =
          NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i) := by
      intro mMix hOther i
      dsimp only [res, anchorErasureRes]
      rw [← hEqErT.1]
      exact hMixErT.1 mMix hOther i
    have hErasedT : ∀ (mMix : Store Tape Cell),
        (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
          mMix p = postScan2MirroredStore dT A.rowCount accCount p) →
        (mMix CofinalWinningRecoveryBootCm.queryWidth = tape (num wRad) ∧
         mMix CofinalWinningRecoveryBootCm.queryZeros = List.replicate wRad (.bit false) ∧
         mMix CofinalWinningRecoveryBootCm.tableWidth = tape (num wRad) ∧
         mMix CofinalWinningRecoveryBootCm.regroupZeros = List.replicate wRad (.bit false) ∧
         mMix CofinalWinningRecoveryBootCm.queryContext = [.bit true]) →
        WideErasureUseCm.block.Exec
          (WideQualifiedMaskCm.bank (maskStoreOfMix mMix) (requestsStoreOfMix mMix)
            (WideCompletionGateCm.bank
              (wideStoreOfMix mMix WideReachedMainErasureCm.certPort)
              (PrivateCompletionDictionaryCm.frames
                ((dT.firstMulti.map Multi.certificate) ++ (dT.laterMulti.map Multi.certificate))).reverse
              (nStoreOfMix mMix NarrowTwoPassCommitCm.firstMiss) [] []) [])
          res.erasure res.eraseCost := by
      intro mMix hOther hRad
      dsimp only [res, anchorErasureRes]
      rw [← hEqErT.1, ← hEqErT.2]
      exact hMixErT.2 mMix hOther hRad.1 hRad.2.1 hRad.2.2.1 hRad.2.2.2.1 hRad.2.2.2.2
    -- Stage 4 driver bounds & `exactDriverWorkFitInRowSplit`
    let F := concreteFamilyOfOpened setupOut
    let slots0 := concreteRecipeSlots F body A.cols0 A.ready0
    let pCaps := concreteCaps F ref
    let solverLim := concreteSolverLimit ledgerT
    let D := exactDriverWorkBoundsSplit A.cols0 A.K_prop F body ledgerT pCaps scratch slots0
      (u * v).size q solverLim positive (Wave3GSparseFiniteLossCm.streamOfBits A.midS) 0
      (dT.firstMulti.map Multi.certificate) (dT.laterMulti.map Multi.certificate)
      res.eraseCost erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap
    have hLedgerTBodyEq : ledgerT =
        buildStage4ConcreteLedger big' setupOut
          (concreteBodyOfOpened setupOut (MMain (u * v)) (MWide (B column) (u * v)) (MGrp (u * v))
            st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp)
          A.colsRef A.countCall (A.hSeedsEq.1 ▸ A.hSeedsEq.2.1 ▸ A.hSeedsEq.2.2.1 ▸ A.readyRef) A.hCountCallRef
          res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
          A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimT
          A.narSum.report origT res.mask res.hLatch hShapeT res.hActualMask
          (fun _ hr _ hSp => concretePeelLimit_fits allRules
            (DescendantExpandedSparseCm.selected origT res.mask) hr hSp)
          mcT A.wideCert A.narrowCert := by
      have hEqBody : body = concreteBodyOfOpened setupOut (MMain (u * v)) (MWide (B column) (u * v)) (MGrp (u * v))
          st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp := by
        dsimp only [body]; rw [A.hSeedsEq.1, A.hSeedsEq.2.1, A.hSeedsEq.2.2.1]
      have hGo : ∀ (b1 b2 : T) (hB : b1 = b2)
          (r1 : BitYFlag.Ready F b1 A.colsRef) (r2 : BitYFlag.Ready F b2 A.colsRef),
          buildStage4ConcreteLedger big' setupOut b1 A.colsRef A.countCall r1 A.hCountCallRef
            res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
            A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimT
            A.narSum.report origT res.mask res.hLatch hShapeT res.hActualMask
            (fun _ hr _ hSp => concretePeelLimit_fits allRules
              (DescendantExpandedSparseCm.selected origT res.mask) hr hSp)
            mcT A.wideCert A.narrowCert =
          buildStage4ConcreteLedger big' setupOut b2 A.colsRef A.countCall r2 A.hCountCallRef
            res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
            A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimT
            A.narSum.report origT res.mask res.hLatch hShapeT res.hActualMask
            (fun _ hr _ hSp => concretePeelLimit_fits allRules
              (DescendantExpandedSparseCm.selected origT res.mask) hr hSp)
            mcT A.wideCert A.narrowCert := by
        intro b1 b2 hB r1 r2; subst hB; cases Subsingleton.elim r1 r2; rfl
      exact hGo _ _ hEqBody A.readyRef (A.hSeedsEq.1 ▸ A.hSeedsEq.2.1 ▸ A.hSeedsEq.2.2.1 ▸ A.readyRef)
    have hDriverFitT := exactDriverWorkFitInRowSplit A.cols0 A.K_prop big' F body ledgerT pCaps scratch slots0
      (u * v).size q solverLim positive (Wave3GSparseFiniteLossCm.streamOfBits A.midS) 0
      (dT.firstMulti.map Multi.certificate) (dT.laterMulti.map Multi.certificate)
      res.eraseCost erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap
      hErMaxT' hInMaxT
      (by rw [hLedgerTBodyEq]; exact hPostFlagsT.2.2.2.1)
      (by rw [hLedgerTBodyEq]; exact hPostFlagsT.2.2.2.2)
    -- Assemble Stage-4 snapshot & traces bundle on `mMirT` (matching `ConcreteFibreReplayDataFixedSplit.hBillFits`!)
    let bookM := Wave3GCompactProbeMount.encoded setupOut.main.PMain (some setupOut.main.bookMain)
    let bookW := Wave3GCompactProbeMount.encoded setupOut.wide.PWide (some setupOut.wide.bookWide)
    let bookA := Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)
    let seedModelT := PrivateSharedBootCm.model
      (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw (privateQuery privateRates (u * v) pos)))
      PrivatePlanInputCm.caps (classEquiv.symm x.1)
    have hSeedPathT : RunBandPlanCm.follow [false, true, false, false] seedModelT = num (canonPair x.1).a :=
      (stage1_seed_properties (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw (privateQuery privateRates (u * v) pos)))
        PrivatePlanInputCm.caps x.1).2.2
    have hFitM : st1.rowsMain.length ≤ 1 := by rw [A.hRowsMainEq]; simp
    have hFitW : st1.rowsWide.length ≤ 1 := by rw [A.hRowsWideEq]; simp
    have hStockRowsT : postScan2MirroredStore dT A.rowCount accCount CofinalPrepareReceiptsCm.stockReceipt =
        (batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) mainRecs0).reverse := by
      rw [hNonBlanksT.2.2.2.1]
      dsimp only [mPrepT, mRec0T, mS0T, outMain0T, outPreludeT]
      rw [hPrepPost0T.picked_eq.2.1, hMainRecsEqN, hBatchMain0 st1.hqN mainRecs0]
    let bundleT := buildPostScan2SnapshotAndTraces dT mPrepT wideDoneT
      inpT.loInst inpT.hiInst (st1.hqN ▸ inpT.rsInst) hMInstTSt1
      A.rowCount accCount A.rowCount A.lo A.hi (wideLower column (u * v)) A.countCall
      st1.aKey.key bookM bookW bookA mainRecs0
      hStage1PortsT.1 hStage1PortsT.2.1 hStage1PortsT.2.2.1 hMainPortsT.2.2.2.1
      hBlanksT.1 hBlanksT.2.1 (hNonBlanksT.2.2.1.trans hMainPortsT.2.2.2.2.2.2.2.2.2.2.2)
      hStockRowsT hBlanksT.2.2.1 (hNonBlanksT.2.2.2.2.2.1.trans (hRowCntT ▸ hMainPortsT.1))
      (hNonBlanksT.2.2.2.2.2.2.2.2.2.2.1.trans hStampPortT) hBlanksT.2.2.2.1
      seedModelT (canonPair x.1).a (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).1
      hSeedPathT hStage1PortsT.2.2.2.1
      (nMain (u * v)) setupOut.main.QMain setupOut.main.rMain 1
      (WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) (MMain (u * v)))
      st1.outsMain st1.rowsMain st1.hTypedMain hFitM
      ⟨RetimedMainExactSetupCm.sigma (u * v) (B column), hMainPortsT.2.2.2.2.2.2.1⟩
      hStage1PortsT.2.2.2.2.2.1
      (nWide (B column) (u * v)) 0 0 1
      (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v)))
      st1.outsWide st1.rowsWide st1.hTypedWide hFitW
      ⟨AuxiliaryPrintedScales.noise (u * v), hMainPortsT.2.2.2.2.2.2.2.1⟩
      hStage1PortsT.2.2.2.2.2.2.2.1
      (nGrp (u * v)) 0 0 st1.rowsGrp.length
      (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v)))
      st1.outsGrp st1.rowsGrp st1.hTypedGrp le_rfl
      ⟨AuxiliaryPrintedScales.noise (u * v), hMainPortsT.2.2.2.2.2.2.2.2.1⟩
      hStage1PortsT.2.2.2.2.2.2.2.2.2
    -- Build `FibreBillWitness` & discharge `hBillFits` via `A.hBillEventual`!
    let mMirT := postScan2MirroredStore dT A.rowCount accCount
    have hPresSt1T : ∀ k0 : CofinalLiveFieldFamilyCm.Kind, ∀ p0 : FreshSetupEntryCm.Tape,
        mMirT (CofinalLiveFieldFamilyCm.source k0 p0) = mPrepT (CofinalLiveFieldFamilyCm.source k0 p0) := by
      have hRaw := (Wave3GConcreteGoldenStage4ViewBridgeCm.stage3_postNarrow_preserves_stage1_ports
        mPrepT wideDoneT A.lo A.hi rsInst0 (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT))
        A.rowCount accCount dT.firstMulti dT.laterMulti).1
      intro k0 p0; dsimp only [mMirT, postScan2MirroredStore]; rw [hDTmInst]; exact hRaw k0 p0
    have hBodyEqFam : CofinalCRTResidentContextsCm.family
        (ResidentAcceptedFamilyCm.output (u * v) (nMain (u * v)) (projectedPayload st1.outsMain st1.rowsMain)
          (WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) (MMain (u * v))))
        (ResidentAcceptedFamilyCm.output (u * v) (nWide (B column) (u * v)) (projectedPayload st1.outsWide st1.rowsWide)
          (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v))))
        (ResidentAcceptedFamilyCm.output (u * v) (nGrp (u * v)) (projectedPayload st1.outsGrp st1.rowsGrp)
          (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v))))
        bookM bookW bookA = body := by
      dsimp only [body]; rw [A.hSeedsEq.1, A.hSeedsEq.2.1, A.hSeedsEq.2.2.1]; rfl
    let itemsCap := (column.descending.length + 1) *
      bandItemsCap privateRates (stage2MCap column privateRates margin kClock) wideWordCap (u * v)
        column.descending.length
    have hItemsLenAll : A.narSum.pastItems.length + A.narSum.frontItems.length ≤ itemsCap := by
      have h1 : A.narSum.pastItems.length + A.narSum.frontItems.length =
          (A.narSum.pastItems ++ A.narSum.frontItems).length := (List.length_append ..).symm
      rw [h1]
      exact hNarItemsLenT.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hMultisLenAll : (dT.firstMulti ++ dT.laterMulti).length ≤ itemsCap ∧
        ReachedNarrowMultiRuleFramesCm.count (dT.firstMulti ++ dT.laterMulti) ≤ itemsCap := by
      have hCountEq : ReachedNarrowMultiRuleFramesCm.count (dT.firstMulti ++ dT.laterMulti) =
          A.narSum.pastItems.length + A.narSum.frontItems.length := by
        have hF : ∀ (js : List Job) (bs : List BandReadOut),
            List.Forall₂ (BandCertEvidence (N := u * v) (m := setupOut.groupedPool.aTailGrp.length)
              (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
              (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))) js bs →
            ReachedNarrowMultiRuleFramesCm.count (bs.flatMap BandReadOut.multis) =
              (bs.flatMap BandReadOut.items).length := by
          intro js bs hF2
          induction hF2 with
          | nil => rfl
          | @cons j b js' bs' hEv _ ih =>
            simp only [List.flatMap_cons, List.length_append, ReachedNarrowMultiRuleFramesCm.count,
              List.map_append, List.sum_append]
            have h0 : (b.multis.map (fun r => r.archives.length)).sum = b.items.length := by
              have h1 := congrArg List.length hEv.itemsRawEq
              rw [List.length_map, List.length_flatMap] at h1
              exact h1.symm
            change (b.multis.map (fun r => r.archives.length)).sum +
              ReachedNarrowMultiRuleFramesCm.count (bs'.flatMap BandReadOut.multis) = _
            rw [h0, ih]
        rw [hDTfirst, hDTlater, hOutsMultis, hF _ _ hF2EvT, ← hOutsItems, List.length_append]
      have hLenLeCount : (dT.firstMulti ++ dT.laterMulti).length ≤
          ReachedNarrowMultiRuleFramesCm.count (dT.firstMulti ++ dT.laterMulti) := by
        have go : ∀ ms : List Multi, ms.length ≤ ReachedNarrowMultiRuleFramesCm.count ms := by
          intro ms; induction ms with
          | nil => exact le_rfl
          | cons hd tl ih =>
            simp only [List.length_cons, ReachedNarrowMultiRuleFramesCm.count, List.map_cons, List.sum_cons]
            have h1 : 1 ≤ hd.archives.length := by change 1 ≤ (hd.source :: hd.bulk).length; simp
            unfold ReachedNarrowMultiRuleFramesCm.count at ih
            omega
        exact go _
      exact ⟨hLenLeCount.trans (hCountEq.le.trans hItemsLenAll), hCountEq.le.trans hItemsLenAll⟩
    have hRoomRulesLe : roomRules ≤
        (TreeIO.width (CappedPrivateDescendantWalkCm.context (u * v) A.lo A.hi st1.aKey.key A.rowCount) +
          narFrmCap + narArchCap + wideWordCap (u * v) + A.M +
          (FifthOwnRationalPopulation.rationalCutoff (u * v)).size +
          (WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length + itemsCap).size +
          (setupOut.groupedPool.aTailGrp.length + 3).size +
          (st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width (NarrowAcceptedOrdinalCm.raw y))) 0) + 200) ^ 5 := by
      have hS := le_sum10
        (TreeIO.width (CappedPrivateDescendantWalkCm.context (u * v) A.lo A.hi st1.aKey.key A.rowCount))
        narFrmCap narArchCap (wideWordCap (u * v)) A.M
        (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
        (WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length + itemsCap).size
        (setupOut.groupedPool.aTailGrp.length + 3).size
        (st1.rowsGrp.foldr (fun y acc => max acc (TreeIO.width (NarrowAcceptedOrdinalCm.raw y))) 0) 200
      exact hRoomRulesPack.2.2.2 _ hS.1 hS.2.1
        (by
          have hAccLe : accCount + 2 ≤ setupOut.groupedPool.aTailGrp.length + 3 := by
            dsimp only [accCount]; rw [st1.hAccGrp]; exact le_rfl
          exact (Nat.size_le_size hAccLe).trans hS.2.2.1)
        (by
          have h1 : A.rowCount + ReachedNarrowMultiRuleFramesCm.count (A.narSum.firstMulti ++ A.narSum.laterMulti) ≤
              WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length + itemsCap :=
            A.hNarCountOrigin.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          exact (Nat.size_le_size h1).trans hS.2.2.2.1)
        (fun mu hmu => by
          obtain ⟨hAL, _, hAW⟩ := hNarArchCapsSplit mu hmu
          have hParCut : mu.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
            have go : ∀ (js : List Job) (bs : List BandReadOut),
                List.Forall₂ (BandCertEvidence (N := u * v) (m := setupOut.groupedPool.aTailGrp.length)
                  (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
                  (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))) js bs →
                (∀ j ∈ js, j.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)) →
                ∀ m0 ∈ bs.flatMap BandReadOut.multis, m0.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
              intro js bs hF
              induction hF with
              | nil => intro _ _ h; cases h
              | @cons j b js' bs' hEv _ ih =>
                intro hJ m0 hm0; rw [List.flatMap_cons] at hm0
                rcases List.mem_append.mp hm0 with h0 | h1
                · exact (hEv.parentPrime m0 h0).2.2.trans (hJ j List.mem_cons_self)
                · exact ih (fun j' hj' => hJ j' (List.mem_cons_of_mem _ hj')) m0 h1
            exact go (st1.firstJob :: st1.restJobs) outsT hF2EvT
              (fun j hj => (A.hSideJobs j hj).2.2.2.2.2.1) mu (hOutsMultis ▸ hmu)
          have hFieldLe : ∀ a ∈ mu.archives, a.field ≤ setupOut.groupedPool.aTailGrp.length + 2 := by
            intro a ha
            have go : ∀ (js : List Job) (bs : List BandReadOut),
                List.Forall₂ (BandCertEvidence (N := u * v) (m := setupOut.groupedPool.aTailGrp.length)
                  (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
                  (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))) js bs →
                ∀ m0 ∈ bs.flatMap BandReadOut.multis, ∀ a0 ∈ m0.archives,
                  a0.field ≤ setupOut.groupedPool.aTailGrp.length + 2 := by
              intro js bs hF
              induction hF with
              | nil => intro _ h; cases h
              | @cons j b js' bs' hEv _ ih =>
                intro m0 hm0 a0 ha0; rw [List.flatMap_cons] at hm0
                rcases List.mem_append.mp hm0 with h0 | h1
                · obtain ⟨_, hSF, _, _, hBlk⟩ := hEv.reports m0 h0
                  rcases List.mem_cons.mp ha0 with rfl | hB
                  · exact hSF
                  · exact (hBlk a0 hB).2.1
                · exact ih m0 h1 a0 ha0
            exact go (st1.firstJob :: st1.restJobs) outsT hF2EvT mu (hOutsMultis ▸ hmu) a ha
          exact ⟨(Nat.size_le_size hParCut).trans hS.2.2.2.2.1, hAL.trans hS.2.2.2.2.2, fun a ha =>
            ⟨(hAW a ha).trans hS.2.2.2.2.2,
             (Nat.size_le_size ((hFieldLe a ha).trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _))).trans hS.2.2.1⟩⟩)
    have hEraseCostLe : res.eraseCost ≤ wideErasureCostCap mainRecs0.length A.M
        (WideReachedQueueArchiveCm.certificates wideItems0).length
        ((dT.firstMulti ++ dT.laterMulti).map Multi.certificate).length
        (max wideCertW narCertW) A.narSum.report.length M_er wRad
        (PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs0) 0).length := by
      have h1 := wideErasureCost_le mainRecs0
        ((WideReachedQueueArchiveCm.certificates wideItems0).map mkTag)
        (((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate).map mkTag)
        A.narSum.report (wideLower column (u * v)) A.lo A.hi wRad M_er A.M (max wideCertW narCertW)
        hMainRecsFrameW
        (fun r hr => (A.hErCaps.2.2.2.1 r hr).2.1)
        (fun c hc => by
          rcases List.mem_append.mp hc with hW | hN
          · exact (hWideCertRecW c hW).trans (le_max_left _ _)
          · exact (hNarCertRecW c hN).trans (le_max_right _ _))
      have hL1 : (List.map mkTag (WideReachedQueueArchiveCm.certificates wideItems0)).length =
          (WideReachedQueueArchiveCm.certificates wideItems0).length := List.length_map ..
      have hL2 : (List.map mkTag ((A.narSum.firstMulti ++ A.narSum.laterMulti).map Multi.certificate)).length =
          ((dT.firstMulti ++ dT.laterMulti).map Multi.certificate).length := by
        rw [List.length_map, ← hDTfirst, ← hDTlater]
      rw [hL1, hL2] at h1
      exact h1
    have hNarScan2Eq : narrowScan2Store inpT = mNarT := by
      unfold narrowScan2Store; dsimp only [inpT, mNarT]; rw [hDTmInst, hNarrowOutEq]
    let wBill : FibreBillWitness rh grh room column privateRates z margin kClock
        wFirst wGrouped wPrelude wFeed wideWordCap (u * v) := {
      u := u
      v := v
      hu := inferInstance
      hv := inferInstance
      odd := odd
      pos := pos
      big := big'
      s := s
      hSc := hSc
      x := x
      hA := hA
      hT := hT
      afterA := afterA
      drawsT := fun i => (t i).val
      coinsT := List.ofFn x.2.2
      afterHT := afterA
      hReadT := hReadT
      setupOut := setupOut
      hMatch := hMatch
      st1 := st1
      hQSplitEq := A.hQSplitEq
      hPStockEq := A.hPStockEq
      hKeyW := A.hKeyW
      hSeedsEq := A.hSeedsEq
      hRowsMainEq := A.hRowsMainEq
      hRowsWideEq := A.hRowsWideEq
      hRowsGrpEq := A.hRowsGrpEq
      hOutsEq := A.hOutsEq
      hGrpCountLe := A.hGrpCountLe
      hGrpAddr := A.hGrpAddr
      hGrpCoeff := A.hGrpCoeff
      hMainCoeff := A.hMainCoeff
      hWideCoeff := A.hWideCoeff
      hProposalTape := A.hProposalTape
      W := W
      top := top
      archW := A.archW
      lo := A.lo
      hi := A.hi
      M := A.M
      minRows := A.minRows
      rowCount := A.rowCount
      rowsT := rowsT
      numberedA := A.numberedA
      receipts := A.receipts
      overheadT := Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
        MainSettledSettingCm.coordinates st1.qSplit.N W (width st1.aKey.key)
        A.archW A.lo A.hi rowsT.length st1.aKey.s.Q st1.aKey.s.r 20
      hWEq := A.hWEq
      hTopEq := A.hTopEq
      hArchWEq := A.hArchWEq
      hLoEq := A.hLoEq
      hHiEq := A.hHiEq
      hMEq := hMEqT
      hMinEq := A.hMinEq
      hRowCntEq := hRowCntT
      hRowsLenLe := A.hCapEq ▸ (hRowsLenEq.le.trans A.hRowsLenLe)
      hNumLen := hNumLenT.symm
      hRcpLen := by rw [A.hPrintedA, List.length_map, hNumLenT]
      hRowBounds := hFitAndArchT
      hFrameW := A.hFrameW
      hOutSegW := fun r hr => by
        have hF := hRecFitsT completed0T hRows0T
          (canonicalCompleted0_spec A.lo A.hi rowsT A.numberedA A.receipts hNumLenT hNumIdxT A.hPrintedA).2.1
          hRecs0T r hr
        refine ⟨?_, hF.2.2.2.trans (Nat.le_succ A.M)⟩
        change (TreeIO.tape (r.output 0 A.lo A.hi) ++ [Cell.last]).length ≤ A.M + 1
        rw [List.length_append, List.length_singleton, TreeIO.tape_len]
        exact Nat.add_le_add_right hF.2.1 1
      hOvEq := rfl
      hMainQRLe := A.hMainQRLe
      hLoHiCut := A.hLoHiCut
      mPrepT := mPrepT
      inpT := inpT
      dT := dT
      wideItems := wideItems0
      hWideInp := ⟨rfl, A.hXWideProps.1, A.hXWideProps.2.1, A.hXWideProps.2.2.1,
        A.hXWideProps.2.2.2.1, A.hXWideProps.2.2.2.2.1, A.hXWideProps.2.2.2.2.2.1,
        A.hXWideProps.2.2.2.2.2.2.1, A.hXWideProps.2.2.2.2.2.2.2.1, A.hXWideProps.2.2.2.2.2.2.2.2.1,
        rfl, rfl, rfl,
        rfl, rfl, rfl,
        by
          have hLen : mainWide.length = mainRecs0.length := by
            dsimp only [mainWide]
            have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Record (u * v))),
                (hN ▸ rs : List (Record N')).length = rs.length := by
              intro N' hN rs; subst hN; rfl
            exact hGo (A.hxN.trans st1.hqN) mainRecs0
          rw [hLen]; exact (List.length_map ..).le.trans (List.length_take_le _ _),
        by
          intro r hr
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Record (u * v))),
              (∀ y ∈ rs, TreeIO.width (HistoryDemandSurveyCm.mainFrame A.lo A.hi y) ≤ A.M) →
              ∀ y ∈ (hN ▸ rs : List (Record N')), TreeIO.width (HistoryDemandSurveyCm.mainFrame A.lo A.hi y) ≤ A.M := by
            intro N' hN rs h; subst hN; exact h
          exact hGo (A.hxN.trans st1.hqN) mainRecs0 hMainRecsFrameW r hr,
        by
          dsimp only [inpT, xsSt1]
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item (u * v))),
              (hN ▸ (hN.symm ▸ xs : List (WideReachedQueueArchiveCm.Item N')) : List (WideReachedQueueArchiveCm.Item (u * v))) = xs := by
            intro N' hN xs; subst hN; rfl
          exact hGo st1.hqN wideItems0,
        by
          dsimp only [inpT, xsSt1]
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (WideReachedQueueArchiveCm.Item (u * v))),
              (hN ▸ (hN.symm ▸ xs : List (WideReachedQueueArchiveCm.Item N')) : List (WideReachedQueueArchiveCm.Item (u * v))) = xs := by
            intro N' hN xs; subst hN; rfl
          exact hGo st1.hqN wideItems0,
        rfl, rfl,
        by
          have hPres : mWideT CofinalPostNarrowRulesCm.historyReceipt =
              mPrepT CofinalPostNarrowRulesCm.historyReceipt := by
            refine (mWideOfPrep_other mPrepT wideDoneT _ (fun i => ?_)).symm
            unfold finishPort publicOrPrivate
            split_ifs <;> nofun
          dsimp only [inpT]
          rw [hPres]
          change mPrepT CofinalOversampleMainTrimCm.driverHistoryAt = _
          dsimp only [mPrepT, mRec0T, mS0T, outMain0T, outPreludeT, completed0T]
          rw [hPrepPost0T.driver_receipts_eq.2.1, hMainRecsEqN, hBatchMain0 st1.hqN mainRecs0]
          dsimp only [mainWide]
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Record (u * v))),
              batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) (hN ▸ rs : List (Record N')) =
                batch (HistoryDemandSurveyCm.mainFrame A.lo A.hi) rs := by
            intro N' hN rs; subst hN; rfl
          rw [hGo (A.hxN.trans st1.hqN) mainRecs0],
        rfl, rfl, rfl, hRsInstEq0⟩
      mainRecs := mainRecs0
      hMainRecsEq := ⟨by
          dsimp only [inpT, mainWide]
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Record (u * v))),
              HEq (hN ▸ rs : List (Record N')) rs := by
            intro N' hN rs; subst hN; exact HEq.rfl
          exact hGo (A.hxN.trans st1.hqN) mainRecs0,
        by
          dsimp only [inpT, mainWide]
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Record (u * v))),
              rs.length = (hN ▸ rs : List (Record N')).length := by
            intro N' hN rs; subst hN; rfl
          exact hGo (A.hxN.trans st1.hqN) mainRecs0,
        hMainRecsFrameW⟩
      hWideItemsProps := ⟨by
          have hLen : mainWide.length = mainRecs0.length := by
            dsimp only [mainWide]
            have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Record (u * v))),
                (hN ▸ rs : List (Record N')).length = rs.length := by
              intro N' hN rs; subst hN; rfl
            exact hGo (A.hxN.trans st1.hqN) mainRecs0
          rw [hLen]; exact A.hWideWordCap.2.1,
        fun it hit => let h := A.hWideWordCap.2.2 it hit; ⟨h.1, h.2.1, h.2.2.1, fun w hw => (h.2.2.2 w hw).2.1⟩⟩
      pastItems := A.narSum.pastItems
      frontItems := A.narSum.frontItems
      report := A.narSum.report
      narArchCap := narArchCap
      narFrmCap := narFrmCap
      hNarCapsEq := by exact ⟨rfl, rfl⟩
      hNarWorkLe := hNarWorkLeT
      hNarCounts := ⟨hItemsLenAll, hMultisLenAll.1, hMultisLenAll.2,
        A.hNarReportLen.le.trans (by rw [← hDTfirst, ← hDTlater]; exact hMultisLenAll.1),
        hDTpast, hDTfront, hNarItemBoundsT,
        fun mu hmu => by
          rw [hDTfirst, hDTlater] at hmu
          obtain ⟨hAL, hSW, hAW⟩ := hNarArchCapsSplit mu hmu
          have hParCut : mu.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
            have go : ∀ (js : List Job) (bs : List BandReadOut),
                List.Forall₂ (BandCertEvidence (N := u * v) (m := setupOut.groupedPool.aTailGrp.length)
                  (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
                  (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp))) js bs →
                (∀ j ∈ js, j.upper ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)) →
                ∀ m0 ∈ bs.flatMap BandReadOut.multis, m0.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) := by
              intro js bs hF
              induction hF with
              | nil => intro _ _ h; cases h
              | @cons j b js' bs' hEv _ ih =>
                intro hJ m0 hm0; rw [List.flatMap_cons] at hm0
                rcases List.mem_append.mp hm0 with h0 | h1
                · exact (hEv.parentPrime m0 h0).2.2.trans (hJ j List.mem_cons_self)
                · exact ih (fun j' hj' => hJ j' (List.mem_cons_of_mem _ hj')) m0 h1
            exact go (st1.firstJob :: st1.restJobs) outsT hF2EvT
              (fun j hj => (A.hSideJobs j hj).2.2.2.2.2.1) mu (hOutsMultis ▸ hmu)
          exact ⟨hParCut, hAL, hSW, hAW⟩⟩
      src := afterNarrowRecipes (narrowScan2Store inpT) A.rowCount dT.firstMulti dT.laterMulti accCount
      mMir := mMirT
      snap := bundleT.snap
      ma := bundleT.ma
      wi := bundleT.wi
      na := bundleT.na
      σM := RetimedMainExactSetupCm.sigma (u * v) (B column)
      σW := AuxiliaryPrintedScales.noise (u * v)
      σN := AuxiliaryPrintedScales.noise (u * v)
      roomRules := roomRules
      ref := ref
      ledgerT := ledgerT
      hCommon := hCommonT
      qQuota := q
      qPos := positive
      cols0 := A.cols0
      K_prop := A.K_prop
      ready0 := A.ready0
      midS := A.midS
      scratch := scratch
      eraseCost := res.eraseCost
      erasureMaxCap := erasureMaxCap
      inputMaxCap := inputMaxCap
      mixedStepsCap := mixedStepsCap
      maxFlagCap := maxFlagCap
      hSrcWide := by rw [hNarScan2Eq]; exact hS34PortsT.2.2.2.2.1.trans hRulesPortT
      hMirWideCert := hS34PortsT.2.2.2.2.2.1.trans hCertPortT
      hRoomRules := ⟨hRoomRulesPack.1, hRoomRulesLe⟩
      hSnapFields := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl,
        (hPresSt1T .main CompactSourcePlanCm.headerPort).trans hMainPortsT.2.2.2.2.2.2.1,
        (hPresSt1T .main CompactSourcePlanCm.archivePort).trans hStage1PortsT.2.2.2.2.2.1,
        (hPresSt1T .wide CompactSourcePlanCm.headerPort).trans hMainPortsT.2.2.2.2.2.2.2.1,
        (hPresSt1T .wide CompactSourcePlanCm.archivePort).trans hStage1PortsT.2.2.2.2.2.2.2.1,
        (hPresSt1T .narrow CompactSourcePlanCm.headerPort).trans hMainPortsT.2.2.2.2.2.2.2.2.1,
        (hPresSt1T .narrow CompactSourcePlanCm.archivePort).trans hStage1PortsT.2.2.2.2.2.2.2.2.2,
        hBodyEqFam, A.hCountCall0⟩
      hLedgerSpecs := ⟨hq, A.hCols0Eq, A.hKPropEq, A.hScratchLen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by rw [hDTfirst, hDTlater]; rfl, rfl, rfl, by rw [hDTpast, hDTfront]; rfl,
        mixed_tree_width_le_any_cost ledgerT.resident.probes.mixed body rfl,
        A.hCountCall0,
        (reconstructOriginal_len_le rowsT0 mainRecs0).trans ((List.length_map ..).le.trans (List.length_take_le _ _)),
        hOrigTOutW,
        fun r hr => ⟨(hOrigTOutW r.source (Wave3GConcreteGoldenStage4ExecPackCm.selected_mem
          (by rw [← ledgerT.selected]; exact List.mem_map_of_mem hr))).1,
          identity_and_raw_width_le A.lo A.hi A.M r.source (hOrigTOutW r.source
            (Wave3GConcreteGoldenStage4ExecPackCm.selected_mem
              (by rw [← ledgerT.selected]; exact List.mem_map_of_mem hr))).1⟩,
        fun r hr => by
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
          obtain ⟨k0, _, rfl⟩ := List.mem_map.mp hr0
          rfl,
        rfl,
        (by
          rw [hDTfirst, hDTlater]
          dsimp only [M_er] at hEraseCostLe
          rw [hDTfirst, hDTlater] at hEraseCostLe
          exact hEraseCostLe),
        by
          dsimp only [erasureMaxCap, erasureMaxCapOf]
          simp only [List.length_map]
          rw [hDTfirst, hDTlater]
          have h1 : wideCertW + 1 ≤
              (wideWordCap (u * v) + 1) * (wideWordCap (u * v) + 4) *
                (20 * wideWordCap (u * v) + 4 * (WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length).size +
                  4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 81) +
                16 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + wideWordCap (u * v) +
                4 * (u * v).size + 4 * (WideAuxJobInputCm.origin A.rowCount (u * v) + wideItems0.length).size + 100 := by
            dsimp only [wideCertW]; rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide : 90 + 1 ≤ 100) _
          have h2 : narCertW + 1 ≤
              4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + (narArchCap + 2) * (narArchCap + 2) + 30 := by
            dsimp only [narCertW]; rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide : 20 + 1 ≤ 30) _
          have hM1 := Nat.mul_le_mul_left (WideReachedQueueArchiveCm.certificates wideItems0).length h1
          have hM2 := Nat.mul_le_mul_left (A.narSum.firstMulti ++ A.narSum.laterMulti).length h2
          exact add_mono_mid2 hM1 hM2 (by decide),
        by
          dsimp only [inputMaxCap, inputMaxCapOf]
          have hArcEq : ledgerT.resident.probes.archive = dT.pastEnd ++ dT.frontEnd := by
            rw [hDTpast, hDTfront]; rfl
          rw [hArcEq]
          have hM1 : (dT.pastEnd ++ dT.frontEnd).length * (narFrmCap + 20) ≤
              (dT.pastEnd ++ dT.frontEnd).length *
                (narFrmCap + 8 * (WideAuxJobInputCm.origin A.rowCount (u * v)).size + 40) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_add_right _ _) (by decide : 20 ≤ 40))
          exact add_mono_mid1 hM1 (by decide)⟩
      peelBands := peelBandsT
      hPeelBands := ⟨hPBLenT, hPBFlatT, hPBBandsT, hPBOrigT⟩
      hPostPeelFlags := ⟨hPostFlagsA.1, hPostFlagsA.2.1, by
        have hEqBody : body = concreteBodyOfOpened setupOut (MMain (u * v)) (MWide (B column) (u * v)) (MGrp (u * v))
            st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp := by
          dsimp only [body]; rw [A.hSeedsEq.1, A.hSeedsEq.2.1, A.hSeedsEq.2.2.1]
        have hGo : ∀ (b1 b2 : T) (hB : b1 = b2)
            (r1 : BitYFlag.Ready F b1 A.colsRef) (r2 : BitYFlag.Ready F b2 A.colsRef),
            buildStage4ConcreteLedger big' setupOut b1 A.colsRef A.countCall r1 A.hCountCallRef
              res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
              A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
              A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
              (fun _ hr _ hSp => concretePeelLimit_fits allRules
                (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
              mcA A.wideCert A.narrowCert =
            buildStage4ConcreteLedger big' setupOut b2 A.colsRef A.countCall r2 A.hCountCallRef
              res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
              A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount peelLimA
              A.narSum.report origA res.mask res.hLatch hShapeA res.hActualMask
              (fun _ hr _ hSp => concretePeelLimit_fits allRules
                (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
              mcA A.wideCert A.narrowCert := by
          intro b1 b2 hB r1 r2; subst hB; cases Subsingleton.elim r1 r2; rfl
        have hRefBodyEq : ref = _ :=
          hGo _ _ hEqBody A.readyRef (A.hSeedsEq.1 ▸ A.hSeedsEq.2.1 ▸ A.hSeedsEq.2.2.1 ▸ A.readyRef)
        rw [hRefBodyEq]; exact hPostFlagsA.2.2.1⟩
      huv := rfl }
    have hBillT := A.hBillEventual wBill
    have hSignedTMatch : ∀ sp : InitialMainSignedLedgerCm.Port,
        postScan2MirroredStore dT A.rowCount accCount (signedTapePort sp) = ledgerT.signedTape sp := by
      have hBatchOut : mPrepT CofinalPrepareReceiptsCm.solverSigned =
          (batch (ReachedRow.output 0 A.lo A.hi) (st1.hqN.symm ▸ origT : List (ReachedRow st1.qSplit.N))).reverse := by
        dsimp only [mPrepT, mRec0T, mS0T, outMain0T, outPreludeT]
        rw [hPrepPost0T.picked_eq.1]
        have h1 := batch_output_reconstruct_eq_picked A.lo A.hi A.minRows rowsT A.numberedA A.receipts
          hNumLenT hNumIdxT A.hPrintedA
        have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (rs : List (Row N')) (ns : List (Record N')),
            reconstructOriginal rs ((((ns.zip (MainOutcomeBitsCm.flags ns)).filter Prod.snd).take
              (2 * A.minRows)).map Prod.fst) =
            (hN.symm ▸ reconstructOriginal (hN ▸ rs : List (Row (u * v)))
              ((((((hN ▸ ns : List (Record (u * v))).zip
                (MainOutcomeBitsCm.flags (hN ▸ ns : List (Record (u * v))))).filter Prod.snd).take
                (2 * A.minRows)).map Prod.fst)) : List (ReachedRow N')) := by
          intro N' hN rs ns; subst hN; rfl
        rw [h1, hGo st1.hqN rowsT A.numberedA, hRowsTTransport]
      have hBatchCast : batch (ReachedRow.output 0 A.lo A.hi) (st1.hqN.symm ▸ origT : List (ReachedRow st1.qSplit.N)) =
          batch (ReachedRow.output 0 A.lo A.hi) origT := by
        have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (xs : List (ReachedRow (u * v))),
            batch (ReachedRow.output 0 A.lo A.hi) (hN.symm ▸ xs : List (ReachedRow N')) =
              batch (ReachedRow.output 0 A.lo A.hi) xs := by
          intro N' hN xs; subst hN; rfl
        exact hGo st1.hqN origT
      have hMatchSt1 := stage4_signedTape_match (source privateRates kClock pos) outMain0T
        (batch (ReachedRow.receipt A.lo A.hi) completed0T).reverse outPreludeT st1.qSplit
        A.lo A.hi A.minRows rowsT.length st1.firstJob st1.restJobs A.numberedA completed0T
        dTSt1 wideDoneT A.lo A.hi rsInstSt1 A.rowCount accCount hDTSt1mInst
        (st1.hqN.symm ▸ origT) hBatchOut
      intro sp
      rw [← hMirStoreSt1Eq, hMatchSt1 sp, hBatchCast]
      rfl
    have hWinFits := concreteWindowsLimit_fits big' 0 A.lo A.hi origT
    let pt0 : Wave3GConcreteGoldenStage1Cm.Stage1Point rh grh column privateRates kClock (u * v) :=
      ⟨u, v, inferInstance, inferInstance, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
        hSc, x, hA, afterA, setupOut⟩
    let cfd : ConcreteFibreReplayDataFixedSplit (S := S) (U := U) (W := W) (top := top) (cap := cap)
        rh grh column privateRates margin kClock odd pos big' s x hA afterA setupOut
        (wFirst (u * v) pt0) (wGrouped (u * v) pt0) (wPrelude (u * v) pt0) (wFeed (u * v) pt0)
        st1 A.lo A.hi A.M A.minRows A.rowCount A.countCall A.receipts mRecA
        ref body q positive A.cols0 A.K_prop A.ready0 A.readySplit flags
        A.cMainRef A.cWideRef A.cNarRef A.midS t := {
      hT := hT
      hReadT := hReadT
      rowsT := rowsT
      hCapT := hRowsTTransport.symm ▸ hCapT0
      hFitT := fun r hr => (hFitAndArchT r hr).1
      hRecFitsT := hRecFitsT
      overheadT := Wave3GConcreteGoldenStage2ReadyCm.lapOverheadCap
        MainSettledSettingCm.coordinates st1.qSplit.N W (width st1.aKey.key)
        A.archW A.lo A.hi rowsT.length st1.aKey.s.Q st1.aKey.s.r 20
      wPrepCap := fibreWPrepCap st1 A.lo A.hi A.M A.minRows rowsT A.numberedA hT
      hLocalFitsT := fun completedT => A.hLocalFitsOf rowsT completedT hRowsLenEq hFitAndArchT
      mPrepT := mPrepT
      historyFirstT := historyFirstT
      hPrepStepT := hPrepStepT
      inpT := inpT
      dT := dT
      hEndBadFalse := hDTeBad
      wideDoneT := wideDoneT
      hMWideEq := rfl
      hNarrowEq := by
        unfold narrowScan2Store; simp only [inpT]; rw [hDTmInst, hNarrowOutEq]
      hMInstEq := hMInstTSt1
      hCoinsT := ⟨fun cW leftW wW hSp _ hExec =>
        (wideRun_coins_unique (fun _ => rfl) hExec hWideExecT hSp hSplitW).trans hCWideTEq, hCNarTEq⟩
      ledgerT := ledgerT
      mainField := rfl
      mainRows := hMainRowsT
      maskEq := rfl
      rulesEq := rfl
      probesEq := rfl
      ss := ssT
      src := srcT
      sameFlags := hSrcFlagsT
      hsub := hSubT
      hScalarRoom := hWinFits.1
      hScalarCtx := hWinFits.2.1
      hScalarOrig := hWinFits.2.2
      firstLo := A.lo
      firstHi := A.hi
      commonLo := wideLower column (u * v)
      roomRules := roomRules
      keyM := st1.aKey.key
      bookM := bookM
      bookW := bookW
      bookA := bookA
      recordsT := mainRecs0
      hCursorNar := hNonBlanksT.2.2.2.2.1.trans (hRowCntT ▸ hMainPortsT.1)
      hFitRules := by rw [hDTfirst, hDTlater]; exact hRoomRulesPack.2.2.1
      hRulesFree := by
        have hRetSt1Eq : CofinalOddNarrowRunCm.returned dTSt1.mInst
            (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dTSt1)) =
            CofinalOddNarrowRunCm.returned dT.mInst
            (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) := by
          dsimp only [dTSt1]
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (d : TwoPassOddNarrowData (u * v)),
              CofinalOddNarrowRunCm.returned (hN.symm ▸ d : TwoPassOddNarrowData N').mInst
                (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach (hN.symm ▸ d : TwoPassOddNarrowData N'))) =
              CofinalOddNarrowRunCm.returned d.mInst
                (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) := by
            intro N' hN d; subst hN; rfl
          exact hGo st1.hqN dT
        exact hRetSt1Eq ▸ hBlanksT.2.2.2.2.1
      hGrpArchNar := hNonBlanksT.2.2.2.2.2.2.1.trans hMainPortsT.2.1
      hRecipeFreeNar := by
        have hRetSt1Eq : CofinalOddNarrowRunCm.returned dTSt1.mInst
            (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dTSt1)) =
            CofinalOddNarrowRunCm.returned dT.mInst
            (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) := by
          dsimp only [dTSt1]
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (d : TwoPassOddNarrowData (u * v)),
              CofinalOddNarrowRunCm.returned (hN.symm ▸ d : TwoPassOddNarrowData N').mInst
                (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach (hN.symm ▸ d : TwoPassOddNarrowData N'))) =
              CofinalOddNarrowRunCm.returned d.mInst
                (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) := by
            intro N' hN d; subst hN; rfl
          exact hGo st1.hqN dT
        have h1 := hBlanksT.2.2.2.2.2.1
        unfold afterNarrowRules CofinalWidePortsMountCm.write at h1
        rw [ite_eq_right (by nofun), hRetSt1Eq] at h1
        exact h1
      hWidths := hRoomRulesPack.1
      hFitSlots := hRoomRulesPack.2.1
      wideFree := by
        have hRetSt1Eq : CofinalOddNarrowRunCm.returned dTSt1.mInst
            (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dTSt1)) =
            CofinalOddNarrowRunCm.returned dT.mInst
            (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) := by
          dsimp only [dTSt1]
          have hGo : ∀ {N' : ℕ} (hN : N' = u * v) (d : TwoPassOddNarrowData (u * v)),
              CofinalOddNarrowRunCm.returned (hN.symm ▸ d : TwoPassOddNarrowData N').mInst
                (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach (hN.symm ▸ d : TwoPassOddNarrowData N'))) =
              CofinalOddNarrowRunCm.returned d.mInst
                (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)) := by
            intro N' hN d; subst hN; rfl
          exact hGo st1.hqN dT
        rw [← hRetSt1Eq, ← hDTSt1First, ← hDTSt1Later]
        exact hBlanksT.2.2.2.2.2.2.1
      hMainBookPrep := hStage1PortsT.1
      hWideBookPrep := hStage1PortsT.2.1
      hNarBookPrep := hStage1PortsT.2.2.1
      hOrigPrep := hMainPortsT.2.2.2.1
      seedModelT := seedModelT
      hSeedPath := hSeedPathT
      hSeedPrep := hStage1PortsT.2.2.2.1
      QM := setupOut.main.QMain
      rM := setupOut.main.rMain
      capM := 1
      QW := 0
      rW := 0
      capW := 1
      QN := 0
      rN := 0
      capN := st1.rowsGrp.length
      seedM := WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) (MMain (u * v))
      seedW := WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) (MWide (B column) (u * v))
      seedN := WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v))
      fitM := hFitM
      fitW := hFitW
      fitN := le_rfl
      σM := RetimedMainExactSetupCm.sigma (u * v) (B column)
      σW := AuxiliaryPrintedScales.noise (u * v)
      σN := AuxiliaryPrintedScales.noise (u * v)
      hdrM := hMainPortsT.2.2.2.2.2.2.1
      archM := hStage1PortsT.2.2.2.2.2.1
      hdrW := hMainPortsT.2.2.2.2.2.2.2.1
      archW := hStage1PortsT.2.2.2.2.2.2.2.1
      hdrN := hMainPortsT.2.2.2.2.2.2.2.2.1
      archN := hStage1PortsT.2.2.2.2.2.2.2.2.2
      hRecipeCtxFree := hBlanksT.1
      hRationalFree := hBlanksT.2.1
      hStockHeader := hNonBlanksT.2.2.1.trans hMainPortsT.2.2.2.2.2.2.2.2.2.2.2
      hStockRows := hStockRowsT
      hBootFree := hBlanksT.2.2.1
      hCursorMir := hNonBlanksT.2.2.2.2.2.1.trans (hRowCntT ▸ hMainPortsT.1)
      hStampMir := hNonBlanksT.2.2.2.2.2.2.2.2.2.2.1.trans hStampPortT
      hParityFree := hBlanksT.2.2.2.1
      hFamEq := hBodyEqFam
      hTreeEq := by rw [hDTpast, hDTfront]; rfl
      hCtxNil := rfl
      hAuxNil := rfl
      scratch := scratch
      hMirSigned := hSignedTMatch
      hMirQuota := (hNonBlanksT.2.1.trans hPrepPost0T.picked_eq.2.2).trans
        (congrArg Compact.bin (hMinEqQuota.trans hq.symm))
      hMirWide := hNonBlanksT.2.2.2.2.2.2.2.2.2.1.trans hRulesPortT
      hMirNarrow := by rw [hNonBlanksT.2.2.2.2.2.2.2.1, hDTfirst, hDTlater]; rfl
      hMirRecipe := hNonBlanksT.2.2.2.2.2.2.2.2.1.trans (by
        dsimp only [accCount]; rw [st1.hAccGrp]; rfl)
      hMirCompact := fun i => (hNonBlanksT.2.2.2.2.2.2.2.2.2.2.2.1 i).trans (hMainPortsT.2.2.1 i)
      hMirMaskBandZero := hBlanksT.2.2.2.2.2.2.2.1
      hMirGateBlank := hBlanksT.2.2.2.2.2.2.2.2.1
      hMirErasureScratch := hBlanksT.2.2.2.2.2.2.2.2.2.1
      hMirDriverBlank := hBlanksT.2.2.2.2.2.2.2.2.2.2
      eraseCost := res.eraseCost
      hNarKeepMix := hNonBlanksT.2.2.2.2.2.2.2.2.2.2.2.2
      hOldBandBlanks := hOldBandT.2.2
      hKeptBand := hKeptBandT
      hErased := hErasedT
      hCommon0 := hCommonT
      driverBounds := D
      hDriverFit := hDriverFitT
      hBillFits := by
        dsimp only [wBill] at hBillT
        exact hBillT }
    exact ⟨⟨cfd, fun hSelf => by
      change ledgerT = ref
      have hRowsEqSelf : rowsT0 = rowsA0 := hSelfEqT hSelf
      have hOrigEqSelf : origT = origA := congrArg (reconstructOriginal · mainRecs0) hRowsEqSelf
      exact buildStage4ConcreteLedger_congr_original big' setupOut body A.colsRef A.countCall
        A.readyRef A.hCountCallRef res.erasure wideItems0 (A.narSum.firstMulti ++ A.narSum.laterMulti)
        A.narSum.pastItems A.narSum.frontItems .nil .nil A.lo A.hi A.rowCount A.narSum.report res.mask
        res.hLatch res.hActualMask hOrigEqSelf (by dsimp only [peelLimT, peelLimA]; rw [hOrigEqSelf])
        hShapeT hShapeA _ _ mcT mcA A.wideCert A.wideCert A.narrowCert A.narrowCert⟩⟩
  exact ⟨hShapeA, mcA,
    ⟨buildMemberOfAndAnchorEqFixedSplit rh grh column privateRates margin kClock odd pos s x
      hA afterA setupOut A.hreadA A.hunit A.hnoEarlySlot _ _ _ _ st1
      A.readyRun A.paidRun A.inputFits A.outputFits A.lo A.hi A.M A.minRows A.rowCount A.countCall peelLimA
      A.hCapEq A.hLoEq A.hHiEq A.rowsA A.hCapA A.afterWideProbe A.cMainRef A.tailMain A.cWideRef A.cNarRef A.midS
      A.receipts A.hObsA A.hSplitA A.hAfterAll A.completedA A.numberedA A.hRecsA A.hPrintedA
      A.hFitsFactorA A.hNoFactorA mRecA A.colsRef A.readyRef A.cols0 A.K_prop A.ready0 A.readySplit
      A.hCountCallRef res.erasure wideItems0 A.narSum.firstMulti A.narSum.laterMulti
      A.narSum.pastItems A.narSum.frontItems .nil .nil A.narSum.report origA res.mask
      res.hLatch hShapeA res.hActualMask
      (fun _ hr _ hSp => concretePeelLimit_fits allRules
        (DescendantExpandedSparseCm.selected origA res.mask) hr hSp)
      mcA A.wideCert A.narrowCert flags
      (fun big' q hq => hQuotaLe big' q hq hShapeA mcA)
      (fun big' q positive hq t => (Classical.choice (hCfd big' q positive hq t)).1)
      (fun big' q positive hq => (Classical.choice (hCfd big' q positive hq (selfFibre x.1 x.2.1))).2 rfl)⟩⟩

end Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5dCm
