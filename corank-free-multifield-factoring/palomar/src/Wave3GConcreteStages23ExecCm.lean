/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteMainSignedExecCm
public import Wave3GConcreteEarlyShortcutCm
public import Wave3GConcreteAuxAndSparseWiringCm
public import Wave3GConcreteWideCommutedStageCm
public import Wave3GConcreteNarrowAndSparseClosedCm
public import Wave3GConcreteTrimmedAlignmentCm
public import Wave3GConcreteWideNarrowChainCm
public import Wave3GConcreteG2PostMainCm
public import Wave3GConcretePublicClockFitsCm
public import Wave3GConcreteFibreCompleteBridgeCm
public import Wave3GConcreteFibreEndpointMatchCm
public import MainResidentFloorHybridRateCm
public import CofinalReachedMainSurveyWidthCm
public import CofinalWideBilledRunCm
public import CofinalWideSharpPrefixRateCm
public import CofinalWideFirstMeasuredBranchCm
public import CofinalOddNarrowReachedClockCm
public import ReachedNarrowCRTMainInputAgreementCm
public import ReachedNarrowCRTHistoryPublicCm
public import ReachedNarrowCRTCommonMountCm
public import ReachedNarrowCRTMemberMountCm
public import Batteries.Tactic.OpenPrivate
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import NarrowWideDirectRecoveryCm
public import CofinalPairedMainCapLoadCm
import all CofinalPairedMainCapLoadCm
public import CofinalNarrowWideStageCm
import all CofinalNarrowWideStageCm
import all CofinalOversampledWideFirstCoreCm
import all CofinalWinningDriverCm
import all CofinalOversampleMainTrimCm
import all CofinalOddNarrowRunCm
import all CofinalWideFirstCoreCm
import all CofinalDriverLayoutCm
import all WideEnumeratedReachedPrefixCm
import all NarrowWideFactorMountCm
import all CofinalWinningMixedDriverCm
import all CofinalWinningPostNarrowCm
import all MainReceiptProjectionCm
import all CofinalMainSignedSchedulerCm

public section

/-! Concrete Stage 2 (Main cascade, receipt mount, early-factor scan, oversample
trim, receipt preparation) and Stage 3 (Wide run, first factor scan, demand
installation, two-pass Odd Narrow run, second factor scan, non-short quota bound,
and fibre-invariance agreement entering Stage 4), with explicit work-rate bounds. -/
noncomputable section
namespace Wave3GConcreteStages23ExecCm

open Filter BitTape BitXCode BitYBackend
open BitTape.Packing
open BitTape.Private.Entry (Setting)
open TreeIO (tape width)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off)
open ProbePlanNumbersCm (Query saved)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridNumberedFactorProofCm (CertifiedRecord)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (fixed)
open MainSettledSettingCm (coordinates)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalMainSignedSchedulerCm (preludePort beforeMain)
open CofinalWinningDriverCm (Tape finish finishPort receipt canContinue mainPort)
open CofinalWinningMixedDriverCm (scan found)
open CofinalWinningPostNarrowCm (wideRun)
open CofinalPostNarrowRulesCm (mirrorMain)
open CofinalWideFirstHistoryCm (install)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open CofinalPublicWinningTailCm (Full)
open CofinalPrivateSizeRatesCm (B ζ)
open FixedCofinalParametersCm (Parameters)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open Wave3GCRTEndpointCertificate (Fibre)
open PrivateMixedDriverTailCm (Ledger Exit chosen)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open NarrowWideDirectRecoveryCm (wide)
open private measureFee feedFee from CofinalPairedMainCapLoadCm
open scoped Classical

local instance : DecidableEq Tape := Classical.decEq _

open private recovery from CofinalNarrowWideStageCm in
private def stage3DriverLink := recovery
open NarrowWideDirectRecoveryCm (recovery) in
private def stage3FactorLink := recovery

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 180000

/-! ### Section 1. Stage 2A: `mainRest` execution from `outPrelude` & `Rate (2 * B column)` -/

/-- Exact work expression of `mainRest` when entering the live Main cascade branch. -/
@[expose] def mainRestWork (keyWork ctxFare loadPrice rowSum : ℕ) : ℕ :=
  (keyWork + 1 + (ctxFare + 1 + (loadPrice + 1 + (rowSum + 1)))) + 2

/-- Execute `mainRest` directly from the post-Stage-1 store `outPrelude`, given
that `admitted = true` and a work-bounded `CofinalMainResidentFeedCm.block.Exec`
witness. Also proves `canContinue = true` on the resulting driver store. -/
theorem stage2_mainRest_exec {k S U W top : ℕ} {q : Query} {c : Plan q.N}
    {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (start : Store Compact.Stack Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    {keyWork : ℕ}
    (live : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start) outPrelude)) = true)
    (lo hi : ℕ) (ledger : List Cell)
    (key : CofinalMainResidentFeedCm.block.Exec
      (overlay link (mainStart start) outPrelude)
      (CofinalMainSignedContextCm.start outPrelude a.key lo hi ledger) keyWork)
    (plan : outPrelude savedPlanPort = tape (saved q))
    {rows : List (Row q.N)} {receipts : List T} {bits tail : List Bool}
    (fit : ∀ row ∈ rows, row.original.endpoint.a ≤ q.N)
    (savedRows : outPrelude (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (observed : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rows).read bits =
      some (receipts, tail)) :
    ∃ (completed : List (ReachedRow q.N)) (used : List Bool) (numbered : List (Record q.N)),
      let outMain := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
          ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      receipts = numbered.map (frame lo hi) ∧
      numbered.map Prod.fst = completed.map ReachedRow.index ∧
      (∀ t ∈ numbered, CertifiedRecord t.2) ∧
      (∀ row ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 coordinates a.key lo hi a.s.Q a.s.r 20 W
        (top + fixed W (fuel q.N)) (MainHybridReaderCm.source c a) row) ∧
      bits = used ++ tail ∧
      mainRest.Exec (overlay link (mainStart start) outPrelude) outMain used
        (mainRestWork keyWork (CofinalMainSignedContextCm.fare q a.key lo hi)
          (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum) ∧
      canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true := by
  obtain ⟨completed, used, numbered, rowsEq, order, recorded, printed, numberedOrder,
    certified, measured, suffix, ran⟩ :=
    CofinalPaidMainMountCm.from_rows mounted ready paid inputFits outputFits q.positive
      outPrelude lo hi ledger fit savedRows observed
  have normalized : CofinalMainSignedMountCm.block.Exec
      (CofinalMainSignedMountCm.readyStore outPrelude q.N lo hi 0 a.key ledger)
      (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
        ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
      used (CappedPrivateDescendantBatchCm.loadPrice rows + 1 +
        ((completed.map ReachedRow.work).sum + 1)) := by
    simpa only [Nat.zero_add] using ran
  have onTape := CofinalMainSignedContextCm.native_after_plan outPrelude q a.key lo hi ledger _
    plan normalized
  have hSeq : (CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block).Exec
      (overlay link (mainStart start) outPrelude)
      (CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
          ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))
      used
      (keyWork + 1 + (CofinalMainSignedContextCm.fare q a.key lo hi + 1 +
        (CappedPrivateDescendantBatchCm.loadPrice rows + 1 +
          ((completed.map ReachedRow.work).sum + 1)))) := by
    simpa only [List.nil_append] using key.draw.seq onTape
  have hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) _ used
      (mainRestWork keyWork (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum) :=
    Wave3GStage1OpeningBridgeCm.main_choose_yes live hSeq
  let outMain := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPrelude q.N lo hi rows.length a.key
      ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  have hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) =
      true := by
    unfold canContinue CofinalMainSignedSchedulerCm.admitted
    have hpeek1 : (fun p => peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
        (mainPort p)) = peek outMain := by
      funext p
      exact congrArg List.head?
        (overlay_at CofinalWinningDriverCm.main (searchStart start) outMain (i := p) rfl)
    rw [hpeek1]
    have hpeek2 : (fun p => peek outMain (preludePort p)) = peek outPrelude := by
      funext p
      rfl
    rw [hpeek2]
    have hlive : (fun p => peek (overlay link (mainStart start) outPrelude) (preludePort p)) =
        peek outPrelude := by
      funext p
      exact congrArg List.head? (overlay_at link (mainStart start) outPrelude (i := p) rfl)
    unfold CofinalMainSignedSchedulerCm.admitted at live
    rwa [hlive] at live
  exact ⟨completed, used, numbered, rowsEq, order, recorded, printed, numberedOrder,
    certified, measured, suffix, hMain, hCont⟩

/-- Execute `mainRest` directly from the post-Stage-1 store `outPrelude` when
`CofinalMainResidentFeedCm.block` clears `Compact.Stack.d` (`clearSourceD outPrelude`),
producing `outMain` over `clearSourceD outPrelude` (so `.d = []`) and `canContinue = true`. -/
theorem stage2_mainRest_exec_clearD {k S U W top : ℕ} {q : Query} {c : Plan q.N}
    {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (start : Store Compact.Stack Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    {keyWork : ℕ}
    (live : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart start) outPrelude)) = true)
    (lo hi : ℕ) (ledger : List Cell)
    (key : CofinalMainResidentFeedCm.block.Exec
      (overlay link (mainStart start) outPrelude)
      (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD outPrelude)
        a.key lo hi ledger) keyWork)
    (plan : outPrelude savedPlanPort = tape (saved q))
    {rows : List (Row q.N)} {receipts : List T} {bits tail : List Bool}
    (fit : ∀ row ∈ rows, row.original.endpoint.a ≤ q.N)
    (savedRows : outPrelude (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (observed : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rows).read bits =
      some (receipts, tail)) :
    ∃ (completed : List (ReachedRow q.N)) (used : List Bool) (numbered : List (Record q.N)),
      let outPrelude' := CofinalMainResidentFeedCm.clearSourceD outPrelude
      let outMain := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key
          ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      receipts = numbered.map (frame lo hi) ∧
      numbered.map Prod.fst = completed.map ReachedRow.index ∧
      (∀ t ∈ numbered, CertifiedRecord t.2) ∧
      (∀ row ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 coordinates a.key lo hi a.s.Q a.s.r 20 W
        (top + fixed W (fuel q.N)) (MainHybridReaderCm.source c a) row) ∧
      bits = used ++ tail ∧
      mainRest.Exec (overlay link (mainStart start) outPrelude) outMain used
        (mainRestWork keyWork (CofinalMainSignedContextCm.fare q a.key lo hi)
          (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum) ∧
      canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true := by
  let outPrelude' := CofinalMainResidentFeedCm.clearSourceD outPrelude
  have plan' : outPrelude' savedPlanPort = tape (saved q) :=
    (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans plan
  have savedRows' : outPrelude' (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse :=
    (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun)).trans savedRows
  obtain ⟨completed, used, numbered, rowsEq, order, recorded, printed, numberedOrder,
    certified, measured, suffix, ran⟩ :=
    CofinalPaidMainMountCm.from_rows mounted ready paid inputFits outputFits q.positive
      outPrelude' lo hi ledger fit savedRows' observed
  have normalized : CofinalMainSignedMountCm.block.Exec
      (CofinalMainSignedMountCm.readyStore outPrelude' q.N lo hi 0 a.key ledger)
      (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key
        ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
      used (CappedPrivateDescendantBatchCm.loadPrice rows + 1 +
        ((completed.map ReachedRow.work).sum + 1)) := by
    simpa only [Nat.zero_add] using ran
  have onTape := CofinalMainSignedContextCm.native_after_plan outPrelude' q a.key lo hi ledger _
    plan' normalized
  have hSeq : (CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block).Exec
      (overlay link (mainStart start) outPrelude)
      (CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key
          ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))
      used
      (keyWork + 1 + (CofinalMainSignedContextCm.fare q a.key lo hi + 1 +
        (CappedPrivateDescendantBatchCm.loadPrice rows + 1 +
          ((completed.map ReachedRow.work).sum + 1)))) := by
    simpa only [List.nil_append] using key.draw.seq onTape
  have hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) _ used
      (mainRestWork keyWork (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum) :=
    Wave3GStage1OpeningBridgeCm.main_choose_yes live hSeq
  let outMain := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPrelude' q.N lo hi rows.length a.key
      ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  have hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) =
      true := by
    unfold canContinue CofinalMainSignedSchedulerCm.admitted
    have hpeek1 : (fun p => peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
        (mainPort p)) = peek outMain := by
      funext p
      exact congrArg List.head?
        (overlay_at CofinalWinningDriverCm.main (searchStart start) outMain (i := p) rfl)
    rw [hpeek1]
    have hpeek2 : (fun p => peek outMain (preludePort p)) = peek outPrelude' := by
      funext p
      rfl
    rw [hpeek2]
    have hlive : (fun p => peek (overlay link (mainStart start) outPrelude) (preludePort p)) =
        peek outPrelude := by
      funext p
      exact congrArg List.head? (overlay_at link (mainStart start) outPrelude (i := p) rfl)
    unfold CofinalMainSignedSchedulerCm.admitted at live
    rw [hlive] at live
    unfold CofinalGroupedAndWideCm.admitted GroupedAuxAfterMainCm.admitted FreshAuxAfterMainCm.admitted at live ⊢
    have hS : peek outPrelude' (.inl (.inl (.inl FreshAuxAfterMainCm.saved))) =
        peek outPrelude (.inl (.inl (.inl FreshAuxAfterMainCm.saved))) :=
      congrArg List.head? (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun))
    have hF : peek outPrelude' (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f)))) =
        peek outPrelude (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f)))) :=
      congrArg List.head? (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun))
    have hFl : peek outPrelude' (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) =
        peek outPrelude (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) :=
      congrArg List.head? (CofinalMainResidentFeedCm.clearSourceD_other outPrelude (by nofun))
    change (peek outPrelude' (.inl (.inl (.inl FreshAuxAfterMainCm.saved)))).isSome &&
      (peek outPrelude' (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f))))).isSome &&
      !(peek outPrelude' (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) == some (.bit true)) = true
    rw [hS, hF, hFl]
    exact live
  exact ⟨completed, used, numbered, rowsEq, order, recorded, printed, numberedOrder,
    certified, measured, suffix, hMain, hCont⟩

/-- Wrapper around `CofinalPaidMainSchedulerCm.reached` carrying `mainRest` work and
fair-stream coverage when starting from a full Stage-1 `CofinalGroupedAndWideCm.block` run. -/
theorem stage2_paid_scheduler_exec {k S U W top : ℕ} {q : Query} {c : Plan q.N}
    {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (setup : Draw.Block PrivateThenSetupCm.Setup)
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (m : Store CofinalMainSignedSchedulerCm.Tape Cell)
    {start source : Store CofinalGroupedAndWideCm.Tape Cell}
    {prior : List Bool} {opening keyWork : ℕ} (w : Stream)
    (initial : ∀ i, m (preludePort i) = start i)
    (opened : (CofinalGroupedAndWideCm.block setup).Exec start source prior opening)
    (left : Draw.Covers w 0 prior)
    (live : CofinalMainSignedSchedulerCm.admitted (peek (beforeMain m source)) = true)
    (lo hi : ℕ) (ledger : List Cell)
    (key : CofinalMainResidentFeedCm.block.Exec (beforeMain m source)
      (CofinalMainSignedContextCm.start source a.key lo hi ledger) keyWork)
    (plan : source savedPlanPort = tape (saved q))
    {rows : List (Row q.N)} {receipts : List T} {bits tail : List Bool}
    (fit : ∀ row ∈ rows, row.original.endpoint.a ≤ q.N)
    (savedRows : source (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (right : Draw.Covers (Fair.drop prior.length w) 0 bits)
    (observed : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rows).read bits =
      some (receipts, tail)) :
    ∃ (completed : List (ReachedRow q.N)) (used : List Bool) (numbered : List (Record q.N)),
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' 0 rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      receipts = numbered.map (frame lo hi) ∧
      numbered.map Prod.fst = completed.map ReachedRow.index ∧
      (∀ t ∈ numbered, CertifiedRecord t.2) ∧
      (∀ row ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 coordinates a.key lo hi a.s.Q a.s.r 20 W
        (top + fixed W (fuel q.N)) (MainHybridReaderCm.source c a) row) ∧
      bits = used ++ tail ∧ Draw.Covers w 0 (prior ++ used) ∧
      (CofinalMainSignedSchedulerCm.block setup CofinalMainResidentFeedCm.block).Exec m
        (CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore source q.N lo hi rows.length a.key
            ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
          (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi)))
        (prior ++ used)
        (CofinalPaidMainSchedulerCm.price opening keyWork
          (CofinalMainSignedContextCm.fare q a.key lo hi)
          (CappedPrivateDescendantBatchCm.loadPrice rows) (completed.map ReachedRow.work).sum) := by
  obtain ⟨completed, used, numbered, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    CofinalPaidMainSchedulerCm.reached setup CofinalMainResidentFeedCm.block mounted ready paid
      inputFits outputFits m w initial opened left live lo hi ledger key plan fit savedRows
      right observed
  rw [CofinalPaidMainSchedulerCm.price_exact] at h10
  exact ⟨completed, used, numbered, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Per-row hybrid floor rate from `MainResidentFloorHybridRateCm.exact_rate` widened to
`Rate (B column : ℝ)`, multiplied by row count (`Rate (B column : ℝ)`) to yield
`Rate (2 * (B column : ℝ))` for the Main row-sum work. -/
theorem stage2_main_row_sum_rate {X : ℕ → Type} (column : Parameters)
    (jobs : ∀ N, X N → MainResidentFloorHybridRateCm.Job N)
    (positive : (0 : ℝ) < (B column - 1 / 100000 : ℚ))
    (same : ∀ N x, (jobs N x).plan.floor = B column)
    {span stack height rowCount rowSum : Cost X}
    (U : Rate 0 span) (W : Rate 0 stack) (H : Rate 0 height)
    (setup : Rate 0 (fun N x => MainResidentFloorHybridRateCm.prep (jobs N x)))
    (countRate : Rate (B column : ℝ) rowCount)
    (sumBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      rowSum N x ≤ rowCount N x *
        (MainResidentFloorWorkCm.fare (jobs N x).plan (jobs N x).field (jobs N x).slope
          (jobs N x).budget (jobs N x).level (span N x) (stack N x) (height N x) +
          fixed (stack N x) (height N x))) :
    Rate (2 * (B column : ℝ)) rowSum := by
  have hrow_exact := MainResidentFloorHybridRateCm.exact_rate (jobs := jobs)
    positive same U W H setup
  have hle : (((B column - 1 / 100000 : ℚ) : ℝ)) ≤ (B column : ℝ) := by
    push_cast
    linarith
  have hrow : Rate (B column : ℝ) (fun N x =>
      let job := jobs N x
      MainResidentFloorWorkCm.fare job.plan job.field job.slope job.budget job.level
        (span N x) (stack N x) (height N x) + fixed (stack N x) (height N x)) :=
    hrow_exact.widen hle
  exact (countRate.times hrow).mono sumBound

/-- `Rate (2 * (B column : ℝ))` for both `mainRestWork` and `CofinalPaidMainSchedulerCm.price`. -/
theorem stage2_main_work_rate {X : ℕ → Type} (column : Parameters)
    {opening resident context load rowSum : Cost X}
    (openRate : Rate (2 * (B column : ℝ)) opening)
    (residentRate : Rate (2 * (B column : ℝ)) resident)
    (contextRate : Rate (2 * (B column : ℝ)) context)
    (loadRate : Rate (2 * (B column : ℝ)) load)
    (rowRate : Rate (2 * (B column : ℝ)) rowSum) :
    Rate (2 * (B column : ℝ)) (fun N x =>
      CofinalPaidMainSchedulerCm.price (opening N x) (resident N x) (context N x)
        (load N x) (rowSum N x)) ∧
    Rate (2 * (B column : ℝ)) (fun N x =>
      mainRestWork (resident N x) (context N x) (load N x) (rowSum N x)) := by
  have hSched := CofinalPaidMainSchedulerCm.rate openRate residentRate contextRate loadRate rowRate
  have hRest : Rate (2 * (B column : ℝ)) (fun N x =>
      mainRestWork (resident N x) (context N x) (load N x) (rowSum N x)) := by
    refine hSched.mono (Eventually.of_forall fun N x => ?_)
    unfold mainRestWork CofinalPaidMainSchedulerCm.price
    omega
  exact ⟨hSched, hRest⟩

/-! ### Section 2. Stage 2B: Receipt Mount, Factor Scan, Oversample Trim, Prepare Receipts -/

/-- Lift `CofinalPublicReceiptCostCm.receipt` to the driver tape via
`CofinalWinningDriverCm.receipt.subcall`, exposing the exact `receiptWork` cost and
updated `historyAt` / `wideAt` / `signedAt` tapes. -/
theorem stage2_receipt_mount_exec {N : ℕ} (m : Store Tape Cell) (lo hi M : ℕ)
    (rows : List (ReachedRow N))
    (saved : m (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) rows).reverse)
    (emptyHistory : m (.inr CofinalMainReceiptMountCm.historyAt) = [])
    (emptyWide : m (.inr CofinalMainReceiptMountCm.wideAt) = [])
    (fits : MainReceiptProjectionCm.fits lo hi M rows) :
    let mRec := overlay receipt m
      (CofinalMainReceiptMountCm.installed (fun p => m (.inr p))
        (batch (ReachedRow.receipt lo hi) rows).reverse)
    (receipt.subcall CofinalMainReceiptMountCm.block).Exec m mRec
      (CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) rows).length
        (batch (ReachedRow.receipt lo hi) rows).length rows.length M) ∧
      mRec CofinalWideFirstMainFactorMountCm.historyAt =
        (batch (ReachedRow.receipt lo hi) rows).reverse ∧
      mRec CofinalOversampleMainTrimCm.driverSignedAt =
        (batch (ReachedRow.output 0 lo hi) rows).reverse ∧
      ∀ p : Compact.Stack, mRec (.inl p) = m (.inl p) := by
  intro mRec
  let sub := CofinalMainReceiptMountCm.installed (fun p => m (.inr p))
    (batch (ReachedRow.receipt lo hi) rows).reverse
  have hlocal := CofinalPublicReceiptCostCm.receipt (fun p => m (.inr p)) lo hi M rows
    saved emptyHistory emptyWide fits
  have hsub : (receipt.subcall CofinalMainReceiptMountCm.block).Exec m mRec
      (CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) rows).length
        (batch (ReachedRow.receipt lo hi) rows).length rows.length M) := by
    refine receipt.subrun hlocal (m := m) (s := mRec) (fun _ => rfl)
      (fun p => show sub p = mRec (.inr p) from (overlay_at receipt m sub (i := p) rfl).symm) ?_
    intro p off
    exact (overlay_off receipt m sub off).symm
  have hHist : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (ReachedRow.receipt lo hi) rows).reverse := by
    have h1 := overlay_at receipt m sub (i := CofinalMainReceiptMountCm.historyAt) rfl
    simpa [sub, CofinalMainReceiptMountCm.installed,
      CofinalWideFirstMainFactorMountCm.historyAt] using h1
  have hSigned : mRec CofinalOversampleMainTrimCm.driverSignedAt =
      (batch (ReachedRow.output 0 lo hi) rows).reverse := by
    have h1 := overlay_at receipt m sub (i := CofinalMainReceiptMountCm.signedAt) rfl
    have hne1 : CofinalMainReceiptMountCm.signedAt ≠ CofinalMainReceiptMountCm.historyAt := by
      nofun
    have hne2 : CofinalMainReceiptMountCm.signedAt ≠ CofinalMainReceiptMountCm.wideAt := by
      nofun
    have h2 : sub CofinalMainReceiptMountCm.signedAt = m (.inr CofinalMainReceiptMountCm.signedAt) := by
      simp [sub, CofinalMainReceiptMountCm.installed, hne1, hne2]
    exact h1.trans (h2.trans saved)
  have hCompact : ∀ p : Compact.Stack, mRec (.inl p) = m (.inl p) := by
    intro p
    have hoff : receipt.fromSlot (.inl p) = none :=
      ExpandedRadixRecoveryCm.injection_off _ _ (fun _ h => by cases h)
    exact overlay_off receipt m sub hoff
  exact ⟨hsub, hHist, hSigned, hCompact⟩

/-- Stage 2 early-factor shortcut: if `MainFactorPickCm.first rows = some d`,
produce the early-factor `Draw.Runs` ready for `Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs`. -/
theorem stage2_main_factor_early_runs
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain : List Bool}
    {wFirst wGrouped wPrelude wMain wRec N : ℕ}
    {d : MainFactorPickCm.Proper N}
    (hsrc_x : start .x = Compact.bin N)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec)
    (j f clock : List Cell) (lo hi M : ℕ) (rows : List (Record N))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (input : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
      Compact.setup (Compact.bin N) j f clock [] [])
    (hit : MainFactorPickCm.first rows = some d) :
    let land := CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block start outPriv
    ∃ (state : Store (Full checked) Cell) (sw : ℕ),
      sw ≤ Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcreteRunsFromLandingCm.startMaxLen start)
        (Wave3GConcreteRunsFromLandingCm.privMaxLen outPriv)
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 +
              (ScheduledPrivateDivisorReturnCm.price N j f clock .nil d.val + 2))) + 1 +
              ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ∧
      (∀ i, state (Sum.inl i) = Compact.output N (some d.val) i) ∧
      Draw.Runs checked.raw.rule land.pc land.store checked.raw.done state
        (cFirst ++ cGrouped ++ cPrelude ++ cMain) sw :=
  Wave3GConcreteEarlyShortcutCm.stage2_main_factor_runs
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    start outPriv hsrc_x hFirst hGrouped hPrelude hMain hCont hRec
    j f clock lo hi M rows fits read input hit

/-- Stage 2 no-early-factor path: run `CofinalOversampleMainTrimCm.block` and
`CofinalPrepareReceiptsCm.block` with exact algebraic work expressions. -/
theorem stage2_no_factor_trim_and_prep_exec {N : ℕ}
    (mRec : Store Tape Cell) (lo hi M minRows : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N))
    (minimum : mRec CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows)
    (readMain : mRec CofinalOversampleMainTrimCm.driverHistoryAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rs).reverse)
    (signed : mRec CofinalOversampleMainTrimCm.driverSignedAt =
      (batch (ReachedRow.output 0 lo hi) ss).reverse)
    (paired : ss.map (ReachedRow.receipt lo hi) = rs.map (frame lo hi))
    (time : 30 ≤ M)
    (fits : ∀ r ∈ rs, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M)
    {resident history wide : Store Tape Cell} {feeA feeB feeC : ℕ}
    (xSurv : CofinalWinningSurveyHeadersCm.Input)
    (hRes : CofinalHistoryResidentMountCm.block.Exec
      (CofinalOversampleMainTrimCm.installed mRec
        (batch (ReachedRow.output 0 lo hi ∘ Prod.fst)
          (((ss.zip (MainOutcomeBitsCm.flags rs)).filter Prod.snd).take (2 * minRows))).reverse
        (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
          (((ss.zip (MainOutcomeBitsCm.flags rs)).filter Prod.snd).take (2 * minRows))).reverse)
      resident feeA)
    (hJobs : CofinalHistoryJobsMountCm.block.Exec resident history feeB)
    (hWidePorts : CofinalWidePortsMountCm.block.Exec history wide feeC)
    (signedFree : wide CofinalPrepareReceiptsCm.solverSigned = [])
    (stockFree : wide CofinalPrepareReceiptsCm.stockReceipt = [])
    (quotaFree : wide CofinalPrepareReceiptsCm.solverQuota = [])
    (saved : wide CofinalWidePortsMountCm.savedAt =
      TreeIO.tape (ProbePlanNumbersCm.saved xSurv.plan))
    (bounds : wide CofinalWinningSurveyMountCm.firstBoundsAt =
      TreeIO.tape (BandLowerDependenciesCm.bounds xSurv.firstLo xSurv.firstHi))
    (noWide : wide CofinalWinningSurveyMountCm.wideAt = [])
    (noMask : wide CofinalWinningSurveyMountCm.maskAt = [])
    (noRuleCtx : wide CofinalPrepareReceiptsCm.ruleCtxAt = [])
    (noCertCtx : wide CofinalPrepareReceiptsCm.certCtxAt = [])
    (noScanCtx : wide CofinalPrepareReceiptsCm.scanCtxAt = [])
    (noMaskWalkCtx : wide CofinalPrepareReceiptsCm.maskWalkCtxAt = []) :
    let wTrim := CofinalOversampleMainTrimCm.work mRec lo hi M minRows rs ss
    let wPrep := CofinalPublicReceiptCostCm.preparedSurveyWork feeA feeB feeC
      (wide CofinalPrepareReceiptsCm.signedSource).length
      (wide CofinalPrepareReceiptsCm.stockSource).length
      (wide CofinalPrepareReceiptsCm.quotaSource).length
      (CofinalPublicReceiptCostCm.surveyWork xSurv)
    (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec (CofinalPrepareReceiptsCm.prepared wide xSurv) [] (wTrim + 1 + wPrep) := by
  have hTrim := CofinalOversampleMainTrimCm.reached mRec lo hi M minRows rs ss
    minimum readMain signed paired time fits
  have hPrep := CofinalPublicReceiptCostCm.prepared xSurv hRes hJobs hWidePorts
    signedFree stockFree quotaFree saved bounds noWide noMask noRuleCtx noCertCtx noScanCtx noMaskWalkCtx
  exact Wave3GConcreteG2PostMainCm.trim_and_prepare_exec hTrim hPrep

/-! #### Explicit `Rate` bounds for Stage 2B (receipt, scan, trim, prepare) -/

/-- `Rate a` for `MainReachedFactorReturnCm.scanFee`. -/
theorem stage2_scanFee_rate {X : ℕ → Type} {a : ℝ}
    (lo hi M : Cost X) (rs : ∀ N, X N → List (Record N))
    (rawRate : Rate a (fun N x =>
      (batch (HistoryDemandSurveyCm.mainFrame (lo N x) (hi N x)) (rs N x)).length))
    (rowRate : Rate a (fun N x => (rs N x).length))
    (widthRate : Rate 0 M) :
    Rate a (fun N x => MainReachedFactorReturnCm.scanFee (lo N x) (hi N x) (M N x) (rs N x)) := by
  have hWalk := Walk.price_rate MainFactorPickCm.program widthRate rowRate
  have hAll := (((Rate.c 4).left rawRate).add hWalk).add ((Rate.c 7).widen rawRate.sign)
  exact hAll.mono (Eventually.of_forall fun N x => by
    dsimp only [MainReachedFactorReturnCm.scanFee]
    omega)

private theorem borrow_le_length : ∀ w : BitXHeap.Word, Countdown.borrow w ≤ w.length
  | [] => Nat.zero_le _
  | true :: _ => Nat.zero_le _
  | false :: bs => by
    simp only [Countdown.borrow, List.length_cons]
    exact Nat.add_le_add_right (borrow_le_length bs) 1

private theorem retained_scanFee_le (rs : List RetainedSignedMainFramesCm.Entry) :
    ∀ n : ℕ, RetainedSignedMainFramesCm.scanFee rs n ≤
      (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows rs)).length +
      rs.length * (2 * (n + rs.length).size + 10) := by
  induction rs with
  | nil =>
    intro n
    simp [RetainedSignedMainFramesCm.scanFee]
  | cons r rs ih =>
    intro n
    have htail := ih (n + r.2.toNat)
    have hSize : (n + r.2.toNat + rs.length).size ≤ (n + (r :: rs).length).size := by
      apply Nat.size_le_size
      have hb : r.2.toNat ≤ 1 := by cases r.2 <;> decide
      simp only [List.length_cons]
      omega
    have hBorrow : Countdown.borrow (Countdown.code (n + 1)) ≤ (n + (r :: rs).length).size := by
      have h1 := borrow_le_length (Countdown.code (n + 1))
      rw [Countdown.code_length] at h1
      exact h1.trans (Nat.size_le_size (by simp only [List.length_cons]; omega))
    have hHeadLen : (RetainedSignedMainFramesCm.framed
        (RetainedSignedMainFramesCm.inputRows (r :: rs))).length =
        (Packing.segment r.1).length +
          (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows rs)).length := by
      simp [RetainedSignedMainFramesCm.framed, RetainedSignedMainFramesCm.inputRows,
        Packing.batch, List.length_append]
    have hMul : rs.length * (2 * (n + r.2.toNat + rs.length).size + 10) ≤
        rs.length * (2 * (n + (r :: rs).length).size + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [hHeadLen]
    simp only [RetainedSignedMainFramesCm.scanFee, List.length_cons, Nat.add_mul, Nat.one_mul] at hSize hBorrow hMul ⊢
    have hStep : (Packing.segment r.1).length +
        (if r.2 then 1 + (2 * Countdown.borrow (Countdown.code (n + 1)) + 3) else 0) + 4 + 2 ≤
        (Packing.segment r.1).length + (2 * (n + (rs.length + 1)).size + 10) := by
      cases r.2 <;> simp <;> omega
    change ((Packing.segment r.1).length +
        (if r.2 then 1 + (2 * Countdown.borrow (Countdown.code (n + 1)) + 3) else 0) + 4) + 2 +
        RetainedSignedMainFramesCm.scanFee rs (n + r.2.toNat) ≤ _
    omega

private theorem batch_take_le {α : Type} (f : α → T) (xs : List α) (n : ℕ) :
    (batch f (xs.take n)).length ≤ (batch f xs).length := by
  induction xs generalizing n with
  | nil => simp [batch]
  | cons x xs ih =>
    cases n with
    | zero => simp [batch]
    | succ n =>
      simp only [List.take_succ_cons, batch, List.flatMap_cons, List.length_append]
      exact Nat.add_le_add_left (ih n) _

private theorem batch_filter_le {α : Type} (f : α → T) (p : α → Bool) (xs : List α) :
    (batch f (xs.filter p)).length ≤ (batch f xs).length := by
  induction xs with
  | nil => simp [batch]
  | cons x xs ih =>
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, batch,
        List.flatMap_cons, List.length_append]
      unfold batch at ih
      omega
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, batch, List.flatMap_cons, List.length_append]
      exact Nat.add_le_add_left ih _

private theorem batch_zip_fst_le {α β : Type} (f : α → T) (xs : List α) (ys : List β) :
    (batch (f ∘ Prod.fst) (xs.zip ys)).length ≤ (batch f xs).length := by
  induction xs generalizing ys with
  | nil => simp [batch]
  | cons x xs ih =>
    cases ys with
    | nil => simp [batch]
    | cons y ys =>
      simp only [List.zip_cons_cons, batch, List.flatMap_cons, Function.comp_apply,
        List.length_append]
      exact Nat.add_le_add_left (ih ys) _

private theorem capped_fee_le (rows : List RetainedSignedMainFramesCm.Entry) (cap : ℕ) :
    CofinalCappedSuccessfulMainCm.fee rows cap ≤
      4 * (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows rows)).length +
      rows.length * (2 * rows.length.size + 10) + 10 := by
  have hScan := retained_scanFee_le rows 0
  rw [Nat.zero_add] at hScan
  have hRet : (batch id (RetainedSignedMainFramesCm.retained rows)).length ≤
      (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows rows)).length := by
    have h1 : (batch id ((rows.filter Prod.snd).map Prod.fst)).length =
        (batch (id ∘ Prod.fst) (rows.filter Prod.snd)).length := by
      simp [batch, List.flatMap_map]
    have h2 := batch_filter_le (id ∘ Prod.fst) Prod.snd rows
    have h3 : (batch (id ∘ Prod.fst) rows).length =
        (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows rows)).length := by
      simp [RetainedSignedMainFramesCm.framed, RetainedSignedMainFramesCm.inputRows,
        batch, List.flatMap_map]
    unfold RetainedSignedMainFramesCm.retained
    omega
  have hTake : (batch id ((RetainedSignedMainFramesCm.retained rows).take cap)).length ≤
      (batch id (RetainedSignedMainFramesCm.retained rows)).length :=
    batch_take_le id (RetainedSignedMainFramesCm.retained rows) cap
  unfold CofinalCappedSuccessfulMainCm.fee RetainedSignedMainFramesCm.fee
  omega

/-- Explicit `Rate a` bound for `CofinalOversampleMainTrimCm.work` (applies directly at
`a = (B column : ℝ)` or `a = 2 * (B column : ℝ)`). -/
theorem stage2_trim_work_rate {X : ℕ → Type} {a : ℝ}
    (m : ∀ N, X N → Store Tape Cell)
    (lo hi M minRows : Cost X)
    (rs : ∀ N, X N → List (Record N))
    (ss : ∀ N, X N → List (ReachedRow N))
    (minRate : Rate a minRows)
    (rawRate : Rate a (fun N x =>
      (batch (HistoryDemandSurveyCm.mainFrame (lo N x) (hi N x)) (rs N x)).length))
    (signedRate : Rate a (fun N x =>
      (batch (ReachedRow.output 0 (lo N x) (hi N x)) (ss N x)).length))
    (receiptRate : Rate a (fun N x =>
      (batch (ReachedRow.receipt (lo N x) (hi N x)) (ss N x)).length))
    (rowRate : Rate a (fun N x => (rs N x).length))
    (signedLenRate : Rate a (fun N x => (ss N x).length))
    (oldSignedRate : Rate a (fun N x => (m N x CofinalOversampleMainTrimCm.driverSignedAt).length))
    (oldHistRate : Rate a (fun N x => (m N x CofinalOversampleMainTrimCm.driverHistoryAt).length))
    (oldWideRate : Rate a (fun N x => (m N x CofinalOversampleMainTrimCm.driverWideAt).length))
    (widthRate : Rate 0 M) :
    Rate a (fun N x =>
      CofinalOversampleMainTrimCm.work (m N x) (lo N x) (hi N x) (M N x) (minRows N x)
        (rs N x) (ss N x)) := by
  have hWalk := Walk.price_rate MainOutcomeBitsCm.program widthRate rowRate
  have hMinSize : Rate 0 (fun N x => (minRows N x).size) := minRate.size
  have hRsSize : Rate 0 (fun N x => (rs N x).length.size) := rowRate.size
  have hSsSize : Rate 0 (fun N x => (ss N x).length.size) := signedLenRate.size
  have hRowTerm := rowRate.right (((Rate.c 2).left hRsSize).add (Rate.c 10))
  have hSsTerm := signedLenRate.right (((Rate.c 2).left hSsSize).add (Rate.c 10))
  have hMinSizeA : Rate a (fun N x => (minRows N x).size) := hMinSize.widen minRate.sign
  have hBig : Rate a (fun N x =>
      100 * (minRows N x + (minRows N x).size +
        (batch (HistoryDemandSurveyCm.mainFrame (lo N x) (hi N x)) (rs N x)).length +
        (batch (ReachedRow.output 0 (lo N x) (hi N x)) (ss N x)).length +
        (batch (ReachedRow.receipt (lo N x) (hi N x)) (ss N x)).length +
        (rs N x).length + (ss N x).length +
        (m N x CofinalOversampleMainTrimCm.driverSignedAt).length +
        (m N x CofinalOversampleMainTrimCm.driverHistoryAt).length +
        (m N x CofinalOversampleMainTrimCm.driverWideAt).length +
        Walk.price MainOutcomeBitsCm.program (M N x) (rs N x).length +
        (rs N x).length * (2 * (rs N x).length.size + 10) +
        (ss N x).length * (2 * (ss N x).length.size + 10)) + 2000) := by
    have s1 := minRate.add hMinSizeA
    have s2 := (s1.add rawRate).add signedRate
    have s3 := ((s2.add receiptRate).add rowRate).add signedLenRate
    have s4 := ((s3.add oldSignedRate).add oldHistRate).add oldWideRate
    have s5 := ((s4.add hWalk).add hRowTerm).add hSsTerm
    exact ((Rate.c 100).left s5).add ((Rate.c 2000).widen minRate.sign)
  refine hBig.mono (Eventually.of_forall fun N x => ?_)
  set m0 := m N x
  set lo0 := lo N x
  set hi0 := hi N x
  set M0 := M N x
  set mr := minRows N x
  set rs0 := rs N x
  set ss0 := ss N x
  set rawL := (batch (HistoryDemandSurveyCm.mainFrame lo0 hi0) rs0).length
  set sgnL := (batch (ReachedRow.output 0 lo0 hi0) ss0).length
  set recL := (batch (ReachedRow.receipt lo0 hi0) ss0).length
  set picked := ((ss0.zip (MainOutcomeBitsCm.flags rs0)).filter Prod.snd).take (2 * mr)
  have hNewSigned : (batch (ReachedRow.output 0 lo0 hi0 ∘ Prod.fst) picked).length ≤ sgnL := by
    calc (batch (ReachedRow.output 0 lo0 hi0 ∘ Prod.fst) picked).length
        ≤ (batch (ReachedRow.output 0 lo0 hi0 ∘ Prod.fst)
            ((ss0.zip (MainOutcomeBitsCm.flags rs0)).filter Prod.snd)).length :=
          batch_take_le _ _ _
      _ ≤ (batch (ReachedRow.output 0 lo0 hi0 ∘ Prod.fst)
            (ss0.zip (MainOutcomeBitsCm.flags rs0))).length :=
          batch_filter_le _ _ _
      _ ≤ sgnL := batch_zip_fst_le _ _ _
  have hNewRec : (batch (ReachedRow.receipt lo0 hi0 ∘ Prod.fst) picked).length ≤ recL := by
    calc (batch (ReachedRow.receipt lo0 hi0 ∘ Prod.fst) picked).length
        ≤ (batch (ReachedRow.receipt lo0 hi0 ∘ Prod.fst)
            ((ss0.zip (MainOutcomeBitsCm.flags rs0)).filter Prod.snd)).length :=
          batch_take_le _ _ _
      _ ≤ (batch (ReachedRow.receipt lo0 hi0 ∘ Prod.fst)
            (ss0.zip (MainOutcomeBitsCm.flags rs0))).length :=
          batch_filter_le _ _ _
      _ ≤ recL := batch_zip_fst_le _ _ _
  have hCapS := capped_fee_le (CofinalPairedMainCapLoadCm.signedRows 0 lo0 hi0 rs0 ss0) (2 * mr)
  have hCapR := capped_fee_le (CofinalPairedMainCapLoadCm.receiptRows lo0 hi0 rs0) (2 * mr)
  have hLenSR : (CofinalPairedMainCapLoadCm.signedRows 0 lo0 hi0 rs0 ss0).length ≤ ss0.length := by
    simp [CofinalPairedMainCapLoadCm.signedRows]
  have hLenRR : (CofinalPairedMainCapLoadCm.receiptRows lo0 hi0 rs0).length ≤ rs0.length := by
    simp [CofinalPairedMainCapLoadCm.receiptRows]
  have hFrmSR : (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows
      (CofinalPairedMainCapLoadCm.signedRows 0 lo0 hi0 rs0 ss0))).length ≤ sgnL := by
    have h1 : (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows
        (CofinalPairedMainCapLoadCm.signedRows 0 lo0 hi0 rs0 ss0))).length =
        (batch (id ∘ Prod.fst) ((ss0.map (ReachedRow.output 0 lo0 hi0)).zip
          (MainOutcomeBitsCm.flags rs0))).length := by
      simp [RetainedSignedMainFramesCm.framed, RetainedSignedMainFramesCm.inputRows,
        CofinalPairedMainCapLoadCm.signedRows, batch, List.flatMap_map]
    rw [h1]
    have h2 := batch_zip_fst_le id (ss0.map (ReachedRow.output 0 lo0 hi0))
      (MainOutcomeBitsCm.flags rs0)
    simpa [sgnL, batch, List.flatMap_map] using h2
  have hFrmRR : (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows
      (CofinalPairedMainCapLoadCm.receiptRows lo0 hi0 rs0))).length ≤ rawL := by
    have h1 : (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows
        (CofinalPairedMainCapLoadCm.receiptRows lo0 hi0 rs0))).length =
        (batch (id ∘ Prod.fst) ((rs0.map (HistoryDemandSurveyCm.mainFrame lo0 hi0)).zip
          (MainOutcomeBitsCm.flags rs0))).length := by
      simp [RetainedSignedMainFramesCm.framed, RetainedSignedMainFramesCm.inputRows,
        CofinalPairedMainCapLoadCm.receiptRows, batch, List.flatMap_map]
    rw [h1]
    have h2 := batch_zip_fst_le id (rs0.map (HistoryDemandSurveyCm.mainFrame lo0 hi0))
      (MainOutcomeBitsCm.flags rs0)
    simpa [rawL, batch, List.flatMap_map] using h2
  have hSizeSR : (CofinalPairedMainCapLoadCm.signedRows 0 lo0 hi0 rs0 ss0).length.size ≤
      ss0.length.size := Nat.size_le_size hLenSR
  have hSizeRR : (CofinalPairedMainCapLoadCm.receiptRows lo0 hi0 rs0).length.size ≤
      rs0.length.size := Nat.size_le_size hLenRR
  have hMulSR : (CofinalPairedMainCapLoadCm.signedRows 0 lo0 hi0 rs0 ss0).length *
      (2 * (CofinalPairedMainCapLoadCm.signedRows 0 lo0 hi0 rs0 ss0).length.size + 10) ≤
      ss0.length * (2 * ss0.length.size + 10) :=
    Nat.mul_le_mul hLenSR (by omega)
  have hMulRR : (CofinalPairedMainCapLoadCm.receiptRows lo0 hi0 rs0).length *
      (2 * (CofinalPairedMainCapLoadCm.receiptRows lo0 hi0 rs0).length.size + 10) ≤
      rs0.length * (2 * rs0.length.size + 10) :=
    Nat.mul_le_mul hLenRR (by omega)
  have hMaskLen : (bits (MainOutcomeBitsCm.flags rs0)).length = rs0.length := by
    simp [bits, MainOutcomeBitsCm.flags]
  have hTallyLen : (Arena.tally (2 * mr)).length = 2 * mr := by
    simp [Arena.tally]
  have hBinLen : (Compact.bin mr).length = mr.size := Compact.bin_len mr
  unfold CofinalOversampleMainTrimCm.work CofinalOversampleMainTrimCm.innerCapWork
    CofinalOversampleMainTrimCm.writeBackFee CofinalMainSuccessTallyCm.fee
    CofinalPairedMainCapLoadCm.fee CofinalPairedSuccessfulMainCapCm.cost
    measureFee feedFee Expand.price
  simp only [CofinalMainSuccessTallyCm.bank, Sum.elim_inl, List.length_reverse,
    hMaskLen, hTallyLen, hBinLen, picked] at *
  omega

/-- Combined Stage 2B rate lemma for receipt mount, factor scan, oversample trim, and
receipt preparation at rate `a` (in particular `a = (B column : ℝ)` or `2 * (B column : ℝ)`). -/
theorem stage2_postMain_rates {X : ℕ → Type} {a : ℝ}
    {rawCells receiptCells rowsCount M : Cost X}
    {resident jobs wide signed stock quota : Cost X}
    (rawRate : Rate a rawCells) (printedRate : Rate a receiptCells) (rowRate : Rate a rowsCount)
    (widthRate : Rate 0 M)
    (residentRate : Rate a resident) (jobRate : Rate a jobs) (wideRate : Rate a wide)
    (signedRate : Rate a signed) (stockRate : Rate a stock) (quotaRate : Rate a quota) :
    Rate a (fun N x => CofinalPublicReceiptCostCm.receiptWork (rawCells N x) (receiptCells N x)
      (rowsCount N x) (M N x)) ∧
    Rate a (fun N x => CofinalPublicReceiptCostCm.preparedWork (resident N x) (jobs N x)
      (wide N x) (signed N x) (stock N x) (quota N x)) :=
  ⟨CofinalPublicReceiptCostCm.receipt_rate rawRate printedRate rowRate widthRate,
   CofinalPublicReceiptCostCm.prepared_rate residentRate jobRate wideRate signedRate stockRate quotaRate⟩

theorem stage2_postMain_survey_rates {X : ℕ → Type} {a : ℝ}
    {rawCells receiptCells rowsCount M : Cost X}
    {resident jobs wide signed stock quota survey : Cost X}
    (rawRate : Rate a rawCells) (printedRate : Rate a receiptCells) (rowRate : Rate a rowsCount)
    (widthRate : Rate 0 M)
    (residentRate : Rate a resident) (jobRate : Rate a jobs) (wideRate : Rate a wide)
    (signedRate : Rate a signed) (stockRate : Rate a stock) (quotaRate : Rate a quota)
    (surveyRate : Rate a survey) :
    Rate a (fun N x => CofinalPublicReceiptCostCm.receiptWork (rawCells N x) (receiptCells N x)
      (rowsCount N x) (M N x)) ∧
    Rate a (fun N x => CofinalPublicReceiptCostCm.preparedSurveyWork (resident N x) (jobs N x)
      (wide N x) (signed N x) (stock N x) (quota N x) (survey N x)) :=
  ⟨CofinalPublicReceiptCostCm.receipt_rate rawRate printedRate rowRate widthRate,
   CofinalPublicReceiptCostCm.preparedSurvey_rate residentRate jobRate wideRate signedRate stockRate quotaRate surveyRate⟩

/-! ### Section 3. Stage 3: Wide Run, `scan1`, `installDemand`, Odd Narrow, `scan2` & Rates -/

/-- Lift any `WideEnumeratedReachedPrefixCm.block.Exec` (such as `CofinalWideBilledRunCm.reached`)
directly to `CofinalWinningPostNarrowCm.wideRun.Exec` on the driver tape. -/
theorem stage3_wideRun_exec
    {x y : Store WideEnumeratedReachedPrefixCm.Port Cell}
    {mStart mEnd : Store Tape Cell} {coins : List Bool} {work : ℕ}
    (hLocal : WideEnumeratedReachedPrefixCm.block.Exec x y coins work)
    (hStart : ∀ i, x i = mStart (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))))
    (hEnd : ∀ i, y i = mEnd (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))))
    (hOther : ∀ p, (∀ i, p ≠ finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) →
      mStart p = mEnd p) :
    wideRun.Exec mStart mEnd coins work := by
  let dStart : Store NarrowWideDirectRecoveryCm.Tape Cell :=
    fun p => mStart (finishPort (.inr p))
  let dEnd : Store NarrowWideDirectRecoveryCm.Tape Cell :=
    fun p => mEnd (finishPort (.inr p))
  have h1 : (wide.drawSub WideEnumeratedReachedPrefixCm.block).Exec dStart dEnd coins work := by
    refine wide.drawRun hLocal hStart hEnd ?_
    intro p hoff
    apply hOther (finishPort (.inr p))
    intro i heq
    have hinj : ∀ a b : CofinalWinningDriverCm.Finish, finishPort a = finishPort b → a = b := by
      intro a b h
      have h1 := finish.forward a (finishPort b) (congrArg some h)
      have h2 := finish.forward b (finishPort b) rfl
      exact Option.some.inj (h1.symm.trans h2)
    have hp : p = NarrowWideDirectRecoveryCm.directPort i := Sum.inr.inj (hinj _ _ heq)
    subst hp
    have := wide.forward i (NarrowWideDirectRecoveryCm.directPort i) rfl
    rw [this] at hoff
    cases hoff
  let fStart : Store CofinalWinningDriverCm.Finish Cell := fun p => mStart (finishPort p)
  let fEnd : Store CofinalWinningDriverCm.Finish Cell := fun p => mEnd (finishPort p)
  have h2 : (stage3DriverLink.drawSub (wide.drawSub WideEnumeratedReachedPrefixCm.block)).Exec
      fStart fEnd coins work := by
    refine stage3DriverLink.drawRun h1 (fun _ => rfl) (fun _ => rfl) ?_
    rintro (p | p) hoff
    · apply hOther (finishPort (.inl p))
      intro i heq
      have hinj : ∀ a b : CofinalWinningDriverCm.Finish, finishPort a = finishPort b → a = b := by
        intro a b h
        have h1 := finish.forward a (finishPort b) (congrArg some h)
        have h2 := finish.forward b (finishPort b) rfl
        exact Option.some.inj (h1.symm.trans h2)
      cases hinj _ _ heq
    · cases (hoff.symm.trans (stage3DriverLink.forward p (.inr p) rfl))
  refine finish.drawRun h2 (fun _ => rfl) (fun _ => rfl) ?_
  intro p hoff
  apply hOther p
  intro i heq
  subst heq
  cases (hoff.symm.trans (finish.forward (.inr (NarrowWideDirectRecoveryCm.directPort i))
    (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) rfl))

/-- Room-level Wide prefix work rate bounded at `2 * (B column : ℝ) + (margin : ℝ) / 2`
via `CofinalWideSharpPrefixRateCm.rate` and `Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds`. -/
theorem stage3_wide_prefix_rate_room {X : ℕ → Type} {target : ℝ} {g : ℕ}
    (room : CofinalGeneratedRoomCm.Room target g)
    (column : Parameters) (margin : ℚ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : RationalBandSpecsCm.value column.base = room.common)
    {a : ℝ} (ha : a ≤ (B column : ℝ) + (margin : ℝ) / 2)
    (q : ∀ N, X N → Query)
    (z : ∀ N, X N → CofinalWideResidentGeometryCm.Reached N)
    (seed : ∀ N, X N → T)
    (main : ∀ N, X N → List (Record N))
    (lo hi firstLo firstHi M : Cost X) (literal : T)
    (sameQuery : ∀ N x, (q N x).N = N)
    (fixed : ∀ N x,
      PlannedCompactSetupCm.schedulePlan
        (WideEnumeratedContextPlanCm.attach (q N x)
          (WideEnumeratedCofinalPlanCm.rates column margin)) = literal)
    (degree : ∀ᶠ N : ℕ in atTop, ∀ x,
      (CofinalWideResidentGeometryCm.resident (z N x)).d =
        ActualFieldDegree.degree
          (RetimedWideGeometryCm.degreeRate
            (WideEnumeratedCofinalPlanCm.rates column margin).base) N)
    (heightExact : ∀ᶠ N : ℕ in atTop, ∀ x,
      (CofinalWideResidentGeometryCm.resident (z N x)).S.height =
        AuxiliaryPrintedScales.height
          (RetimedWideGeometryCm.degreeRate
            (WideEnumeratedCofinalPlanCm.rates column margin).base) N)
    (eligible : ∀ᶠ N : ℕ in atTop, ∀ x,
      (WideReachedResidentRowCm.bad (z N x).input.row).natAbs.size ≤ N.size ^ 3 + 1)
    (archive : Rate 0 (fun N x => width (z N x).input.row.raw))
    (coefficient : Rate 0 (fun N x => (z N x).input.row.B))
    (height : Rate 0 (fun N x => (z N x).input.row.height.size))
    (geometry : Rate 0 (fun N x =>
      width (WideDirectContextBlockCm.payload (z N x).input (seed N x))))
    (occ : Rate 0 (fun N x => (z N x).input.row.occurrence.size))
    (ord : Rate 0 (fun N x => (z N x).input.row.ordinal.size))
    (stock : ∀ᶠ N : ℕ in atTop, ∀ x, hi N x ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (rows : Rate a (fun N x => (main N x).length))
    (frame : Rate 0 M)
    (measured : ∀ᶠ N : ℕ in atTop, ∀ x,
      width (BandLowerDependenciesCm.bounds (lo N x) (hi N x)) ≤ M N x ∧
      (main N x).length.size ≤ M N x ∧
      ∀ y ∈ main N x,
        width (HistoryDemandSurveyCm.mainFrame (firstLo N x) (firstHi N x) y) ≤ M N x ∧
        BitTape.Packing.Survey.wr (HistoryDemandSurveyCm.mainKeys (lo N x) (hi N x) y) ≤ M N x) :
    Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) (fun N x =>
      CofinalWideSharpPrefixRateCm.price (WideEnumeratedCofinalPlanCm.rates column margin)
        (q N x) (z N x) (seed N x) (lo N x) (hi N x) (firstLo N x) (firstHi N x)
        (M N x) (main N x)) := by
  let r := WideEnumeratedCofinalPlanCm.rates column margin
  obtain ⟨hrad, hlo, hhi, hresPos, hresCap⟩ :=
    Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds room column margin mp hm10000 colEq
  have hraw := CofinalWideSharpPrefixRateCm.rate r hrad hlo hhi hresPos.le hresCap
    q z seed main lo hi firstLo firstHi M literal sameQuery fixed degree heightExact
    eligible archive coefficient height geometry occ ord stock rows frame measured
  have hbase : (r.base : ℝ) = (B column : ℝ) := by
    change (ScheduledThresholdCm.coefficient
      (CofinalCommonBaseCm.query column 1 (by decide)).main.a
      (CofinalCommonBaseCm.query column 1 (by decide)).main.b : ℝ) =
      (RationalBandSpecsCm.value column.base : ℝ)
    rfl
  exact hraw.widen (by rw [hbase]; linarith)

/-- Lift a `NarrowWideFactorMountCm.scan.Exec` directly to `CofinalWinningMixedDriverCm.scan.Exec`. -/
theorem stage3_scan_exec {s1 s2 : Store NarrowWideFactorMountCm.Tape Cell}
    {m1 m2 : Store Tape Cell} {w : ℕ}
    (hLocal : NarrowWideFactorMountCm.scan.Exec s1 s2 w)
    (hStart : ∀ p, s1 p = m1 (CofinalWinningMixedDriverCm.factorAt p))
    (hEnd : ∀ p, s2 p = m2 (CofinalWinningMixedDriverCm.factorAt p))
    (hOther : ∀ p, (∀ q, p ≠ CofinalWinningMixedDriverCm.factorAt q) → m1 p = m2 p) :
    scan.Exec m1 m2 w := by
  have hinj : ∀ a b : CofinalWinningDriverCm.Finish, finishPort a = finishPort b → a = b := by
    intro a b h
    have h1 := finish.forward a (finishPort b) (congrArg some h)
    have h2 := finish.forward b (finishPort b) rfl
    exact Option.some.inj (h1.symm.trans h2)
  let d1 : Store NarrowWideDirectRecoveryCm.Tape Cell := fun p => m1 (finishPort (.inr p))
  let d2 : Store NarrowWideDirectRecoveryCm.Tape Cell := fun p => m2 (finishPort (.inr p))
  have h1 : (stage3FactorLink.subcall NarrowWideFactorMountCm.scan).Exec
      d1 d2 w := by
    refine stage3FactorLink.subrun hLocal hStart hEnd ?_
    rintro (p | p) hoff
    · cases (hoff.symm.trans (stage3FactorLink.forward p (.inl p) rfl))
    · apply hOther (finishPort (.inr (.inr p)))
      intro q heq
      cases Sum.inr.inj (hinj _ _ heq)
  let f1 : Store CofinalWinningDriverCm.Finish Cell := fun p => m1 (finishPort p)
  let f2 : Store CofinalWinningDriverCm.Finish Cell := fun p => m2 (finishPort p)
  have h2 : (stage3DriverLink.subcall (stage3FactorLink.subcall NarrowWideFactorMountCm.scan)).Exec
      f1 f2 w := by
    refine stage3DriverLink.subrun h1 (fun _ => rfl) (fun _ => rfl) ?_
    rintro (p | p) hoff
    · apply hOther (finishPort (.inl p))
      intro q heq
      cases hinj _ _ heq
    · cases (hoff.symm.trans (stage3DriverLink.forward p (.inr p) rfl))
  refine finish.subrun h2 (fun _ => rfl) (fun _ => rfl) ?_
  intro p hoff
  apply hOther p
  intro q heq
  subst heq
  cases (hoff.symm.trans (finish.forward (.inr (.inl q))
    (CofinalWinningMixedDriverCm.factorAt q) rfl))

/-- Stage 3 `scan1` early-factor shortcut: produces `Draw.Runs` from `landing` ready for
`Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs`. -/
theorem stage3_scan1_factor_early_runs
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mWide mScan1 : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cPrep cWide : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep wWide wScan1 N d : ℕ}
    (hsrc_x : start .x = Compact.bin N)
    (safe : BitXHeap.Safe N d)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec)
    (lo hi M : ℕ) (rows : List (Record N))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep cPrep wPrep)
    (hWide : wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : scan.Exec mWide mScan1 wScan1)
    (hFound1 : found (peek mScan1) = true)
    (hPub : ∀ i, mScan1 (Sum.inl i) = Compact.output N (some d) i) :
    let land := CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block start outPriv
    ∃ (state : Store (Full checked) Cell) (sw : ℕ),
      sw ≤ Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcreteRunsFromLandingCm.startMaxLen start)
        (Wave3GConcreteRunsFromLandingCm.privMaxLen outPriv)
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 + (1 + 2))) + 2) + 1 +
                ((tape T.nil).length + 2)))) + 2)) ∧
      (∀ i, state (Sum.inl i) = Compact.output N (some d) i) ∧
      Draw.Runs checked.raw.rule land.pc land.store checked.raw.done state
        (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ (cPrep ++ cWide)) sw :=
  Wave3GConcreteEarlyShortcutCm.stage3_scan1_factor_runs
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    start outPriv hsrc_x safe hFirst hGrouped hPrelude hMain hCont hRec
    lo hi M rows fits read absent hPrep hWide hScan1 hFound1 hPub

/-- When `scan1` finds no factor, run `installDemand` (`mirrorMain.seq install`) followed
by `CofinalOddNarrowRunCm.block`, with exact algebraic work and fair-stream coverage. -/
theorem stage3_install_and_narrow_exec {N : ℕ}
    (mScan1 : Store Tape Cell) (lo hi room : ℕ)
    (rs : List (WideNarrowReceiptCm.Receipt N))
    (maskFree : mScan1 CofinalPostNarrowRulesCm.maskReceipt = [])
    (raw : (CofinalWidePortsMountCm.write mScan1 CofinalPostNarrowRulesCm.maskReceipt
      (mScan1 CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.rawSource =
      (batch WideNarrowReceiptCm.Receipt.signed rs).reverse)
    (ctx : (CofinalWidePortsMountCm.write mScan1 CofinalPostNarrowRulesCm.maskReceipt
      (mScan1 CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.contextSource =
      tape (BandLowerDependenciesCm.bounds lo hi))
    (fit : ∀ r ∈ rs, (WideNarrowHistoryCm.Job.mk lo hi r).room ≤ room)
    (narrow : CofinalOddNarrowReachedClockCm.Reach)
    (hNarrowIn : narrow.input =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write mScan1 CofinalPostNarrowRulesCm.maskReceipt
          (mScan1 CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output lo hi rs).reverse ++
          (CofinalWidePortsMountCm.write mScan1 CofinalPostNarrowRulesCm.maskReceipt
            (mScan1 CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.ledger)) :
    let mMir := CofinalWidePortsMountCm.write mScan1 CofinalPostNarrowRulesCm.maskReceipt
      (mScan1 CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output lo hi rs).reverse ++ mMir CofinalWideFirstHistoryCm.ledger)
    let wMir := 3 * (mScan1 CofinalPostNarrowRulesCm.historyReceipt).length + 4
    let wInst := CofinalWideUniformDemandAppendCm.cost lo hi room rs
    (CofinalWideFirstMixedCm.installDemand.draw.seq CofinalOddNarrowRunCm.block).Exec
      mScan1 (CofinalOddNarrowRunCm.returned mInst (CofinalOddNarrowReachedClockCm.done narrow))
      (narrow.front ++ narrow.tail)
      ((wMir + 1 + wInst) + 1 + CofinalOddNarrowReachedClockCm.work narrow) ∧
      Draw.Covers narrow.fair 0 (narrow.front ++ narrow.tail) := by
  intro mMir mInst wMir wInst
  have hMir : mirrorMain.Exec mScan1 mMir wMir :=
    CofinalPostNarrowRulesCm.main_mirrored mScan1 maskFree
  have hInst : install.Exec mMir mInst wInst :=
    CofinalWideFirstHistoryCm.extended lo hi room rs mMir raw ctx fit
  have hDem : CofinalWideFirstMixedCm.installDemand.Exec mScan1 mInst (wMir + 1 + wInst) :=
    hMir.seq hInst
  obtain ⟨hNar, hCov⟩ := CofinalOddNarrowReachedClockCm.reached narrow
  rw [hNarrowIn] at hNar
  exact ⟨by simpa only [List.nil_append] using hDem.draw.seq hNar, hCov⟩

/-- Stage 3 `scan2` early-factor shortcut: produces `Draw.Runs` from `landing` ready for
`Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs`. -/
theorem stage3_scan2_factor_early_runs
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mWide mScan1 mNar mScan2 : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cPrep cWide cNar : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep wWide wScan1 wNar wScan2 N d : ℕ}
    (hsrc_x : start .x = Compact.bin N)
    (safe : BitXHeap.Safe N d)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec)
    (lo hi M : ℕ) (rows : List (Record N))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep cPrep wPrep)
    (hWide : wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : scan.Exec mWide mScan1 wScan1)
    (hFound1 : found (peek mScan1) = false)
    (hNar : (CofinalWideFirstMixedCm.installDemand.draw.seq CofinalOddNarrowRunCm.block).Exec
      mScan1 mNar cNar wNar)
    (hScan2 : scan.Exec mNar mScan2 wScan2)
    (hFound2 : found (peek mScan2) = true)
    (hPub : ∀ i, mScan2 (Sum.inl i) = Compact.output N (some d) i) :
    let land := CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block start outPriv
    ∃ (state : Store (Full checked) Cell) (sw : ℕ),
      sw ≤ Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcreteRunsFromLandingCm.startMaxLen start)
        (Wave3GConcreteRunsFromLandingCm.privMaxLen outPriv)
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 +
                ((wNar + 1 + (wScan2 + 1 + (1 + 2))) + 2))) + 2) + 1 +
                ((tape T.nil).length + 2)))) + 2)) ∧
      (∀ i, state (Sum.inl i) = Compact.output N (some d) i) ∧
      Draw.Runs checked.raw.rule land.pc land.store checked.raw.done state
        (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ (cPrep ++ (cWide ++ cNar))) sw :=
  Wave3GConcreteEarlyShortcutCm.stage3_scan2_factor_runs
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    start outPriv hsrc_x safe hFirst hGrouped hPrelude hMain hCont hRec
    lo hi M rows fits read absent hPrep hWide hScan1 hFound1 hNar hScan2 hFound2 hPub

/-- `Rate a` for `installDemand` work (`wMir + 1 + CofinalWideUniformDemandAppendCm.cost`). -/
theorem stage3_installDemand_work_rate {X : ℕ → Type} {a : ℝ}
    (histLen lo hi room : Cost X)
    (rs : ∀ N, X N → List (WideNarrowReceiptCm.Receipt N))
    (histRate : Rate a histLen)
    (bytesRate : Rate a (fun N x => (batch WideNarrowReceiptCm.Receipt.signed (rs N x)).length))
    (outRate : Rate a (fun N x => (WideNarrowHistoryCm.output (lo N x) (hi N x) (rs N x)).length))
    (countRate : Rate a (fun N x => (rs N x).length))
    (ctxRate : Rate 0 (fun N x => (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x))).length))
    (roomRate : Rate 0 room) :
    Rate a (fun N x =>
      (3 * histLen N x + 4) + 1 +
        CofinalWideUniformDemandAppendCm.cost (lo N x) (hi N x) (room N x) (rs N x)) := by
  have hFeeRate : Rate 0 (fun N x => CofinalWideUniformHistoryCm.writer.fee (room N x)) :=
    CofinalWideUniformHistoryCm.writer.fee_rate roomRate
  have hWalk : Rate a (fun N x =>
      Walk.price CofinalWideUniformHistoryCm.writer.code
        (CofinalWideUniformHistoryCm.writer.fee (room N x)) (rs N x).length) :=
    Walk.price_rate CofinalWideUniformHistoryCm.writer.code hFeeRate countRate
  have hCtxA : Rate a (fun N x => (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x))).length) :=
    ctxRate.widen histRate.sign
  have hSum := (((((Rate.c 3).left histRate).add ((Rate.c 4).left bytesRate)).add
    ((Rate.c 4).left hCtxA)).add (hWalk.add outRate)).add ((Rate.c 30).widen histRate.sign)
  exact hSum.mono (Eventually.of_forall fun N x => by
    dsimp only [CofinalWideUniformDemandAppendCm.cost]
    omega)

/-- Explicit `Rate` bound strictly below `2 * (B privateRates : ℝ)` for the combined
Stage 3 `installDemand` + Odd-Narrow + `scan2` work (and strict room below the scheduled
clock coefficient via `Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds`). -/
theorem stage3_narrow_work_rate_lt_two_private {X : ℕ → Type}
    (privateRates : Parameters) {a : ℝ} (ha : a < 2 * (B privateRates : ℝ))
    {wInst wScan2 : Cost X}
    (reaches : ∀ N, X N → CofinalOddNarrowReachedClockCm.Reach)
    (instRate : Rate a wInst)
    (frontRate : Rate a (fun N x => (reaches N x).frontWork))
    (tailRate : Rate a (fun N x => (reaches N x).tailWork))
    (handoffRate : Rate a (fun N x => CofinalOddNarrowCostCm.handoffFee (reaches N x).first))
    (transferRate : Rate a (fun N x =>
      CofinalOddNarrowCostCm.finalFee (CofinalOddNarrowReachedClockCm.done (reaches N x))))
    (scan2Rate : Rate a wScan2) :
    a < 2 * (B privateRates : ℝ) ∧
    Rate a (fun N x => wInst N x + 1 + CofinalOddNarrowReachedClockCm.work (reaches N x) + 1 + wScan2 N x) := by
  have hNar := CofinalOddNarrowReachedClockCm.rate reaches frontRate tailRate handoffRate transferRate
  have hOne : Rate a (fun _ _ => (1 : ℕ)) := (Rate.c (X := X) 1).widen instRate.sign
  exact ⟨ha, (((instRate.add hOne).add hNar).add hOne).add scan2Rate⟩

/-- Full non-early Stage 2 + Stage 3 + Stage 4 execution composition from `landing`,
combining `stage2_mainRest_exec`, `stage2_receipt_mount_exec`, `stage2_no_factor_trim_and_prep_exec`,
`stage3_wideRun_exec`, `stage3_install_and_narrow_exec`, and `WideNarrowTrace` into a
`Draw.Runs` from `landing` returning `Compact.output N answer`. -/
theorem stage23_non_early_runs_of_stages
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mEnd : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cPrep : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep N : ℕ}
    {answer : Option ℕ}
    (hsrc_x : start .x = Compact.bin N)
    (safe : ∀ d, answer = some d → BitXHeap.Safe N d)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec)
    (lo hi M : ℕ) (rows : List (Record N))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep cPrep wPrep)
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mPrep mEnd)
    (hPub : ∀ i, mEnd (.inl i) = Compact.output N answer i) :
    let land := CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block start outPriv
    let wBody := Wave3GConcreteG2PostMainCm.wideNarrowWork wnTr
    let cBody := Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr
    ∃ (state : Store (Full checked) Cell) (sw : ℕ),
      sw ≤ Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcreteRunsFromLandingCm.startMaxLen start)
        (Wave3GConcreteRunsFromLandingCm.privMaxLen outPriv)
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + wBody) + 2) + 1 + ((tape T.nil).length + 2)))) + 2)) ∧
      (∀ i, state (Sum.inl i) = Compact.output N answer i) ∧
      Draw.Runs checked.raw.rule land.pc land.store checked.raw.done state
        (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ (cPrep ++ cBody)) sw := by
  intro land wBody cBody
  let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
  let next := (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).seq
    (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block)
  have hBody : (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block).Exec
      mPrep mEnd cBody wBody := wnTr.body_exec
  have hNext : next.Exec mRec mEnd (cPrep ++ cBody) (wPrep + 1 + wBody) := hPrep.seq hBody
  have hNone := CofinalWideFirstMainFactorMountCm.none next mRec mEnd lo hi M rows fits read
    absent hNext
  have hAfter : (CofinalOversampledWideFirstCoreCm.afterMain
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      mS mEnd (cPrep ++ cBody)
      (wRec + 1 +
        ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
          (((wPrep + 1 + wBody) + 2) + 1 + ((tape T.nil).length + 2)))) := by
    simpa only [CofinalOversampledWideFirstCoreCm.afterMain, List.nil_append] using
      hRec.draw.seq hNone
  have hRest : (CofinalOversampledWideFirstCoreCm.rest
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      mS mEnd (cPrep ++ cBody)
      ((wRec + 1 +
        ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
          (((wPrep + 1 + wBody) + 2) + 1 + ((tape T.nil).length + 2)))) + 2) :=
    Draw.Block.choose_yes (cond := canContinue) hCont hAfter
  exact Wave3GConcreteRunsFromLandingCm.landing_runs_of_stages
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    start outPriv hsrc_x safe hFirst hGrouped hPrelude hMain hRest hPub

/-! ### Section 4. Non-Short Tag & `32 * units (B privateRates) N ≤ l.count` from `¬ auxFaultOf` -/

/-- From `¬ auxFaultOf` (`¬ commutedWideBad` and `anyBandMiss = false`) together with
`CofinalWideFirstMeasuredBranchCm.native` and `CofinalWideFirstErasureLawCm.reached_leaf`,
prove that:
1. the solver tag is NOT `[Exit.short.tag]`,
2. `32 * LatePrivateCutoffs.units (B privateRates) N ≤ l.count`, and
3. every narrow band reader returned `false`. -/
theorem stage3_not_short_and_quota
    {E : Type} {raw fuel N kFam : ℕ} [NeZero N] {μ : Type}
    (privateRates : Parameters)
    (pfx : E × (Fin raw → E) → FairStoppedSuffix.Reader μ)
    (widePool : FairStoppedSuffix.Reader (Option (RelaxedDispatchCm.Mount N)))
    (midStep : E × (Fin raw → E) → μ → FairStoppedSuffix.Reader μ)
    (good : E × (Fin raw → E) → μ → μ → Prop)
    (mainOf : E × (Fin raw → E) → μ → μ → List (Record N))
    (occurrence ordinal lower top : ℕ)
    (nextLeaf : E × (Fin raw → E) → μ → μ → RelaxedDispatchCm.Mount N →
      List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word) →
      FairStoppedSuffix.Reader CofinalWideFirstErasureCm.Leaf)
    (admitA : E × (Fin raw → E) → μ → Prop)
    (narrowMiss : CofinalIdealWinningFloorCm.Seeded E raw fuel → Prop)
    (m : ℕ)
    (rsN : E × (Fin raw → E) → μ → Fin m → FairStoppedSuffix.Reader Bool)
    (x : CofinalIdealWinningFloorCm.Seeded E raw fuel)
    (hnot : ¬ Wave3GConcreteAuxAndSparseWiringCm.auxFaultOf
      (Wave3GConcreteWideCommutedStageCm.commutedWideBad pfx widePool midStep good mainOf
        occurrence ordinal lower top (LatePrivateCutoffs.units (B privateRates) N) nextLeaf admitA)
      narrowMiss x)
    (a : μ) (mid1 : List Bool)
    (hpfx : (pfx (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid1))
    (hadmitA : admitA (x.1, x.2.1) a)
    (c : RelaxedDispatchCm.Mount N) (mid2 : List Bool)
    (hwide : widePool.read mid1 = some (some c, mid2))
    (mm : μ) (mid3 : List Bool)
    (hmid : (midStep (x.1, x.2.1) a).read mid2 = some (mm, mid3))
    (hgood : good (x.1, x.2.1) a mm)
    (outs : List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word))
    (mid4 : List Bool)
    (hqueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
        (mainOf (x.1, x.2.1) a mm))).read mid3 = some (outs, mid4))
    (F : NativeMixedLedger.Family N kFam) (f : T)
    (l : Ledger N) (caps : PrivateMixedRationalTailCm.Caps) (budget q : ℕ)
    (positive : 0 < q) (seed : ZMod N)
    (slots : List (ResidentRecipeQueueCm.Source N kFam F f))
    (fair : Stream) (cursor : ℕ)
    (narrowCerts : List PrivateCompletionMaskCm.Certificate)
    (report : List Bool) (rem : List Bool)
    (hnext : (nextLeaf (x.1, x.2.1) a mm c outs).read mid4 =
      some (⟨narrowCerts, report, l.count⟩, rem))
    (bitsN remN : List Bool)
    (hmiss : (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN (x.1, x.2.1) a)).read bitsN =
      some (false, remN))
    (out : Store PrivateMixedDriverTailCm.Tape Cell)
    (tag : out PrivateMixedDriverTailCm.tagAt =
      [(chosen l caps budget q positive seed slots fair cursor).tag])
    (price : q ≤ 32 * LatePrivateCutoffs.units (B privateRates) N)
    (clear : ¬ LaterBandTargetLatchCm.missed report)
    (complete : ∀ p ∈ (CappedPrivateDescendantDemandCm.requests lower
        (FifthOwnRationalPopulation.rationalCutoff N) (mainOf (x.1, x.2.1) a mm)).flatten,
      p ≤ top → PrivateCompletionMaskCm.covered narrowCerts p = true)
    (noFactor : ¬ WideReachedQueueBookCm.foundFactor outs)
    {before model : Store WideQualifiedMaskCm.Port Cell} {liveWork modelWork : ℕ}
    (erased : WideErasureUseCm.block.Exec before l.resident.erasure liveWork)
    (measured : WideErasureUseCm.block.Exec before model modelWork)
    (mask : model WideQualifiedMaskCm.maskPort = BitTape.bits
      (SuccessfulDescendantMaskCm.mask (mainOf (x.1, x.2.1) a mm)
        (WideCompletionGateCm.qualified report
          (CofinalWideFirstErasureCm.wideCerts
            (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
              (mainOf (x.1, x.2.1) a mm))
            occurrence ordinal outs)
          narrowCerts)
        lower (FifthOwnRationalPopulation.rationalCutoff N))) :
    out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag] ∧
    32 * LatePrivateCutoffs.units (B privateRates) N ≤ l.count ∧
    (∃ mid : Fin m → List Bool,
      (∀ i : Fin m, ∃ rem_i, (rsN (x.1, x.2.1) a i).read (mid i) = some (false, rem_i)) ∧
      (m = 0 → remN = bitsN)) := by
  obtain ⟨hNoFail, hBands⟩ :=
    Wave3GConcreteAuxAndSparseWiringCm.not_auxFaultOf_unpack
      pfx widePool midStep good mainOf occurrence ordinal lower top
      (LatePrivateCutoffs.units (B privateRates) N) nextLeaf admitA narrowMiss m rsN x hnot
      a mid1 hpfx hadmitA c mid2 hwide mm mid3 hmid hgood outs mid4 hqueue
      ⟨narrowCerts, report, l.count⟩ rem hnext bitsN remN hmiss
  have hNotShort : out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag] := by
    intro hShort
    exact hNoFail (CofinalWideFirstMeasuredBranchCm.native F f l caps budget q positive seed
      slots fair cursor (mainOf (x.1, x.2.1) a mm)
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
        (mainOf (x.1, x.2.1) a mm))
      occurrence ordinal lower top (FifthOwnRationalPopulation.rationalCutoff N)
      (32 * LatePrivateCutoffs.units (B privateRates) N)
      outs narrowCerts report out tag hShort price clear complete noFactor erased measured mask)
  have hCount : 32 * LatePrivateCutoffs.units (B privateRates) N ≤ l.count := by
    by_contra hlt
    have hlt' : l.count < 32 * LatePrivateCutoffs.units (B privateRates) N :=
      Nat.lt_of_not_ge hlt
    have hMaskEq := (CofinalWideFirstMeasuredBranchCm.same_measure l erased measured).1.trans mask
    exact hNoFail (CofinalWideFirstErasureLawCm.reached_leaf l (mainOf (x.1, x.2.1) a mm)
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
        (mainOf (x.1, x.2.1) a mm))
      occurrence ordinal lower top (FifthOwnRationalPopulation.rationalCutoff N)
      (32 * LatePrivateCutoffs.units (B privateRates) N)
      outs narrowCerts report clear complete hMaskEq hlt' noFactor)
  exact ⟨hNotShort, hCount, hBands⟩

/-! ### Section 5. Fibre-Invariance Agreement Across `t : Fibre x.1 (endpointClasses x.1 x.2.1)` -/

/-- Stage 2 fibre invariance: when `x.1` and every fibre slot have unit norm, every
fibre member `t : Fibre x.1 (endpointClasses x.1 x.2.1)` completes `screens` on the
exact same unread suffix `afterA` with the same `observed` private prefix, so its
capped Main rows agree publicly (`List.Forall₂ PublicRow`) and produce the exact same
`MainJoinedSignedDriverCm.readRows` reader (hence identical Main coins and receipts). -/
theorem stage23_fibre_main_reader_agree
    {u v raw k : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (start : Classes u v) (draws : Fin raw → Classes u v)
    (a afterA : List Bool) (hA : CofinalPrivateHistoryPlanCm.History)
    (hreadA : (CofinalIdealPrivatePrefixCm.screens rh cg
      (classEquiv.symm start) (fun i => classEquiv.symm (draws i))
      CofinalPrivateHistoryPlanCm.empty).read a = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical start).norm : RamifiedTranslation.A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      start * T ^ 2 = start * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : RamifiedTranslation.A u v))
    (cap lo hi : ℕ) (c : Plan (u * v)) (s : Setting k (u * v))
    (xsA : List (Row (u * v)))
    (hCapA : xsA.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap) :
    ∀ t : Fibre start (endpointClasses start draws),
      ∃ hT,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm start) (fun i => classEquiv.symm (t i).val)
          CofinalPrivateHistoryPlanCm.empty).read a = some (.complete hT, afterA) ∧
        ReachedNarrowCRTPrivatePrefixCm.observed hT =
          ReachedNarrowCRTPrivatePrefixCm.observed hA ∧
        (∀ i : Fin raw, ∃ r : ReachedCRTCompactCm.Captured start t, r.slot = i) ∧
        ∀ (xsT : List (Row (u * v))),
          xsT.map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap →
          List.Forall₂ ReachedNarrowCRTMainTranscriptCm.PublicRow xsA xsT ∧
          MainJoinedSignedDriverCm.readRows c s lo hi 0 xsA =
            MainJoinedSignedDriverCm.readRows c s lo hi 0 xsT := by
  let anchor : Fibre start (endpointClasses start draws) :=
    fun i => ⟨draws i, by simp [KalaiCompositeRow.canonical_represents, endpointClasses]⟩
  have hmatch : ∀ (t' : Fibre start (endpointClasses start draws)) (i : Fin raw)
      (rA : PrivateChronological.Row (u * v)),
      BitTape.Private.Endpoint.result (classEquiv.symm start) (classEquiv.symm (draws i)) =
        .accepted rA →
      ∃ rT, BitTape.Private.Endpoint.result (classEquiv.symm start) (classEquiv.symm (t' i).val) =
        .accepted rT ∧ rT.endpoint = rA.endpoint := by
    intro t' i rA hrA
    have heq : start * (t' i).val ^ 2 = start * (draws i) ^ 2 := by
      simpa only [KalaiCompositeRow.canonical_represents, Function.comp_apply,
        endpointClasses] using (t' i).property
    exact Wave3GConcreteFibreEndpointMatchCm.fibre_endpoint_match_of_units
      start (endpointClasses start draws) anchor t' hunit i (hnoEarlySlot i (t' i).val heq) rA hrA
  intro t
  obtain ⟨⟨hT, hreadT, hobs⟩, hcap⟩ :=
    Wave3GConcreteFibreCompleteBridgeCm.fibre_all_complete_and_captured
      rh cg start draws a afterA hA hreadA hmatch t
  refine ⟨hT, hreadT, hobs, hcap, ?_⟩
  intro xsT hCapT
  have hPubRows := ReachedNarrowCRTMainInputAgreementCm.capped_rows hobs.symm cap hCapA hCapT
  exact ⟨hPubRows, ReachedNarrowCRTMainInputAgreementCm.native c s lo hi hPubRows 0⟩

/-- Stage 3 Narrow history public-shell fibre invariance: two Narrow history carriers
satisfying `ReachedNarrowCRTHistoryPublicCm.Agree` replay the exact same width + shell
execution with identical coins and produce identical public band outputs (`sourceAt`,
`ordinaryAt`) entering Stage 4. -/
theorem stage23_fibre_narrow_shells_agree
    {a b : Store NarrowHistoryShellMountCm.Tape Cell}
    {N : ℕ} {w : CompactSourceTemplateCm.Window} {wa wb : ℕ}
    (publicInput : ReachedNarrowCRTHistoryPublicCm.Agree a b)
    (runA : NarrowHistoryWidthMountCm.block.Exec
      (ReachedNarrowCRTHistoryPublicCm.initialized a N w)
      (ReachedNarrowCRTHistoryPublicCm.widened a N w) wa)
    (runB : NarrowHistoryWidthMountCm.block.Exec
      (ReachedNarrowCRTHistoryPublicCm.initialized b N w)
      (ReachedNarrowCRTHistoryPublicCm.widened b N w) wb)
    {out : Store NarrowHistoryShellMountCm.Band Cell} {coins : List Bool} {work : ℕ}
    (shell : NarrowBandShellsCm.block.Exec
      (ReachedNarrowCRTHistoryPublicCm.project (ReachedNarrowCRTHistoryPublicCm.widened a N w))
      out coins work) :
    let outA := ReachedNarrowCRTHistoryPublicCm.finished
      (ReachedNarrowCRTHistoryPublicCm.widened a N w) out
    let outB := ReachedNarrowCRTHistoryPublicCm.finished
      (ReachedNarrowCRTHistoryPublicCm.widened b N w) out
    (NarrowHistoryWidthMountCm.block.draw.seq NarrowHistoryShellMountCm.planned).Exec
      (ReachedNarrowCRTHistoryPublicCm.initialized a N w) outA coins (wa + 1 + work) ∧
    (NarrowHistoryWidthMountCm.block.draw.seq NarrowHistoryShellMountCm.planned).Exec
      (ReachedNarrowCRTHistoryPublicCm.initialized b N w) outB coins (wb + 1 + work) ∧
    (∀ p, outA (NarrowHistoryShellMountCm.port p) = outB (NarrowHistoryShellMountCm.port p)) ∧
    outA (.inl NarrowHistoryBulkInputCm.sourceAt) =
      outB (.inl NarrowHistoryBulkInputCm.sourceAt) ∧
    outA (.inl NarrowHistoryBulkInputCm.ordinaryAt) =
      outB (.inl NarrowHistoryBulkInputCm.ordinaryAt) ∧
    ∀ i, ¬ ReachedNarrowCRTHistoryPublicCm.visible i → outA i = a i ∧ outB i = b i := by
  intro outA outB
  obtain ⟨hA, hB, hPort, hHidden⟩ :=
    ReachedNarrowCRTHistoryPublicCm.width_shells runA runB publicInput shell
  obtain ⟨hSrc, hOrd⟩ :=
    ReachedNarrowCRTHistoryPublicCm.shell_inputs
      (ReachedNarrowCRTHistoryPublicCm.widened a N w)
      (ReachedNarrowCRTHistoryPublicCm.widened b N w) out
  exact ⟨hA, hB, hPort, hSrc, hOrd, hHidden⟩

/-- Master Stage 2+3 fibre-invariance package entering Stage 4: for any non-early fibre
member `t : Fibre start ends`, combining public Main/Wide/Narrow agreement yields
`ReachedNarrowCRTPublicCm.Common reference ledger`, identical unread coin cursor
(`Draw.Covers fair cursor (sparseCoins reference.records reference.count commonFair commonCursor)`),
and trimmed CRT alignment (`Aligned start t (sharedAddress base cap flags) ledger`). -/
theorem stage23_fibre_common_and_cursor
    {u v raw base cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {start : Classes u v} {ends : Fin raw → Classes u v}
    (t : Fibre start ends)
    (reference ledger : Ledger (u * v))
    (mainField : reference.windows.field = ledger.windows.field)
    (mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
      ReachedNarrowCRTMainTranscriptCm.observed ledger.original)
    (mask : reference.resident.erasure WideQualifiedMaskCm.maskPort =
      ledger.resident.erasure WideQualifiedMaskCm.maskPort)
    (rules : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
        reference.resident.narrow =
      WideCompletionGateCm.eligible ledger.report ledger.resident.wide ++
        ledger.resident.narrow)
    (probes : reference.resident.probes.tree = ledger.resident.probes.tree)
    (commonFair fair : Stream) (commonCursor cursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair)
    {ss : List (ReachedRow (u * v))}
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t base cap ss)
    (flags : List Bool) (sameFlags : src.flags = flags)
    (hsub : ledger.original.Sublist ss) :
    ReachedNarrowCRTPublicCm.Common reference ledger ∧
    Draw.Covers fair cursor
      (DescendantExpandedSparseCm.sparseCoins reference.records reference.count
        commonFair commonCursor) ∧
    Nonempty (ReachedNarrowCRTSelectionCm.Aligned start t
      (ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags) ledger) ∧
    ∀ r ∈ ledger.origins, ∃ i ∈ (Finset.univ : Finset (Fin raw)),
      i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags r.index :=
  ⟨ReachedNarrowCRTCommonMountCm.reached mainField mainRows mask rules probes,
   ReachedNarrowCRTMemberMountCm.same_packet reference fair commonFair cursor commonCursor suffix,
   ⟨Wave3GConcreteTrimmedAlignmentCm.aligned_of_sublist src flags sameFlags ledger hsub⟩,
   Wave3GConcreteTrimmedAlignmentCm.present_of_sublist src flags sameFlags ledger hsub⟩

end Wave3GConcreteStages23ExecCm

#print axioms Wave3GConcreteStages23ExecCm.stage2_mainRest_exec
#print axioms Wave3GConcreteStages23ExecCm.stage2_mainRest_exec_clearD
#print axioms Wave3GConcreteStages23ExecCm.stage2_paid_scheduler_exec
#print axioms Wave3GConcreteStages23ExecCm.stage2_main_row_sum_rate
#print axioms Wave3GConcreteStages23ExecCm.stage2_main_work_rate
#print axioms Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec
#print axioms Wave3GConcreteStages23ExecCm.stage2_main_factor_early_runs
#print axioms Wave3GConcreteStages23ExecCm.stage2_no_factor_trim_and_prep_exec
#print axioms Wave3GConcreteStages23ExecCm.stage2_scanFee_rate
#print axioms Wave3GConcreteStages23ExecCm.stage2_trim_work_rate
#print axioms Wave3GConcreteStages23ExecCm.stage2_postMain_rates
#print axioms Wave3GConcreteStages23ExecCm.stage3_wideRun_exec
#print axioms Wave3GConcreteStages23ExecCm.stage3_wide_prefix_rate_room
#print axioms Wave3GConcreteStages23ExecCm.stage3_scan_exec
#print axioms Wave3GConcreteStages23ExecCm.stage3_scan1_factor_early_runs
#print axioms Wave3GConcreteStages23ExecCm.stage3_install_and_narrow_exec
#print axioms Wave3GConcreteStages23ExecCm.stage3_scan2_factor_early_runs
#print axioms Wave3GConcreteStages23ExecCm.stage3_installDemand_work_rate
#print axioms Wave3GConcreteStages23ExecCm.stage3_narrow_work_rate_lt_two_private
#print axioms Wave3GConcreteStages23ExecCm.stage23_non_early_runs_of_stages
#print axioms Wave3GConcreteStages23ExecCm.stage3_not_short_and_quota
#print axioms Wave3GConcreteStages23ExecCm.stage23_fibre_main_reader_agree
#print axioms Wave3GConcreteStages23ExecCm.stage23_fibre_narrow_shells_agree
#print axioms Wave3GConcreteStages23ExecCm.stage23_fibre_common_and_cursor
