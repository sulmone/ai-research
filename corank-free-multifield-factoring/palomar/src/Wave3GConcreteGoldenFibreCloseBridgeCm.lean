/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenFibreMemberCm
public import Wave3GConcreteGoldenStage4ViewBridgeCm
public import Wave3GConcreteGoldenWideExecBridgeCm
public import Wave3GConcreteGoldenStage1BridgeCm
public import Wave3GConcreteGoldenOddNarrowReachCm
public import Wave3GConcreteGoldenPostScan2WorkCm
public import Wave3GConcreteGoldenDriverWorkCm
public import Batteries.Tactic.OpenPrivate
public import CofinalWinningMixedCm
import all CofinalWinningMixedCm
public import CofinalDriverLayoutCm
import all CofinalDriverLayoutCm
public import CofinalWinningRecoveryBootCm
public import CofinalMixedEndLiveCm
import all CofinalMixedEndLiveCm
public import PrivateMixedErasureDriverCm
import all PrivateMixedErasureDriverCm
public import PrivateMixedRecoveryTailCm
import all PrivateMixedRecoveryTailCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all CofinalWinningDriverCm
import all CofinalOddNarrowRunCm
import all PrivateThenSetupCm
import all Wave3GConcreteGoldenOddNarrowReachCm
import all RelaxedTerminalReaderCm
import all Wave3GConcreteGoldenExecInstCm_draft

public section

/-! Turn-key Stage-3-to-Stage-4 fibre closure bridge:
1. Evaluates EVERY port of `mMix := fun p => (CofinalMixedInstallExecCm.installed flds uIn) (.inl p)`
   against `CofinalNativeResumeCm.view mMix` after the Bug #6 A1 scalar-seed boot patch
   (`CofinalWinningMeasuredBootCm.seedSource` -> `Pick.Scalar.num N.size seedA`),
2. Discharges ALL 4 remaining port checks (`hMaskBandZero`, `hGateBlank`, `hErasureScratch`,
   and all 28/28 ports of `hDriverMatch`) of `viewEqExact_of_port_checks` completely,
3. Wires `Stage1BridgeData`, `multiRulesAndRecipes_exec_from_oddNarrow`,
   `buildPostScan2SnapshotAndTraces`, `nStoreOfMix_certs_of_oddNarrow`, `maskStoreOfMix_sameBand`,
   `viewEqExact_of_mMix`, and `driverExec_of_wire_uniform` into `FibreReplayMemberInputs`,
   exporting the single 1-call builder `buildMemberOfAndAnchorEq` delivering BOTH
   `Stage34ExecInstBundle.memberOf` and `Stage34ExecInstBundle.anchorLedgerEq`! -/
noncomputable section
namespace Wave3GConcreteGoldenFibreCloseBridgeCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitTape.TreeIO (tape state width)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalIdealWinningFloorCm (Seeded)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open PrivateChronological (canonPair)
open RamifiedTranslation
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GRealizedCRTViewCm (selfFibre)
open NativeMixedLedger (Family FieldSlot)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridRunCm (Ready Paid desk fuel)
open PrivateMixedDriverTailCm (Ledger Exit chosen drawBits)
open ReachedBandPrivateDriverCm (Bands compactAt tagAt bandFailure erasureBand)
open ReachedNarrowCRTPublicCm (Common)
open ReachedNarrowCRTSelectionCm (Aligned)
open CofinalWinningDriverCm (Tape finishPort)
open CofinalWinningMixedCm (Full FieldTrace packetAt residentAt)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed withContexts withRadix withScalar booted cleared withOrdinals)
open CofinalMixedInstallBuffersCm (write at_write away)
open CofinalMixedInstallJunctionsCm (call_aside context_exact bootView)
open CofinalOversampleProductionObservedCm (source privateOut)
open Wave3GConcreteOpeningWiringCm (nMain nWide nGrp SetupOpened)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStages23Cm (Stage23Executed)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost)
open Wave3GConcreteGoldenStage3InstCm (PostStage2Stage3Inputs afterNarrowRecipes)
open Wave3GConcreteGoldenStage4Cm (stage4TotalStagesWork)
open Wave3GConcreteGoldenStage4InstCm
  (concreteFamilyOfOpened concreteRecipeSlots concreteRecipeSlots_batch_eq_recipeTokens)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs projectedPayload project_call_exact
   concreteBodyOfOpened concreteCaps
   concreteSolverLimit concreteSolveFit concreteRecoveryLimit concreteRecoverFit)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   concreteCountCall buildStage4ConcreteLedger)
open Wave3GConcreteGoldenOddNarrowReachCm
  (TwoPassOddNarrowData buildOddNarrowReach)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData)
open Wave3GConcreteGoldenWideExecBridgeCm (mWideOfPrep)
open Wave3GConcreteGoldenStage4ViewBridgeCm
  (postScan2MirroredStore PostScan2SnapshotBundle
   stage3_postNarrow_preserves_stage1_ports
   multiRulesAndRecipes_exec_from_oddNarrow buildPostScan2SnapshotAndTraces
   scanScratchOfMix nStoreOfMix wideStoreOfMix oldBandOfMix maskStoreOfMix requestsStoreOfMix
   maskStoreOfMix_sameBand viewEqExact_of_port_checks nStoreOfMix_certs_of_oddNarrow
   driverExec_of_wire_uniform driverExec_of_wire_uniform_bounded)
open Wave3GConcreteGoldenFibreMemberCm
  (narrowScan2Store stage4TotalStagesWorkCap landingBill_stage4TotalStagesWork_le_cap
   FibreReplayMemberInputs
   buildExactMemberStage4Inputs_for_fibre buildExactMemberStage4Inputs_anchorLedgerEq)
open CofinalWinningMixedCm (pairAt callAt)
open private contextLink contextPort bootLink bootPort residentLink from CofinalWinningMixedCm
open private shared from CofinalDriverLayoutCm
open CofinalWinningRecoveryBootCm (publicAt)
open private raw_end from CofinalMixedEndLiveCm
open PrivateMixedErasureDriverCm (start)
open private producer from PrivateMixedErasureDriverCm
open private rationalAt scalarAt recipeAt productAt from PrivateMixedRecoveryTailCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40500
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 180000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 1. Seed Norm Bound & `mMix` Port Evaluation -/

/-- For every reduced form `I : KalaiClassLaw.Reduced (u * v)` with `2 < u` and `2 < v`,
its leading norm `I.a` satisfies `I.a < u * v`, so `(I.a : ZMod (u * v)).val = I.a`. -/
theorem reduced_a_lt_mul {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (I : KalaiClassLaw.Reduced (u * v)) :
    I.a < u * v := by
  have hu : 2 < u := Fact.out
  have hv : 2 < v := Fact.out
  have hN : 9 ≤ u * v := by nlinarith
  have hsq : I.a * I.a ≤ 4 * (u * v) := by
    have h0 : I.a ^ 2 ≤ 4 * (u * v) := by
      simpa [KalaiClassLaw.disc] using I.leading_square_bound
    simpa [pow_two] using h0
  nlinarith

/-- For any `startClass : Classes u v` (`2 < u`, `2 < v`), `(canonPair startClass).a < u * v`,
`((canonPair startClass).a : A u v).val = (canonPair startClass).a`, and projecting
`[false, true, false, false]` on `PrivateSharedBootCm.model ctx caps (classEquiv.symm startClass)`
recovers `num (canonPair startClass).a`. -/
theorem stage1_seed_properties {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (ctx : T) (caps : MainPrivateScreenScan.Caps) (startClass : Classes u v) :
    (canonPair startClass).a < u * v ∧
    ((canonPair startClass).a : A u v).val = (canonPair startClass).a ∧
    RunBandPlanCm.follow [false, true, false, false]
      (PrivateSharedBootCm.model ctx caps (classEquiv.symm startClass)) =
        num (canonPair startClass).a := by
  have hEq : (canonPair startClass).a = (classEquiv.symm startClass).a := by
    rw [PrivateChronological.canonPair_norm, KalaiCompositeRow.canonical_norm]
  have hLt : (canonPair startClass).a < u * v := hEq ▸ reduced_a_lt_mul (classEquiv.symm startClass)
  refine ⟨hLt, ?_, ?_⟩
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hLt]
  · rw [hEq]
    rfl

/-- Helper: `installed s x (.inl CofinalPostNarrowRulesCm.mixedAt) = tape x.resident.tree`. -/
theorem installed_raw_mixedAt (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    installed s x (.inl CofinalPostNarrowRulesCm.mixedAt) = tape x.resident.tree :=
  at_write _ _ _

/-- Helper: for any `p ≠ CofinalPostNarrowRulesCm.mixedAt`, `installed s x (.inl p)` equals
`cleared s x (.inl p)` (neither `withOrdinals`, `residentOut`, nor final `moved` touches `.inl p`). -/
theorem installed_raw_eq_cleared (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input)
    (p : Tape) (hp : p ≠ CofinalPostNarrowRulesCm.mixedAt) :
    installed s x (.inl p) = cleared s x (.inl p) := by
  have h1 : (.inl p : Full) ≠ .inl CofinalPostNarrowRulesCm.mixedAt := fun h => hp (Sum.inl.inj h)
  have h2 : (.inl p : Full) ≠ residentAt (.inl .x) := by nofun
  have h3 : ∀ i, residentAt i ≠ (.inl p : Full) := fun _ h => by cases h
  have hStep1 : installed s x (.inl p) = withOrdinals s x (.inl p) := by
    unfold installed CofinalMixedInstallBuffersCm.moved
    rw [away _ _ _ _ h1, away _ _ _ _ h2]
    exact overlay_off residentLink _ _ (injection_off _ _ h3)
  rw [hStep1]
  unfold withOrdinals CofinalMixedInstallJunctionsCm.ordinalResult
    CofinalMixedInstallJunctionsCm.armed CofinalMixedInstallJunctionsCm.ordinalInput
    CofinalMixedInstallBuffersCm.moved CofinalMixedInstallBuffersCm.pairResult
  rw [away _ _ _ _ (by nofun : (.inl p : Full) ≠ residentAt (.inr .ordinals)),
    away _ _ _ _ (by nofun : (.inl p : Full) ≠ packetAt),
    call_aside _ _ _ (by intro i; cases i <;> nofun),
    away _ _ _ _ (by nofun : (.inl p : Full) ≠ callAt .second),
    away _ _ _ _ (by nofun : (.inl p : Full) ≠ packetAt),
    away _ _ _ _ (by nofun : (.inl p : Full) ≠ pairAt .out),
    away _ _ _ _ (by nofun : (.inl p : Full) ≠ pairAt .out),
    away _ _ _ _ (by nofun : (.inl p : Full) ≠ pairAt .x),
    away _ _ _ _ (by nofun : (.inl p : Full) ≠ pairAt .out),
    away _ _ _ _ (by nofun : (.inl p : Full) ≠ pairAt .x)]

/-- `cleared s x (.inl p)` is always `withScalar s x (.inl p)`. -/
theorem cleared_raw_eq_withScalar (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (p : Tape) :
    cleared s x (.inl p) = withScalar s x (.inl p) :=
  (away (booted s x) packetAt (.inl p) [] (by nofun)).trans
    (overlay_at bootLink (withContexts s x) (withScalar s x) (i := .inl p) rfl)

/-- Helper: `installed s x (.inl p)` at each of the 10 `constantState` ports. -/
theorem installed_raw_constants (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    installed s x (.inl CofinalWinningRecoveryBootCm.rowsContext) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.peelContext) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.peelFlag) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.parityFlag) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.rationalView) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.rationalViewFlag) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.rationalEval) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.rationalEvalFlag) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.queryContext) = [.bit true] ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.sparseHeader) = tape (Survey.state .nil 0 0) := by
  have hStep : ∀ p : Tape, p ≠ CofinalPostNarrowRulesCm.mixedAt →
      installed s x (.inl p) = withScalar s x (.inl p) :=
    fun p hp => (installed_raw_eq_cleared s x p hp).trans (cleared_raw_eq_withScalar s x p)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hStep _ (by nofun)]
    dsimp only [withScalar, CofinalRecoveryBootExecCm.expose, CofinalRecoveryBootExecCm.constantState,
      CofinalRecoveryBootExecCm.marked]
    repeat (first | exact CofinalRecoveryBootExecCm.here _ _ _ | rw [CofinalRecoveryBootExecCm.away _ _ _ _ (by nofun)])

/-- Helper: `installed s x (.inl p)` at each of the 5 `numericState` ports (including `scalarAcc`
now carrying `Pick.Scalar.num x.N.size x.seedA` on `Pick.Fold.Stack.base`!). -/
theorem installed_raw_numerics (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    installed s x (.inl CofinalWinningRecoveryBootCm.scalarWidth) = tape (num x.N.size) ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.scalarAcc) = Pick.Scalar.num x.N.size x.seedA ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.scalarMod) = Compact.bin x.N ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.productMod) = Compact.bin x.N ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.rationalMod) = Compact.bin x.N := by
  have hStep : ∀ p : Tape, p ≠ CofinalPostNarrowRulesCm.mixedAt →
      installed s x (.inl p) = withScalar s x (.inl p) :=
    fun p hp => (installed_raw_eq_cleared s x p hp).trans (cleared_raw_eq_withScalar s x p)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hStep _ (by nofun)]
    dsimp only [withScalar, CofinalRecoveryBootExecCm.expose, CofinalRecoveryBootExecCm.constantState,
      CofinalRecoveryBootExecCm.marked, CofinalMeasuredScalarBootExecCm.numericState]
    repeat (first | exact CofinalRecoveryBootExecCm.here _ _ _ | rw [CofinalRecoveryBootExecCm.away _ _ _ _ (by nofun)])

/-- Helper: `installed s x (.inl p)` at the 5 radix-boot ports (`queryWidth`, `queryZeros`,
`tableWidth`, `regroupZeros`, `queryContext`). -/
theorem installed_raw_radix (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    let wRad := CofinalMeasuredRadixWidthCm.chosen x.widthInfo
    installed s x (.inl CofinalWinningRecoveryBootCm.queryWidth) = tape (num wRad) ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.queryZeros) = List.replicate wRad (.bit false) ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.tableWidth) = tape (num wRad) ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.regroupZeros) = List.replicate wRad (.bit false) ∧
    installed s x (.inl CofinalWinningRecoveryBootCm.queryContext) = [.bit true] := by
  have hToRadix : ∀ p : Tape,
      p ≠ CofinalPostNarrowRulesCm.mixedAt →
      p ≠ CofinalWinningRecoveryBootCm.rowsContext →
      p ≠ CofinalWinningRecoveryBootCm.peelContext →
      p ≠ CofinalWinningRecoveryBootCm.peelFlag →
      p ≠ CofinalWinningRecoveryBootCm.parityFlag →
      p ≠ CofinalWinningRecoveryBootCm.rationalView →
      p ≠ CofinalWinningRecoveryBootCm.rationalViewFlag →
      p ≠ CofinalWinningRecoveryBootCm.rationalEval →
      p ≠ CofinalWinningRecoveryBootCm.rationalEvalFlag →
      p ≠ CofinalWinningRecoveryBootCm.queryContext →
      p ≠ CofinalWinningRecoveryBootCm.sparseHeader →
      p ≠ CofinalWinningRecoveryBootCm.scalarWidth →
      p ≠ CofinalWinningRecoveryBootCm.scalarAcc →
      p ≠ CofinalWinningRecoveryBootCm.scalarMod →
      p ≠ CofinalWinningRecoveryBootCm.productMod →
      p ≠ CofinalWinningRecoveryBootCm.rationalMod →
      installed s x (.inl p) = withRadix s x (.inl p) := by
    intro p hM h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    rw [installed_raw_eq_cleared s x p hM, cleared_raw_eq_withScalar s x p]
    have dis : ∀ q : Tape, p ≠ q → (.inl (.inl p) : CofinalWinningRecoveryBootCm.Full) ≠ publicAt q :=
      fun _ hne h => hne (Sum.inl.inj (Sum.inl.inj h))
    simp only [withScalar, CofinalRecoveryBootExecCm.expose, CofinalRecoveryBootExecCm.constantState,
      CofinalRecoveryBootExecCm.marked, CofinalRecoveryBootExecCm.write,
      ite_eq_right (dis _ h1), ite_eq_right (dis _ h2), ite_eq_right (dis _ h3),
      ite_eq_right (dis _ h4), ite_eq_right (dis _ h5), ite_eq_right (dis _ h6),
      ite_eq_right (dis _ h7), ite_eq_right (dis _ h8), ite_eq_right (dis _ h9),
      ite_eq_right (dis _ h10)]
    rw [CofinalMeasuredScalarBootExecCm.aside _ _ _ _ (dis _ h11) (dis _ h12) (dis _ h13)
      (dis _ h14) (dis _ h15)]
    rfl
  refine ⟨?_, ?_, ?_, ?_, (installed_raw_constants s x).2.2.2.2.2.2.2.2.1⟩
  · rw [hToRadix _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
    dsimp only [withRadix, CofinalMeasuredRadixBootCm.installed, CofinalMeasuredRadixBootCm.write]
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
  · rw [hToRadix _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
    dsimp only [withRadix, CofinalMeasuredRadixBootCm.installed, CofinalMeasuredRadixBootCm.write]
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]; rfl
  · rw [hToRadix _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
    dsimp only [withRadix, CofinalMeasuredRadixBootCm.installed, CofinalMeasuredRadixBootCm.write]
    rw [ite_eq_right (by nofun), ite_eq_left rfl]
  · rw [hToRadix _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
    dsimp only [withRadix, CofinalMeasuredRadixBootCm.installed, CofinalMeasuredRadixBootCm.write]
    rw [ite_eq_left rfl]; rfl

/-- Helper: `installed s x (.inl p)` at `recipeContext` and `rationalHeader`. -/
theorem installed_raw_contexts (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    installed s x (.inl CofinalPostNarrowRecipeSlotsCm.recipeContext) =
      tape (ResidentRecipeQueueCm.context x.N x.family) ∧
    installed s x (.inl CofinalCRTResidentContextsCm.rationalHeader) =
      ReachedSignedEvaluatorCm.header x.N.size x.N x.k x.family := by
  have hPass : ∀ p : Tape,
      p ≠ CofinalPostNarrowRulesCm.mixedAt →
      p ≠ CofinalWinningRecoveryBootCm.rowsContext →
      p ≠ CofinalWinningRecoveryBootCm.peelContext →
      p ≠ CofinalWinningRecoveryBootCm.peelFlag →
      p ≠ CofinalWinningRecoveryBootCm.parityFlag →
      p ≠ CofinalWinningRecoveryBootCm.rationalView →
      p ≠ CofinalWinningRecoveryBootCm.rationalViewFlag →
      p ≠ CofinalWinningRecoveryBootCm.rationalEval →
      p ≠ CofinalWinningRecoveryBootCm.rationalEvalFlag →
      p ≠ CofinalWinningRecoveryBootCm.queryContext →
      p ≠ CofinalWinningRecoveryBootCm.sparseHeader →
      p ≠ CofinalWinningRecoveryBootCm.scalarWidth →
      p ≠ CofinalWinningRecoveryBootCm.scalarAcc →
      p ≠ CofinalWinningRecoveryBootCm.scalarMod →
      p ≠ CofinalWinningRecoveryBootCm.productMod →
      p ≠ CofinalWinningRecoveryBootCm.rationalMod →
      p ≠ CofinalWinningRecoveryBootCm.queryWidth →
      p ≠ CofinalWinningRecoveryBootCm.queryZeros →
      p ≠ CofinalWinningRecoveryBootCm.tableWidth →
      p ≠ CofinalWinningRecoveryBootCm.regroupZeros →
      installed s x (.inl p) = withContexts s x (.inl p) := by
    intro p hM h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
    rw [installed_raw_eq_cleared s x p hM, cleared_raw_eq_withScalar s x p]
    have dis : ∀ q : Tape, p ≠ q → (.inl (.inl p) : CofinalWinningRecoveryBootCm.Full) ≠ publicAt q :=
      fun _ hne h => hne (Sum.inl.inj (Sum.inl.inj h))
    simp only [withScalar, CofinalRecoveryBootExecCm.expose, CofinalRecoveryBootExecCm.constantState,
      CofinalRecoveryBootExecCm.marked, CofinalRecoveryBootExecCm.write,
      ite_eq_right (dis _ h1), ite_eq_right (dis _ h2), ite_eq_right (dis _ h3),
      ite_eq_right (dis _ h4), ite_eq_right (dis _ h5), ite_eq_right (dis _ h6),
      ite_eq_right (dis _ h7), ite_eq_right (dis _ h8), ite_eq_right (dis _ h9),
      ite_eq_right (dis _ h10)]
    rw [CofinalMeasuredScalarBootExecCm.aside _ _ _ _ (dis _ h11) (dis _ h12) (dis _ h13)
      (dis _ h14) (dis _ h15)]
    change withRadix s x (.inl p) = withContexts s x (.inl p)
    have disP : ∀ q : Tape, p ≠ q → (.inl p : CofinalWinningRecoveryBootCm.Port) ≠ .inl q :=
      fun _ hne h => hne (Sum.inl.inj h)
    simp only [withRadix, CofinalMeasuredRadixBootCm.installed, CofinalMeasuredRadixBootCm.write,
      ite_eq_right (disP _ h16), ite_eq_right (disP _ h17), ite_eq_right (disP _ h18),
      ite_eq_right (disP _ h19)]
    rfl
  constructor
  · rw [hPass _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
    have hCtx := context_exact (CofinalMixedInstallExecCm.measured s x)
      (CofinalCRTContextMountCm.bank
        (CofinalCRTContextMountCm.installed
          (fun q => CofinalMixedInstallJunctionsCm.contextView (CofinalMixedInstallExecCm.measured s x) (.inl q))
          x.packet)
        (tape x.packet))
      (.inl CofinalCRTContextMountCm.recipe)
    change withContexts s x (.inl CofinalPostNarrowRecipeSlotsCm.recipeContext) = _ at hCtx
    rw [hCtx]
    dsimp only [CofinalCRTContextMountCm.bank, Sum.elim, CofinalCRTContextMountCm.installed,
      CofinalCRTContextMountCm.write]
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
    rfl
  · rw [hPass _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)]
    have hCtx := context_exact (CofinalMixedInstallExecCm.measured s x)
      (CofinalCRTContextMountCm.bank
        (CofinalCRTContextMountCm.installed
          (fun q => CofinalMixedInstallJunctionsCm.contextView (CofinalMixedInstallExecCm.measured s x) (.inl q))
          x.packet)
        (tape x.packet))
      (.inl CofinalCRTContextMountCm.rational)
    change withContexts s x (.inl CofinalCRTResidentContextsCm.rationalHeader) = _ at hCtx
    rw [hCtx]
    dsimp only [CofinalCRTContextMountCm.bank, Sum.elim, CofinalCRTContextMountCm.installed,
      CofinalCRTContextMountCm.write]
    rw [ite_eq_left rfl]
    rfl

/-- List of the 22 `Tape` ports written by `CofinalMixedInstallExecCm.installed`. -/
@[expose] def installedWrittenPorts : List Tape :=
  [CofinalPostNarrowRulesCm.mixedAt,
   CofinalPostNarrowRecipeSlotsCm.recipeContext,
   CofinalCRTResidentContextsCm.rationalHeader,
   CofinalWinningRecoveryBootCm.queryWidth,
   CofinalWinningRecoveryBootCm.queryZeros,
   CofinalWinningRecoveryBootCm.tableWidth,
   CofinalWinningRecoveryBootCm.regroupZeros,
   CofinalWinningRecoveryBootCm.scalarWidth,
   CofinalWinningRecoveryBootCm.scalarAcc,
   CofinalWinningRecoveryBootCm.scalarMod,
   CofinalWinningRecoveryBootCm.productMod,
   CofinalWinningRecoveryBootCm.rationalMod,
   CofinalWinningRecoveryBootCm.rowsContext,
   CofinalWinningRecoveryBootCm.peelContext,
   CofinalWinningRecoveryBootCm.peelFlag,
   CofinalWinningRecoveryBootCm.parityFlag,
   CofinalWinningRecoveryBootCm.rationalView,
   CofinalWinningRecoveryBootCm.rationalViewFlag,
   CofinalWinningRecoveryBootCm.rationalEval,
   CofinalWinningRecoveryBootCm.rationalEvalFlag,
   CofinalWinningRecoveryBootCm.queryContext,
   CofinalWinningRecoveryBootCm.sparseHeader]

/-- For every `p : Tape` outside `installedWrittenPorts`, `installed s x (.inl p) = s (.inl p)`. -/
theorem installed_raw_other (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input)
    (p : Tape) (hp : ∀ q ∈ installedWrittenPorts, p ≠ q) :
    installed s x (.inl p) = s (.inl p) := by
  have hNotMix : p ≠ CofinalPostNarrowRulesCm.mixedAt := hp _ (by simp [installedWrittenPorts])
  rw [installed_raw_eq_cleared s x p hNotMix]
  exact raw_end s x p (fun q hq => hp q (List.mem_cons_of_mem _ hq))

/-! ### Section 2. Complete 28/28-Port `viewEqExact` Alignment Theorem -/

/-- Exact `finishPort` evaluation on a non-`compactAt` `PrivateMixedDriverTailCm.Tape` port. -/
theorem view_at_driver_nonCompact (m : Store Tape Cell) (p : PrivateMixedDriverTailCm.Tape)
    (hNonComp : ∀ i : Compact.Stack, p ≠ PrivateMixedDriverTailCm.compactAt i) :
    CofinalNativeResumeCm.view m (.inl (.inr (.inr (.inr (.inr p))))) =
      m (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p))) := by
  unfold CofinalNativeResumeCm.view CofinalNativeResumeCm.innerView CofinalNativeResumeCm.outerView
    CofinalWinningDriverCm.finishPort
  have hNoHit : ¬ ∃ i : Compact.Stack, CofinalNarrowWideStageCm.compactAt i =
      .inr (.inl (.inl (.inr (.inr (.inr (.inr p)))))) := by
    rintro ⟨i, hi⟩
    have hP : PrivateMixedDriverTailCm.compactAt i = p :=
      Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj hi))))))
    exact hNonComp i hP.symm
  change m (if hit : ∃ i, CofinalNarrowWideStageCm.compactAt i =
      .inr (.inl (.inl (.inr (.inr (.inr (.inr p))))))
    then .inl (Classical.choose hit)
    else .inr (.inr (.inr (.inl (.inl (.inr (.inr (.inr (.inr p))))))))) = _
  rw [dite_eq_right hNoHit]
  rfl

/-- Exact `finishPort` evaluation on `PrivateMixedDriverTailCm.compactAt i`. -/
theorem view_at_driver_compact (m : Store Tape Cell) (i : Compact.Stack) :
    CofinalNativeResumeCm.view m (.inl (.inr (.inr (.inr (.inr (PrivateMixedDriverTailCm.compactAt i)))))) =
      m (.inl i) := by
  unfold CofinalNativeResumeCm.view CofinalNativeResumeCm.innerView CofinalNativeResumeCm.outerView
  exact congrArg m (CofinalWinningDriverCm.outputPort i)

/-- Exact `finishPort` evaluation on any `WideQualifiedMaskCm.Port` port (never hits `compactAt`). -/
theorem view_at_erasure (m : Store Tape Cell) (e : WideQualifiedMaskCm.Port) :
    CofinalNativeResumeCm.view m (.inl (.inr (.inr (.inr (.inl e))))) =
      m (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl e))) := by
  unfold CofinalNativeResumeCm.view CofinalNativeResumeCm.innerView CofinalNativeResumeCm.outerView
    CofinalWinningDriverCm.finishPort
  have hNoHit : ¬ ∃ i : Compact.Stack, CofinalNarrowWideStageCm.compactAt i =
      .inr (.inl (.inl (.inr (.inr (.inr (.inl e)))))) := by
    rintro ⟨i, hi⟩
    cases hi
  change m (if hit : ∃ i, CofinalNarrowWideStageCm.compactAt i =
      .inr (.inl (.inl (.inr (.inr (.inr (.inl e))))))
    then .inl (Classical.choose hit)
    else .inr (.inr (.inr (.inl (.inl (.inr (.inr (.inr (.inl e))))))))) = _
  rw [dite_eq_right hNoHit]
  rfl

/-- Helper: `Compact.bin 0 = []`. -/
private theorem compact_bin_zero : Compact.bin 0 = [] := by
  have hs := Compact.bin_len 0
  rw [Nat.size_zero] at hs
  exact List.length_eq_zero_iff.mp hs

/-- Helper: `BitTape.PreHit.Main.Mark.raw 0 0 0 0 [] st = []` for every `st : BitTape.Pipeline.Stack`. -/
private theorem mark_raw_zero (st : BitTape.Pipeline.Stack) :
    BitTape.PreHit.Main.Mark.raw 0 0 0 0 [] st = [] := by
  rcases st with (t | e)
  · rcases t with (s | te)
    · cases s <;> rfl
    · cases te <;> rfl
  · cases e with
    | key => exact compact_bin_zero
    | _ => rfl

/-- Helper: `Tape` port for a `InitialMainSignedLedgerCm.Port` inside the driver store. -/
@[expose] def signedTapePort (sp : InitialMainSignedLedgerCm.Port) : Tape :=
  CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr (PrivateMixedDriverTailCm.liveAt (.inl (.inl (.inl (.inl (.inr sp))))))))

/-- **Complete 28/28-Port `viewEqExact` Alignment Theorem**:
On `mMix := fun p => (installed flds u) (.inl p)` (with `∀ p, flds (.inl p) = mMir p`),
ALL 4 checks (`hMaskBandZero`, `hGateBlank`, `hErasureScratch`, and ALL 28/28 ports of
`hDriverMatch`, including `scalarAcc = Pick.Scalar.num N.size seed.val` via Bug #6 patch!)
hold completely, discharging `FibreReplayMemberInputs.viewEqExact`! -/
theorem viewEqExact_of_mMix {N k : ℕ} [NeZero N]
    {F : Family N k} {body : T}
    (mMir : Store Tape Cell)
    (flds : Store Full Cell) (hFlds : ∀ p : Tape, flds (.inl p) = mMir p)
    (u : CofinalMixedInstallExecCm.Input)
    (l : Ledger N) (caps : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F body))
    (scratch : ReachedRecoverStageCm.Scratch)
    (seed : ZMod N) (qQuota : ℕ)
    -- Input-to-Ledger metadata alignment
    (hUN : u.N = N) (hUK : u.k = k)
    (hUFam : u.family = body)
    (hUTree : u.resident.tree = l.resident.probes.tree)
    (hUSeed : u.seedA = seed.val)
    (hCapsBudget : caps.budget = N.size)
    (hCtxNil : l.context = .nil)
    (hAuxNil : l.resident.aux = .nil)
    -- Live ports on `mMir` before `CofinalWinningMixedCm.install`
    (hMirSigned : ∀ sp : InitialMainSignedLedgerCm.Port, mMir (signedTapePort sp) = l.signedTape sp)
    (hMirQuota : mMir CofinalPrepareReceiptsCm.solverQuota = Compact.bin qQuota)
    (hMirWide : mMir CofinalPostNarrowRulesCm.wideAt =
      OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree l.resident.wide)
    (hMirNarrow : mMir CofinalPostNarrowRulesCm.narrowAt =
      OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree l.resident.narrow)
    (hMirRecipe : mMir CofinalPostNarrowRecipeSlotsCm.recipeSource =
      batch ResidentRecipeQueueCm.message slots)
    (hMirCompact : ∀ i : Compact.Stack, mMir (.inl i) = ReachedRecoverStageCm.initial N scratch i)
    -- Untouched blank ports on `mMir`
    (hMirMaskBandZero : ∀ j,
      mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl (.inl (.inl j)))))) = [])
    (hMirGateBlank : ∀ g : WideCompletionGateCm.Port,
      mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inr (.inl g)))))) = [])
    (hMirErasureScratch :
      mMir (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inr (.inr ())))))) = [])
    (hMirDriverBlank : ∀ p : PrivateMixedDriverTailCm.Tape,
      (∀ i, p ≠ PrivateMixedDriverTailCm.compactAt i) →
      let tp := CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p))
      (∀ q ∈ installedWrittenPorts, tp ≠ q) →
      (∀ sp, tp ≠ signedTapePort sp) →
      tp ≠ CofinalPrepareReceiptsCm.solverQuota →
      tp ≠ CofinalPostNarrowRulesCm.wideAt →
      tp ≠ CofinalPostNarrowRulesCm.narrowAt →
      tp ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource →
      mMir tp = []) :
    let mMix : Store Tape Cell := fun p => (installed flds u) (.inl p)
    CofinalNativeResumeCm.view mMix =
      NarrowWideFactorMountCm.bank
        (Wave3GConcreteCRTDepositRootCm.preResumeBase l caps slots scratch
          (nStoreOfMix mMix) (wideStoreOfMix mMix) (oldBandOfMix mMix)
          (maskStoreOfMix mMix) (requestsStoreOfMix mMix) seed qQuota)
        (scanScratchOfMix mMix) := by
  intro mMix
  have hConst := installed_raw_constants flds u
  have hNum := installed_raw_numerics flds u
  have hCtx := installed_raw_contexts flds u
  have hMixAt := installed_raw_mixedAt flds u
  have hOther : ∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) → mMix p = mMir p :=
    fun p hp => (installed_raw_other flds u p hp).trans (hFlds p)
  have hBlank : ∀ (p0 : PrivateMixedDriverTailCm.Tape),
      (∀ i, p0 ≠ PrivateMixedDriverTailCm.compactAt i) →
      (∀ q ∈ installedWrittenPorts, CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p0)) ≠ q) →
      (∀ sp, CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p0)) ≠ signedTapePort sp) →
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p0)) ≠ CofinalPrepareReceiptsCm.solverQuota →
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p0)) ≠ CofinalPostNarrowRulesCm.wideAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p0)) ≠ CofinalPostNarrowRulesCm.narrowAt →
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p0)) ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource →
      CofinalNativeResumeCm.view mMix (.inl (.inr (.inr (.inr (.inr p0))))) = [] := by
    intro p0 hNC hNW h1 h2 h3 h4 h5
    rw [view_at_driver_nonCompact mMix p0 hNC]
    exact (hOther _ hNW).trans (hMirDriverBlank p0 hNC hNW h1 h2 h3 h4 h5)
  apply viewEqExact_of_port_checks mMix l caps slots scratch seed qQuota
  · -- hMaskBandZero
    intro j
    rw [view_at_erasure]
    refine (hOther _ ?_).trans (hMirMaskBandZero j)
    intro q hq
    simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> nofun
  · -- hGateBlank
    intro g
    rw [view_at_erasure]
    refine (hOther _ ?_).trans (hMirGateBlank g)
    intro q hq
    simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> nofun
  · -- hErasureScratch
    rw [view_at_erasure]
    refine (hOther _ ?_).trans hMirErasureScratch
    intro q hq
    simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> nofun
  · -- hDriverMatch (ALL 28 ports!)
    intro p
    rcases p with (recov | uTag)
    · rcases recov with (live | (comp | (rat | (scal | (rcp | prod)))))
      · -- 1. `live : PrivateMixedSparsePortCm.Port`
        rcases live with (prodP | sparseSide)
        · rcases prodP with (leftProd | rightProd)
          · rcases leftProd with (qual | pubRows)
            · rcases qual with (maskOrSigned | filt)
              · rcases maskOrSigned with (maskP | signedP)
                · apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
                · -- `signedTapePort signedP`
                  rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                  refine (hOther _ ?_).trans (hMirSigned signedP)
                  intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · cases filt with
                | count =>
                  refine Eq.trans ?_ compact_bin_zero.symm
                  apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
                | _ =>
                  apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
            · cases pubRows <;>
              · apply hBlank
                · intro i; nofun
                · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                · intro sp; nofun
                · nofun
                · nofun
                · nofun
                · nofun
          · rcases rightProd with (mach | spare)
            · rcases mach with (queueP | archWork)
              · cases queueP with
                | ctx =>
                  -- `rowsContext`
                  rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                  change installed flds u (.inl CofinalWinningRecoveryBootCm.rowsContext) = tape l.context
                  rw [hCtxNil]
                  exact hConst.1
                | _ =>
                  apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
              · rcases archWork with (cbWork | archBit)
                · rcases cbWork with (mixedPeeled | narUnit)
                  · rcases mixedPeeled with (retPeel | (pairParity | resBool))
                    · rcases retPeel with (wideBase | (pairPeel | rawUnit))
                      · rcases wideBase with (erP | gateP)
                        · apply hBlank
                          · intro i; nofun
                          · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                            rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                          · intro sp; nofun
                          · nofun
                          · nofun
                          · nofun
                          · nofun
                        · rcases gateP with (ruleWire | gateBool)
                          · rcases ruleWire with (walk1 | walk2)
                            · cases walk1 with
                              | ctx =>
                                -- `peelContext`
                                rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                                change installed flds u (.inl CofinalWinningRecoveryBootCm.peelContext) = tape l.resident.aux
                                rw [hAuxNil]
                                exact hConst.2.1
                              | _ =>
                                apply hBlank
                                · intro i; nofun
                                · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                                · intro sp; nofun
                                · nofun
                                · nofun
                                · nofun
                                · nofun
                            · cases walk2 <;>
                              · apply hBlank
                                · intro i; nofun
                                · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                                · intro sp; nofun
                                · nofun
                                · nofun
                                · nofun
                                · nofun
                          · cases gateBool with
                            | false =>
                              -- `wideAt`
                              rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                              refine (hOther _ ?_).trans hMirWide
                              intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                            | true =>
                              apply hBlank
                              · intro i; nofun
                              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                              · intro sp; nofun
                              · nofun
                              · nofun
                              · nofun
                              · nofun
                      · cases pairPeel with
                        | second =>
                          -- `peelFlag`
                          rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                          exact hConst.2.2.1
                        | _ =>
                          apply hBlank
                          · intro i; nofun
                          · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                            rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                          · intro sp; nofun
                          · nofun
                          · nofun
                          · nofun
                          · nofun
                      · cases rawUnit
                        apply hBlank
                        · intro i; nofun
                        · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                          rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                        · intro sp; nofun
                        · nofun
                        · nofun
                        · nofun
                        · nofun
                    · cases pairParity with
                      | second =>
                        -- `parityFlag`
                        rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                        exact hConst.2.2.2.1
                      | _ =>
                        apply hBlank
                        · intro i; nofun
                        · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                          rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                        · intro sp; nofun
                        · nofun
                        · nofun
                        · nofun
                        · nofun
                    · cases resBool with
                      | false =>
                        -- `mixedAt`
                        rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                        exact hMixAt.trans (congrArg tape hUTree)
                      | true =>
                        apply hBlank
                        · intro i; nofun
                        · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                          rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                        · intro sp; nofun
                        · nofun
                        · nofun
                        · nofun
                        · nofun
                  · cases narUnit
                    -- `narrowAt`
                    rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                    refine (hOther _ ?_).trans hMirNarrow
                    intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                · cases archBit <;>
                  · apply hBlank
                    · intro i; nofun
                    · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                      rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                    · intro sp; nofun
                    · nofun
                    · nofun
                    · nofun
                    · nofun
            · cases spare
              apply hBlank
              · intro i; nofun
              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · intro sp; nofun
              · nofun
              · nofun
              · nofun
              · nofun
        · -- `sparseSide : DescendantExpandedSparseCm.Tape`
          rcases sparseSide with (cntM | (frmM | (expSp | (quotaOrReady | spareS))))
          · apply hBlank
            · intro i; nofun
            · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            · intro sp; nofun
            · nofun
            · nofun
            · nofun
            · nofun
          · apply hBlank
            · intro i; nofun
            · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            · intro sp; nofun
            · nofun
            · nofun
            · nofun
            · nofun
          · rcases expSp with (spBase | spFin3)
            · rcases spBase with ((spArch | spTrial) | spBool)
              · rcases spArch with (spEnc | spHdr)
                · rcases spEnc with (_ | encStack)
                  · apply hBlank
                    · intro i; nofun
                    · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                      rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                    · intro sp; nofun
                    · nofun
                    · nofun
                    · nofun
                    · nofun
                  · cases encStack <;>
                    · apply hBlank
                      · intro i; nofun
                      · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                        rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                      · intro sp; nofun
                      · nofun
                      · nofun
                      · nofun
                      · nofun
                · cases spHdr
                  -- `sparseHeader` (`SparseDimensionMountCm.survey = .inl (.inl (.inr ()))`)
                  rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                  exact hConst.2.2.2.2.2.2.2.2.2
              · -- `Mark.raw 0 0 0 0 []` (all `[]` via `mark_raw_zero`!)
                refine Eq.trans ?_ (mark_raw_zero spTrial).symm
                apply hBlank
                · intro i; nofun
                · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                · intro sp; nofun
                · nofun
                · nofun
                · nofun
                · nofun
              · cases spBool with
                | false =>
                  refine Eq.trans ?_ compact_bin_zero.symm
                  apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
                | true =>
                  apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
            · fin_cases spFin3 <;>
              · apply hBlank
                · intro i; nofun
                · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                · intro sp; nofun
                · nofun
                · nofun
                · nofun
                · nofun
          · cases quotaOrReady with
            | false =>
              -- `solverQuota`
              rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
              refine (hOther _ ?_).trans hMirQuota
              intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            | true =>
              apply hBlank
              · intro i; nofun
              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · intro sp; nofun
              · nofun
              · nofun
              · nofun
              · nofun
          · cases spareS
            apply hBlank
            · intro i; nofun
            · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            · intro sp; nofun
            · nofun
            · nofun
            · nofun
            · nofun
      · -- 2. `comp : Compact.Stack`
        change CofinalNativeResumeCm.view mMix
          (.inl (.inr (.inr (.inr (.inr (PrivateMixedDriverTailCm.compactAt comp)))))) = _
        rw [view_at_driver_compact mMix comp]
        refine (hOther _ ?_).trans (hMirCompact comp)
        intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
      · -- 3. `rat : PrivateMixedRationalTailCm.Tape`
        rcases rat with (ratFold | ratModU)
        · rcases ratFold with (ratView | ratEval)
          · rcases ratView with (ratLive | ratArch)
            · apply hBlank
              · intro i; nofun
              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · intro sp; nofun
              · nofun
              · nofun
              · nofun
              · nofun
            · rcases ratArch with (rowP | archB)
              · rcases rowP with (rowPair | rowField)
                · cases rowPair with
                  | second =>
                    -- `rationalViewFlag`
                    rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                    exact hConst.2.2.2.2.2.1
                  | _ =>
                    apply hBlank
                    · intro i; nofun
                    · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                      rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                    · intro sp; nofun
                    · nofun
                    · nofun
                    · nofun
                    · nofun
                · cases rowField with
                  | field =>
                    -- `rationalView` (`[.bit true] = tape (num 0) = privateKey`)
                    rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                    exact hConst.2.2.2.2.1
                  | _ =>
                    apply hBlank
                    · intro i; nofun
                    · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                      rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                    · intro sp; nofun
                    · nofun
                    · nofun
                    · nofun
                    · nofun
              · cases archB <;>
                · apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
          · rcases ratEval with (pickS | arithS)
            · rcases pickS with (_ | ps)
              · apply hBlank
                · intro i; nofun
                · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                · intro sp; nofun
                · nofun
                · nofun
                · nofun
                · nofun
              · cases ps <;>
                · apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
            · rcases arithS with (arithPair | arithB)
              · cases arithPair with
                | x =>
                  -- `rationalEval`
                  rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                  exact hConst.2.2.2.2.2.2.1
                | second =>
                  -- `rationalEvalFlag`
                  rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                  exact hConst.2.2.2.2.2.2.2.1
                | _ =>
                  apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
              · cases arithB with
                | false =>
                  apply hBlank
                  · intro i; nofun
                  · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                  · intro sp; nofun
                  · nofun
                  · nofun
                  · nofun
                  · nofun
                | true =>
                  -- `rationalHeader`
                  rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                  exact hCtx.2.trans (by rw [hUN, hUK, hUFam, ← hCapsBudget]; rfl)
        · cases ratModU
          -- `rationalMod`
          rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
          exact hNum.2.2.2.2.trans (by rw [hUN]; rfl)
      · -- 4. `scal : PrivateMixedScalarRecoveryCm.Finish`
        rcases scal with (scalPrev | scalFold)
        · rcases scalPrev with (scalLive | scalArch)
          · apply hBlank
            · intro i; nofun
            · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            · intro sp; nofun
            · nofun
            · nofun
            · nofun
            · nofun
          · rcases scalArch with (onceP | extraU)
            · cases onceP with
              | x =>
                -- `scalarWidth`
                rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
                exact hNum.1.trans (by rw [hUN]; rfl)
              | out =>
                apply hBlank
                · intro i; nofun
                · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                · intro sp; nofun
                · nofun
                · nofun
                · nofun
                · nofun
            · cases extraU
              apply hBlank
              · intro i; nofun
              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · intro sp; nofun
              · nofun
              · nofun
              · nofun
              · nofun
        · rcases scalFold with (scalPick | scalAccP)
          · rcases scalPick with (_ | ps)
            · apply hBlank
              · intro i; nofun
              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · intro sp; nofun
              · nofun
              · nofun
              · nofun
              · nofun
            · cases ps <;>
              · apply hBlank
                · intro i; nofun
                · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
                · intro sp; nofun
                · nofun
                · nofun
                · nofun
                · nofun
          · cases scalAccP with
            | base =>
              -- `scalarAcc` = `Pick.Fold.Stack.base` (CLOSED BY BUG #6a + #6b A1 PATCH!)
              rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
              exact hNum.2.1.trans (by rw [hUN, hUSeed]; rfl)
            | modulus =>
              -- `scalarMod` (`Compact.bin N = Pick.Scalar.num N.size N`)
              rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
              exact hNum.2.2.1.trans (by rw [hUN, CofinalWinningRecoveryBootCm.fixed_width]; rfl)
            | _ =>
              apply hBlank
              · intro i; nofun
              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · intro sp; nofun
              · nofun
              · nofun
              · nofun
              · nofun
      · -- 5. `rcp : ResidentRecipeRecoveryMountCm.Port`
        rcases rcp with (rcpWalk | rcpStage)
        · cases rcpWalk with
          | src =>
            -- `recipeSource`
            rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
            refine (hOther _ ?_).trans hMirRecipe
            intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
          | ctx =>
            -- `recipeContext`
            rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
            exact hCtx.1.trans (by rw [hUN, hUFam]; rfl)
          | _ =>
            apply hBlank
            · intro i; nofun
            · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            · intro sp; nofun
            · nofun
            · nofun
            · nofun
            · nofun
        · rcases rcpStage with (rcpLive | rcpLoader)
          · apply hBlank
            · intro i; nofun
            · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            · intro sp; nofun
            · nofun
            · nofun
            · nofun
            · nofun
          · refine Eq.trans ?_ (by
              change [] = PrivateRecipeQueueBootCm.blank [] rcpLoader
              unfold PrivateRecipeQueueBootCm.blank
              split_ifs <;> rfl)
            apply hBlank
            · intro i; nofun
            · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            · intro sp; nofun
            · nofun
            · nofun
            · nofun
            · nofun
      · -- 6. `prod : ReachedCRTProductCloseCm.Field`
        rcases prod with (prodLoad | prodRest)
        · rcases prodLoad with (prodPlain | prodModOrRat)
          · cases prodPlain <;>
            · apply hBlank
              · intro i; nofun
              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · intro sp; nofun
              · nofun
              · nofun
              · nofun
              · nofun
          · cases prodModOrRat with
            | false =>
              -- `productMod` (`Compact.bin N = Pick.Scalar.num N.size N`)
              rw [view_at_driver_nonCompact mMix _ (by intro i; nofun)]
              exact hNum.2.2.2.1.trans (by rw [hUN, CofinalWinningRecoveryBootCm.fixed_width]; rfl)
            | true =>
              apply hBlank
              · intro i; nofun
              · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
              · intro sp; nofun
              · nofun
              · nofun
              · nofun
              · nofun
        · cases prodRest <;>
          · apply hBlank
            · intro i; nofun
            · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
            · intro sp; nofun
            · nofun
            · nofun
            · nofun
            · nofun
    · -- 7. `tagAt : .inr ()`
      cases uTag
      apply hBlank
      · intro i; nofun
      · intro q hq; simp only [installedWrittenPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
      · intro sp; nofun
      · nofun
      · nofun
      · nofun
      · nofun

/-! ### Section 3. Single 1-Call `buildMemberOfAndAnchorEq` Builder for `Stage34ExecInstBundle` -/

/-- Exact `Tape` port read by `wideStoreOfMix mMix WideReachedMainErasureCm.certPort`. -/
@[expose] def wideCertPort : Tape :=
  .inr (.inr (.inr (.inl (.inl (.inr (.inl WideReachedMainErasureCm.certPort))))))

theorem wideStoreOfMix_certPort (mMix : Store Tape Cell) :
    wideStoreOfMix mMix WideReachedMainErasureCm.certPort = mMix wideCertPort := by
  unfold wideStoreOfMix CofinalNativeResumeCm.view CofinalNativeResumeCm.innerView
    CofinalNativeResumeCm.outerView CofinalWinningDriverCm.finishPort
  have hNoHit : ¬ ∃ i : Compact.Stack, CofinalNarrowWideStageCm.compactAt i =
      .inr (.inl (.inl (.inr (.inl WideReachedMainErasureCm.certPort)))) := by
    rintro ⟨i, hi⟩
    cases hi
  change mMix (if hit : ∃ i, CofinalNarrowWideStageCm.compactAt i =
      .inr (.inl (.inl (.inr (.inl WideReachedMainErasureCm.certPort))))
    then .inl (Classical.choose hit)
    else .inr (.inr (.inr (.inl (.inl (.inr (.inl WideReachedMainErasureCm.certPort))))))) = _
  rw [dite_eq_right (fun h => (hNoHit h).elim)]
  rfl

theorem wideCertPort_not_mem_installedWrittenPorts :
    ∀ q ∈ installedWrittenPorts, wideCertPort ≠ q := by
  intro q hq
  simp only [installedWrittenPorts, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    nofun

/-- Deterministic upper bound on `Wave3GConcreteMixedWorkBoundsCm.copyWorkBound` for
`preResumeBase` built from `mMix` on `postScan2MirroredStore dT rowCount accCount`. -/
@[expose] def resumeCopyWorkCap {N : ℕ} (dT : TwoPassOddNarrowData N) (rowCount accCount : ℕ) : ℕ :=
  ((((3 * (PrivateCompletionDictionaryCm.frames
      (dT.firstMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)).length + 4) + 1 +
     (3 * (PrivateCompletionDictionaryCm.frames
      (dT.laterMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)).length + 4)) + 1 +
     (3 * 1 + 4)) + 1 +
     (3 * 0 + 4)) + 1 +
     (3 * (postScan2MirroredStore dT rowCount accCount wideCertPort).length + 4)

private theorem copyWorkBound_preResumeBase_le_cap
    {N k : ℕ} [NeZero N] {F : Family N k} {body : T}
    (dT : TwoPassOddNarrowData N) (rowCount accCount : ℕ)
    (ledgerT : Ledger N) (caps : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F body))
    (scratch : ReachedRecoverStageCm.Scratch)
    (mMix : Store Tape Cell) (seed : ZMod N) (qQuota : ℕ)
    (hMixPres : ∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount accCount p)
    (hNarKeep : ∀ i : NarrowErasureInputsCm.Narrow,
      mMix (CofinalOddNarrowRunCm.narrowPort i) =
        CofinalOddNarrowRunCm.returned dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT))
          (CofinalOddNarrowRunCm.narrowPort i))
    (hEndBadFalse : dT.endBad = false) :
    Wave3GConcreteMixedWorkBoundsCm.copyWorkBound WideReachedMainErasureCm.certPort
      (Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT caps slots scratch
        (nStoreOfMix mMix) (wideStoreOfMix mMix) (oldBandOfMix mMix)
        (maskStoreOfMix mMix) (requestsStoreOfMix mMix) seed qQuota) ≤
      resumeCopyWorkCap dT rowCount accCount := by
  have hCerts := nStoreOfMix_certs_of_oddNarrow dT mMix hNarKeep hEndBadFalse
  have hWideEq : wideStoreOfMix mMix WideReachedMainErasureCm.certPort =
      postScan2MirroredStore dT rowCount accCount wideCertPort :=
    (wideStoreOfMix_certPort mMix).trans (hMixPres wideCertPort wideCertPort_not_mem_installedWrittenPorts)
  have hLFirst : (nStoreOfMix mMix NarrowTwoPassCommitCm.firstKeys).length =
      (PrivateCompletionDictionaryCm.frames
        (dT.firstMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)).length := by
    rw [hCerts.2.1, List.length_reverse]
  have hLLater : (nStoreOfMix mMix NarrowTwoPassCommitCm.laterKeys).length =
      (PrivateCompletionDictionaryCm.frames
        (dT.laterMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)).length := by
    rw [hCerts.2.2.1, List.length_reverse]
  have hLMiss1 : (nStoreOfMix mMix NarrowTwoPassCommitCm.firstMiss).length ≤ 1 := by
    rw [hCerts.2.2.2]
    cases dT.firstBad <;> simp [LaterBandTargetLatchCm.latch]
  have hLMiss2 : (nStoreOfMix mMix NarrowTwoPassCommitCm.laterMiss).length = 0 := by
    rw [hCerts.1]; rfl
  unfold Wave3GConcreteMixedWorkBoundsCm.copyWorkBound resumeCopyWorkCap
    Wave3GConcreteCRTDepositRootCm.preResumeBase
  change ((((3 * (nStoreOfMix mMix NarrowTwoPassCommitCm.firstKeys).length + 4) + 1 +
      (3 * (nStoreOfMix mMix NarrowTwoPassCommitCm.laterKeys).length + 4)) + 1 +
      (3 * (nStoreOfMix mMix NarrowTwoPassCommitCm.firstMiss).length + 4)) + 1 +
      (3 * (nStoreOfMix mMix NarrowTwoPassCommitCm.laterMiss).length + 4)) + 1 +
      (3 * (wideStoreOfMix mMix WideReachedMainErasureCm.certPort).length + 4) ≤ _
  rw [hLFirst, hLLater, hLMiss2, hWideEq]
  omega

/-- `ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body c r)` depends only on
the slot IDs, not on the column count `c` or readiness witness `r`. -/
theorem concreteRecipeSlots_ready_eq {N m : ℕ} (F : Family N (m + 2)) (body : T)
    (c₁ : ℕ) (r₁ : BitYFlag.Ready F body c₁)
    (c₂ : ℕ) (r₂ : BitYFlag.Ready F body c₂) :
    ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body c₁ r₁) =
      ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body c₂ r₂) := by
  have h1 : ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body c₁ r₁) =
      ((concreteRecipeSlots F body c₁ r₁).map ResidentRecipeQueueCm.Source.id).map
        (fun id => ResidentFieldRecipeCm.recipe F id) := by
    simp [ResidentRecipeRecoveryMountCm.ready, List.map_map, Function.comp_def]
  have h2 : ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body c₂ r₂) =
      ((concreteRecipeSlots F body c₂ r₂).map ResidentRecipeQueueCm.Source.id).map
        (fun id => ResidentFieldRecipeCm.recipe F id) := by
    simp [ResidentRecipeRecoveryMountCm.ready, List.map_map, Function.comp_def]
  rw [h1, h2, Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots_ids,
    Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots_ids]

/-- `PrivateMixedLiveEchoCm.waiting` on `concreteRecipeSlots F body c r` is independent of
`(c, r)` because `batch ResidentRecipeQueueCm.message` is always `recipeTokens (m + 1)`. -/
theorem concreteRecipeSlots_waiting_eq {N m : ℕ} (F : Family N (m + 2)) (body : T)
    (caps : PrivateMixedRationalTailCm.Caps) (scratch : ReachedRecoverStageCm.Scratch) (seed : ZMod N)
    (c₁ : ℕ) (r₁ : BitYFlag.Ready F body c₁)
    (c₂ : ℕ) (r₂ : BitYFlag.Ready F body c₂) :
    PrivateMixedLiveEchoCm.waiting caps scratch seed (concreteRecipeSlots F body c₁ r₁) =
      PrivateMixedLiveEchoCm.waiting caps scratch seed (concreteRecipeSlots F body c₂ r₂) := by
  unfold PrivateMixedLiveEchoCm.waiting PrivateMixedLiveEchoCm.localState
    PrivateMixedLiveEchoCm.recipeState
  rw [Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots_batch_eq_recipeTokens F body c₁ r₁,
    Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots_batch_eq_recipeTokens F body c₂ r₂]

/-- `PrivateMixedDriverTailCm.chosen` on `concreteRecipeSlots F body c r` is independent of
`(c, r)` because it reads `slots` only through `ResidentRecipeRecoveryMountCm.ready slots`. -/
theorem concreteRecipeSlots_chosen_eq {N m : ℕ} [NeZero N] (F : Family N (m + 2)) (body : T)
    (l : Ledger N) (caps : PrivateMixedRationalTailCm.Caps) (A q : ℕ) (qPos : 0 < q) (seed : ZMod N)
    (c₁ : ℕ) (r₁ : BitYFlag.Ready F body c₁)
    (c₂ : ℕ) (r₂ : BitYFlag.Ready F body c₂)
    (fair : Stream) (cursor : ℕ) :
    chosen l caps A q qPos seed (concreteRecipeSlots F body c₁ r₁) fair cursor =
      chosen l caps A q qPos seed (concreteRecipeSlots F body c₂ r₂) fair cursor := by
  unfold chosen
  rw [concreteRecipeSlots_ready_eq F body c₁ r₁ c₂ r₂]

private theorem wireOfMixedStore_input_eq_slots {N m : ℕ} [NeZero N]
    (F : Family N (m + 2)) (body : T) (big : 1 < N)
    (l : Ledger N) (caps : PrivateMixedRationalTailCm.Caps)
    (scratch : ReachedRecoverStageCm.Scratch)
    (n : Store NarrowErasureInputsCm.Narrow Cell)
    (oldBand : Store Bands Cell)
    (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell)
    (wideStore : Store NarrowWideFactorMountCm.Wide Cell)
    (first later : List PrivateCompletionMaskCm.Certificate)
    (eraseCost c₁ c₂ solverLimit recLim₁ recLim₂ : ℕ)
    (clear : n NarrowTwoPassCommitCm.laterMiss = [])
    (readFirst : n NarrowTwoPassCommitCm.firstKeys =
      (PrivateCompletionDictionaryCm.frames first).reverse)
    (readLater : n NarrowTwoPassCommitCm.laterKeys =
      (PrivateCompletionDictionaryCm.frames later).reverse)
    (sameBand : ∀ i, mask (.inl (.inl i)) = NarrowErasureRunCm.bandOf n oldBand (.inl i))
    (keptBand : ∀ i, l.resident.erasure (erasureBand i) =
      NarrowErasureRunCm.bandOf n oldBand (.inl i))
    (erased : WideErasureUseCm.block.Exec
      (WideQualifiedMaskCm.bank mask requests
        (WideCompletionGateCm.bank
          (wideStore WideReachedMainErasureCm.certPort)
          (PrivateCompletionDictionaryCm.frames (first ++ later)).reverse
          (n NarrowTwoPassCommitCm.firstMiss) [] []) [])
      l.resident.erasure eraseCost)
    (r₁ : BitYFlag.Ready F body c₁) (r₂ : BitYFlag.Ready F body c₂)
    (solveFits : PrivateMixedDriverTailCm.SolveFit l solverLimit)
    (recFits₁ : PrivateMixedDriverTailCm.RecoverFit l caps
      (concreteRecipeSlots F body c₁ r₁) big recLim₁)
    (recFits₂ : PrivateMixedDriverTailCm.RecoverFit l caps
      (concreteRecipeSlots F body c₂ r₂) big recLim₂)
    (seed : ZMod N) (q : ℕ) :
    (Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body big l caps
      (concreteRecipeSlots F body c₁ r₁) scratch n oldBand mask requests wideStore
      first later eraseCost c₁ solverLimit recLim₁ clear readFirst readLater
      sameBand keptBand erased r₁ solveFits recFits₁).input seed q =
    (Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body big l caps
      (concreteRecipeSlots F body c₂ r₂) scratch n oldBand mask requests wideStore
      first later eraseCost c₂ solverLimit recLim₂ clear readFirst readLater
      sameBand keptBand erased r₂ solveFits recFits₂).input seed q := by
  unfold ReachedNarrowCRTMemberMountCm.Wire.input Wave3GConcreteCRTDepositRootCm.wireOfMixedStore
  dsimp only
  rw [concreteRecipeSlots_waiting_eq F body caps scratch seed c₁ r₁ c₂ r₂]

/-- Per-fibre Stage-2/3/4 concrete witnesses for a single fibre member
`t : Fibre x.1 (endpointClasses x.1 x.2.1)`, automatically producing `FibreReplayMemberInputs`
via `multiRulesAndRecipes_exec_from_oddNarrow_bounded`, `buildPostScan2SnapshotAndTraces`,
`nStoreOfMix_certs_of_oddNarrow`, `viewEqExact_of_mMix` (all 28/28 ports!), and
`driverExec_of_wire_uniform_bounded` at the fixed readiness witness `(cols0, ready0)`! -/
structure ConcreteFibreReplayData
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (lo hi M minRows rowCount countCall : ℕ) (receipts : List T)
    (mRecA : Store Tape Cell)
    (reference : Ledger (u * v))
    (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (flags cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1)) where
  -- Fibre history & Stage-2 outputs on `outPreludeOf hT`
  hT : History
  hReadT : (screens rh (Link1AcceptedClosure.production_character_grh grh)
    (classEquiv.symm x.1) (fun i => classEquiv.symm (t i).val) empty).read (List.ofFn x.2.2) =
      some (.complete hT, afterA)
  rowsT : List (Row st1.qSplit.N)
  hCapT : (st1.hqN ▸ rowsT : List (Row (u * v))).map
    (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap
  hFitT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ st1.qSplit.N
  hRecFitsT : ∀ completedT : List (ReachedRow st1.qSplit.N),
    completedT.map ReachedRow.row = rowsT →
    completedT.map ReachedRow.index = List.range' 0 rowsT.length →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    MainReceiptProjectionCm.fits lo hi M completedT
  overheadT : ℕ
  wPrepCap : ℕ
  hLocalFitsT : ∀ completedT : List (ReachedRow st1.qSplit.N),
    completedT.map ReachedRow.row = rowsT →
    completedT.map ReachedRow.index = List.range' 0 rowsT.length →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    ∀ data ∈ completedT, ∀ {answer coins tail},
      BitDirectPrivateSlots.primes (MainHybridReaderCm.source st1.cPlan st1.aKey) data.row.factors coins =
        some (answer, tail) →
      MainPaidSignedLedgerCm.lapPrice 0 MainSettledSettingCm.coordinates st1.aKey.key lo hi
        data.index st1.aKey.s.Q st1.aKey.s.r 20 W 0 data.row answer + 2 ≤ overheadT
  mPrepT : Store Tape Cell
  historyFirstT : Store CofinalHistoryJobsMountCm.History Cell
  hPrepStepT : ∀ (completedT : List (ReachedRow st1.qSplit.N)) (numberedT : List (Record st1.qSplit.N)),
    completedT.map ReachedRow.row = rowsT →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    receipts = numberedT.map (frame lo hi) →
    let outMainT := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (CofinalMainResidentFeedCm.clearSourceD (st1.outPreludeOf hT))
        st1.qSplit.N lo hi rowsT.length st1.aKey.key
        (batch (ReachedRow.output 0 lo hi) completedT).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mST := overlay CofinalWinningDriverCm.main (searchStart (source privateRates kClock pos)) outMainT
    let mRecT := overlay CofinalWinningDriverCm.receipt mST
      (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
        (batch (ReachedRow.receipt lo hi) completedT).reverse)
    mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
      mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
    mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
      mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
    mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
    (∃ wPrepT, wPrepT ≤ wPrepCap ∧
      (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRecT mPrepT [] wPrepT ∧
      Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)
  hFitsFactorT : ∀ (numberedT : List (Record st1.qSplit.N)),
    MainFactorPickCm.first numberedT = none → MainFactorPickCm.Fits lo hi M numberedT
  hReadHistT : ∀ (mRecT : Store Tape Cell) (numberedT : List (Record st1.qSplit.N)),
    (∃ wPrepT, (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRecT mPrepT [] wPrepT) →
    MainFactorPickCm.first numberedT = none →
    mRecT CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedT).reverse
  -- Stage-3 `inpT` + concrete `TwoPassOddNarrowData`
  inpT : PostStage2Stage3Inputs (N := st1.qSplit.N) column margin mPrepT
  dT : TwoPassOddNarrowData (u * v)
  hEndBadFalse : dT.endBad = false
  wideDoneT : Store NarrowWideDirectRecoveryCm.Direct Cell
  hMWideEq : inpT.mWide = mWideOfPrep mPrepT wideDoneT
  hNarrowEq : narrowScan2Store inpT =
    CofinalOddNarrowRunCm.returned dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT))
  hMInstEq : dT.mInst =
    CofinalWideUniformDemandAppendCm.write
      (CofinalWidePortsMountCm.write (mWideOfPrep mPrepT wideDoneT) CofinalPostNarrowRulesCm.maskReceipt
        (mWideOfPrep mPrepT wideDoneT CofinalPostNarrowRulesCm.historyReceipt))
      CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst (st1.hqN ▸ inpT.rsInst)).reverse ++
        CofinalWidePortsMountCm.write (mWideOfPrep mPrepT wideDoneT) CofinalPostNarrowRulesCm.maskReceipt
          (mWideOfPrep mPrepT wideDoneT CofinalPostNarrowRulesCm.historyReceipt) CofinalWideFirstHistoryCm.ledger)
  hCoinsT :
    (∀ cW leftW wW, MainInternalFreshTape.toList _ inpT.bookWide = cW ++ leftW →
      Draw.Covers inpT.fairWide 0 cW →
      CofinalWinningPostNarrowCm.wideRun.Exec mPrepT inpT.mWide cW wW →
      cW = cWideRef) ∧
    inpT.narrow.front ++ inpT.narrow.tail = cNarRef
  -- Stage-4 fibre ledger & CRT invariance
  ledgerT : Ledger (u * v)
  mainField : reference.windows.field = ledgerT.windows.field
  mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
    ReachedNarrowCRTMainTranscriptCm.observed ledgerT.original
  maskEq : reference.resident.erasure WideQualifiedMaskCm.maskPort =
    ledgerT.resident.erasure WideQualifiedMaskCm.maskPort
  rulesEq : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
      reference.resident.narrow =
    WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++
      ledgerT.resident.narrow
  probesEq : reference.resident.probes.tree = ledgerT.resident.probes.tree
  ss : List (ReachedRow (u * v))
  src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ss
  sameFlags : src.flags = flags
  hsub : ledgerT.original.Sublist ss
  hScalarRoom : (u * v).size + 2 ≤ ledgerT.windows.limit
  hScalarCtx : width (num (u * v).size) ≤ ledgerT.windows.limit
  hScalarOrig : ∀ r ∈ ledgerT.original,
    width (r.output ledgerT.windows.field ledgerT.windows.low ledgerT.windows.high) ≤
      ledgerT.windows.limit ∧
    (RetainedScalarViewCm.emitted
      ⟨u * v, pos, ledgerT.windows.field, ledgerT.windows.low, ledgerT.windows.high, r⟩).length ≤
      ledgerT.windows.limit
  -- Post-`scan2` rules/recipes + Snapshot + `mMix` port assumptions
  firstLo : ℕ
  firstHi : ℕ
  commonLo : ℕ
  roomRules : ℕ
  keyM : T
  bookM : T
  bookW : T
  bookA : T
  recordsT : List (Record (u * v))
  hCursorNar : CofinalOddNarrowRunCm.returned dT.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) CofinalWidePortsMountCm.mainCursor =
    tape (CappedPrivateDescendantWalkCm.context (u * v) firstLo firstHi keyM rowCount)
  hFitRules : ReachedNarrowMultiRuleFramesCm.Fits roomRules rowCount (dT.firstMulti ++ dT.laterMulti)
  hRulesFree : CofinalOddNarrowRunCm.returned dT.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) CofinalPostNarrowRulesCm.narrowAt = []
  hGrpArchNar : CofinalOddNarrowRunCm.returned dT.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) CofinalPostNarrowRecipeSlotsCm.groupedArchive =
    FieldArchiveDecodeCm.archive (st1.rowsGrp.map NarrowAcceptedOrdinalCm.raw)
  hRecipeFreeNar : CofinalOddNarrowRunCm.returned dT.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)) CofinalPostNarrowRecipeSlotsCm.recipeSource = []
  hWidths : ∀ r ∈ st1.rowsGrp, width (NarrowAcceptedOrdinalCm.raw r) ≤ roomRules
  hFitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted st1.outsGrp).length →
    CofinalRecipeSlotFramesCm.numeric roomRules j
  wideFree :
    afterNarrowRecipes
      (CofinalOddNarrowRunCm.returned dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT)))
      rowCount dT.firstMulti dT.laterMulti (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.wideAt = []
  -- Stage-1 ports on `mPrepT`
  hMainBookPrep : mPrepT CofinalPostNarrowProbeBooksCm.mainAt = tape bookM
  hWideBookPrep : mPrepT CofinalPostNarrowProbeBooksCm.wideAt = tape bookW
  hNarBookPrep : mPrepT CofinalPostNarrowProbeBooksCm.narrowAt = tape bookA
  hOrigPrep : mPrepT CofinalWinningRecoveryBootCm.original = Compact.bin (u * v)
  seedModelT : T
  hSeedPath : RunBandPlanCm.follow [false, true, false, false] seedModelT = num (canonPair x.1).a
  hSeedPrep : mPrepT CofinalWinningMeasuredBootCm.seedSource = tape seedModelT
  QM : ℕ
  rM : ℕ
  capM : ℕ
  QW : ℕ
  rW : ℕ
  capW : ℕ
  QN : ℕ
  rN : ℕ
  capN : ℕ
  seedM : T
  seedW : T
  seedN : T
  fitM : st1.rowsMain.length ≤ capM
  fitW : st1.rowsWide.length ≤ capW
  fitN : st1.rowsGrp.length ≤ capN
  σM : ℕ
  σW : ℕ
  σN : ℕ
  hdrM : mPrepT (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σM (u * v) (nMain (u * v)) QM rM seedM)
  archM : mPrepT (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort) =
    FieldArchiveDecodeCm.archive (st1.rowsMain.map fun y => T.pair y .nil)
  hdrW : mPrepT (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σW (u * v) (nWide (B column) (u * v)) QW rW seedW)
  archW : mPrepT (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort) =
    FieldArchiveDecodeCm.archive (st1.rowsWide.map fun y => T.pair y .nil)
  hdrN : mPrepT (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σN (u * v) (nGrp (u * v)) QN rN seedN)
  archN : mPrepT (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort) =
    FieldArchiveDecodeCm.archive (st1.rowsGrp.map fun y => T.pair y .nil)
  -- Post-Narrow mirrored store snapshot & `mMix` alignment checks
  hRecipeCtxFree : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRecipeSlotsCm.recipeContext = []
  hRationalFree : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalCRTResidentContextsCm.rationalHeader = []
  hStockHeader : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalWinningSurveyMountCm.maskAt =
    tape (Survey.state (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff (u * v))) 0 0)
  hStockRows : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPrepareReceiptsCm.stockReceipt =
    (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) recordsT).reverse
  hBootFree : CofinalRecoveryBootExecCm.Blank
    (postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length)
  hCursorMir : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalWidePortsMountCm.mainCursor =
    tape (CappedPrivateDescendantWalkCm.context (u * v) firstLo firstHi keyM rowCount)
  hStampMir : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalWidePortsMountCm.stampAt =
    tape (.pair (num 1) (num (WideAuxJobInputCm.origin rowCount (u * v))))
  hParityFree : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.mixedAt = []
  -- Input-to-ledger match (`family = body`, `resident.tree = ledgerT.resident.probes.tree`, etc.)
  hFamEq : CofinalCRTResidentContextsCm.family
      (ResidentAcceptedFamilyCm.output (u * v) (nMain (u * v))
        (projectedPayload st1.outsMain st1.rowsMain) seedM)
      (ResidentAcceptedFamilyCm.output (u * v) (nWide (B column) (u * v))
        (projectedPayload st1.outsWide st1.rowsWide) seedW)
      (ResidentAcceptedFamilyCm.output (u * v) (nGrp (u * v))
        (projectedPayload st1.outsGrp st1.rowsGrp) seedN)
      bookM bookW bookA = body
  hTreeEq : (MixedExpandedFlagsCm.Resident.mk
      ⟨(MixedProbeBooksCm.merged bookM bookW bookA).left.left,
        CofinalCRTResidentContextsCm.counts body, countCall⟩
      rowCount (WideAuxJobInputCm.origin rowCount (u * v))
      (dT.pastEnd ++ dT.frontEnd)).tree = ledgerT.resident.probes.tree
  hCtxNil : ledgerT.context = .nil
  hAuxNil : ledgerT.resident.aux = .nil
  -- Pre-install driver live/blank checks on `postScan2MirroredStore`
  scratch : ReachedRecoverStageCm.Scratch
  hMirSigned : ∀ sp : InitialMainSignedLedgerCm.Port,
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      (signedTapePort sp) = ledgerT.signedTape sp
  hMirQuota : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPrepareReceiptsCm.solverQuota = Compact.bin qQuota
  hMirWide : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.wideAt =
    OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree ledgerT.resident.wide
  hMirNarrow : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.narrowAt =
    OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree ledgerT.resident.narrow
  hMirRecipe : postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRecipeSlotsCm.recipeSource =
    CofinalPostNarrowRecipeSlotsCm.recipeTokens (setupOut.groupedPool.aTailGrp.length + 1)
  hMirCompact : ∀ i : Compact.Stack,
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length (.inl i) =
      ReachedRecoverStageCm.initial (u * v) scratch i
  hMirMaskBandZero : ∀ j,
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl (.inl (.inl j)))))) = []
  hMirGateBlank : ∀ g : WideCompletionGateCm.Port,
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inr (.inl g)))))) = []
  hMirErasureScratch :
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inr (.inr ())))))) = []
  hMirDriverBlank : ∀ p : PrivateMixedDriverTailCm.Tape,
    (∀ i, p ≠ PrivateMixedDriverTailCm.compactAt i) →
    let tp := CofinalPrepareReceiptsCm.recoveryAt (.inr (.inr p))
    (∀ q ∈ installedWrittenPorts, tp ≠ q) →
    (∀ sp, tp ≠ signedTapePort sp) →
    tp ≠ CofinalPrepareReceiptsCm.solverQuota →
    tp ≠ CofinalPostNarrowRulesCm.wideAt →
    tp ≠ CofinalPostNarrowRulesCm.narrowAt →
    tp ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource →
    postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length tp = []
  -- Erasure & `narrowPort` preservation across `afterNarrowRules → afterNarrowRecipes → mirrored → installed`
  eraseCost : ℕ
  hNarKeepMix : ∀ (mMix : Store Tape Cell),
    (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length p) →
    ∀ i : NarrowErasureInputsCm.Narrow,
      mMix (CofinalOddNarrowRunCm.narrowPort i) =
        CofinalOddNarrowRunCm.returned dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach dT))
          (CofinalOddNarrowRunCm.narrowPort i)
  hOldBandBlanks : ∀ (mMix : Store Tape Cell),
    (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length p) →
    oldBandOfMix mMix (.inl PrivateSeededPairedBandsCm.firstKeyPort) = [] ∧
    oldBandOfMix mMix (.inl PrivateSeededPairedBandsCm.laterKeyPort) = [] ∧
    oldBandOfMix mMix bandFailure = []
  hKeptBand : ∀ (mMix : Store Tape Cell),
    (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length p) →
    ∀ i, ledgerT.resident.erasure (erasureBand i) =
      NarrowErasureRunCm.bandOf (nStoreOfMix mMix) (oldBandOfMix mMix) (.inl i)
  hErased : ∀ (mMix : Store Tape Cell),
    (∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length p) →
    (let wRad := CofinalMeasuredRadixWidthCm.chosen
        ⟨WideMainDemandCm.info commonLo (FifthOwnRationalPopulation.rationalCutoff (u * v)) recordsT, (u * v).size⟩
     mMix CofinalWinningRecoveryBootCm.queryWidth = tape (num wRad) ∧
     mMix CofinalWinningRecoveryBootCm.queryZeros = List.replicate wRad (.bit false) ∧
     mMix CofinalWinningRecoveryBootCm.tableWidth = tape (num wRad) ∧
     mMix CofinalWinningRecoveryBootCm.regroupZeros = List.replicate wRad (.bit false) ∧
     mMix CofinalWinningRecoveryBootCm.queryContext = [.bit true]) →
    WideErasureUseCm.block.Exec
      (WideQualifiedMaskCm.bank (maskStoreOfMix mMix) (requestsStoreOfMix mMix)
        (WideCompletionGateCm.bank
          (wideStoreOfMix mMix WideReachedMainErasureCm.certPort)
          (PrivateCompletionDictionaryCm.frames
            ((dT.firstMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate) ++
              (dT.laterMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate))).reverse
          (nStoreOfMix mMix NarrowTwoPassCommitCm.firstMiss) [] []) [])
      ledgerT.resident.erasure eraseCost
  hCommon0 : Common reference ledgerT
  -- Deterministic Stage-4 driver work bounds & fit at fixed `(cols0, ready0)`
  driverBounds : Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds
  hDriverFit : Wave3GConcreteGoldenDriverWorkCm.DriverWorkFit cols0 big
    (concreteFamilyOfOpened setupOut) body ledgerT
    (concreteCaps (concreteFamilyOfOpened setupOut) reference)
    scratch (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0)
    (u * v).size qQuota (concreteSolverLimit ledgerT) positive
    (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
    (dT.firstMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
    (dT.laterMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
    eraseCost driverBounds
  -- Single ZERO-QUANTIFIER Stage-4 total work-bill fit inequality!
  hBillFits :
    let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
    let src := afterNarrowRecipes (narrowScan2Store inpT) rowCount dT.firstMulti dT.laterMulti accCount
    let bundle := buildPostScan2SnapshotAndTraces dT mPrepT wideDoneT
      inpT.loInst inpT.hiInst (st1.hqN ▸ inpT.rsInst) hMInstEq
      rowCount accCount rowCount firstLo firstHi commonLo countCall
      keyM bookM bookW bookA recordsT
      hMainBookPrep hWideBookPrep hNarBookPrep hOrigPrep
      hRecipeCtxFree hRationalFree hStockHeader hStockRows hBootFree
      hCursorMir hStampMir hParityFree
      seedModelT (canonPair x.1).a (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).1 hSeedPath hSeedPrep
      (nMain (u * v)) QM rM capM seedM st1.outsMain st1.rowsMain st1.hTypedMain fitM ⟨σM, hdrM⟩ archM
      (nWide (B column) (u * v)) QW rW capW seedW st1.outsWide st1.rowsWide st1.hTypedWide fitW ⟨σW, hdrW⟩ archW
      (nGrp (u * v)) QN rN capN seedN st1.outsGrp st1.rowsGrp st1.hTypedGrp fitN ⟨σN, hdrN⟩ archN
    let wMainCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := st1.qSplit.N)
      wFeed (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
      (CappedPrivateDescendantBatchCm.loadPrice rowsT) rowsT.length overheadT top W (fuel st1.qSplit.N)
    let wRecCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap rowsT.length M
    let wWideVal := CofinalWideSharpPrefixRateCm.price (Wave3GConcreteGoldenStage3InstCm.wideRates column margin)
      inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
      inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide
    let wScan1Val := WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3
    let wMirVal := 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
    let wInstVal := CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst
    let wNarVal := CofinalOddNarrowReachedClockCm.work inpT.narrow
    let wScan2Val := WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3
    let firstCap := Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (u * v) firstLo firstHi
      rowCount roomRules keyM dT.firstMulti dT.laterMulti st1.rowsGrp accCount
    let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap
      (Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit bundle.snap)
      bundle.snap bundle.ma bundle.wi bundle.na σM σW σN
    let copyCap := resumeCopyWorkCap dT rowCount accCount
    let drvCap := Wave3GConcreteGoldenDriverWorkCm.driverWorkCap
      (setupOut.groupedPool.aTailGrp.length + 2) ledgerT driverBounds
    Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
      (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
      (stage4TotalStagesWorkCap M receipts.length
        wFirst wGrouped wPrelude wMainCap wRecCap wPrepCap
        wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstCap mixCap)
        (copyCap + 1 + drvCap)) ≤
      publicBudget kClock (u * v)

private theorem groupedArchive_ne_narrowAt :
    CofinalPostNarrowRecipeSlotsCm.groupedArchive ≠ CofinalPostNarrowRulesCm.narrowAt := by
  unfold CofinalPostNarrowRecipeSlotsCm.groupedArchive CofinalHistoryResidentMountCm.source
    CofinalDriverLayoutCm.mainPort shared
  split_ifs <;> nofun

private theorem map_eqRec_rows {n₁ n₂ : ℕ} (h : n₁ = n₂) (rs : List (Row n₁)) :
    (h ▸ rs : List (Row n₂)).map (fun r => FullPrivateParityCm.augmented r.retained) =
      rs.map (fun r => FullPrivateParityCm.augmented r.retained) := by
  cases h; rfl

private theorem snapshotInput_buildPostScan2_fields {N : ℕ}
    (d : TwoPassOddNarrowData N)
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (hMInst : d.mInst =
      CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.maskReceipt
          (mWideOfPrep mPrep wideDone CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
          CofinalWidePortsMountCm.write (mWideOfPrep mPrep wideDone) CofinalPostNarrowRulesCm.maskReceipt
            (mWideOfPrep mPrep wideDone CofinalPostNarrowRulesCm.historyReceipt)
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
      tape (Survey.state (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0))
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
    let b := buildPostScan2SnapshotAndTraces d mPrep wideDone loInst hiInst rsInst hMInst
      base accCount privateCount firstLo firstHi commonLo countCall key M W A records
      hMainBookPrep hWideBookPrep hNarBookPrep hOrigPrep
      hRecipeFree hRationalFree hStockHeader hStockRows hBootFree hCursor hStamp hParityFree
      seedModel seedA seedFit seedPath hSeedPrep
      degM QM rM capM seedM outsM rowsM typedM fitM hdrM archM
      degW QW rW capW seedW outsW rowsW typedW fitW hdrW archW
      degN QN rN capN seedN outsN rowsN typedN fitN hdrN archN
    let u0 := snapshotInput b.snap b.ma b.wi b.na
      (projectedPayload b.ma.outs b.ma.rows)
      (projectedPayload b.wi.outs b.wi.rows)
      (projectedPayload b.na.outs b.na.rows)
      (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows (b.na))
    u0.N = N ∧
    u0.k = (AcceptedFieldArchiveCm.accepted outsN).length + 1 ∧
    u0.family = CofinalCRTResidentContextsCm.family
      (ResidentAcceptedFamilyCm.output N degM (projectedPayload outsM rowsM) seedM)
      (ResidentAcceptedFamilyCm.output N degW (projectedPayload outsW rowsW) seedW)
      (ResidentAcceptedFamilyCm.output N degN (projectedPayload outsN rowsN) seedN)
      M W A ∧
    u0.resident = MixedExpandedFlagsCm.Resident.mk
      ⟨(MixedProbeBooksCm.merged M W A).left.left,
        CofinalCRTResidentContextsCm.counts u0.family, countCall⟩
      privateCount (WideAuxJobInputCm.origin privateCount N) (d.pastEnd ++ d.frontEnd) ∧
    u0.seedA = seedA ∧
    u0.widthInfo = ⟨WideMainDemandCm.info commonLo (FifthOwnRationalPopulation.rationalCutoff N) records, N.size⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem afterNarrowRules_groupedArchive_eq {mNar : Store Tape Cell}
    {base : ℕ} {firstM laterM : List ReachedNarrowMultiRuleFramesCm.Multi} {v : List Cell}
    (h : mNar CofinalPostNarrowRecipeSlotsCm.groupedArchive = v) :
    Wave3GConcreteGoldenStage3InstCm.afterNarrowRules mNar base firstM laterM
      CofinalPostNarrowRecipeSlotsCm.groupedArchive = v := by
  unfold Wave3GConcreteGoldenStage3InstCm.afterNarrowRules CofinalWidePortsMountCm.write
  rw [ite_eq_right groupedArchive_ne_narrowAt]
  exact h

private theorem afterNarrowRules_recipeSource_eq {mNar : Store Tape Cell}
    {base : ℕ} {firstM laterM : List ReachedNarrowMultiRuleFramesCm.Multi}
    (h : mNar CofinalPostNarrowRecipeSlotsCm.recipeSource = []) :
    Wave3GConcreteGoldenStage3InstCm.afterNarrowRules mNar base firstM laterM
      CofinalPostNarrowRecipeSlotsCm.recipeSource = [] := by
  unfold Wave3GConcreteGoldenStage3InstCm.afterNarrowRules CofinalWidePortsMountCm.write
  rw [ite_eq_right (by nofun)]
  exact h

private theorem mirrored_afterNarrowRecipes_eq_postScan2 {N : ℕ}
    (m : Store Tape Cell) (d : TwoPassOddNarrowData N) (base accCount : ℕ)
    (hEq : m = CofinalOddNarrowRunCm.returned d.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))) :
    CofinalNativeMixedReachedCm.mirrored (afterNarrowRecipes m base d.firstMulti d.laterMulti accCount) =
      postScan2MirroredStore d base accCount := by
  rw [hEq]; rfl

attribute [local irreducible]
  Wave3GConcreteGoldenOddNarrowReachCm.buildOddNarrowReach
  Wave3GConcreteGoldenStage4InstCm.concreteFamilyOfOpened
  Wave3GConcreteGoldenStage4ExecPackCm.concreteBodyOfOpened
  Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots
  Wave3GConcreteGoldenStage4ExecPackCm.concreteSolverLimit
  Wave3GConcreteGoldenStage4ExecPackCm.concreteRecoveryLimit
  Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload
  Wave3GConcreteGoldenExecInstCm.buildStage4ConcreteLedger
  Wave3GConcreteGoldenStage4ViewBridgeCm.buildPostScan2SnapshotAndTraces
  Wave3GConcreteGoldenStage4ViewBridgeCm.postScan2MirroredStore
  CofinalMixedCoreLiveCm.snapshotInput
  CofinalMixedCoreLiveCm.readyFields
  CofinalNativeMixedReachedCm.mirrored
  Wave3GConcreteGoldenStage3InstCm.afterNarrowRules
  Wave3GConcreteGoldenStage3InstCm.afterNarrowRecipes
  Wave3GConcreteGoldenFibreMemberCm.narrowScan2Store
  CofinalOddNarrowRunCm.returned
  CofinalOddNarrowRunCm.afterHistory
  CofinalOddNarrowRunCm.update
  CofinalWidePortsMountCm.write
  CofinalWideUniformDemandAppendCm.write
  CofinalMixedInstallExecCm.installed
  CofinalNativeResumeCm.view
  Wave3GConcreteCRTDepositRootCm.preResumeBase
  Wave3GConcreteCRTDepositRootCm.wireOfMixedStore

private structure Stage4SideResult
    {u v k : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (pos : 0 < u * v) (big : 1 < u * v)
    (startClass : Classes u v)
    (reference ledgerT : Ledger (u * v))
    (F : Family (u * v) k) (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (columns : ℕ) (ready : BitYFlag.Ready F body columns)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) k F body))
    (midS : List Bool)
    (scratch : ReachedRecoverStageCm.Scratch)
    (firstCerts laterCerts : List PrivateCompletionMaskCm.Certificate)
    (eraseCost : ℕ)
    (hScalarRoom : (u * v).size + 2 ≤ ledgerT.windows.limit)
    (hScalarCtx : width (num (u * v).size) ≤ ledgerT.windows.limit)
    (hScalarOrig : ∀ r ∈ ledgerT.original,
      width (r.output ledgerT.windows.field ledgerT.windows.low ledgerT.windows.high) ≤
        ledgerT.windows.limit ∧
      (RetainedScalarViewCm.emitted
        ⟨u * v, pos, ledgerT.windows.field, ledgerT.windows.low, ledgerT.windows.high, r⟩).length ≤
        ledgerT.windows.limit)
    (σM σW σN mixCapRef copyCapRef drvCapRef : ℕ)
    (mMir : Store Tape Cell) where
  limit : ℕ
  snap : Snapshot (u * v) mMir
  sized : SurveyFit snap limit
  ma : FieldTrace (u * v) mMir .main
  wi : FieldTrace (u * v) mMir .wide
  na : FieldTrace (u * v) mMir .narrow
  hHdrM : mMir (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σM (u * v) ma.degree ma.Q ma.r ma.seed)
  hHdrW : mMir (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σW (u * v) wi.degree wi.Q wi.r wi.seed)
  hHdrN : mMir (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σN (u * v) na.degree na.Q na.r na.seed)
  hMixCapEq : Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap limit snap ma wi na σM σW σN = mixCapRef
  nStore : Store NarrowErasureInputsCm.Narrow Cell
  oldBand : Store Bands Cell
  maskStore : Store WideQualifiedMaskCm.Mask Cell
  requestsStore : Store WideQualifiedMaskCm.Demand Cell
  wideStore : Store NarrowWideFactorMountCm.Wide Cell
  clearMiss : nStore NarrowTwoPassCommitCm.laterMiss = []
  readFirstCerts : nStore NarrowTwoPassCommitCm.firstKeys =
    (PrivateCompletionDictionaryCm.frames firstCerts).reverse
  readLaterCerts : nStore NarrowTwoPassCommitCm.laterKeys =
    (PrivateCompletionDictionaryCm.frames laterCerts).reverse
  sameBand : ∀ i, maskStore (.inl (.inl i)) = NarrowErasureRunCm.bandOf nStore oldBand (.inl i)
  keptBand : ∀ i, ledgerT.resident.erasure (erasureBand i) =
    NarrowErasureRunCm.bandOf nStore oldBand (.inl i)
  erased : WideErasureUseCm.block.Exec
    (WideQualifiedMaskCm.bank maskStore requestsStore
      (WideCompletionGateCm.bank
        (wideStore WideReachedMainErasureCm.certPort)
        (PrivateCompletionDictionaryCm.frames (firstCerts ++ laterCerts)).reverse
        (nStore NarrowTwoPassCommitCm.firstMiss) [] []) [])
    ledgerT.resident.erasure eraseCost
  blankFirst : oldBand (.inl PrivateSeededPairedBandsCm.firstKeyPort) = []
  blankLater : oldBand (.inl PrivateSeededPairedBandsCm.laterKeyPort) = []
  blankFail : oldBand bandFailure = []
  scanScratch : Store Walk.Port Cell
  viewEqExact :
    let aExact := projectedPayload ma.outs ma.rows
    let bExact := projectedPayload wi.outs wi.rows
    let cExact := projectedPayload na.outs na.rows
    let cpExact : na.AcceptedRows cExact := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows (na))
    let uIn := snapshotInput snap ma wi na aExact bExact cExact cpExact
    let flds := CofinalWinningMixedCm.store mMir (readyFields ma wi na aExact bExact cExact) (fun _ => [])
    let mMix : Store Tape Cell := fun p => (installed flds uIn) (.inl p)
    CofinalNativeResumeCm.view mMix =
      NarrowWideFactorMountCm.bank
        (Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT (concreteCaps F reference) slots
          scratch nStore wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) qQuota)
        scanScratch
  outDriver : Store ReachedBandPrivateDriverCm.Tape Cell
  driverWork : ℕ
  hDriverExec : ∀ (hCommon : Common reference ledgerT),
    ReachedNarrowDriverCm.fixedBlock.Exec
      ((Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body big ledgerT
        (concreteCaps F reference) slots scratch nStore oldBand maskStore requestsStore wideStore
        firstCerts laterCerts eraseCost columns (concreteSolverLimit ledgerT)
        (concreteRecoveryLimit body slots) clearMiss readFirstCerts readLaterCerts sameBand
        keptBand erased ready (concreteSolveFit ledgerT)
        (concreteRecoverFit body reference ledgerT slots big hCommon
          hScalarRoom hScalarCtx hScalarOrig)).input ((canonPair startClass).a : A u v) qQuota)
      outDriver (drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0) driverWork
  hDriverCov : Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
    (drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0)
  hDriverCompact : ∀ i, outDriver (compactAt i) =
    Compact.output (u * v)
      (chosen ledgerT (concreteCaps F reference) (u * v).size qQuota positive
        ((canonPair startClass).a : A u v) slots
        (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).answer i
  hDriverSafe : ∀ fac,
    (chosen ledgerT (concreteCaps F reference) (u * v).size qQuota positive
      ((canonPair startClass).a : A u v) slots
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).answer = some fac →
    BitXHeap.Safe (u * v) fac
  hCopyWorkLe : Wave3GConcreteMixedWorkBoundsCm.copyWorkBound WideReachedMainErasureCm.certPort
    (Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT (concreteCaps F reference) slots
      scratch nStore wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) qQuota) ≤
    copyCapRef
  hDriverWorkLe : driverWork ≤ drvCapRef

set_option maxHeartbeats 3000000 in
private def buildStage4SideOfMirrored
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (lo hi M minRows rowCount countCall : ℕ) (receipts : List T)
    (mRecA : Store Tape Cell)
    (reference : Ledger (u * v))
    (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (columns : ℕ) (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (flags cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1))
    (cfd : ConcreteFibreReplayData (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 ready0 flags cMainRef cWideRef cNarRef midS t)
    (mMir : Store Tape Cell)
    (hMirEq : mMir = postScan2MirroredStore cfd.dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length) :
    let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
    let bundleRef := buildPostScan2SnapshotAndTraces cfd.dT cfd.mPrepT cfd.wideDoneT
      cfd.inpT.loInst cfd.inpT.hiInst (st1.hqN ▸ cfd.inpT.rsInst) cfd.hMInstEq
      rowCount accCount rowCount cfd.firstLo cfd.firstHi cfd.commonLo countCall
      cfd.keyM cfd.bookM cfd.bookW cfd.bookA cfd.recordsT
      cfd.hMainBookPrep cfd.hWideBookPrep cfd.hNarBookPrep cfd.hOrigPrep
      cfd.hRecipeCtxFree cfd.hRationalFree cfd.hStockHeader cfd.hStockRows cfd.hBootFree
      cfd.hCursorMir cfd.hStampMir cfd.hParityFree
      cfd.seedModelT (canonPair x.1).a (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).1
      cfd.hSeedPath cfd.hSeedPrep
      (nMain (u * v)) cfd.QM cfd.rM cfd.capM cfd.seedM st1.outsMain st1.rowsMain st1.hTypedMain cfd.fitM ⟨cfd.σM, cfd.hdrM⟩ cfd.archM
      (nWide (B column) (u * v)) cfd.QW cfd.rW cfd.capW cfd.seedW st1.outsWide st1.rowsWide st1.hTypedWide cfd.fitW ⟨cfd.σW, cfd.hdrW⟩ cfd.archW
      (nGrp (u * v)) cfd.QN cfd.rN cfd.capN cfd.seedN st1.outsGrp st1.rowsGrp st1.hTypedGrp cfd.fitN ⟨cfd.σN, cfd.hdrN⟩ cfd.archN
    Stage4SideResult pos big x.1 reference cfd.ledgerT (concreteFamilyOfOpened setupOut) body
      qQuota positive columns ready
      (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
      midS cfd.scratch
      (cfd.dT.firstMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
      (cfd.dT.laterMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
      cfd.eraseCost cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig
      cfd.σM cfd.σW cfd.σN
      (Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap
        (Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit bundleRef.snap)
        bundleRef.snap bundleRef.ma bundleRef.wi bundleRef.na cfd.σM cfd.σW cfd.σN)
      (resumeCopyWorkCap cfd.dT rowCount accCount)
      (Wave3GConcreteGoldenDriverWorkCm.driverWorkCap
        (setupOut.groupedPool.aTailGrp.length + 2) cfd.ledgerT cfd.driverBounds)
      mMir := by
  cases hMirEq
  have hSeedLt : (canonPair x.1).a < u * v :=
    (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).1
  have hSeedVal : ((canonPair x.1).a : A u v).val = (canonPair x.1).a :=
    (stage1_seed_properties .nil PrivatePlanInputCm.caps x.1).2.1
  let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
  let bundle := buildPostScan2SnapshotAndTraces cfd.dT cfd.mPrepT cfd.wideDoneT
    cfd.inpT.loInst cfd.inpT.hiInst (st1.hqN ▸ cfd.inpT.rsInst) cfd.hMInstEq
    rowCount accCount rowCount cfd.firstLo cfd.firstHi cfd.commonLo countCall
    cfd.keyM cfd.bookM cfd.bookW cfd.bookA cfd.recordsT
    cfd.hMainBookPrep cfd.hWideBookPrep cfd.hNarBookPrep cfd.hOrigPrep
    cfd.hRecipeCtxFree cfd.hRationalFree cfd.hStockHeader cfd.hStockRows cfd.hBootFree
    cfd.hCursorMir cfd.hStampMir cfd.hParityFree
    cfd.seedModelT (canonPair x.1).a hSeedLt cfd.hSeedPath cfd.hSeedPrep
    (nMain (u * v)) cfd.QM cfd.rM cfd.capM cfd.seedM st1.outsMain st1.rowsMain st1.hTypedMain cfd.fitM ⟨cfd.σM, cfd.hdrM⟩ cfd.archM
    (nWide (B column) (u * v)) cfd.QW cfd.rW cfd.capW cfd.seedW st1.outsWide st1.rowsWide st1.hTypedWide cfd.fitW ⟨cfd.σW, cfd.hdrW⟩ cfd.archW
    (nGrp (u * v)) cfd.QN cfd.rN cfd.capN cfd.seedN st1.outsGrp st1.rowsGrp st1.hTypedGrp cfd.fitN ⟨cfd.σN, cfd.hdrN⟩ cfd.archN
  have hPresSt1 : ∀ k : CofinalLiveFieldFamilyCm.Kind, ∀ p : FreshSetupEntryCm.Tape,
      postScan2MirroredStore cfd.dT rowCount accCount (CofinalLiveFieldFamilyCm.source k p) =
        cfd.mPrepT (CofinalLiveFieldFamilyCm.source k p) := by
    have hRaw := (stage3_postNarrow_preserves_stage1_ports cfd.mPrepT cfd.wideDoneT
      cfd.inpT.loInst cfd.inpT.hiInst (st1.hqN ▸ cfd.inpT.rsInst)
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach cfd.dT))
      rowCount accCount cfd.dT.firstMulti cfd.dT.laterMulti).1
    intro k p
    unfold postScan2MirroredStore
    rw [cfd.hMInstEq]
    exact hRaw k p
  have hHdrM : postScan2MirroredStore cfd.dT rowCount accCount
      (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header cfd.σM (u * v) bundle.ma.degree bundle.ma.Q bundle.ma.r bundle.ma.seed) := by
    dsimp only [bundle]
    unfold Wave3GConcreteGoldenStage4ViewBridgeCm.buildPostScan2SnapshotAndTraces
    exact (hPresSt1 .main CompactSourcePlanCm.headerPort).trans cfd.hdrM
  have hHdrW : postScan2MirroredStore cfd.dT rowCount accCount
      (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header cfd.σW (u * v) bundle.wi.degree bundle.wi.Q bundle.wi.r bundle.wi.seed) := by
    dsimp only [bundle]
    unfold Wave3GConcreteGoldenStage4ViewBridgeCm.buildPostScan2SnapshotAndTraces
    exact (hPresSt1 .wide CompactSourcePlanCm.headerPort).trans cfd.hdrW
  have hHdrN : postScan2MirroredStore cfd.dT rowCount accCount
      (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header cfd.σN (u * v) bundle.na.degree bundle.na.Q bundle.na.r bundle.na.seed) := by
    dsimp only [bundle]
    unfold Wave3GConcreteGoldenStage4ViewBridgeCm.buildPostScan2SnapshotAndTraces
    exact (hPresSt1 .narrow CompactSourcePlanCm.headerPort).trans cfd.hdrN
  let aExact := projectedPayload bundle.ma.outs bundle.ma.rows
  let bExact := projectedPayload bundle.wi.outs bundle.wi.rows
  let cExact := projectedPayload bundle.na.outs bundle.na.rows
  let cpExact : bundle.na.AcceptedRows cExact := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows (bundle.na))
  let uIn := snapshotInput bundle.snap bundle.ma bundle.wi bundle.na aExact bExact cExact cpExact
  let flds := CofinalWinningMixedCm.store
    (postScan2MirroredStore cfd.dT rowCount accCount)
    (readyFields bundle.ma bundle.wi bundle.na aExact bExact cExact) (fun _ => [])
  let mMix : Store Tape Cell := fun p => (installed flds uIn) (.inl p)
  have hMixPres : ∀ p : Tape, (∀ q ∈ installedWrittenPorts, p ≠ q) →
      mMix p = postScan2MirroredStore cfd.dT rowCount accCount p :=
    fun p hp => installed_raw_other flds uIn p hp
  have hMeta := snapshotInput_buildPostScan2_fields cfd.dT cfd.mPrepT cfd.wideDoneT
    cfd.inpT.loInst cfd.inpT.hiInst (st1.hqN ▸ cfd.inpT.rsInst) cfd.hMInstEq
    rowCount accCount rowCount cfd.firstLo cfd.firstHi cfd.commonLo countCall
    cfd.keyM cfd.bookM cfd.bookW cfd.bookA cfd.recordsT
    cfd.hMainBookPrep cfd.hWideBookPrep cfd.hNarBookPrep cfd.hOrigPrep
    cfd.hRecipeCtxFree cfd.hRationalFree cfd.hStockHeader cfd.hStockRows cfd.hBootFree
    cfd.hCursorMir cfd.hStampMir cfd.hParityFree
    cfd.seedModelT (canonPair x.1).a hSeedLt cfd.hSeedPath cfd.hSeedPrep
    (nMain (u * v)) cfd.QM cfd.rM cfd.capM cfd.seedM st1.outsMain st1.rowsMain st1.hTypedMain cfd.fitM ⟨cfd.σM, cfd.hdrM⟩ cfd.archM
    (nWide (B column) (u * v)) cfd.QW cfd.rW cfd.capW cfd.seedW st1.outsWide st1.rowsWide st1.hTypedWide cfd.fitW ⟨cfd.σW, cfd.hdrW⟩ cfd.archW
    (nGrp (u * v)) cfd.QN cfd.rN cfd.capN cfd.seedN st1.outsGrp st1.rowsGrp st1.hTypedGrp cfd.fitN ⟨cfd.σN, cfd.hdrN⟩ cfd.archN
  have hRadixMix :
      let wRad := CofinalMeasuredRadixWidthCm.chosen
        ⟨WideMainDemandCm.info cfd.commonLo (FifthOwnRationalPopulation.rationalCutoff (u * v)) cfd.recordsT,
          (u * v).size⟩
      mMix CofinalWinningRecoveryBootCm.queryWidth = tape (num wRad) ∧
      mMix CofinalWinningRecoveryBootCm.queryZeros = List.replicate wRad (.bit false) ∧
      mMix CofinalWinningRecoveryBootCm.tableWidth = tape (num wRad) ∧
      mMix CofinalWinningRecoveryBootCm.regroupZeros = List.replicate wRad (.bit false) ∧
      mMix CofinalWinningRecoveryBootCm.queryContext = [.bit true] := by
    have hR := installed_raw_radix flds uIn
    rw [hMeta.2.2.2.2.2] at hR
    exact hR
  have hCerts := nStoreOfMix_certs_of_oddNarrow cfd.dT mMix
    (cfd.hNarKeepMix mMix hMixPres) cfd.hEndBadFalse
  have hBlanks := cfd.hOldBandBlanks mMix hMixPres
  have hSameBand := maskStoreOfMix_sameBand mMix
  have hKeptBand := cfd.hKeptBand mMix hMixPres
  have hErased := cfd.hErased mMix hMixPres hRadixMix
  have hViewEq :
      CofinalNativeResumeCm.view mMix =
        NarrowWideFactorMountCm.bank
          (Wave3GConcreteCRTDepositRootCm.preResumeBase cfd.ledgerT
            (concreteCaps (concreteFamilyOfOpened setupOut) reference)
            (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
            cfd.scratch (nStoreOfMix mMix) (wideStoreOfMix mMix) (oldBandOfMix mMix)
            (maskStoreOfMix mMix) (requestsStoreOfMix mMix) ((canonPair x.1).a : A u v) qQuota)
          (scanScratchOfMix mMix) := by
    have hUK : uIn.k = setupOut.groupedPool.aTailGrp.length + 2 := by
      rw [hMeta.2.1, st1.hAccGrp]; rfl
    have hUFam : uIn.family = body := hMeta.2.2.1.trans cfd.hFamEq
    have hUTree : uIn.resident.tree = cfd.ledgerT.resident.probes.tree := by
      rw [hMeta.2.2.2.1, hMeta.2.2.1, cfd.hFamEq]
      exact cfd.hTreeEq
    have hUSeed : uIn.seedA = ((canonPair x.1).a : A u v).val := hMeta.2.2.2.2.1.trans hSeedVal.symm
    have hMirRecipeSlots : postScan2MirroredStore cfd.dT rowCount accCount
        CofinalPostNarrowRecipeSlotsCm.recipeSource =
        batch ResidentRecipeQueueCm.message
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready) := by
      rw [concreteRecipeSlots_batch_eq_recipeTokens]
      exact cfd.hMirRecipe
    exact viewEqExact_of_mMix (postScan2MirroredStore cfd.dT rowCount accCount) flds (fun _ => rfl) uIn
      cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference)
      (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
      cfd.scratch ((canonPair x.1).a : A u v) qQuota
      hMeta.1 hUK hUFam hUTree hUSeed rfl cfd.hCtxNil cfd.hAuxNil
      cfd.hMirSigned cfd.hMirQuota cfd.hMirWide cfd.hMirNarrow hMirRecipeSlots cfd.hMirCompact
      cfd.hMirMaskBandZero cfd.hMirGateBlank cfd.hMirErasureScratch cfd.hMirDriverBlank
  have hCopyWorkLe := copyWorkBound_preResumeBase_le_cap cfd.dT rowCount accCount cfd.ledgerT
    (concreteCaps (concreteFamilyOfOpened setupOut) reference)
    (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
    cfd.scratch mMix ((canonPair x.1).a : A u v) qQuota
    hMixPres (cfd.hNarKeepMix mMix hMixPres) cfd.hEndBadFalse
  have hDrv := driverExec_of_wire_uniform_bounded (concreteFamilyOfOpened setupOut) body big
    reference cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference)
    (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0)
    cfd.scratch (nStoreOfMix mMix) (oldBandOfMix mMix) (maskStoreOfMix mMix)
    (requestsStoreOfMix mMix) (wideStoreOfMix mMix)
    (cfd.dT.firstMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
    (cfd.dT.laterMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
    cfd.eraseCost cols0 (concreteSolverLimit cfd.ledgerT)
    (concreteRecoveryLimit body (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0))
    (u * v).size qQuota positive ((canonPair x.1).a : A u v) midS
    hCerts.1 hCerts.2.1 hCerts.2.2.1 hSameBand hKeptBand hErased ready0
    (concreteSolveFit cfd.ledgerT)
    (fun hCommon => concreteRecoverFit body reference cfd.ledgerT
      (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0) big hCommon
      cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig)
    cfd.hCommon0 cfd.driverBounds cfd.hDriverFit
  let outDriver := Classical.choose hDrv
  let driverWork := Classical.choose (Classical.choose_spec hDrv)
  have hDrvSpec := Classical.choose_spec (Classical.choose_spec hDrv)
  have hChosenEq := concreteRecipeSlots_chosen_eq (concreteFamilyOfOpened setupOut) body
    cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference) (u * v).size qQuota positive
    ((canonPair x.1).a : A u v) cols0 ready0 columns ready
    (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
  exact {
    limit := Wave3GConcreteGoldenOddNarrowReachCm.postNarrowSurveyLimit bundle.snap
    snap := bundle.snap
    sized := bundle.sized
    ma := bundle.ma
    wi := bundle.wi
    na := bundle.na
    hHdrM := hHdrM
    hHdrW := hHdrW
    hHdrN := hHdrN
    hMixCapEq := rfl
    nStore := nStoreOfMix mMix
    oldBand := oldBandOfMix mMix
    maskStore := maskStoreOfMix mMix
    requestsStore := requestsStoreOfMix mMix
    wideStore := wideStoreOfMix mMix
    clearMiss := hCerts.1
    readFirstCerts := hCerts.2.1
    readLaterCerts := hCerts.2.2.1
    sameBand := hSameBand
    keptBand := hKeptBand
    erased := hErased
    blankFirst := hBlanks.1
    blankLater := hBlanks.2.1
    blankFail := hBlanks.2.2
    scanScratch := scanScratchOfMix mMix
    viewEqExact := hViewEq
    outDriver := outDriver
    driverWork := driverWork
    hDriverExec := fun hCommon => by
      have hInpEq := wireOfMixedStore_input_eq_slots (concreteFamilyOfOpened setupOut) body big
        cfd.ledgerT (concreteCaps (concreteFamilyOfOpened setupOut) reference)
        cfd.scratch (nStoreOfMix mMix) (oldBandOfMix mMix) (maskStoreOfMix mMix)
        (requestsStoreOfMix mMix) (wideStoreOfMix mMix)
        (cfd.dT.firstMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
        (cfd.dT.laterMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
        cfd.eraseCost cols0 columns (concreteSolverLimit cfd.ledgerT)
        (concreteRecoveryLimit body (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0))
        (concreteRecoveryLimit body (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready))
        hCerts.1 hCerts.2.1 hCerts.2.2.1 hSameBand hKeptBand hErased ready0 ready
        (concreteSolveFit cfd.ledgerT)
        (concreteRecoverFit body reference cfd.ledgerT
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body cols0 ready0) big hCommon
          cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig)
        (concreteRecoverFit body reference cfd.ledgerT
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready) big hCommon
          cfd.hScalarRoom cfd.hScalarCtx cfd.hScalarOrig)
        ((canonPair x.1).a : A u v) qQuota
      rw [← hInpEq]
      exact hDrvSpec.2.1 hCommon
    hDriverCov := hDrvSpec.2.2.1
    hDriverCompact := fun i => by rw [← hChosenEq]; exact hDrvSpec.2.2.2.2.1 i
    hDriverSafe := fun fac hFac => by rw [← hChosenEq] at hFac; exact hDrvSpec.2.2.2.2.2 fac hFac
    hCopyWorkLe := hCopyWorkLe
    hDriverWorkLe := hDrvSpec.1 }

attribute [local irreducible] buildStage4SideOfMirrored

set_option maxHeartbeats 3000000 in
/-- Build `FibreReplayMemberInputs` cleanly from `ConcreteFibreReplayData` with `.ledgerT = cfd.ledgerT`. -/
private def buildFibreReplayMemberInputs_with_ledger
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (lo hi M minRows rowCount countCall : ℕ) (receipts : List T)
    (mRecA : Store Tape Cell)
    (reference : Ledger (u * v))
    (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (columns : ℕ) (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (flags cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1))
    (hCapEq : cap = PrivateOversamplePortsCm.ceiling
      (FixedCofinalParametersCm.privateQuery privateRates (u * v) pos))
    (hLoEq : lo = st1.firstJob.lower) (hHiEq : hi = st1.firstJob.upper)
    (cfd : ConcreteFibreReplayData (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 ready0 flags cMainRef cWideRef cNarRef midS t) :
    { m : FibreReplayMemberInputs (S := S) (U := U) (W := W) (top := top) (cap := cap)
        rh (Link1AcceptedClosure.production_character_grh grh)
        column privateRates margin kClock pos big x.1 x.2.1 (List.ofFn x.2.2) afterA hA
        st1.qSplit st1.hqN st1.cPlan st1.aKey lo hi M minRows receipts mRecA reference
        (concreteFamilyOfOpened setupOut) body qQuota positive columns ready
        (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
        flags st1.cFirst st1.cGrouped st1.cPrelude cMainRef cWideRef cNarRef midS t //
      m.ledgerT = cfd.ledgerT } := by
  have hArchAfterRules :
      Wave3GConcreteGoldenStage3InstCm.afterNarrowRules
        (CofinalOddNarrowRunCm.returned cfd.dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach cfd.dT)))
        rowCount cfd.dT.firstMulti cfd.dT.laterMulti CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (st1.rowsGrp.map NarrowAcceptedOrdinalCm.raw) :=
    afterNarrowRules_groupedArchive_eq cfd.hGrpArchNar
  have hRecFreeAfterRules :
      Wave3GConcreteGoldenStage3InstCm.afterNarrowRules
        (CofinalOddNarrowRunCm.returned cfd.dT.mInst (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach cfd.dT)))
        rowCount cfd.dT.firstMulti cfd.dT.laterMulti CofinalPostNarrowRecipeSlotsCm.recipeSource = [] :=
    afterNarrowRules_recipeSource_eq cfd.hRecipeFreeNar
  have hPreRaw := Wave3GConcreteGoldenPostScan2WorkCm.multiRulesAndRecipes_exec_from_oddNarrow_bounded
    cfd.dT cfd.firstLo cfd.firstHi
    rowCount cfd.roomRules cfd.keyM (outs := st1.outsGrp) (rows := st1.rowsGrp)
    cfd.hCursorNar cfd.hFitRules
    cfd.hRulesFree st1.hTypedGrp hArchAfterRules hRecFreeAfterRules cfd.hWidths cfd.hFitSlots
  let firstWork := Classical.choose hPreRaw
  have hPreSpec := Classical.choose_spec hPreRaw
  have hFirstWorkLe : firstWork ≤ Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (u * v)
      cfd.firstLo cfd.firstHi rowCount cfd.roomRules cfd.keyM
      cfd.dT.firstMulti cfd.dT.laterMulti st1.rowsGrp (AcceptedFieldArchiveCm.accepted st1.outsGrp).length :=
    hPreSpec.1
  have hPreExec : Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec (narrowScan2Store cfd.inpT)
      (afterNarrowRecipes (narrowScan2Store cfd.inpT)
        rowCount cfd.dT.firstMulti cfd.dT.laterMulti (AcceptedFieldArchiveCm.accepted st1.outsGrp).length)
      firstWork := by
    rw [cfd.hNarrowEq]
    exact hPreSpec.2
  have hWideFree : afterNarrowRecipes (narrowScan2Store cfd.inpT)
      rowCount cfd.dT.firstMulti cfd.dT.laterMulti (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
      CofinalPostNarrowRulesCm.wideAt = [] := by
    rw [cfd.hNarrowEq]
    exact cfd.wideFree
  have hMirStoreEq :
      CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes (narrowScan2Store cfd.inpT)
          rowCount cfd.dT.firstMulti cfd.dT.laterMulti (AcceptedFieldArchiveCm.accepted st1.outsGrp).length) =
      postScan2MirroredStore cfd.dT rowCount (AcceptedFieldArchiveCm.accepted st1.outsGrp).length :=
    mirrored_afterNarrowRecipes_eq_postScan2 (narrowScan2Store cfd.inpT) cfd.dT rowCount
      (AcceptedFieldArchiveCm.accepted st1.outsGrp).length cfd.hNarrowEq
  let r := buildStage4SideOfMirrored rh grh column privateRates margin kClock odd pos big s x
    hA afterA setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall
    receipts mRecA reference body qQuota positive cols0 ready0 columns ready flags cMainRef cWideRef cNarRef midS t
    cfd _ hMirStoreEq
  have hSt1Exec := st1.hExecH cfd.hT
  have hUniqHT : ∀ hT',
      (screens rh (Link1AcceptedClosure.production_character_grh grh)
        (classEquiv.symm x.1) (fun i => classEquiv.symm (t i).val) empty).read (List.ofFn x.2.2) =
        some (.complete hT', afterA) → hT' = cfd.hT := by
    intro hT' hEq
    have hInj := Option.some.inj (hEq.symm.trans cfd.hReadT)
    have hRes := (Prod.mk.inj hInj).1
    cases hRes; rfl
  exact ⟨{
    outFirst := st1.outFirstOf cfd.hT
    outGrouped := st1.outGroupedOf cfd.hT
    outPrelude := st1.outPreludeOf cfd.hT
    wFirst := wFirst
    wGrouped := wGrouped
    wPrelude := wPrelude
    hFirst := fun hT' hEq => (hUniqHT hT' hEq) ▸ hSt1Exec.1
    hGrouped := hSt1Exec.2.1
    hPrelude := hSt1Exec.2.2.1
    rowsT := cfd.rowsT
    hCapT := fun hT' hEq => (hUniqHT hT' hEq) ▸ cfd.hCapT
    hFitT := cfd.hFitT
    keyWorkT := wFeed
    overheadT := cfd.overheadT
    wPrepCap := cfd.wPrepCap
    hLiveT := hSt1Exec.2.2.2.1
    hKeyT := by
      have hK := hSt1Exec.2.2.2.2.1
      rw [← hLoEq, ← hHiEq] at hK
      exact hK
    hPlanT := hSt1Exec.2.2.2.2.2.1
    hSavedRowsT := by
      have hSaved := hSt1Exec.2.2.2.2.2.2.2.1
      have hMapEq : (cfd.rowsT.map fun row => FullPrivateParityCm.augmented row.retained) =
          cfd.hT.rows.take (PrivateOversamplePortsCm.ceiling
            (FixedCofinalParametersCm.privateQuery privateRates (u * v) pos)) := by
        rw [← hCapEq, ← map_eqRec_rows st1.hqN cfd.rowsT]
        exact cfd.hCapT
      rw [hMapEq]
      exact hSaved
    hRecFitsT := cfd.hRecFitsT
    hLocalFitsT := cfd.hLocalFitsT
    mPrepT := cfd.mPrepT
    historyFirstT := cfd.historyFirstT
    hPrepStepT := cfd.hPrepStepT
    hFitsFactorT := cfd.hFitsFactorT
    hReadHistT := cfd.hReadHistT
    inpT := cfd.inpT
    hCoinsT := cfd.hCoinsT
    ledgerT := cfd.ledgerT
    mainField := cfd.mainField
    mainRows := cfd.mainRows
    maskEq := cfd.maskEq
    rulesEq := cfd.rulesEq
    probesEq := cfd.probesEq
    ss := cfd.ss
    src := cfd.src
    sameFlags := cfd.sameFlags
    hsub := cfd.hsub
    hScalarRoom := cfd.hScalarRoom
    hScalarCtx := cfd.hScalarCtx
    hScalarOrig := cfd.hScalarOrig
    base := rowCount
    firstM := cfd.dT.firstMulti
    laterM := cfd.dT.laterMulti
    outs := st1.outsGrp
    firstWork := firstWork
    hPreExec := hPreExec
    wideFree := hWideFree
    limit := r.limit
    snap := r.snap
    sized := r.sized
    ma := r.ma
    wi := r.wi
    na := r.na
    σM := cfd.σM
    σW := cfd.σW
    σN := cfd.σN
    hHdrM := r.hHdrM
    hHdrW := r.hHdrW
    hHdrN := r.hHdrN
    scratch := cfd.scratch
    nStore := r.nStore
    oldBand := r.oldBand
    maskStore := r.maskStore
    requestsStore := r.requestsStore
    wideStore := r.wideStore
    firstCerts := cfd.dT.firstMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate
    laterCerts := cfd.dT.laterMulti.map ReachedNarrowMultiRuleFramesCm.Multi.certificate
    eraseCost := cfd.eraseCost
    clearMiss := r.clearMiss
    readFirstCerts := r.readFirstCerts
    readLaterCerts := r.readLaterCerts
    sameBand := r.sameBand
    keptBand := r.keptBand
    erased := r.erased
    blankFirst := r.blankFirst
    blankLater := r.blankLater
    blankFail := r.blankFail
    scanScratch := r.scanScratch
    viewEqExact := r.viewEqExact
    outDriver := r.outDriver
    driverWork := r.driverWork
    hDriverExec := r.hDriverExec
    hDriverCov := r.hDriverCov
    hDriverCompact := r.hDriverCompact
    hDriverSafe := r.hDriverSafe
    hBillFits := by
      have hMono :
          let accCount := (AcceptedFieldArchiveCm.accepted st1.outsGrp).length
          let src := afterNarrowRecipes (narrowScan2Store cfd.inpT) rowCount cfd.dT.firstMulti cfd.dT.laterMulti accCount
          let bStore := Wave3GConcreteCRTDepositRootCm.preResumeBase cfd.ledgerT
            (concreteCaps (concreteFamilyOfOpened setupOut) reference)
            (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
            cfd.scratch r.nStore r.wideStore r.oldBand r.maskStore r.requestsStore ((canonPair x.1).a : A u v) qQuota
          let wMainCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := st1.qSplit.N)
            wFeed (CofinalMainSignedContextCm.fare st1.qSplit st1.aKey.key lo hi)
            (CappedPrivateDescendantBatchCm.loadPrice cfd.rowsT) cfd.rowsT.length cfd.overheadT top W (fuel st1.qSplit.N)
          let wRecCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap cfd.rowsT.length M
          let wWideVal := CofinalWideSharpPrefixRateCm.price (Wave3GConcreteGoldenStage3InstCm.wideRates column margin)
            cfd.inpT.qWide ⟨cfd.inpT.xWide, rfl⟩ cfd.inpT.uWide cfd.inpT.loWide cfd.inpT.hiWide
            cfd.inpT.firstLoWide cfd.inpT.firstHiWide cfd.inpT.KWide cfd.inpT.mainWide
          let wScan1Val := WideReachedFactorReturnCm.inspectFee cfd.inpT.xs1 cfd.inpT.B1 + 1 + 3
          let wMirVal := 3 * (cfd.inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
          let wInstVal := CofinalWideUniformDemandAppendCm.cost cfd.inpT.loInst cfd.inpT.hiInst cfd.inpT.roomInst cfd.inpT.rsInst
          let wNarVal := CofinalOddNarrowReachedClockCm.work cfd.inpT.narrow
          let wScan2Val := WideReachedFactorReturnCm.inspectFee cfd.inpT.xs2 cfd.inpT.B2 + 1 + 3
          let firstCap := Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap (u * v) cfd.firstLo cfd.firstHi
            rowCount cfd.roomRules cfd.keyM cfd.dT.firstMulti cfd.dT.laterMulti st1.rowsGrp accCount
          let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap r.limit r.snap r.ma r.wi r.na cfd.σM cfd.σW cfd.σN
          Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
            (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
            (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
            (stage4TotalStagesWorkCap M receipts.length
              wFirst wGrouped wPrelude wMainCap wRecCap cfd.wPrepCap
              wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
              (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixCap)
              (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
                WideReachedMainErasureCm.certPort bStore + 1 + r.driverWork)) ≤
          Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
            (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
            (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
            (stage4TotalStagesWorkCap M receipts.length
              wFirst wGrouped wPrelude wMainCap wRecCap cfd.wPrepCap
              wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
              (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstCap mixCap)
              (resumeCopyWorkCap cfd.dT rowCount accCount + 1 +
                Wave3GConcreteGoldenDriverWorkCm.driverWorkCap
                  (setupOut.groupedPool.aTailGrp.length + 2) cfd.ledgerT cfd.driverBounds)) := by
        dsimp only
        have hC := r.hCopyWorkLe
        have hD := r.hDriverWorkLe
        unfold Wave3GConcreteRunsFromLandingCm.landingBill stage4TotalStagesWorkCap
          Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
        dsimp only
        omega
      refine hMono.trans ?_
      rw [r.hMixCapEq]
      exact cfd.hBillFits }, rfl⟩

/-- Build `FibreReplayMemberInputs` cleanly from `ConcreteFibreReplayData`. -/
def buildFibreReplayMemberInputs
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (lo hi M minRows rowCount countCall : ℕ) (receipts : List T)
    (mRecA : Store Tape Cell)
    (reference : Ledger (u * v))
    (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (columns : ℕ) (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (flags cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1))
    (hCapEq : cap = PrivateOversamplePortsCm.ceiling
      (FixedCofinalParametersCm.privateQuery privateRates (u * v) pos))
    (hLoEq : lo = st1.firstJob.lower) (hHiEq : hi = st1.firstJob.upper)
    (cfd : ConcreteFibreReplayData (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 ready0 flags cMainRef cWideRef cNarRef midS t) :
    FibreReplayMemberInputs (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh (Link1AcceptedClosure.production_character_grh grh)
      column privateRates margin kClock pos big x.1 x.2.1 (List.ofFn x.2.2) afterA hA
      st1.qSplit st1.hqN st1.cPlan st1.aKey lo hi M minRows receipts mRecA reference
      (concreteFamilyOfOpened setupOut) body qQuota positive columns ready
      (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
      flags st1.cFirst st1.cGrouped st1.cPrelude cMainRef cWideRef cNarRef midS t :=
  (buildFibreReplayMemberInputs_with_ledger rh grh column privateRates margin kClock odd pos big s x
    hA afterA setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts
    mRecA reference body qQuota positive cols0 ready0 columns ready flags cMainRef cWideRef cNarRef midS t
    hCapEq hLoEq hHiEq cfd).1

private theorem buildFibreReplayMemberInputs_ledgerT
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (big : 1 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (lo hi M minRows rowCount countCall : ℕ) (receipts : List T)
    (mRecA : Store Tape Cell)
    (reference : Ledger (u * v))
    (body : T) (qQuota : ℕ) (positive : 0 < qQuota)
    (cols0 : ℕ) (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (columns : ℕ) (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (flags cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre x.1 (endpointClasses x.1 x.2.1))
    (hCapEq : cap = PrivateOversamplePortsCm.ceiling
      (FixedCofinalParametersCm.privateQuery privateRates (u * v) pos))
    (hLoEq : lo = st1.firstJob.lower) (hHiEq : hi = st1.firstJob.upper)
    (cfd : ConcreteFibreReplayData (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 ready0 flags cMainRef cWideRef cNarRef midS t) :
    (buildFibreReplayMemberInputs rh grh column privateRates margin kClock odd pos big s x hA afterA
      setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
      reference body qQuota positive cols0 ready0 columns ready flags cMainRef cWideRef cNarRef midS t
      hCapEq hLoEq hHiEq cfd).ledgerT = cfd.ledgerT :=
  (buildFibreReplayMemberInputs_with_ledger rh grh column privateRates margin kClock odd pos big s x
    hA afterA setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts
    mRecA reference body qQuota positive cols0 ready0 columns ready flags cMainRef cWideRef cNarRef midS t
    hCapEq hLoEq hHiEq cfd).2

/-- **Single 1-Call Builder for `Stage34ExecInstBundle.memberOf` & `anchorLedgerEq`**:
Given `Stage1BridgeData`, Stage-2 anchor data, and a per-fibre `ConcreteFibreReplayData`
(whose anchor ledger equals `buildStage4ConcreteLedger ...`), directly returns BOTH
`Stage34ExecInstBundle.memberOf` and `Stage34ExecInstBundle.anchorLedgerEq`! -/
def buildMemberOfAndAnchorEq
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    {u v S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin kClock odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hreadA : (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (hunit : IsUnit ((canonical x.1).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    (wFirst wGrouped wPrelude wFeed : ℕ)
    (st1 : Stage1BridgeData rh grh column privateRates margin kClock odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    {cost : ℕ → ℕ → ℕ}
    (readyRun : Ready st1.cPlan st1.aKey S U W)
    (paidRun : Paid st1.cPlan st1.aKey S U W cost top)
    (inputFits : st1.qSplit.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output st1.qSplit.N
      (desk st1.qSplit.N U) (fuel st1.qSplit.N) ≤ W)
    (lo hi M minRows rowCount countCall peelLimit : ℕ)
    (hCapEq : cap = PrivateOversamplePortsCm.ceiling
      (FixedCofinalParametersCm.privateQuery privateRates (u * v) pos))
    (hLoEq : lo = st1.firstJob.lower) (hHiEq : hi = st1.firstJob.upper)
    (rowsA : List (Row st1.qSplit.N))
    (hCapA : (st1.hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMainRef tailMain cWideRef cNarRef midS : List Bool)
    (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMainRef ++ tailMain)
    (hAfterAll : afterA =
      (st1.cFirst ++ st1.cGrouped ++ st1.cPrelude ++ cMainRef ++ ([] ++ (cWideRef ++ cNarRef))) ++ midS)
    (completedA : List (ReachedRow st1.qSplit.N)) (numberedA : List (Record st1.qSplit.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (cols0 : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
      (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp) cols0)
    (hCountCall : concreteCountCall setupOut.groupedPool.aTailGrp.length cols0 ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (firstMulti laterMulti : List ReachedNarrowMultiRuleFramesCm.Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (report : List Bool) (original : List (ReachedRow (u * v))) (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount (firstMulti ++ laterMulti)) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount (firstMulti ++ laterMulti) pastItems frontItems)
    (flags : List Bool)
    (hQuotaLe : ∀ (big : 1 < u * v) (q : ℕ),
      q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      let ref := buildStage4ConcreteLedger big setupOut
        (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
          st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp)
        cols0 countCall ready0 hCountCall erasure wideItems
        (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
        report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
      q ≤ ref.count ∧
      Wave3GSparseFiniteLossCm.sparsePacketLen ref.records ref.count ≤ midS.length)
    (cfdOf : ∀ (big : 1 < u * v)
      (q : ℕ) (positive : 0 < q), q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
        st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
      let ref := buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
        hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
        aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert
      ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
        ConcreteFibreReplayData (S := S) (U := U) (W := W) (top := top) (cap := cap)
          rh grh column privateRates margin kClock odd pos big s x hA afterA setupOut
          wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall receipts mRecA
          ref body q positive cols0 ready0 flags cMainRef cWideRef cNarRef midS t)
    (hAnchorLedger : ∀ (big : 1 < u * v)
      (q : ℕ) (positive : 0 < q) (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v)),
      (cfdOf big q positive hq (selfFibre x.1 x.2.1)).ledgerT =
        buildStage4ConcreteLedger big setupOut
          (concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
            st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp)
          cols0 countCall ready0 hCountCall erasure wideItems
          (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
          report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert) :
    let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
      st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
    { memberOf :
        ∀ (big : 1 < u * v) (columns : ℕ)
          (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
          (q : ℕ) (positive : 0 < q),
          q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
          let ref := buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
            hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
            aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
            mainCert wideCert narrowCert
          ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
            ExactMemberStage4Inputs column privateRates margin kClock
              setupOut.groupedPool.aTailGrp.length pos big
              rh (Link1AcceptedClosure.production_character_grh grh)
              x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
              (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) ref
              (concreteFamilyOfOpened setupOut) body
              (concreteCaps (concreteFamilyOfOpened setupOut) ref) q positive
              (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
              (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 //
      ∀ (big : 1 < u * v) (columns : ℕ)
        (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
        (q : ℕ) (positive : 0 < q) (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v)),
        (memberOf big columns ready q positive hq (selfFibre x.1 x.2.1)).ledger =
          buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
            hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
            aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
            mainCert wideCert narrowCert } := by
  let body := concreteBodyOfOpened setupOut st1.MMainSeed st1.MWideSeed st1.MGrpSeed
    st1.outsMain st1.rowsMain st1.outsWide st1.rowsWide st1.outsGrp st1.rowsGrp
  refine ⟨fun big columns ready q positive hq t =>
    buildExactMemberStage4Inputs_for_fibre rh (Link1AcceptedClosure.production_character_grh grh)
      column privateRates margin kClock pos big x.1 x.2.1 (List.ofFn x.2.2) afterA hA
      hreadA hunit hnoEarlySlot st1.qSplit st1.hqN st1.mounted readyRun paidRun inputFits outputFits
      lo hi M minRows rowsA hCapA afterWideProbe st1.cFirst st1.cGrouped st1.cPrelude
      cMainRef tailMain cWideRef cNarRef midS receipts hObsA hSplitA hAfterAll
      completedA numberedA hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA
      (buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
        hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
        aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert)
      (concreteFamilyOfOpened setupOut) body q positive
      (hQuotaLe big q hq).1 (hQuotaLe big q hq).2
      columns ready (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready) flags t
      (buildFibreReplayMemberInputs rh grh column privateRates margin kClock odd pos big s x
        hA afterA setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall
        receipts mRecA
        (buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
          hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
          aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
          mainCert wideCert narrowCert)
        body q positive cols0 ready0 columns ready flags cMainRef cWideRef cNarRef midS t
        hCapEq hLoEq hHiEq (cfdOf big q positive hq t)),
    fun big columns ready q positive hq =>
      buildExactMemberStage4Inputs_anchorLedgerEq rh (Link1AcceptedClosure.production_character_grh grh)
        column privateRates margin kClock pos big x.1 x.2.1 (List.ofFn x.2.2) afterA hA
        hreadA hunit hnoEarlySlot st1.qSplit st1.hqN st1.mounted readyRun paidRun inputFits outputFits
        lo hi M minRows rowsA hCapA afterWideProbe st1.cFirst st1.cGrouped st1.cPrelude
        cMainRef tailMain cWideRef cNarRef midS receipts hObsA hSplitA hAfterAll
        completedA numberedA hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA
        (buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
          hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
          aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
          mainCert wideCert narrowCert)
        (concreteFamilyOfOpened setupOut) body q positive
        (hQuotaLe big q hq).1 (hQuotaLe big q hq).2
        columns ready (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready) flags
        (buildFibreReplayMemberInputs rh grh column privateRates margin kClock odd pos big s x
          hA afterA setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall
          receipts mRecA
          (buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
            hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
            aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
            mainCert wideCert narrowCert)
          body q positive cols0 ready0 columns ready flags cMainRef cWideRef cNarRef midS (selfFibre x.1 x.2.1)
          hCapEq hLoEq hHiEq (cfdOf big q positive hq (selfFibre x.1 x.2.1)))
        ((buildFibreReplayMemberInputs_ledgerT rh grh column privateRates margin kClock odd pos big s x
          hA afterA setupOut wFirst wGrouped wPrelude wFeed st1 lo hi M minRows rowCount countCall
          receipts mRecA
          (buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
            hCountCall erasure wideItems (firstMulti ++ laterMulti) pastItems frontItems
            aux ctx lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
            mainCert wideCert narrowCert)
          body q positive cols0 ready0 columns ready flags cMainRef cWideRef cNarRef midS (selfFibre x.1 x.2.1)
          hCapEq hLoEq hHiEq (cfdOf big q positive hq (selfFibre x.1 x.2.1))).trans
          (hAnchorLedger big q positive hq))⟩

end Wave3GConcreteGoldenFibreCloseBridgeCm

#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.reduced_a_lt_mul
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.stage1_seed_properties
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.installed_raw_mixedAt
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.installed_raw_eq_cleared
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.installed_raw_constants
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.installed_raw_numerics
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.installed_raw_radix
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.installed_raw_contexts
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.installed_raw_other
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.viewEqExact_of_mMix
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.wideStoreOfMix_certPort
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.wideCertPort_not_mem_installedWrittenPorts
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.concreteRecipeSlots_ready_eq
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.concreteRecipeSlots_waiting_eq
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.concreteRecipeSlots_chosen_eq
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.buildFibreReplayMemberInputs
#print axioms Wave3GConcreteGoldenFibreCloseBridgeCm.buildMemberOfAndAnchorEq
