/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage4Cm
public import Wave3GConcreteGoldenStage3InstCm
public import CofinalCRTActualMultiReceiptsCm
public import CofinalCRTResidentContextsCm
public import CofinalOddArchiveRootReceiptCm
public import ReachedNarrowCRTWideRulesCm
public import MixedResidentFamilyCm
public import NarrowOddCommittedHistoryCm
public import Batteries.Tactic.OpenPrivate
public import Wave3GConcreteOpeningWiringCm
import all Wave3GConcreteOpeningWiringCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalNativePrivateLandingCm

public section

/-! Golden Witness Stage-4 Concrete Instantiation (`Wave3GConcreteGoldenStage3InstCm` ->
`Wave3GConcreteGoldenStage4Cm`):
1. Concrete `.sparse` phase predicate (`concreteSparseBad`) mounted via `pfxOfTail` + `guardDepth`
   + `guardedSparseLedger` + `admitOnTail`, with unconditional room-level `.sparse` bound
   (`concreteSparseBad_room_eventual`, ZERO uninterpreted depth or quota hypotheses), eventual
   `sparsePacketLen` fit inside `sparseTailBudget`, and deterministic unpack (`not_concreteSparseBad_unpack`)
   delivering `(sparseAnswer ... commonFair commonCursor).isSome = true`.
2. Concrete multi-field `Family (u * v) (m + 2)` (`concreteFamilyOfOpened`), canonical recipe slots
   (`concreteRecipeSlots` matching `CofinalPostNarrowRecipeSlotsCm.recipeTokens`), serialized
   probe-cache injectivity (`mounted_direct_probes_eq`, `narrow_request_probes_eq`), concrete
   `SlotTraceCertified` (`concreteSlotTraceCertified_of_opened`), `GoodRows` (`narrow_items_goodRows`),
   `AcceptedBook` / `Fields` eventual quota discharge (`concreteFields_quota_eventual`), and Wide/Narrow
   rule payment + rational roughness discharge from `SetupOpened` and `MainPrivateGenusLimit.Rough`.
3. End-to-end concrete Stage-4 closure (`concrete_stage4_fibrePackage` and
   `concrete_stage4_room_ready_eventual`) combining post-`scan2` mixed execution, `wireOfMixedStore`,
   `stage4_post_scan2_member_exec` across all `t : Fibre x.1 (endpointClasses x.1 x.2.1)`,
   `golden_stage4_work_fits_publicBudget_eventual`, and `golden_stage4_fibrePackage`. -/

noncomputable section
namespace Wave3GConcreteGoldenStage4InstCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open CofinalWinningDriverCm (Tape)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed)
open NativeMixedLedger (Family FieldSlot slotID)
open NativeInitializedField (Proposal)
open PrivateMixedDriverTailCm (Ledger SolveFit RecoverFit Exit chosen drawBits)
open ReachedBandPrivateDriverCm (Bands bandFailure erasureBand)
open ReachedNarrowCRTSelectedDepositCm (Root)
open ReachedNarrowCRTLiveSquareCm (MainReceipt)
open ReachedNarrowCRTRuleBookCm (Paid)
open ReachedNarrowCRTPublicCm (Common publicResult)
open ReachedNarrowCRTMemberMountCm (Wire)
open ReachedNarrowCRTSelectionCm (Aligned)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open PrivateChronological (canonPair)
open RamifiedTranslation (A)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GRealizedCRTViewCm (FibrePackage)
open Wave3GActualStoreCm (actualStore)
open Wave3GFloorReductionCm (admitOn)
open PrivateVirtualUniform (prob indicator)
open CofinalIdealWinningFloorCm (Seeded readEvent)
open Wave3GConcreteOpeningWiringCm (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups
  probeFuel setupCoinsCap pfxScreens rMainPool pfxOfTail SetupScales SetupOpened)
open Wave3GConcreteGoldenStages23Cm (cleanExcl admitOnTail admitOnTail_cover Stage23Executed)
open Wave3GConcreteGoldenStage3InstCm (wideRates wideLower wideTop wideColumns guardDepth
  guardDepth_depth_le guardDepth_eq afterNarrowRules afterNarrowRecipes stage3_postNarrow_mixed_exec)
open Wave3GConcreteGoldenStage4Cm (ProbeSame SlotTraceCertified goldenSparseBad
  not_goldenSparseBad_accepted stage4TotalStagesWork golden_stage4_work_fits_publicBudget_eventual
  Stage4MemberPostScan2 stage4_post_scan2_member_exec golden_stage4_anchor_no_factor
  golden_stage4_fibrePackage)
open private rMainPool_depth_le from Wave3GConcreteOpeningWiringCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalNativePrivateLandingCm (preludeStart groupedStart firstStart firstRest groupedRest preludeRest)
open scoped Classical BigOperators Polynomial Topology

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 180000
set_option linter.style.haveILetI false

private theorem units_rate_of_nonneg {X : ℕ → Type} {c : ℚ} (hc : 0 ≤ (c : ℝ)) :
    Rate (X := X) (c : ℝ) (fun N _ => LatePrivateCutoffs.units c N) := by
  by_cases hPos : 0 < (c : ℝ)
  · exact RetimedMainFloorSharpRateCm.units_rate hPos
  · have hc0 : c = 0 := by
      have hEq0 : (c : ℝ) = 0 := le_antisymm (not_lt.mp hPos) hc
      exact_mod_cast hEq0
    subst hc0
    have hOne : ∀ N, LatePrivateCutoffs.units 0 N = 1 := fun N => by
      simp [LatePrivateCutoffs.units]
    simpa only [Rat.cast_zero, hOne] using (Rate.c (X := X) 1)

private theorem auxGroups_rate_zero {X : ℕ → Type} :
    Rate (X := X) 0 (fun N _ => auxGroups N) :=
  (Rate.c 8).left (Rate.bits (X := X))

attribute [local irreducible]
  Wave3GConcretePrivMaxRateCm.sourceEnvelope
  Wave3GConcretePrivMaxRateCm.privEnvelope
  Wave3GExactAuxDegree.degree
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ## Section 1. Concrete `.sparse` Phase Predicate, Discharged Room Bound & Unpack -/

/-- Zero-row fallback `Ledger N` used when `guardedSparseLedger` trips a depth or count guard. -/
@[expose] def emptyLedger (N : ℕ) : Ledger N where
  resident := {
    erasure := fun _ => []
    wide := []
    narrow := []
    aux := .nil
    probes := ⟨⟨.nil, .nil, 0⟩, 0, 0, []⟩
  }
  context := .nil
  windows := ⟨0, 0, 0, 0⟩
  peelLimit := 0
  report := []
  original := []
  mask := []
  retained := []
  latch := rfl
  signedTape := fun _ => []
  shape := rfl
  actualMask := rfl
  selected := rfl
  actualSigned := rfl

theorem emptyLedger_not_quota (N : ℕ) :
    ¬ CofinalFormedSparseQuotaCm.Quota (emptyLedger N).records (emptyLedger N).count := by
  intro hq
  have hpos : 0 < (0 : ℕ) := hq.positive
  exact Nat.lt_irrefl 0 hpos

/-- Unconditional per-ledger `.sparse` failure bound: holds for EVERY `l : Ledger N` without any
`Quota` assumption because `sparseStepReader` falls back to `.done false` when `¬ Quota`. -/
theorem sparseStepReader_loss_any {N : ℕ} (l : Ledger N) :
    (Wave3GSparseQuotaInstCm.sparseStepReader l).mean
      (fun b => indicator (b = true)) ≤
    Wave3GConstantBatch.phasePrice .sparse := by
  by_cases hq : CofinalFormedSparseQuotaCm.Quota l.records l.count
  · exact Wave3GSparseQuotaInstCm.sparseStepReader_loss l hq
  · unfold Wave3GSparseQuotaInstCm.sparseStepReader
    rw [dite_eq_right hq]
    norm_num [Reader.mean, indicator, Wave3GConstantBatch.phasePrice]

/-- Unconditional depth bound `(sparseStepReader l).depth ≤ sparsePacketLen l.records l.count`. -/
theorem sparseStepReader_depth_le {N : ℕ} (l : Ledger N) :
    (Wave3GSparseQuotaInstCm.sparseStepReader l).depth ≤
      Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count := by
  unfold Wave3GSparseQuotaInstCm.sparseStepReader
  split_ifs with hq
  · rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
    exact (Wave3GAuxOneSlotAndProbeCm.exactBits_depth _).le
  · simp [Reader.depth]

/-- Coin-depth budget allocated to `rawTailS` and to `sparsePacketLen` after `rMainPool`:
`2 * sparseTailBudget column fresh N ≤ fresh - (rMainPool N (B column)).depth`. -/
@[expose] def sparseTailBudget (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  (fresh - (rMainPool N (B column)).depth) / 2

/-- Depth-guarded Stage 1–3 prefix tail reader for `.sparse`. -/
@[expose] def guardedSparseTail
    {N : ℕ} [NeZero N] (column : Parameters) (fresh : ℕ) {CS : Type} (dfltCS : CS)
    (rawTailS : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CS)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) : Reader CS :=
  guardDepth (sparseTailBudget column fresh N) dfltCS (rawTailS p)

/-- Count- and packet-depth-guarded ledger for `.sparse`: checks
`32 * units (B privateRates) N ≤ l.count`, `l.records.length ≤ 64 * units (B privateRates) N`,
and `sparsePacketLen l.records l.count ≤ cap`, falling back to `emptyLedger N` otherwise. -/
@[expose] def guardedSparseLedger {N : ℕ} (privateRates : Parameters) (cap : ℕ) (l : Ledger N) : Ledger N :=
  if 32 * LatePrivateCutoffs.units (B privateRates) N ≤ l.count ∧
      l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) N ∧
      Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤ cap
  then l else emptyLedger N

theorem guardedSparseLedger_eq {N : ℕ} {privateRates : Parameters} {cap : ℕ} {l : Ledger N}
    (hCount : 32 * LatePrivateCutoffs.units (B privateRates) N ≤ l.count)
    (hLen : l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) N)
    (hPkt : Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤ cap) :
    guardedSparseLedger privateRates cap l = l := by
  unfold guardedSparseLedger
  rw [ite_eq_left ⟨hCount, hLen, hPkt⟩]

theorem sparseStepReader_guarded_depth_le {N : ℕ} (privateRates : Parameters) (cap : ℕ)
    (l : Ledger N) :
    (Wave3GSparseQuotaInstCm.sparseStepReader (guardedSparseLedger privateRates cap l)).depth ≤ cap := by
  unfold guardedSparseLedger
  split_ifs with h
  · exact (sparseStepReader_depth_le l).trans h.2.2
  · unfold Wave3GSparseQuotaInstCm.sparseStepReader
    rw [dite_eq_right (emptyLedger_not_quota N)]
    simp [Reader.depth]

/-- Concrete `.sparse` phase fault predicate mounting `goldenSparseBad` on `pfxOfTail` +
`guardedSparseTail`, `guardedSparseLedger`, and `admitOnTail (B privateRates) (ζ privateRates) excl`. -/
@[expose] def concreteSparseBad
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (before fresh : ℕ)
    (excl : PhysicalRootedLaw.Tape → Mask (u * v))
    {CS : Type} (dfltCS : CS)
    (rawTailS : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CS)
    (rawLedgerOf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      ((CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS) →
      Ledger (u * v))
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)) : Prop :=
  goldenSparseBad
    (pfxOfTail rh grh (B column) (guardedSparseTail (N := u * v) column fresh dfltCS rawTailS))
    (fun y a => guardedSparseLedger privateRates (sparseTailBudget column fresh (u * v)) (rawLedgerOf y a))
    (admitOnTail (B privateRates) (ζ privateRates) excl)
    x

/-- Unconditional room-level `.sparse` phase probability bound for `concreteSparseBad` under the
room hypotheses of `Wave3GFloorDataCm.IdealFloorData`: ZERO uninterpreted depth or quota hypotheses! -/
theorem concreteSparseBad_room_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates
              margin k odd pos),
            let cg := Link1AcceptedClosure.production_character_grh grh
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            let excl := cleanExcl rh grh k odd s.hfit4 (B column) s.hgood
            ∀ {CS : Type} (dfltCS : CS)
              (rawTailS : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
                Reader CS)
              (rawLedgerOf : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                ((CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS) →
                Ledger (u * v)),
              let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
                (B privateRates) (ζ privateRates)
                s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
              prob (fun x => admit x ∧
                  concreteSparseBad rh grh column privateRates
                    s.toAdmitted.before s.toAdmitted.fresh excl
                    dfltCS rawTailS rawLedgerOf x) ≤
                Wave3GConstantBatch.phasePrice .sparse * prob admit := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  filter_upwards [
    Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
      z k zp colEq privateSlack marginBase hclock haux]
    with N _hSc
  intro _valid _odd _rough u v hu hv hN oddN pos s cg excl CS dfltCS rawTailS rawLedgerOf admit
  subst hN
  have : NeZero (u * v) := ⟨pos.ne'⟩
  have hmask : s.toAdmitted.mask = CofinalMainPoolAdmissionCm.onWord (N := u * v)
      (n := nMain (u * v)) (fields := 1) (B column) excl := s.mask_eq
  have hfieldFits : (rMainPool (u * v) (B column)).depth ≤ s.toAdmitted.fresh := by
    rw [s.fresh_eq]
    exact le_max_right _ _
  have hScrBound : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxScreens rh grh y).depth ≤ s.toAdmitted.before := by
    intro y
    rw [s.before_eq]
    exact (CofinalProductionWordDepthCm.prefixes rh cg
      (classEquiv.symm y.1) (fun i => classEquiv.symm (y.2 i))).1
  let cap := sparseTailBudget column s.toAdmitted.fresh (u * v)
  have hCap2 : 2 * cap ≤ s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth := by
    dsimp only [cap, sparseTailBudget]
    omega
  let pfxS := pfxOfTail (u := u) (v := v)
    (rawLen := raw (u * v) (B privateRates) (ζ privateRates))
    rh grh (B column)
    (guardedSparseTail (N := u * v) column s.toAdmitted.fresh dfltCS rawTailS)
  have hPfxDepth : ∀ y,
      (pfxS y).depth ≤
        s.toAdmitted.before + (rMainPool (u * v) (B column)).depth + cap := by
    intro y
    dsimp only [pfxS, pfxOfTail]
    have h1 : ∀ p,
        ((guardedSparseTail (N := u * v) column s.toAdmitted.fresh dfltCS rawTailS p).bind
          fun c => .done (p, c)).depth ≤ cap := by
      intro p
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact guardDepth_depth_le cap dfltCS (rawTailS p)
    have h2 : ∀ res,
        ((rMainPool (u * v) (B column)).bind fun outMain =>
          (guardedSparseTail (N := u * v) column s.toAdmitted.fresh dfltCS rawTailS
            (res, outMain)).bind fun c => .done ((res, outMain), c)).depth ≤
        (rMainPool (u * v) (B column)).depth + cap :=
      fun res => Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _ cap
        (fun outMain => h1 (res, outMain))
    have h3 := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (pfxScreens rh grh y) _ ((rMainPool (u * v) (B column)).depth + cap) h2
    have hs := hScrBound y
    omega
  have hBeforeFits : ∀ y, (pfxS y).depth ≤ s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have hp := hPfxDepth y
    omega
  have hCombinedFits : ∀ y,
      ((pfxS y).bind fun a =>
        (Wave3GSparseQuotaInstCm.sparseStepReader
          (guardedSparseLedger privateRates cap (rawLedgerOf y a))).bind fun b =>
          .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
      s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have hStep : ∀ a,
        ((Wave3GSparseQuotaInstCm.sparseStepReader
          (guardedSparseLedger privateRates cap (rawLedgerOf y a))).bind fun b =>
          .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤ cap := by
      intro a
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact sparseStepReader_guarded_depth_le privateRates cap (rawLedgerOf y a)
    have hTot := Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxS y) _ cap hStep
    have hp := hPfxDepth y
    omega
  exact Wave3GSetupLossCm.conditional_stage_seeded
    pfxS
    (fun y a => Wave3GSparseQuotaInstCm.sparseStepReader
      (guardedSparseLedger privateRates cap (rawLedgerOf y a)))
    (admitOnTail (B privateRates) (ζ privateRates) excl)
    (fun _ _ b => b = true) admit
    (concreteSparseBad rh grh column privateRates s.toAdmitted.before s.toAdmitted.fresh
      excl dfltCS rawTailS rawLedgerOf)
    (Wave3GConstantBatch.phasePrice .sparse)
    (by norm_num [Wave3GConstantBatch.phasePrice])
    hBeforeFits hCombinedFits
    (fun x hx => admitOnTail_cover rh grh (B column) (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask hfieldFits _ x hx)
    (fun _ _ h => h)
    (fun y a _ => sparseStepReader_loss_any
      (guardedSparseLedger privateRates cap (rawLedgerOf y a)))

private theorem nat_log2_le_size (n : ℕ) : n.log2 ≤ n.size := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn
    have h2 : n < 2 ^ n.size := Nat.lt_size_self n
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h2)).le

private theorem nat_clog2_le_size (n : ℕ) : Nat.clog 2 n ≤ n.size := by
  have hle : n ≤ 2 ^ n.size := (Nat.lt_size_self n).le
  exact (Nat.clog_mono_right 2 hle).trans_eq (Nat.clog_pow 2 n.size (by decide))

/-- Eventual proof under the room hypotheses that for every `ConcreteSetup s` and every
`l : Ledger (u * v)` satisfying `Quota l.records l.count` and
`l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v)`,
`sparsePacketLen l.records l.count ≤ sparseTailBudget column s.toAdmitted.fresh (u * v)`! -/
theorem sparsePacketLen_fits_sparseTailBudget_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop,
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates
              margin k odd pos),
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            ∀ l : Ledger (u * v),
              CofinalFormedSparseQuotaCm.Quota l.records l.count →
              l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) →
              Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤
                sparseTailBudget column s.toAdmitted.fresh (u * v) := by
  obtain ⟨_, _, _, hbp, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hBprivEq : (B privateRates : ℝ) = (value privateRates.base : ℝ) := rfl
  have hBprivLt : (B privateRates : ℝ) < CofinalScheduledWinsCm.coefficient k := by
    rw [hBprivEq]
    linarith
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  let rCap : Cost (fun _ => Unit) :=
    fun N _ => 64 * LatePrivateCutoffs.units (B privateRates) N
  have huPriv : Rate (X := fun _ => Unit) (B privateRates)
      (fun N _ => LatePrivateCutoffs.units (B privateRates) N) :=
    RetimedMainFloorSharpRateCm.units_rate hbp
  have hrCap : Rate (X := fun _ => Unit) (B privateRates) rCap :=
    (Rate.c 64).left huPriv
  let pktCap : Cost (fun _ => Unit) := fun N _ =>
    (rCap N ()).size + 4 * rCap N () * (64 * (rCap N ()) ^ 2).size
  have hPktRate : Rate (X := fun _ => Unit) (B privateRates) pktCap := by
    have hSz1 : Rate (X := fun _ => Unit) 0 (fun N _ => (rCap N ()).size) := hrCap.size
    have hSz2 : Rate (X := fun _ => Unit) 0 (fun N _ => (64 * (rCap N ()) ^ 2).size) :=
      ((Rate.c 64).left hrCap.square).size
    exact (hSz1.widen hrCap.sign).add (((Rate.c 4).left hrCap).right hSz2)
  let totalNeed : Cost (fun _ => Unit) := fun N _ =>
    20 * N.size ^ 37 + 2 * pktCap N () + 2
  have hNeedRate : Rate (X := fun _ => Unit) (B privateRates) totalNeed := by
    have hMain0 : Rate (X := fun _ => Unit) 0 (fun N _ => 20 * N.size ^ 37) :=
      (Rate.c 20).left ((Rate.bits (X := fun _ => Unit)).pow 37)
    exact ((hMain0.widen hrCap.sign).add ((Rate.c 2).left hPktRate)).add
      ((Rate.c 2).widen hrCap.sign)
  filter_upwards [
    Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
      z k zp colEq privateSlack marginBase hclock haux,
    Wave3GConcretePublicBudgetRoomCm.cost_fits_publicBudget_16 k totalNeed hNeedRate hBprivLt]
    with N hSc hFits
  intro u v _ _ hN odd pos s l hq hLen
  subst hN
  have : NeZero (u * v) := ⟨pos.ne'⟩
  have hMainDepth : (rMainPool (u * v) (B column)).depth ≤ 20 * (u * v).size ^ 37 :=
    rMainPool_depth_le (u * v) (B column) hSc.hpos hSc.h64
      (by have := hSc.hdeg2Main; omega) hSc.hradMain
  have hFreshGe : publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
    rw [s.fresh_eq]
    exact le_max_left _ _
  have hNeedFits : totalNeed (u * v) () ≤ s.toAdmitted.fresh := by
    have h16 := hFits ()
    omega
  have hrLe : (ExpandedLedgerSurveyCm.rows l.records).length ≤ rCap (u * v) () := by
    have hRowsLen : (ExpandedLedgerSurveyCm.rows l.records).length = l.records.length := by
      simp [ExpandedLedgerSurveyCm.rows]
    rw [hRowsLen]
    exact hLen
  have hCountLe : l.count ≤ rCap (u * v) () := l.countFits.trans hrLe
  have hcLe : (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows l.records)).length ≤
      rCap (u * v) () := by
    have hSur : 32 * CofinalFormedSparseQuotaCm.ranked l.records ≤ l.count := hq.surplus
    unfold CofinalFormedSparseQuotaCm.ranked at hSur
    omega
  have hLogLe : l.count.log2 ≤ (rCap (u * v) ()).size :=
    (nat_log2_le_size l.count).trans (Nat.size_le_size hCountLe)
  have hWidthLe : SparseSolverField.width (ExpandedLedgerSurveyCm.rows l.records).length ≤
      (64 * (rCap (u * v) ()) ^ 2).size := by
    unfold SparseSolverField.width
    have hSq : 64 * (ExpandedLedgerSurveyCm.rows l.records).length ^ 2 ≤
        64 * (rCap (u * v) ()) ^ 2 :=
      Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hrLe 2)
    exact (nat_clog2_le_size _).trans (Nat.size_le_size hSq)
  have hPktLe : Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤ pktCap (u * v) () := by
    unfold Wave3GSparseFiniteLossCm.sparsePacketLen
    dsimp only [pktCap]
    have h3c : 3 * (ExpandedLedgerSurveyCm.rows l.records).length +
        (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows l.records)).length ≤
        4 * rCap (u * v) () := by omega
    exact Nat.add_le_add hLogLe (Nat.mul_le_mul h3c hWidthLe)
  unfold sparseTailBudget
  dsimp only [totalNeed] at hNeedFits
  omega

/-- Deterministic unpack of `¬ concreteSparseBad`: when Stage 3 reaches `reference : Ledger (u * v)`
with `32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ reference.count` (from
`stage3_concrete_quota_and_no_miss`), `Quota reference.records reference.count`, and Stage 1–3 coin
consumption fitting `sparseTailBudget`, `(sparseAnswer ... commonFair commonCursor).isSome = true`! -/
theorem not_concreteSparseBad_unpack
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (before fresh : ℕ)
    (excl : PhysicalRootedLaw.Tape → Mask (u * v))
    {CS : Type} (dfltCS : CS)
    (rawTailS : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CS)
    (rawLedgerOf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      ((CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS) →
      Ledger (u * v))
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (aS : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS)
    (midS : List Bool)
    (hTailDepth : ∀ p, (rawTailS p).depth ≤ sparseTailBudget column fresh (u * v))
    (hRead : (pfxOfTail rh grh (B column) rawTailS (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (aS, midS))
    (hAdmitS : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) aS)
    (hNotBad : ¬ concreteSparseBad rh grh column privateRates before fresh excl
      dfltCS rawTailS rawLedgerOf x)
    (reference : Ledger (u * v))
    (hRefEq : rawLedgerOf (x.1, x.2.1) aS = reference)
    (hCount : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ reference.count)
    (hLen : reference.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v))
    (hQuota : CofinalFormedSparseQuotaCm.Quota reference.records reference.count)
    (hPktCap : Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count ≤
      sparseTailBudget column fresh (u * v))
    (hMidLen : Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count ≤
      midS.length)
    (q : ℕ) (positive : 0 < q) (quota : q ≤ reference.count)
    (commonFair : Stream) (commonCursor : ℕ)
    (hCov : Draw.Covers commonFair commonCursor
      (midS.take (Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count))) :
    (DescendantExpandedSparseCm.sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor).isSome = true := by
  have hTailEq : guardedSparseTail (N := u * v) column fresh dfltCS rawTailS = rawTailS := by
    funext p
    unfold guardedSparseTail
    exact guardDepth_eq (hTailDepth p)
  have hReadG : (pfxOfTail rh grh (B column)
      (guardedSparseTail (N := u * v) column fresh dfltCS rawTailS)
      (x.1, x.2.1)).read (List.ofFn x.2.2) = some (aS, midS) := by
    rw [hTailEq]
    exact hRead
  have hLedEq : guardedSparseLedger privateRates (sparseTailBudget column fresh (u * v))
      (rawLedgerOf (x.1, x.2.1) aS) = reference := by
    rw [hRefEq]
    exact guardedSparseLedger_eq hCount hLen hPktCap
  have hUnpack := not_goldenSparseBad_accepted
    (pfxOfTail rh grh (B column) (guardedSparseTail (N := u * v) column fresh dfltCS rawTailS))
    (fun y a => guardedSparseLedger privateRates (sparseTailBudget column fresh (u * v))
      (rawLedgerOf y a))
    (admitOnTail (B privateRates) (ζ privateRates) excl)
    x aS midS hReadG hAdmitS (hLedEq.symm ▸ hQuota) (hLedEq.symm ▸ hMidLen) hNotBad
  dsimp only at hUnpack
  have hRight := hUnpack.2
  revert hRight
  generalize guardedSparseLedger privateRates (sparseTailBudget column fresh (u * v))
    (rawLedgerOf (x.1, x.2.1) aS) = lG at hLedEq
  subst hLedEq
  intro hRight
  exact hRight q positive quota commonFair commonCursor hCov

/-! ## Section 2. Concrete Multi-Field Family, Recipe Slots, Probe Injectivity & `SlotTraceCertified` -/

/-- Concrete multi-field `Family (u * v) (m + 2)` assembled directly from a `SetupOpened` witness
(`Main` at slot `0`, `Wide` at slot `1`, and `GroupedAux` accepted fields at slots `2 .. m + 2`). -/
@[expose] def concreteFamilyOfOpened
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) :
    Family (u * v) (setupOut.groupedPool.aTailGrp.length + 2) :=
  MixedFamilyRouteCm.mix
    (ResidentAcceptedFamilyCm.model
      (MixedResidentFamilyCm.head setupOut.main.PMain)
      (MixedResidentFamilyCm.headBook setupOut.main.bookMain))
    (ResidentAcceptedFamilyCm.model
      (MixedResidentFamilyCm.head setupOut.wide.PWide)
      (MixedResidentFamilyCm.headBook setupOut.wide.bookWide))
    (ResidentAcceptedFamilyCm.model
      setupOut.groupedProbe.PGrp
      setupOut.groupedProbe.bookGrp)

/-- Canonical `keep` predicate family for `concreteFamilyOfOpened setupOut`, matching
`LateUniformProbeFamily.usable`. -/
@[expose] def concreteKeepFn
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)) : ℕ → Prop :=
  NativePhysicalPrepared.keep
    (NativeProbeParameters.bad ((concreteFamilyOfOpened setupOut).proposal j))

/-- Merged compact probe book tree for `concreteFamilyOfOpened setupOut`, matching
`MixedResidentFamilyCm.ready` and `CofinalMixedInstallExecCm.Input.resident`. -/
@[expose] def concreteMergedBook
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) : T :=
  MixedProbeBooksCm.merged
    (MixedResidentFamilyCm.compact setupOut.main.PMain setupOut.main.bookMain)
    (MixedResidentFamilyCm.compact setupOut.wide.PWide setupOut.wide.bookWide)
    (MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp)

/-- Address/tape alignment of `PMain`, `PWide`, and `PGrp` in `SetupOpened` with their accepted
setup records (`leafMain`, `leafWide`, `SharedProbeTablesCm.field (a0Grp, aTailGrp)`). Holds
definitionally (`⟨rfl, rfl, rfl⟩`) whenever the proposals are built by `proposalOfDraw`. -/
structure SetupProposalsMatched
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) : Prop where
  main : AcceptedProposalAccessCm.Matches setupOut.main.leafMain (setupOut.main.PMain none)
  wide : AcceptedProposalAccessCm.Matches setupOut.wide.leafWide (setupOut.wide.PWide none)
  grp : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
    let recAt := SharedProbeTablesCm.field
      (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i
    AcceptedProposalAccessCm.Matches recAt (setupOut.groupedProbe.PGrp i) ∧
    (setupOut.groupedProbe.PGrp i).base =
      BitYSetup.Field.baseForm (u * v) (nGrp (u * v)) recAt.Q recAt.r

/-- Any `proposalOfDraw` built from an `Accepted` record `a`'s address and coefficients
definitionally satisfies `AcceptedProposalAccessCm.Matches a P` and `P.base = baseForm N n a.Q a.r`. -/
theorem matches_proposalOfDraw {N n height : ℕ} (odd : Odd N) (hM4 : 4 ≤ height)
    (a : RoughInitializedSetupPacket.Accepted n)
    (hQ : a.Q ∈ FifthIncoming.fieldPrimes height)
    (hr : a.r ∈ FifthIncoming.offsets height) :
    let P := Wave3GConcreteProbeManySlotsCm.proposalOfDraw odd hM4 hQ hr a.coefficients
    AcceptedProposalAccessCm.Matches a P ∧ P.base = BitYSetup.Field.baseForm N n a.Q a.r :=
  ⟨⟨rfl, rfl, rfl⟩, rfl⟩

private theorem finish_row_unpack {N n : ℕ} [NeZero N]
    {base : ℕ → ℕ → FieldIncidences.Form (n + 2)} {Q r : ℕ} {xs : List (Option ℤ)}
    {leaf : RoughInitializedSetupPacket.Accepted n}
    (h : RoughInitializedSetupPacket.finish (N := N) base (.row (Q, r)) xs = .row leaf) :
    leaf.Q = Q ∧ leaf.r = r ∧ leaf.coefficients = xs ∧
      PhysicalFieldSetup.run (N := N) leaf.Q leaf.r (base leaf.Q leaf.r) leaf.coefficients =
        .row leaf.field := by
  unfold RoughInitializedSetupPacket.finish at h
  dsimp only at h
  cases hRun : PhysicalFieldSetup.run (N := N) Q r (base Q r) xs with
  | failed =>
    rw [hRun] at h
    cases h
  | factor _ _ =>
    rw [hRun] at h
    cases h
  | row fld =>
    rw [hRun] at h
    have hEq : (⟨Q, r, xs, fld⟩ : RoughInitializedSetupPacket.Accepted n) = leaf :=
      MainInternalChildLoop.Outcome.row.inj h
    subst hEq
    exact ⟨rfl, rfl, rfl, hRun⟩

/-- Complete field-setup and probe-book properties for EVERY slot `j : FieldSlot (m + 2)` of
`concreteFamilyOfOpened setupOut`: automatically proves `PhysicalFieldSetup.run = .row`,
`IsUnit Q` (`unitQ`), `IsUnit A` (`leading`), `IsUnit (aeval m (derivative f))` (`derivUnit`),
`content form = 1` (`primitive`), `SignedCertificates.Usable` (`usable`), `|A| < p` (`probeA`),
and `norm < p` on `Box (2 ^ (2 * N.size))` (`normBelow`)! -/
theorem concreteFamily_slot_guards
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)) :
    let F := concreteFamilyOfOpened setupOut
    PhysicalFieldSetup.run (N := u * v) (F.proposal j).Q (F.proposal j).r
      (F.proposal j).base (F.proposal j).tape = .row (F.proposal j).form ∧
    IsUnit ((F.proposal j).Q : ZMod (u * v)) ∧
    IsUnit ((F.proposal j).A : ZMod (u * v)) ∧
    IsUnit (Polynomial.aeval (F.proposal j).m (Polynomial.derivative (F.proposal j).f)) ∧
    PhysicalFieldSetup.content (F.proposal j).form = 1 ∧
    SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
      (concreteKeepFn setupOut j) (F.probes j) ∧
    (∀ q : Fin (F.probeCount j), ((F.proposal j).A).natAbs < (F.probes j q).p) ∧
    (∀ pt : FieldIncidences.Point,
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) pt →
      ∀ q : Fin (F.probeCount j),
        FieldIncidences.norm (F.proposal j).form pt < (F.probes j q).p) := by
  intro F
  have hMainRun : PhysicalFieldSetup.run (N := u * v) (setupOut.main.PMain none).Q
      (setupOut.main.PMain none).r (setupOut.main.PMain none).base
      (setupOut.main.PMain none).tape = .row (setupOut.main.PMain none).form := by
    have hSlot := setupOut.main.hMainSlot
    rw [RetimedMainNoiseSlotCm.reader_read] at hSlot
    obtain ⟨xs, _, hRes⟩ := RetimedMainNoiseSlotCm.slot_reached hSlot
    obtain ⟨hQ, hr, _, hRun⟩ := finish_row_unpack hRes.symm
    rw [hMatch.main.Q, hMatch.main.r, hMatch.main.tape, setupOut.main.hPMainBase none,
      setupOut.main.hPMainForm none, ← hQ, ← hr]
    exact hRun
  have hWideRun : PhysicalFieldSetup.run (N := u * v) (setupOut.wide.PWide none).Q
      (setupOut.wide.PWide none).r (setupOut.wide.PWide none).base
      (setupOut.wide.PWide none).tape = .row (setupOut.wide.PWide none).form := by
    have hAcc := setupOut.wide.hWideAccepted
    unfold Wave3GConcreteOpeningWiringCm.wideAcceptedField at hAcc
    dsimp only at hAcc
    cases hRes : SharedRootDrawCm.result (N := u * v)
        (BitYSetup.Field.baseForm (u * v) (nWide (B column) (u * v)))
        setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.xsWide with
    | failed =>
      rw [hRes] at hAcc
      cases hAcc
    | factor _ _ =>
      rw [hRes] at hAcc
      cases hAcc
    | row lf =>
      rw [hRes] at hAcc
      have hLfEq : lf = setupOut.wide.leafWide := Option.some.inj hAcc
      subst hLfEq
      obtain ⟨hQ, hr, _, hRun⟩ := finish_row_unpack hRes
      rw [hMatch.wide.Q, hMatch.wide.r, hMatch.wide.tape, setupOut.wide.hPWideBase none,
        setupOut.wide.hPWideForm none, ← hQ, ← hr]
      exact hRun
  have hGrpRun : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
      PhysicalFieldSetup.run (N := u * v) (setupOut.groupedProbe.PGrp i).Q
        (setupOut.groupedProbe.PGrp i).r (setupOut.groupedProbe.PGrp i).base
        (setupOut.groupedProbe.PGrp i).tape = .row (setupOut.groupedProbe.PGrp i).form := by
    intro i
    let recAt := SharedProbeTablesCm.field
      (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i
    have hMem : recAt ∈ Wave3GConcreteOpeningWiringCm.groupedAcceptedFields
        (u * v) (nGrp (u * v)) setupOut.groupedPool.gs := by
      rw [setupOut.groupedPool.hGroupedFields]
      cases i with
      | none => exact List.mem_cons_self
      | some idx => exact List.mem_cons_of_mem _ (List.getElem_mem _)
    obtain ⟨Q, r, xs, w, _, _, hRes⟩ :=
      Wave3GConcreteOpeningWiringCm.mem_groupedAcceptedFields_iff.mp hMem
    obtain ⟨_, _, _, hRun⟩ := finish_row_unpack hRes
    obtain ⟨hM, hB⟩ := hMatch.grp i
    have hForm : (setupOut.groupedProbe.PGrp i).form = recAt.field :=
      (setupOut.groupedProbe.hPGrpForm i).symm
    rw [hM.Q, hM.r, hM.tape, hB, hForm]
    exact hRun
  -- Dispatch over `MixedFamilyRouteCm.origin j`
  have hBySlot :
      PhysicalFieldSetup.run (N := u * v) (F.proposal j).Q (F.proposal j).r
        (F.proposal j).base (F.proposal j).tape = .row (F.proposal j).form ∧
      SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f (F.proposal j).A
        (concreteKeepFn setupOut j) (F.probes j) ∧
      (∀ q : Fin (F.probeCount j), ((F.proposal j).A).natAbs < (F.probes j q).p) ∧
      (∀ pt : FieldIncidences.Point,
        NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) pt →
        ∀ q : Fin (F.probeCount j),
          FieldIncidences.norm (F.proposal j).form pt < (F.probes j q).p) := by
    cases j with
    | none =>
      refine ⟨hMainRun,
        LateUniformProbeFamily.usable setupOut.main.PMain setupOut.main.bookMain
          setupOut.main.hMainProbeGood none,
        fun q => (NativeProbeHeight.leading_le (setupOut.main.PMain none)
          (LateUniformProbeFamily.width (u * v))).trans_lt
            (LateUniformProbeFamily.primeAbove setupOut.main.PMain setupOut.main.bookMain none q),
        fun pt hBox q => LateUniformProbeFamily.normBelow setupOut.main.PMain
          setupOut.main.bookMain none q pt hBox⟩
    | some idx =>
      refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun r => ?_) j1) idx
      · refine ⟨hWideRun,
          LateUniformProbeFamily.usable setupOut.wide.PWide setupOut.wide.bookWide
            setupOut.wide.hWideProbeGood none,
          fun q => (NativeProbeHeight.leading_le (setupOut.wide.PWide none)
            (LateUniformProbeFamily.width (u * v))).trans_lt
              (LateUniformProbeFamily.primeAbove setupOut.wide.PWide setupOut.wide.bookWide none q),
          fun pt hBox q => LateUniformProbeFamily.normBelow setupOut.wide.PWide
            setupOut.wide.bookWide none q pt hBox⟩
      · refine ⟨hGrpRun none,
          LateUniformProbeFamily.usable setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
            setupOut.groupedProbe.hGroupedProbeGood none,
          fun q => (NativeProbeHeight.leading_le (setupOut.groupedProbe.PGrp none)
            (LateUniformProbeFamily.width (u * v))).trans_lt
              (LateUniformProbeFamily.primeAbove setupOut.groupedProbe.PGrp
                setupOut.groupedProbe.bookGrp none q),
          fun pt hBox q => LateUniformProbeFamily.normBelow setupOut.groupedProbe.PGrp
            setupOut.groupedProbe.bookGrp none q pt hBox⟩
      · refine ⟨hGrpRun (some r),
          LateUniformProbeFamily.usable setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
            setupOut.groupedProbe.hGroupedProbeGood (some r),
          fun q => (NativeProbeHeight.leading_le (setupOut.groupedProbe.PGrp (some r))
            (LateUniformProbeFamily.width (u * v))).trans_lt
              (LateUniformProbeFamily.primeAbove setupOut.groupedProbe.PGrp
                setupOut.groupedProbe.bookGrp (some r) q),
          fun pt hBox q => LateUniformProbeFamily.normBelow setupOut.groupedProbe.PGrp
            setupOut.groupedProbe.bookGrp (some r) q pt hBox⟩
  obtain ⟨hRunJ, hUsableJ, hProbeAJ, hNormJ⟩ := hBySlot
  have hValidJ := PhysicalFieldSetup.returned (N := u * v) (F.proposal j).Q (F.proposal j).r
    (F.proposal j).base (F.proposal j).tape (F.proposal j).form hRunJ
  obtain ⟨hQJ, hAJ, hDerivJ⟩ := Wave3GConcreteGoldenStage4Cm.validField_proposal_guards
    (F.proposal j) hValidJ
  exact ⟨hRunJ, hQJ, hAJ, hDerivJ, hValidJ.primitive, hUsableJ, hProbeAJ, hNormJ⟩

/-- Canonical list of all `m + 3` recipe slots `[none, some 0, some 1, ..., some (m + 1)]` on
`F : Family N (m + 2)`, matching `CofinalPostNarrowRecipeSlotsCm.recipeTokens (m + 1)`. -/
@[expose] def concreteRecipeSlots {N m : ℕ} (F : Family N (m + 2)) (body : T) (columns : ℕ)
    (ready : BitYFlag.Ready F body columns) :
    List (ResidentRecipeQueueCm.Source N (m + 2) F body) :=
  ((none : FieldSlot (m + 2)) :: (List.finRange (m + 2)).map some).map
    (fun id => ⟨id, columns, Classical.choice (ready id)⟩)

theorem concreteRecipeSlots_ids {N m : ℕ} (F : Family N (m + 2)) (body : T) (columns : ℕ)
    (ready : BitYFlag.Ready F body columns) :
    (concreteRecipeSlots F body columns ready).map ResidentRecipeQueueCm.Source.id =
      (none : FieldSlot (m + 2)) :: (List.finRange (m + 2)).map some := by
  simp [concreteRecipeSlots, List.map_map, Function.comp_def]

theorem concreteRecipeSlots_unique {N m : ℕ} (F : Family N (m + 2)) (body : T) (columns : ℕ)
    (ready : BitYFlag.Ready F body columns) :
    ((concreteRecipeSlots F body columns ready).map ResidentRecipeQueueCm.Source.id).Nodup := by
  rw [concreteRecipeSlots_ids]
  refine List.nodup_cons.mpr ⟨?_, (List.nodup_finRange (m + 2)).map (Option.some_injective _)⟩
  intro hMem
  obtain ⟨_, _, hEq⟩ := List.mem_map.mp hMem
  cases hEq

theorem concreteRecipeSlots_cover_of_lt {N m : ℕ} (F : Family N (m + 2)) (body : T) (columns : ℕ)
    (ready : BitYFlag.Ready F body columns) {fld : ℕ} (hLt : fld < m + 3) :
    fld ∈ (concreteRecipeSlots F body columns ready).map (fun s => slotID s.id) := by
  have hMapEq : (concreteRecipeSlots F body columns ready).map (fun s => slotID s.id) =
      ((concreteRecipeSlots F body columns ready).map ResidentRecipeQueueCm.Source.id).map slotID := by
    simp [List.map_map, Function.comp_def]
  rw [hMapEq, concreteRecipeSlots_ids]
  cases fld with
  | zero => exact List.mem_cons_self
  | succ idx =>
    have hIdx : idx < m + 2 := by omega
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨some ⟨idx, hIdx⟩, ?_, rfl⟩
    exact List.mem_map.mpr ⟨⟨idx, hIdx⟩, List.mem_finRange _, rfl⟩

theorem concreteRecipeSlots_batch_eq_recipeTokens {N m : ℕ} (F : Family N (m + 2)) (body : T)
    (columns : ℕ) (ready : BitYFlag.Ready F body columns) :
    batch ResidentRecipeQueueCm.message (concreteRecipeSlots F body columns ready) =
      CofinalPostNarrowRecipeSlotsCm.recipeTokens (m + 1) := by
  have hRangeTail : ∀ (len start : ℕ),
      (List.range' start len).flatMap (fun j => Packing.segment (CofinalRecipeSlotFramesCm.slot j)) =
        CofinalRecipeSlotFramesCm.slots start len := fun _ _ => rfl
  have hFinRangeEq : ((List.finRange (m + 2)).map (fun i : Fin (m + 2) => i.val)) =
      0 :: List.range' 1 (m + 1) := by
    rw [List.map_coe_finRange_eq_range, List.range_eq_range', List.range'_succ]
  unfold concreteRecipeSlots CofinalPostNarrowRecipeSlotsCm.recipeTokens
    CofinalRecipeSlotFramesCm.leading
  simp only [batch, List.map_cons, List.map_map, List.flatMap_cons, List.flatMap_map,
    Function.comp_def, ResidentRecipeQueueCm.message]
  have hFinFlat : (List.finRange (m + 2)).flatMap
      (fun i : Fin (m + 2) => Packing.segment (BitYFamily.slot (some i))) =
      ((List.finRange (m + 2)).map (fun i : Fin (m + 2) => i.val)).flatMap
        (fun j => Packing.segment (CofinalRecipeSlotFramesCm.slot j)) := by
    rw [List.flatMap_map]
    rfl
  rw [hFinFlat, hFinRangeEq, List.flatMap_cons, hRangeTail, List.append_assoc]
  rfl

/-! ### Serialized Probe-Cache Injectivity (`item`, `vec`, `bank`) -> Automatic `ProbeSame` -/

private theorem foldr_cache_cons_inj :
    ∀ (xs ys : List T),
      xs.foldr BitTape.Probe.Cache.cons .nil = ys.foldr BitTape.Probe.Cache.cons .nil →
      xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by
    unfold List.foldr BitTape.Probe.Cache.cons at h
    cases h
  | _ :: _, [], h => by
    unfold List.foldr BitTape.Probe.Cache.cons at h
    cases h
  | x :: xs, y :: ys, h => by
    unfold List.foldr BitTape.Probe.Cache.cons at h
    obtain ⟨hx, hrest⟩ := T.pair.inj (T.pair.inj h).2
    rw [hx, foldr_cache_cons_inj xs ys hrest]

private theorem cache_vec_inj {m₁ m₂ : ℕ} {f₁ : Fin m₁ → T} {f₂ : Fin m₂ → T}
    (h : BitTape.Probe.Cache.vec f₁ = BitTape.Probe.Cache.vec f₂) :
    ∃ hm : m₁ = m₂, ∀ q : Fin m₂, f₁ (q.cast hm.symm) = f₂ q := by
  have hList : List.ofFn f₁ = List.ofFn f₂ := foldr_cache_cons_inj _ _ h
  have hm : m₁ = m₂ := by
    have hl := congrArg List.length hList
    simpa only [List.length_ofFn] using hl
  refine ⟨hm, fun q => ?_⟩
  have hGet := congrArg (fun ls => ls[q.val]?) hList
  have hq₁ : q.val < (List.ofFn f₁).length := by
    rw [List.length_ofFn, hm]
    exact q.isLt
  have hq₂ : q.val < (List.ofFn f₂).length := by
    rw [List.length_ofFn]
    exact q.isLt
  rw [List.getElem?_eq_getElem hq₁, List.getElem?_eq_getElem hq₂,
    List.getElem_ofFn, List.getElem_ofFn] at hGet
  exact Option.some.inj hGet

private theorem cache_bank_slot_eq {m₁ m₂ : ℕ} {f₁ : FieldSlot m₁ → T} {f₂ : FieldSlot m₂ → T}
    (hBank : BitTape.Probe.Cache.bank f₁ = BitTape.Probe.Cache.bank f₂)
    (s₁ : FieldSlot m₁) (s₂ : FieldSlot m₂) (hSlot : slotID s₁ = slotID s₂) :
    f₁ s₁ = f₂ s₂ := by
  obtain ⟨hNone, hRest⟩ := T.pair.inj (T.pair.inj hBank).2
  obtain ⟨hm, hVec⟩ := cache_vec_inj hRest
  cases s₁ with
  | none =>
    cases s₂ with
    | none => exact hNone
    | some j₂ =>
      change 0 = j₂.val + 1 at hSlot
      omega
  | some j₁ =>
    cases s₂ with
    | none =>
      change j₁.val + 1 = 0 at hSlot
      omega
    | some j₂ =>
      change j₁.val + 1 = j₂.val + 1 at hSlot
      have hjEq : j₁ = j₂.cast hm.symm := Fin.ext (by simp; omega)
      rw [hjEq]
      exact hVec j₂

private theorem residue_pos_eq_num {p : ℕ} (hp : 0 < p) (r : ZMod p) :
    BitXCode.residue p r = num r.val := by
  cases p with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ _ => rfl

/-- Two serialized probe-cache items `item y₁ = item y₂` represent `ProbeSame y₁.val y₂.val`! -/
theorem cache_item_probeSame {N₁ N₂ n₁ n₂ w₁ w₂ : ℕ}
    {P₁ : Proposal N₁ n₁} {P₂ : Proposal N₂ n₂}
    {y₁ : NativeProbeIdealField.Population P₁ w₁}
    {y₂ : NativeProbeIdealField.Population P₂ w₂}
    (hItem : BitTape.Probe.Cache.item y₁ = BitTape.Probe.Cache.item y₂) :
    ProbeSame y₁.val y₂.val := by
  unfold BitTape.Probe.Cache.item at hItem
  obtain ⟨hP, hR0⟩ := T.pair.inj hItem
  have hRes := (T.pair.inj (T.pair.inj hR0).2).1
  have hp : y₁.val.p = y₂.val.p := BitYLocal.num_inj hP
  have hpPos₁ : 0 < y₁.val.p := y₁.val.prime.pos
  have hpPos₂ : 0 < y₂.val.p := y₂.val.prime.pos
  rw [residue_pos_eq_num hpPos₁, residue_pos_eq_num hpPos₂] at hRes
  have hVal : y₁.val.r.val = y₂.val.r.val := BitYLocal.num_inj hRes
  refine ⟨hp, ?_⟩
  haveI : NeZero y₂.val.p := ⟨hpPos₂.ne'⟩
  apply ZMod.val_injective y₂.val.p
  have hCastVal : ∀ {p₁ p₂ : ℕ} (hEq : p₁ = p₂) (r₁ : ZMod p₁),
      (hEq ▸ r₁ : ZMod p₂).val = r₁.val := by
    rintro p₁ _ rfl r₁
    rfl
  rw [hCastVal hp y₁.val.r, hVal]

private theorem concreteMergedBook_slot_vec
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    {mSrc : ℕ} {fSrc : FieldSlot mSrc → T} (sSrc : FieldSlot mSrc)
    (hBankEq : BitTape.Probe.Cache.bank fSrc = (concreteMergedBook setupOut).left.left)
    (hSlot : slotID sSrc = slotID j)
    {cntSrc : ℕ} {pSrc : Polynomial ℤ}
    (itemsSrc : Fin cntSrc → SignedCertificates.Probe pSrc)
    (hVecSrc : fSrc sSrc =
      BitTape.Probe.Cache.vec (fun q : Fin cntSrc =>
        T.pair (num (itemsSrc q).p) (.pair .nil (.pair (BitXCode.residue (itemsSrc q).p (itemsSrc q).r) .nil)))) :
    ∃ hc : cntSrc = (concreteFamilyOfOpened setupOut).probeCount j,
      ∀ q : Fin ((concreteFamilyOfOpened setupOut).probeCount j),
        ProbeSame (itemsSrc (q.cast hc.symm)) ((concreteFamilyOfOpened setupOut).probes j q) := by
  have hLive := MixedResidentFamilyCm.live_order
    setupOut.main.PMain setupOut.wide.PWide setupOut.groupedProbe.PGrp
    setupOut.main.bookMain setupOut.wide.bookWide setupOut.groupedProbe.bookGrp
  change (concreteMergedBook setupOut).left.left = _ at hLive
  rw [hLive] at hBankEq
  have hSlotVec := cache_bank_slot_eq hBankEq sSrc j hSlot
  rw [hVecSrc] at hSlotVec
  have decodeAt : ∀ {nP : ℕ} {P0 : Proposal (u * v) nP}
      (tup : NativeProbeIdealField.Tuple P0 (LateUniformProbeFamily.width (u * v))),
      BitTape.Probe.Cache.vec (fun q : Fin cntSrc =>
        T.pair (num (itemsSrc q).p) (.pair .nil (.pair (BitXCode.residue (itemsSrc q).p (itemsSrc q).r) .nil))) =
      BitTape.Probe.Cache.vec (fun q => BitTape.Probe.Cache.item (tup q)) →
      ∃ hc : cntSrc = NativeProbeIdealField.count P0,
        ∀ q : Fin (NativeProbeIdealField.count P0),
          ProbeSame (itemsSrc (q.cast hc.symm)) (tup q).val := by
    intro nP P0 tup hV
    obtain ⟨hc, hEach⟩ := cache_vec_inj hV
    refine ⟨hc, fun q => ?_⟩
    have hIt := hEach q
    unfold BitTape.Probe.Cache.item at hIt
    obtain ⟨hP, hR0⟩ := T.pair.inj hIt
    have hRes := (T.pair.inj (T.pair.inj hR0).2).1
    have hp : (itemsSrc (q.cast hc.symm)).p = (tup q).val.p := BitYLocal.num_inj hP
    have hpPos₁ : 0 < (itemsSrc (q.cast hc.symm)).p := (itemsSrc (q.cast hc.symm)).prime.pos
    have hpPos₂ : 0 < (tup q).val.p := (tup q).val.prime.pos
    rw [residue_pos_eq_num hpPos₁, residue_pos_eq_num hpPos₂] at hRes
    have hVal : (itemsSrc (q.cast hc.symm)).r.val = (tup q).val.r.val := BitYLocal.num_inj hRes
    refine ⟨hp, ?_⟩
    haveI : NeZero (tup q).val.p := ⟨hpPos₂.ne'⟩
    apply ZMod.val_injective (tup q).val.p
    have hCastVal : ∀ {p₁ p₂ : ℕ} (hEq : p₁ = p₂) (r₁ : ZMod p₁),
        (hEq ▸ r₁ : ZMod p₂).val = r₁.val := by
      rintro p₁ _ rfl r₁
      rfl
    rw [hCastVal hp (itemsSrc (q.cast hc.symm)).r, hVal]
  cases j with
  | none =>
    exact decodeAt (setupOut.main.bookMain none) hSlotVec
  | some idx =>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun r => ?_) j1) idx hSlotVec
    · exact fun hV => decodeAt (setupOut.wide.bookWide none) hV
    · exact fun hV => decodeAt (setupOut.groupedProbe.bookGrp none) hV
    · exact fun hV => decodeAt (setupOut.groupedProbe.bookGrp (some r)) hV

/-- Automatic discharge of `m.source.count = F.probeCount j` AND `ProbeSame` for every direct
Main/Wide callback visit `m : MainExpandedFlagsCm.Mounted l.resident.probes.mixed a` on the
Stage-4 mixed store from `l.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left`! -/
theorem mounted_direct_probes_eq
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (l : Ledger (u * v))
    (hMixedBook : l.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    (a : ExpandedSignedSplitCm.SignedAtom)
    (m : MainExpandedFlagsCm.Mounted l.resident.probes.mixed a)
    (hField : a.1.field = slotID j) :
    ∃ hc : NativeProbeIdealField.count (m.source.fields m.source.field) = (concreteFamilyOfOpened setupOut).probeCount j,
      ∀ q : Fin ((concreteFamilyOfOpened setupOut).probeCount j),
        ProbeSame (m.source.probes m.source.field (q.cast hc.symm)).val
          ((concreteFamilyOfOpened setupOut).probes j q) := by
  have hBankEq : BitTape.Probe.Cache.bank
      (fun i => BitTape.Probe.Cache.vec (fun q => BitTape.Probe.Cache.item (m.source.probes i q))) =
      (concreteMergedBook setupOut).left.left :=
    m.book.symm.trans hMixedBook
  have hSlot : slotID m.source.field = slotID j := m.field.symm.trans hField
  exact concreteMergedBook_slot_vec setupOut j m.source.field hBankEq hSlot
    (fun q => (m.source.probes m.source.field q).val) rfl

/-- Automatic discharge of `req.count = F.probeCount j` AND `ProbeSame` for any Narrow archive
request `req : CorrectedArchiveFrameCm.Request` whose `savedBook` equals `concreteMergedBook setupOut`! -/
theorem narrow_request_probes_eq
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    (req : CorrectedArchiveFrameCm.Request)
    (hField : req.archive.field = slotID j)
    (hSavedBook : CorrectedArchiveBookMountCm.savedBook req = concreteMergedBook setupOut) :
    ∃ hc : NativeProbeIdealField.count (req.fields req.field) = (concreteFamilyOfOpened setupOut).probeCount j,
      ∀ q : Fin ((concreteFamilyOfOpened setupOut).probeCount j),
        ProbeSame (req.probes req.field (q.cast hc.symm)).val
          ((concreteFamilyOfOpened setupOut).probes j q) := by
  have hBankEq : BitTape.Probe.Cache.bank
      (fun i => BitTape.Probe.Cache.vec (fun q => BitTape.Probe.Cache.item (req.probes i q))) =
      (concreteMergedBook setupOut).left.left :=
    congrArg (fun t => t.left.left) hSavedBook
  have hSlot : slotID req.field = slotID j := req.sameField.symm.trans hField
  exact concreteMergedBook_slot_vec setupOut j req.field hBankEq hSlot
    (fun q => (req.probes req.field q).val) rfl

/-- Any Narrow public archive list emitted by `NarrowOddCertificateSurveyCm.rows` (including
`past ++ frontier` installed by `CofinalPostNarrowArchiveCm.reached`) satisfies `GoodRows`! -/
theorem narrow_items_goodRows (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    {archive : List CorrectedPrivateSurveyCm.Public}
    (hArch : archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems) :
    CofinalNativeCorrectedArchivesCm.GoodRows archive := by
  intro p hp
  rw [hArch] at hp
  unfold NarrowOddCertificateSurveyCm.rows at hp
  rw [← List.map_append] at hp
  obtain ⟨it, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨it.job, rfl⟩

/-- Complete concrete `SlotTraceCertified` constructor for every slot `j : FieldSlot (m + 2)`
of `concreteFamilyOfOpened setupOut` on the post-Narrow mixed ledger `l : Ledger (u * v)`. -/
theorem concreteSlotTraceCertified_of_opened
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (l : Ledger (u * v))
    (hMixedBook : l.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    (hDirectNormBox : ∀ (a : ExpandedSignedSplitCm.SignedAtom),
      Nonempty (MainExpandedFlagsCm.Mounted l.resident.probes.mixed a) →
      a.1.field = slotID j →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form a.1.atom ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.1.atom.point)
    (hNarrowNormBox : ∀ req : CorrectedArchiveFrameCm.Request,
      req.archive.field = slotID j →
      (∃ (bound : ℕ)
        (fit : ∀ e ∈ Wave3GCRTParityRow.entries (CorrectedArchiveFrameCm.request req),
          (Wave3GCRTParityLabels.code e.1).size ≤ bound),
        CorrectedPrivateSurveyCm.Public.archive
          (CorrectedArchiveFrameCm.request req) bound fit ∈ l.resident.probes.archive) →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
        (CofinalNarrowIdealCoverCm.fullAtom req) ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) req.archive.point ∧
      CorrectedArchiveBookMountCm.savedBook req = concreteMergedBook setupOut) :
    SlotTraceCertified (concreteFamilyOfOpened setupOut) l (concreteKeepFn setupOut j) j := by
  obtain ⟨_, _, _, hDeriv, _, hUsable, hProbeA, hNormBelow⟩ :=
    concreteFamily_slot_guards setupOut hMatch j
  refine {
    derivUnit := hDeriv
    usable := hUsable
    probeA := hProbeA
    directVisits := ?_
    narrowArchives := ?_
  }
  · intro a m hF
    obtain ⟨hVN, hBox⟩ := hDirectNormBox a ⟨m⟩ hF
    exact ⟨hVN, hNormBelow a.1.atom.point hBox,
      mounted_direct_probes_eq setupOut l hMixedBook j a m hF⟩
  · intro req hRF hIn
    obtain ⟨hVN, hBox, hSaved⟩ := hNarrowNormBox req hRF hIn
    exact ⟨hVN, hNormBelow req.archive.point hBox,
      narrow_request_probes_eq setupOut j req hRF hSaved⟩

/-- Eventual roughness below `FifthOwnRationalPopulation.rationalCutoff N` from
`MainPrivateGenusLimit.Rough N`, discharging the `rough` premise of `depositRoot_at_bitSize_complete`
and `golden_stage4_fibrePackage`! -/
theorem concrete_rough_below_rationalCutoff_eventual :
    ∀ᶠ N : ℕ in atTop, MainPrivateGenusLimit.Rough N →
      ∀ pr : ℕ, pr.Prime → pr ≤ FifthOwnRationalPopulation.rationalCutoff N → ¬ pr ∣ N := by
  filter_upwards [Wave3GWideScheduleBaseCm.stock_le_topBits_eventual] with N hLe hRough pr hPr hCut
  exact hRough pr hPr (hCut.trans hLe)

/-! ### Concrete `CofinalActualOddColumnSupportCm.Fields` & Eventual Sparse `Quota` from `SetupOpened` -/

/-- Map an ordinal `idx : ℕ` (with `2 ≤ idx < m + 3`) to its GroupedAux `FieldSlot m`. -/
@[expose] def narrowFieldSlotOfOrdinal (m idx : ℕ) : FieldSlot m :=
  if h : idx - 2 < m + 1 then
    match idx - 2, h with
    | 0, _ => none
    | r + 1, hr => some ⟨r, Nat.lt_of_succ_lt_succ hr⟩
  else none

theorem slotID_narrowFieldSlotOfOrdinal {m idx : ℕ} (h2 : 2 ≤ idx) (hLt : idx < m + 3) :
    slotID (narrowFieldSlotOfOrdinal m idx) + 2 = idx := by
  have hSub : idx - 2 < m + 1 := by omega
  unfold narrowFieldSlotOfOrdinal
  rw [dite_eq_left hSub]
  generalize hk : idx - 2 = k at hSub
  cases k with
  | zero =>
    change 0 + 2 = idx
    omega
  | succ r =>
    change (r + 1) + 2 = idx
    omega

/-- Build `CofinalActualOddColumnSupportCm.Fields` directly from `SetupOpened` +
`SetupProposalsMatched`, setting `bad := P.A` (since `P.A ≠ 0` and `P.A ∣ P.A`) or a custom
`wideBad` (such as `wideMount.field.bad` when `PWide.A ∣ wideBad`). -/
@[expose] def concreteFieldsOfOpened
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (wideBad : ℤ) (hWideBadNz : wideBad ≠ 0)
    (hWideLead : (setupOut.wide.PWide none).A ∣ wideBad) :
    CofinalActualOddColumnSupportCm.Fields :=
  let m := setupOut.groupedPool.aTailGrp.length
  let F := concreteFamilyOfOpened setupOut
  have hPrimMain : PhysicalFieldSetup.content (setupOut.main.PMain none).form = 1 :=
    (concreteFamily_slot_guards setupOut hMatch none).2.2.2.2.1
  have hPrimWide : PhysicalFieldSetup.content (setupOut.wide.PWide none).form = 1 :=
    (concreteFamily_slot_guards setupOut hMatch (some 0)).2.2.2.2.1
  have hPrimGrp : ∀ i : FieldSlot m,
      PhysicalFieldSetup.content (setupOut.groupedProbe.PGrp i).form = 1 := by
    intro i
    cases i with
    | none =>
      exact (concreteFamily_slot_guards setupOut hMatch (some (Fin.succ 0))).2.2.2.2.1
    | some r =>
      exact (concreteFamily_slot_guards setupOut hMatch (some r.succ.succ)).2.2.2.2.1
  { main := Wave3GConcreteCRTDepositRootCm.geometryOfProposal (setupOut.main.PMain none)
      hPrimMain (setupOut.main.PMain none).A (setupOut.main.PMain none).leading_ne_zero dvd_rfl
    wide := Wave3GConcreteCRTDepositRootCm.geometryOfProposal (setupOut.wide.PWide none)
      hPrimWide wideBad hWideBadNz hWideLead
    narrowFields := Finset.Ico 2 (m + 3)
    narrowField := fun idx =>
      let sl := narrowFieldSlotOfOrdinal m idx
      Wave3GConcreteCRTDepositRootCm.geometryOfProposal (setupOut.groupedProbe.PGrp sl)
        (hPrimGrp sl) (setupOut.groupedProbe.PGrp sl).A
        (setupOut.groupedProbe.PGrp sl).leading_ne_zero dvd_rfl }

private def castAcceptedBook {M N : ℕ} {g : CofinalOddPeeledColumnWeightCm.Geometry}
    (hMN : M = N) (b : CofinalOddFieldExtrasRateCm.AcceptedBook M g) :
    CofinalOddFieldExtrasRateCm.AcceptedBook N g :=
  hMN ▸ b

/-- Eventual `CofinalFormedSparseQuotaCm.Quota` on the post-Narrow mixed ledger from `SetupOpened`
+ `SetupProposalsMatched` + `Binding` + `32 * units (B privateRates) (u * v) ≤ l.count`,
automatically discharging all `AcceptedBook`, `badCap`, `fieldsRate`, `mainDeg`, and `wideDeg`
hypotheses of `Wave3GConcreteCRTDepositRootCm.mixed_store_sparse_quota_eventual`! -/
theorem concreteFields_quota_eventual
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
    (hAOf : ∀ N (w : X N), History)
    (afterAOf : ∀ N (w : X N), List Bool)
    (openedOf : ∀ N (w : X N),
      @SetupOpened rh grh (uOf N w) (vOf N w) (hu N w) (hv N w) ⟨(posOf N w).ne'⟩
        column (B privateRates) (ζ privateRates) (beforeOf N w) (freshOf N w)
        (xOf N w) (hAOf N w) (afterAOf N w))
    (matchedOf : ∀ N (w : X N),
      @SetupProposalsMatched rh grh (uOf N w) (vOf N w) (hu N w) (hv N w) ⟨(posOf N w).ne'⟩
        column (B privateRates) (ζ privateRates) (beforeOf N w) (freshOf N w)
        (xOf N w) (hAOf N w) (afterAOf N w) (openedOf N w))
    (wideBadOf : ∀ N (w : X N), ℤ)
    (wideBadNz : ∀ N (w : X N), wideBadOf N w ≠ 0)
    (wideLead : ∀ N (w : X N), ((openedOf N w).wide.PWide none).A ∣ wideBadOf N w)
    (wideBadSize : ∀ᶠ N : ℕ in atTop, ∀ w : X N, (wideBadOf N w).natAbs.size ≤ N.size ^ 3 + 1)
    (ledgerOf : ∀ N, X N → Ledger N)
    (mixedBindings : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      let Fw : CofinalActualOddColumnSupportCm.Fields :=
        @concreteFieldsOfOpened rh grh (uOf N w) (vOf N w) (hu N w) (hv N w) ⟨(posOf N w).ne'⟩
          column (B privateRates) (ζ privateRates) (beforeOf N w) (freshOf N w)
          (xOf N w) (hAOf N w) (afterAOf N w) (openedOf N w) (matchedOf N w)
          (wideBadOf N w) (wideBadNz N w) (wideLead N w)
      CofinalNativeCorrectedArchivesCm.GoodRows (ledgerOf N w).resident.probes.archive ∧
      ∃ first later : List ReachedNarrowMultiRuleFramesCm.Multi,
        (ledgerOf N w).resident.probes.archive.map PairedBandOrdinalCm.archiveAt =
          ((first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).map some ∧
        (ledgerOf N w).resident.probes.wideBase =
          (ledgerOf N w).resident.probes.base +
            ((first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length ∧
        (∀ a ∈ (first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives,
          2 ≤ a.field) ∧
        (∀ m ∈ first ++ later,
          CofinalOddIndexedColumnRunCm.Raw
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N) m) ∧
        (ledgerOf N w).resident.narrow =
          ReachedNarrowMultiRuleFramesCm.rules (ledgerOf N w).resident.probes.base (first ++ later) ∧
        (∀ r ∈ (ledgerOf N w).retained,
          CofinalActualOddColumnSupportCm.RowEvidence Fw
            (LatePrivateCutoffs.units (B column) N)
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N) r))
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
  have hBadRate : Rate 0 badCap :=
    ((Rate.bits (X := X)).pow 3).add (Rate.c 1)
  have hFieldsRate : Rate (room.auxiliaryCount : ℝ)
      (fun N w => (fieldsFn N w).narrowFields.card) := by
    have hAuxQNonneg : (0 : ℚ) ≤ value column.auxiliaryCount := by
      unfold RationalBandSpecsCm.value
      positivity
    have hAuxRNonneg : (0 : ℝ) ≤ (value column.auxiliaryCount : ℝ) := by
      exact_mod_cast hAuxQNonneg
    have hRoomAuxNonneg : (0 : ℝ) ≤ (room.auxiliaryCount : ℝ) := by
      rwa [← hauxEqRoom]
    have hUnitsAux : Rate (X := X) (room.auxiliaryCount : ℝ)
        (fun N _ => auxCount column N) := by
      rw [← hauxEqRoom]
      exact units_rate_of_nonneg hAuxRNonneg
    have hGrpCap : Rate (X := X) (room.auxiliaryCount : ℝ)
        (fun N _ => auxGroups N * auxCount column N + 3) :=
      (auxGroups_rate_zero.left hUnitsAux).add ((Rate.c 3).widen hRoomAuxNonneg)
    refine hGrpCap.mono (Eventually.of_forall fun N w => ?_)
    have hSub : (fieldsFn N w).narrowFields ⊆
        Finset.range ((openedOf N w).groupedPool.aTailGrp.length + 3) :=
      fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hCardLe : (fieldsFn N w).narrowFields.card ≤
        (openedOf N w).groupedPool.aTailGrp.length + 3 :=
      (Finset.card_le_card hSub).trans_eq (Finset.card_range _)
    have hRhsEq : auxGroups (uOf N w * vOf N w) * auxCount column (uOf N w * vOf N w) =
        auxGroups N * auxCount column N := by
      rw [huv N w]
    have hmB : (openedOf N w).groupedPool.aTailGrp.length ≤ auxGroups N * auxCount column N :=
      (openedOf N w).groupedPool.hmGrpBound.trans_eq hRhsEq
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
        z k zp colEq privateSlack marginBase hclock haux,
      wideBadSize]
      with N hSc hWBS w
    have hN : uOf N w * vOf N w = N := huv N w
    have hSzEq : (uOf N w * vOf N w).size = N.size := congrArg Nat.size hN
    have hSzLe3 : N.size ≤ N.size ^ 3 + 1 := by
      have hp1 : N.size ≤ N.size ^ 3 := Nat.le_self_pow (by decide) _
      omega
    refine ⟨hSc.h64, ?_, ?_, ?_, ?_, hWBS w, ?_⟩
    · have hDeg : 2 * (nMain (uOf N w * vOf N w) + 2) ≤ (uOf N w * vOf N w).size := by
        rw [hN]
        exact hSc.hdeg2Main
      exact ⟨castAcceptedBook hN (Wave3GConcreteCRTDepositRootCm.acceptedBookOfProposal
        ((openedOf N w).main.PMain none) _ _ _ _ hDeg
        ((openedOf N w).main.hPMainCoeff none))⟩
    · have hDeg : 2 * (nWide (B column) (uOf N w * vOf N w) + 2) ≤ (uOf N w * vOf N w).size := by
        rw [hN]
        exact hSc.hdeg2Wide
      exact ⟨castAcceptedBook hN (Wave3GConcreteCRTDepositRootCm.acceptedBookOfProposal
        ((openedOf N w).wide.PWide none) _ _ _ _ hDeg
        ((openedOf N w).wide.hPWideCoeff none))⟩
    · intro j _
      have hDeg : 2 * (nGrp (uOf N w * vOf N w) + 2) ≤ (uOf N w * vOf N w).size := by
        rw [hN]
        exact hSc.hdeg2Grp
      exact ⟨castAcceptedBook hN (Wave3GConcreteCRTDepositRootCm.acceptedBookOfProposal
        ((openedOf N w).groupedProbe.PGrp _) _ _ _ _ hDeg
        ((openedOf N w).groupedProbe.hPGrpCoeff _))⟩
    · have hLeadLe : (((openedOf N w).main.PMain none).A).natAbs ≤ uOf N w * vOf N w :=
        (openedOf N w).main.hPMainCoeff none (Fin.last _)
      exact (Nat.size_le_size hLeadLe).trans (hSzEq ▸ hSzLe3)
    · intro j _
      let sl := narrowFieldSlotOfOrdinal (openedOf N w).groupedPool.aTailGrp.length j
      have hLeadLe : (((openedOf N w).groupedProbe.PGrp sl).A).natAbs ≤ uOf N w * vOf N w :=
        (openedOf N w).groupedProbe.hPGrpCoeff sl (Fin.last _)
      exact (Nat.size_le_size hLeadLe).trans (hSzEq ▸ hSzLe3)
  have hMainDeg : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      (fieldsFn N w).main.poly.natDegree ≤ ActualFieldDegree.degree (83 / 100) N := by
    have h83 : Wave3GPrivateTenMainInputs.δ ≤ (83 / 100 : ℝ) := by
      norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
    filter_upwards [
      Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
        z k zp colEq privateSlack marginBase hclock haux]
      with N _hSc w
    have hN : uOf N w * vOf N w = N := huv N w
    rw [CofinalOddArchiveRootReceiptCm.degree]
    change nMain (uOf N w * vOf N w) + 2 ≤ ActualFieldDegree.degree (83 / 100) N
    rw [hN]
    have hdn : nMain N + 2 = Wave3GPrivateTenMainInputs.degree N := by
      have hge3 : 3 ≤ Wave3GPrivateTenMainInputs.degree N :=
        (ActualFieldDegree.rounding _).2.1
      unfold nMain
      omega
    rw [hdn]
    unfold Wave3GPrivateTenMainInputs.degree ActualFieldDegree.degree
    have hRnd := ActualFieldDegree.rounding (ActualFieldDegree.target (83 / 100) N)
    refine ActualFieldDegree.least hRnd.1 hRnd.2.1 ?_
    have hBq0 : 0 ≤ (InputDegreeScale.bitQuot N) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by unfold InputDegreeScale.bitQuot; positivity) _
    have hTarg : ActualFieldDegree.target Wave3GPrivateTenMainInputs.δ N ≤
        ActualFieldDegree.target (83 / 100) N := by
      unfold ActualFieldDegree.target
      exact mul_le_mul_of_nonneg_right h83 hBq0
    exact hTarg.trans hRnd.2.2.1
  have hWideDeg : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      (fieldsFn N w).wide.poly.natDegree ≤
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N := by
    filter_upwards [
      Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
        z k zp colEq privateSlack marginBase hclock haux]
      with N hSc w
    rw [CofinalOddArchiveRootReceiptCm.degree]
    change nWide (B column) (uOf N w * vOf N w) + 2 ≤ _
    rw [huv N w, hSc.hdnWide]
  exact Wave3GConcreteCRTDepositRootCm.mixed_store_sparse_quota_eventual
    room column privateRates colEq marginBase ledgerOf fieldsFn badCap hBadRate hFieldsRate
    hBooks mixedBindings hMainDeg hWideDeg retained

/-! ## Section 3. End-to-End Concrete Stage-4 Closure (`Stage23Executed` + `wireOfMixedStore` -> `FibrePackage`) -/

/-- Concrete per-fibre-member Stage 1–4 execution witness built on top of `Stage23Executed`
(`Wave3GConcreteGoldenStages23Cm`) + post-`scan2` mixed install inputs (`stage3_postNarrow_mixed_exec`)
+ `wireOfMixedStore` (`preResumeBase` + `tailView_installed_eq_wire_input`). -/
structure ConcreteMemberStage4Inputs
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (k mGrp : ℕ)
    (pos : 0 < u * v) (large : 1 < u * v)
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (startClass : Classes u v)
    (ends : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (coinsIn : List Bool)
    (t : Fibre startClass ends)
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (F : Family (u * v) (mGrp + 2))
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) (mGrp + 2) F body))
    (commonFair : Stream) (commonCursor : ℕ) where
  -- Stage 1 completion + setup executions up to `outPrelude`
  h : History
  after : List Bool
  tail : List Bool
  hcomp : (screens rh cg (classEquiv.symm startClass)
    (fun i => classEquiv.symm (t i).val) empty).read coinsIn = some (.complete h, after)
  outFirst : Store PrivateThenSetupCm.Tape Cell
  outGrouped : Store GroupedAuxAfterMainCm.Tape Cell
  outPrelude : Store CofinalGroupedAndWideCm.Tape Cell
  cFirst : List Bool
  cGrouped : List Bool
  cPrelude : List Bool
  wFirst : ℕ
  wGrouped : ℕ
  wPrelude : ℕ
  hFirst : firstRest.Exec
    (ExpandedRadixRecoveryCm.overlay privateLink
      (firstStart (source privateRates k pos))
      (privateOut column privateRates margin k pos (classEquiv.symm startClass) h))
    outFirst cFirst wFirst
  hGrouped : groupedRest.Exec
    (ExpandedRadixRecoveryCm.overlay front
      (groupedStart (source privateRates k pos)) outFirst)
    outGrouped cGrouped wGrouped
  hPrelude : preludeRest.Exec
    (ExpandedRadixRecoveryCm.overlay oldLink
      (preludeStart (source privateRates k pos)) outGrouped)
    outPrelude cPrelude wPrelude
  -- Stage 2 + Stage 3 executed chain up to `mScan2` (`Stage23Executed`)
  s23 : Stage23Executed (N := u * v) (source privateRates k pos) outPrelude
  -- Post-`scan2` `stage3_postNarrow_mixed_exec` inputs on `s23.mScan2`
  loN : ℕ
  hiN : ℕ
  base : ℕ
  room : ℕ
  key : T
  firstM : List ReachedNarrowMultiRuleFramesCm.Multi
  laterM : List ReachedNarrowMultiRuleFramesCm.Multi
  outs : List (MainInternalChildLoop.Outcome (u * v) (RoughInitializedSetupPacket.Accepted (nGrp (u * v))))
  rowsN : List T
  cursorRead : s23.mScan2 CofinalWidePortsMountCm.mainCursor =
    tape (CappedPrivateDescendantWalkCm.context (u * v) loN hiN key base)
  firstRead : CofinalPostNarrowRulesCm.bandView s23.mScan2
    PrivateSeededPairedBandsCm.firstKeyPort =
      (ReachedNarrowMultiRuleFramesCm.certificates firstM).reverse
  laterRead : CofinalPostNarrowRulesCm.bandView s23.mScan2
    PrivateSeededPairedBandsCm.laterKeyPort =
      (ReachedNarrowMultiRuleFramesCm.certificates laterM).reverse
  fitRules : ReachedNarrowMultiRuleFramesCm.Fits room base (firstM ++ laterM)
  rulesFree : s23.mScan2 CofinalPostNarrowRulesCm.narrowAt = []
  acceptedN : List.Forall₂ (BitYSetup.Field.OutcomeR (u * v) (BitYSetup.Field.Strong (nGrp (u * v))))
    outs rowsN
  archiveRead : afterNarrowRules s23.mScan2 base firstM laterM
    CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (rowsN.map NarrowAcceptedOrdinalCm.raw)
  recipeFree : afterNarrowRules s23.mScan2 base firstM laterM
    CofinalPostNarrowRecipeSlotsCm.recipeSource = []
  widths : ∀ r ∈ rowsN, width (NarrowAcceptedOrdinalCm.raw r) ≤ room
  fitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted outs).length →
    CofinalRecipeSlotFramesCm.numeric room j
  wideFree : afterNarrowRecipes s23.mScan2 base firstM laterM
    (AcceptedFieldArchiveCm.accepted outs).length CofinalPostNarrowRulesCm.wideAt = []
  limit : ℕ
  snap : Snapshot (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes s23.mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length))
  sized : SurveyFit snap limit
  ma : CofinalWinningMixedCm.FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes s23.mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .main
  wi : CofinalWinningMixedCm.FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes s23.mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .wide
  na : CofinalWinningMixedCm.FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes s23.mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .narrow
  -- `wireOfMixedStore` + `preResumeBase` inputs on the resulting mixed store
  ledger : Ledger (u * v)
  scratch : ReachedRecoverStageCm.Scratch
  nStore : Store NarrowErasureInputsCm.Narrow Cell
  oldBand : Store Bands Cell
  maskStore : Store WideQualifiedMaskCm.Mask Cell
  requestsStore : Store WideQualifiedMaskCm.Demand Cell
  wideStore : Store NarrowWideFactorMountCm.Wide Cell
  firstCerts : List PrivateCompletionMaskCm.Certificate
  laterCerts : List PrivateCompletionMaskCm.Certificate
  eraseCost : ℕ
  columns : ℕ
  solverLimit : ℕ
  recoveryLimit : ℕ
  clearMiss : nStore NarrowTwoPassCommitCm.laterMiss = []
  readFirstCerts : nStore NarrowTwoPassCommitCm.firstKeys =
    (PrivateCompletionDictionaryCm.frames firstCerts).reverse
  readLaterCerts : nStore NarrowTwoPassCommitCm.laterKeys =
    (PrivateCompletionDictionaryCm.frames laterCerts).reverse
  sameBand : ∀ i, maskStore (.inl (.inl i)) = NarrowErasureRunCm.bandOf nStore oldBand (.inl i)
  keptBand : ∀ i, ledger.resident.erasure (erasureBand i) =
    NarrowErasureRunCm.bandOf nStore oldBand (.inl i)
  erased : WideErasureUseCm.block.Exec
    (WideQualifiedMaskCm.bank maskStore requestsStore
      (WideCompletionGateCm.bank
        (wideStore WideReachedMainErasureCm.certPort)
        (PrivateCompletionDictionaryCm.frames (firstCerts ++ laterCerts)).reverse
        (nStore NarrowTwoPassCommitCm.firstMiss) [] []) [])
    ledger.resident.erasure eraseCost
  ready : BitYFlag.Ready F body columns
  solveFits : SolveFit ledger solverLimit
  recoverFits : RecoverFit ledger caps slots large recoveryLimit
  blankFirst : oldBand (.inl PrivateSeededPairedBandsCm.firstKeyPort) = []
  blankLater : oldBand (.inl PrivateSeededPairedBandsCm.laterKeyPort) = []
  blankFail : oldBand bandFailure = []
  scanScratch : Store Walk.Port Cell
  viewEq : ∀ (aT bT cT : T) (cp : na.AcceptedRows cT),
    ma.AcceptedRows aT → wi.AcceptedRows bT →
    let src := afterNarrowRecipes s23.mScan2 base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    let uIn := snapshotInput snap ma wi na aT bT cT cp
    let flds := CofinalWinningMixedCm.store
      (CofinalNativeMixedReachedCm.mirrored src)
      (readyFields ma wi na aT bT cT) (fun _ => [])
    let mMix : Store Tape Cell := fun p => (installed flds uIn) (.inl p)
    CofinalNativeResumeCm.view mMix =
      NarrowWideFactorMountCm.bank
        (Wave3GConcreteCRTDepositRootCm.preResumeBase ledger caps slots scratch nStore
          wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) q)
        scanScratch
  fair : Stream
  cursor : ℕ
  suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair
  same : Common reference ledger
  aligned : Aligned startClass t address ledger
  hCut : after =
    (cFirst ++ cGrouped ++ cPrelude ++ s23.cMain ++
      ([] ++ (s23.cWide ++ (s23.narrow.front ++ s23.narrow.tail) ++
        drawBits ledger q fair cursor))) ++ tail
  billFits : ∀ firstWork mixWork driverWork : ℕ,
    let src := afterNarrowRecipes s23.mScan2 base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    let bStore := Wave3GConcreteCRTDepositRootCm.preResumeBase ledger caps slots scratch nStore
      wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) q
    Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec s23.mScan2 src firstWork →
    (∃ (aT bT cT : T) (cp : na.AcceptedRows cT),
      ma.AcceptedRows aT ∧ wi.AcceptedRows bT ∧
      let uIn := snapshotInput snap ma wi na aT bT cT cp
      let flds := CofinalWinningMixedCm.store
        (CofinalNativeMixedReachedCm.mirrored src)
        (readyFields ma wi na aT bT cT) (fun _ => [])
      CofinalWideFirstMixedCm.mixed.Exec s23.mScan2 (fun p => (installed flds uIn) (.inl p))
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixWork)) →
    (∃ out, ReachedNarrowDriverCm.fixedBlock.Exec
      ((Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body large ledger caps slots
        scratch nStore oldBand maskStore requestsStore wideStore firstCerts laterCerts
        eraseCost columns solverLimit recoveryLimit clearMiss readFirstCerts readLaterCerts
        sameBand keptBand erased ready solveFits recoverFits).input
        ((canonPair startClass).a : A u v) q)
      out (drawBits ledger q fair cursor) driverWork) →
    Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v))
      (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v))
      (stage4TotalStagesWork s23.lo s23.hi s23.M s23.rows
        wFirst wGrouped wPrelude s23.wMain s23.wRec s23.wPrep
        s23.wWide s23.wScan1 s23.wMir s23.wInst (CofinalOddNarrowReachedClockCm.work s23.narrow) s23.wScan2
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixWork)
        (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
          WideReachedMainErasureCm.certPort bStore + 1 + driverWork)) ≤
      publicBudget k (u * v)

/-- Convert `ConcreteMemberStage4Inputs` directly into `Stage4MemberPostScan2`, wiring
`wireOfMixedStore` and `preResumeBase` automatically via `tailView_installed_eq_wire_input`! -/
@[expose] def concrete_member_postScan2_of_wire
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (k mGrp : ℕ)
    (pos : 0 < u * v) (large : 1 < u * v)
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (startClass : Classes u v)
    (ends : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (coinsIn : List Bool)
    (t : Fibre startClass ends)
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (F : Family (u * v) (mGrp + 2))
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) (mGrp + 2) F body))
    (commonFair : Stream) (commonCursor : ℕ)
    (inp : ConcreteMemberStage4Inputs column privateRates margin k mGrp pos large
      rh cg startClass ends coinsIn t address reference F body caps q positive
      slots commonFair commonCursor) :
    Stage4MemberPostScan2 column privateRates margin k (mGrp + 2) (nGrp (u * v)) pos large
      rh cg startClass ends coinsIn t address reference F body caps q positive
      slots commonFair commonCursor :=
  let wireT := Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body large inp.ledger caps slots
    inp.scratch inp.nStore inp.oldBand inp.maskStore inp.requestsStore inp.wideStore
    inp.firstCerts inp.laterCerts inp.eraseCost inp.columns inp.solverLimit inp.recoveryLimit
    inp.clearMiss inp.readFirstCerts inp.readLaterCerts inp.sameBand inp.keptBand inp.erased
    inp.ready inp.solveFits inp.recoverFits
  let bStoreT := Wave3GConcreteCRTDepositRootCm.preResumeBase inp.ledger caps slots
    inp.scratch inp.nStore inp.wideStore inp.oldBand inp.maskStore inp.requestsStore
    ((canonPair startClass).a : A u v) q
  have hTail := Wave3GConcreteCRTDepositRootCm.tailView_installed_eq_wire_input
    (F := F) (f := body) (big := large) (l := inp.ledger) (p := caps) (slots := slots)
    inp.scratch inp.nStore inp.oldBand inp.maskStore inp.requestsStore inp.wideStore
    inp.firstCerts inp.laterCerts inp.eraseCost inp.columns inp.solverLimit inp.recoveryLimit
    inp.clearMiss inp.readFirstCerts inp.readLaterCerts inp.sameBand inp.keptBand inp.erased
    inp.ready inp.solveFits inp.recoverFits inp.blankFirst inp.blankLater inp.blankFail
    ((canonPair startClass).a : A u v) q
  { h := inp.h
    after := inp.after
    tail := inp.tail
    hcomp := inp.hcomp
    outFirst := inp.outFirst
    outGrouped := inp.outGrouped
    outPrelude := inp.outPrelude
    outMain := inp.s23.outMain
    mRec := inp.s23.mRec
    mPrep := inp.s23.mPrep
    cFirst := inp.cFirst
    cGrouped := inp.cGrouped
    cPrelude := inp.cPrelude
    cMain := inp.s23.cMain
    cPrep := []
    wFirst := inp.wFirst
    wGrouped := inp.wGrouped
    wPrelude := inp.wPrelude
    wMain := inp.s23.wMain
    wRec := inp.s23.wRec
    wPrep := inp.s23.wPrep
    hFirst := inp.hFirst
    hGrouped := inp.hGrouped
    hPrelude := inp.hPrelude
    hMain := inp.s23.hMain
    hCont := inp.s23.hCont
    hRec := inp.s23.hRec
    lo := inp.s23.lo
    hi := inp.s23.hi
    M := inp.s23.M
    rows := inp.s23.rows
    fits := inp.s23.fits
    read := inp.s23.read
    absent := inp.s23.noMainFactor
    hPrep := inp.s23.hPrep
    mWide := inp.s23.mWide
    mScan1 := inp.s23.mScan1
    mMir := inp.s23.mMir
    mInst := inp.s23.mInst
    mNar := inp.s23.mNar
    mScan2 := inp.s23.mScan2
    cWide := inp.s23.cWide
    wWide := inp.s23.wWide
    wScan1 := inp.s23.wScan1
    wMir := inp.s23.wMir
    wInst := inp.s23.wInst
    wScan2 := inp.s23.wScan2
    hWide := inp.s23.hWide
    hScan1 := inp.s23.hScan1
    hScan1NotFound := inp.s23.scan1NotFound
    hMir := inp.s23.hMir
    hInst := inp.s23.hInst
    narrow := inp.s23.narrow
    hNarrowInput := inp.s23.narrowInput
    hNarrowDone := inp.s23.narrowDone
    hScan2 := inp.s23.hScan2
    hScan2NotFound := inp.s23.scan2NotFound
    loN := inp.loN
    hiN := inp.hiN
    base := inp.base
    room := inp.room
    key := inp.key
    firstM := inp.firstM
    laterM := inp.laterM
    outs := inp.outs
    rowsN := inp.rowsN
    cursorRead := inp.cursorRead
    firstRead := inp.firstRead
    laterRead := inp.laterRead
    fitRules := inp.fitRules
    rulesFree := inp.rulesFree
    acceptedN := inp.acceptedN
    archiveRead := inp.archiveRead
    recipeFree := inp.recipeFree
    widths := inp.widths
    fitSlots := inp.fitSlots
    wideFree := inp.wideFree
    limit := inp.limit
    snap := inp.snap
    sized := inp.sized
    ma := inp.ma
    wi := inp.wi
    na := inp.na
    ledger := inp.ledger
    wire := wireT
    fair := inp.fair
    cursor := inp.cursor
    suffix := inp.suffix
    same := inp.same
    aligned := inp.aligned
    bStore := bStoreT
    scanScratch := inp.scanScratch
    viewEq := inp.viewEq
    firstLog := hTail.1
    laterLog := hTail.2.1
    firstMiss := hTail.2.2.1
    laterMiss := hTail.2.2.2.1
    wideLog := hTail.2.2.2.2.1
    hInput := hTail.2.2.2.2.2
    hCut := inp.hCut
    billFits := inp.billFits }

/-- End-to-end concrete Stage-4 closure theorem: takes a `SetupOpened` witness (+ `SetupProposalsMatched`),
`¬ concreteSparseBad` unpacked on the post-Stage-3 anchor `reference : Ledger (u * v)`, and
`ConcreteMemberStage4Inputs` across all `t : Fibre x.1 (endpointClasses x.1 x.2.1)`, automatically
discharges `unitQ`, `unique`, `cover`, `leading`, `GoodRows`, `SlotTraceCertified` (hence `IsUnit delta`,
`recoverPrepared.isSome`, and multi-field fold `.row`), `Wire` + `preResumeBase` resume wiring, and
anchor factor exclusion, returning `Nonempty (Wave3GRealizedCRTViewCm.FibrePackage checked ...)`! -/
theorem concrete_stage4_fibrePackage
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hadmit : let cg := Link1AcceptedClosure.production_character_grh grh
      CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask x)
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hunit : IsUnit ((canonical x.1).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    -- Stage-1 `SetupOpened` + proposal match
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    -- Concrete family, ready witness, and canonical recipe slots
    (body : T) (columns : ℕ)
    (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (caps : PrivateMixedRationalTailCm.Caps)
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (presents : ∀ r ∈ reference.origins,
      ∃ i ∈ (Finset.univ : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates)))),
        i.val = address r.index)
    (q : ℕ) (positive : 0 < q) (quota : q ≤ reference.count)
    (commonFair : Stream) (commonCursor : ℕ)
    -- `¬ concreteSparseBad` unpack (or direct `accepted`)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor).isSome = true)
    (hMainField : reference.windows.field = 0)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hArchiveRows : reference.resident.probes.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems)
    (hMixedBook : reference.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left)
    -- Field index bound (`< m + 3`), rational primes/cutoff/roughness, and rule/receipt certificates
    (hFieldLt : ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor),
      ∀ e ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field < setupOut.groupedPool.aTailGrp.length + 3)
    (prime : ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor),
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr.Prime)
    (cutoff : ℕ)
    (bounded : ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor),
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr ≤ cutoff)
    (rough : ∀ pr : ℕ, pr.Prime → pr ≤ cutoff → ¬ pr ∣ u * v)
    (originalMain : ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor),
      MainReceipt (concreteFamilyOfOpened setupOut) none r.source)
    (replacementUnits : ∀ rule ∈ ReachedNarrowCRTLiveSquareCm.rules reference,
      ∀ a e, (Sum.inr a, e) ∈ rule.2 →
        IsUnit (ReachedNarrowCRTFieldProductsCm.residue (concreteFamilyOfOpened setupOut) a))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (narrowWire : reference.resident.narrow =
      ReachedNarrowMultiRuleFramesCm.rules reference.resident.probes.base ms)
    (widePaid : ∀ t ∈ WideCompletionGateCm.eligible reference.report reference.resident.wide,
      Paid (concreteFamilyOfOpened setupOut) t)
    (sourcePaid : ∀ m ∈ ms, ∀ i,
      SignedPeelingSubstitutionCm.value
        (ReachedNarrowCRTLiveSquareCm.read (concreteFamilyOfOpened setupOut))
        (InitialMainSignedRowCm.terms m.source.field i 1
          (Wave3GCRTArchiveCorrection.atom m.source)) =
      (concreteFamilyOfOpened setupOut).keyValue (.prime m.source.parent))
    (bulkPaid : ∀ m ∈ ms, ∀ a ∈ m.bulk, ∀ i,
      SignedPeelingSubstitutionCm.value
        (ReachedNarrowCRTLiveSquareCm.read (concreteFamilyOfOpened setupOut))
        (InitialMainSignedRowCm.terms a.field i 1
          (Wave3GCRTArchiveCorrection.atom a)) = 1)
    (hDirectNormBox : ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
      (a : ExpandedSignedSplitCm.SignedAtom),
      Nonempty (MainExpandedFlagsCm.Mounted reference.resident.probes.mixed a) →
      a.1.field = slotID j →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form a.1.atom ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.1.atom.point)
    (hNarrowNormBox : ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
      (req : CorrectedArchiveFrameCm.Request),
      req.archive.field = slotID j →
      (∃ (bound : ℕ)
        (fit : ∀ e ∈ Wave3GCRTParityRow.entries (CorrectedArchiveFrameCm.request req),
          (Wave3GCRTParityLabels.code e.1).size ≤ bound),
        CorrectedPrivateSurveyCm.Public.archive
          (CorrectedArchiveFrameCm.request req) bound fit ∈ reference.resident.probes.archive) →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
        (CofinalNarrowIdealCoverCm.fullAtom req) ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) req.archive.point ∧
      CorrectedArchiveBookMountCm.savedBook req = concreteMergedBook setupOut)
    (large : 1 < u * v := by
      have hu : 2 < u := Fact.out
      have hv : 2 < v := Fact.out
      have hu3 : 3 ≤ u := hu
      have hv3 : 3 ≤ v := hv
      have h9 : 9 ≤ u * v := Nat.mul_le_mul hu3 hv3
      omega)
    -- Per-fibre-member concrete post-Stage-3 inputs across all `t : Fibre x.1 (endpointClasses x.1 x.2.1)`
    (memberOf : ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
      ConcreteMemberStage4Inputs column privateRates margin k setupOut.groupedPool.aTailGrp.length
        pos large rh (Link1AcceptedClosure.production_character_grh grh)
        x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t address reference
        (concreteFamilyOfOpened setupOut) body caps q positive
        (concreteRecipeSlots (concreteFamilyOfOpened setupOut) body columns ready)
        commonFair commonCursor)
    (anchorLedgerEq : (memberOf (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)).ledger = reference) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    Nonempty (FibrePackage checked privateRates (publicBudget k (u * v)) (u * v).size
      (actualStore column privateRates margin k pos rh cg)
      (admitOn rh cg (B privateRates) (ζ privateRates) s.toAdmitted.fresh s.toAdmitted.mask)
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)) := by
  let F := concreteFamilyOfOpened setupOut
  let slots := concreteRecipeSlots F body columns ready
  have hGoodRows : CofinalNativeCorrectedArchivesCm.GoodRows reference.resident.probes.archive :=
    narrow_items_goodRows pastItems frontItems hArchiveRows
  have hUnitQ : ∀ j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2),
      IsUnit ((F.proposal j).Q : ZMod (u * v)) :=
    fun j => (concreteFamily_slot_guards setupOut hMatch j).2.1
  have hLeading : ∀ sl ∈ slots, IsUnit ((F.proposal sl.id).A : ZMod (u * v)) :=
    fun sl _ => (concreteFamily_slot_guards setupOut hMatch sl.id).2.2.1
  have hUnique : (slots.map ResidentRecipeQueueCm.Source.id).Nodup :=
    concreteRecipeSlots_unique F body columns ready
  have hCover : ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor),
      ∀ e ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field ∈ slots.map (fun sl => slotID sl.id) :=
    fun r hr e he => concreteRecipeSlots_cover_of_lt F body columns ready (hFieldLt r hr e he)
  have hSlotCerts : ∀ sl ∈ slots,
      SlotTraceCertified F reference (concreteKeepFn setupOut sl.id) sl.id :=
    fun sl _ => concreteSlotTraceCertified_of_opened setupOut hMatch reference hMixedBook sl.id
      (hDirectNormBox sl.id) (hNarrowNormBox sl.id)
  let postScan2Of : ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
      Stage4MemberPostScan2 column privateRates margin k
        (setupOut.groupedPool.aTailGrp.length + 2) (nGrp (u * v)) pos large
        rh (Link1AcceptedClosure.production_character_grh grh)
        x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
        address reference F body caps q positive slots commonFair commonCursor :=
    fun t => concrete_member_postScan2_of_wire column privateRates margin k
      setupOut.groupedPool.aTailGrp.length pos large
      rh (Link1AcceptedClosure.production_character_grh grh)
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
      address reference F body caps q positive slots commonFair commonCursor (memberOf t)
  exact golden_stage4_fibrePackage odd pos s x hadmit hfault hunit hnoEarlySlot
    address reference presents F body caps (concreteKeepFn setupOut)
    q positive quota slots commonFair commonCursor accepted hMainField hGoodRows
    hUnitQ hUnique hCover hLeading prime cutoff bounded rough originalMain
    replacementUnits ms narrowWire widePaid sourcePaid bulkPaid hSlotCerts large
    postScan2Of anchorLedgerEq

/-- Room-level Stage-4 readiness under the hypotheses of `Wave3GFloorDataCm.IdealFloorData`:
simultaneously delivers the `.sparse` phase bound (`concreteSparseBad_room_eventual`), the
`sparsePacketLen ≤ sparseTailBudget` fit, roughness below `FifthOwnRationalPopulation.rationalCutoff N`
from `MainPrivateGenusLimit.Rough N`, and the Stage 1–4 `landingBill ≤ publicBudget k N` fit at rate
`bMax = max (2 * B column + margin / 2) (2 * B privateRates) < CofinalScheduledWinsCm.coefficient k`! -/
theorem concrete_stage4_room_ready_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : ScheduledNativeClockCm.gen k = g)
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    {X : ℕ → Type}
    (lo hi M : Cost X)
    (rows : ∀ N, X N → List (CappedPrivateDescendantDemandCm.Record N))
    (wFirst wGrouped wPrelude wMain wRec wPrep : Cost X)
    (wWide wScan1 wMir wInst wNar wScan2 : Cost X)
    (sourceStore : ∀ N, X N → Store Tape Cell)
    (firstWork mixWork : Cost X)
    (baseStore : ∀ N, X N → Store NarrowWideFactorMountCm.Base Cell)
    (copyCap driverWork : Cost X)
    (hStage123Rate : Rate (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ)))
      (fun N w =>
        wFirst N w + wGrouped N w + wPrelude N w + wMain N w + wRec N w +
          MainReachedFactorReturnCm.scanFee (lo N w) (hi N w) (M N w) (rows N w) +
          wPrep N w + wWide N w + wScan1 N w + wMir N w + wInst N w +
          wNar N w + wScan2 N w))
    (hFirst0 : Rate 0 firstWork)
    (hWideLen0 : Rate 0 (fun N w =>
      ((sourceStore N w) CofinalPostNarrowRulesCm.wideSource).length))
    (hMix0 : Rate 0 mixWork)
    (hCopyCap0 : Rate 0 copyCap)
    (hDriver0 : Rate 0 driverWork)
    (hCopies : ∀ᶠ N : ℕ in atTop, ∀ w : X N,
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.firstKeys)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.laterKeys)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.firstMiss)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inl NarrowTwoPassCommitCm.laterMiss)).length ≤ copyCap N w ∧
      ((baseStore N w) (.inr (.inl WideReachedMainErasureCm.certPort))).length ≤ copyCap N w) :
    ∀ᶠ N : ℕ in atTop,
      (MainPrivateGenusLimit.Rough N →
        ∀ pr : ℕ, pr.Prime → pr ≤ FifthOwnRationalPopulation.rationalCutoff N → ¬ pr ∣ N) ∧
      (∀ w : X N,
        Wave3GConcreteRunsFromLandingCm.landingBill N
          (Wave3GConcretePrivMaxRateCm.sourceEnvelope k N)
          (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k N)
          (stage4TotalStagesWork (lo N w) (hi N w) (M N w) (rows N w)
            (wFirst N w) (wGrouped N w) (wPrelude N w) (wMain N w) (wRec N w) (wPrep N w)
            (wWide N w) (wScan1 N w) (wMir N w) (wInst N w) (wNar N w) (wScan2 N w)
            (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
              (sourceStore N w) (firstWork N w) (mixWork N w))
            (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
              WideReachedMainErasureCm.certPort (baseStore N w) + 1 + driverWork N w)) ≤
        publicBudget k N) ∧
      (BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
        ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
          ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
            ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates
                margin k odd pos),
              let cg := Link1AcceptedClosure.production_character_grh grh
              letI : NeZero (u * v) := ⟨pos.ne'⟩
              let excl := cleanExcl rh grh k odd s.hfit4 (B column) s.hgood
              (∀ l : Ledger (u * v),
                CofinalFormedSparseQuotaCm.Quota l.records l.count →
                l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) →
                Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤
                  sparseTailBudget column s.toAdmitted.fresh (u * v)) ∧
              (∀ {CS : Type} (dfltCS : CS)
                (rawTailS : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
                  Reader CS)
                (rawLedgerOf : Classes u v ×
                  (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                  ((CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS) →
                  Ledger (u * v)),
                let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
                  (B privateRates) (ζ privateRates)
                  s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
                prob (fun x => admit x ∧
                    concreteSparseBad rh grh column privateRates
                      s.toAdmitted.before s.toAdmitted.fresh excl
                      dfltCS rawTailS rawLedgerOf x) ≤
                  Wave3GConstantBatch.phasePrice .sparse * prob admit)) := by
  obtain ⟨hlow, hgap, _, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hBcolEq : (B column : ℝ) = (value column.base : ℝ) := rfl
  have hBprivEq : (B privateRates : ℝ) = (value privateRates.base : ℝ) := rfl
  have hGapReal : (B column : ℝ) < (B privateRates : ℝ) := by
    rw [hBcolEq, hBprivEq]
    exact marginBase
  have hBase1920 : (19 / 20 : ℝ) ≤ B privateRates := by linarith
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ)
    rw [privateSlack]
  have hZetaPos : (0 : ℝ) < ζ privateRates := by linarith
  have hZetaSmall : (ζ privateRates : ℝ) ≤ 1 / 4000 := by linarith
  obtain ⟨hPrivClock, _, hColClock, _⟩ :=
    Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds
      room column privateRates z margin k zp mp mr genEq colEq hclock
  have hbStrict :
      max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ)) <
        CofinalScheduledWinsCm.coefficient k :=
    max_lt hColClock hPrivClock
  filter_upwards [
    concrete_rough_below_rationalCutoff_eventual,
    golden_stage4_work_fits_publicBudget_eventual column privateRates margin k
      lo hi M rows wFirst wGrouped wPrelude wMain wRec wPrep
      wWide wScan1 wMir wInst wNar wScan2 sourceStore firstWork mixWork
      baseStore copyCap driverWork hStage123Rate hbStrict hFirst0 hWideLen0 hMix0
      hCopyCap0 hDriver0 hCopies hBase1920 hZetaPos hZetaSmall hPrivClock,
    sparsePacketLen_fits_sparseTailBudget_eventual rh grh room column privateRates z margin k
      zp colEq auxEq privateSlack marginBase hclock,
    concreteSparseBad_room_eventual rh grh room column privateRates z margin k
      zp colEq auxEq privateSlack marginBase hclock]
    with N hRoughEv hBillEv hPktEv hSparseEv
  refine ⟨hRoughEv, hBillEv, ?_⟩
  intro valid oddN roughN u v hu hv hN odd pos s
  exact ⟨hPktEv u v hN odd pos s, hSparseEv valid oddN roughN u v hN odd pos s⟩

end Wave3GConcreteGoldenStage4InstCm

#print axioms Wave3GConcreteGoldenStage4InstCm.emptyLedger
#print axioms Wave3GConcreteGoldenStage4InstCm.emptyLedger_not_quota
#print axioms Wave3GConcreteGoldenStage4InstCm.sparseStepReader_loss_any
#print axioms Wave3GConcreteGoldenStage4InstCm.sparseStepReader_depth_le
#print axioms Wave3GConcreteGoldenStage4InstCm.sparseTailBudget
#print axioms Wave3GConcreteGoldenStage4InstCm.guardedSparseTail
#print axioms Wave3GConcreteGoldenStage4InstCm.guardedSparseLedger
#print axioms Wave3GConcreteGoldenStage4InstCm.guardedSparseLedger_eq
#print axioms Wave3GConcreteGoldenStage4InstCm.sparseStepReader_guarded_depth_le
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteSparseBad
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteSparseBad_room_eventual
#print axioms Wave3GConcreteGoldenStage4InstCm.sparsePacketLen_fits_sparseTailBudget_eventual
#print axioms Wave3GConcreteGoldenStage4InstCm.not_concreteSparseBad_unpack
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteFamilyOfOpened
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteKeepFn
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteMergedBook
#print axioms Wave3GConcreteGoldenStage4InstCm.SetupProposalsMatched
#print axioms Wave3GConcreteGoldenStage4InstCm.matches_proposalOfDraw
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteFamily_slot_guards
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots_ids
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots_unique
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots_cover_of_lt
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteRecipeSlots_batch_eq_recipeTokens
#print axioms Wave3GConcreteGoldenStage4InstCm.cache_item_probeSame
#print axioms Wave3GConcreteGoldenStage4InstCm.mounted_direct_probes_eq
#print axioms Wave3GConcreteGoldenStage4InstCm.narrow_request_probes_eq
#print axioms Wave3GConcreteGoldenStage4InstCm.narrow_items_goodRows
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteSlotTraceCertified_of_opened
#print axioms Wave3GConcreteGoldenStage4InstCm.concrete_rough_below_rationalCutoff_eventual
#print axioms Wave3GConcreteGoldenStage4InstCm.narrowFieldSlotOfOrdinal
#print axioms Wave3GConcreteGoldenStage4InstCm.slotID_narrowFieldSlotOfOrdinal
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteFieldsOfOpened
#print axioms Wave3GConcreteGoldenStage4InstCm.concreteFields_quota_eventual
#print axioms Wave3GConcreteGoldenStage4InstCm.ConcreteMemberStage4Inputs
#print axioms Wave3GConcreteGoldenStage4InstCm.concrete_member_postScan2_of_wire
#print axioms Wave3GConcreteGoldenStage4InstCm.concrete_stage4_fibrePackage
#print axioms Wave3GConcreteGoldenStage4InstCm.concrete_stage4_room_ready_eventual
