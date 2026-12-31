/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1LitBaseCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteGoldenStage1Cm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalNativePrivateLandingCm
import all AddressPoolCm
public import FreshAuxAfterMainCm

@[expose] public section

/-! Master Stage-1 literal characterization theorem `st1_literal_rows_and_key`:
re-exports `Wave3GConcreteGoldenStage1LitBaseCm` in `namespace Wave3GConcreteGoldenStage1LiteralCm`
and combines the three modular literal bundles (`st1_main_lit_bundle`, `st1_grp_lit_bundle`,
`st1_wide_lit_bundle`) with prefix-free `Draw.Block.Exec` uniqueness (`draw_exec_unique`)
and `st1_aKey_eq_literalMainKey`. -/
noncomputable section
namespace Wave3GConcreteGoldenStage1LiteralCm

open Filter Real IntegerInputScales BitTape BitXCode BitYCost BitYBackend
open BitTape.TreeIO (tape state width)
open BitTape.Private.Entry (Setting)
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
open KalaiCompositeRow (Classes classEquiv)
open CofinalIdealWinningFloorCm (Seeded)
open Wave3GPrivateTenCenteredVisit (raw)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off drawSub)
open CofinalOversampleProductionObservedCm (source privateOut)
open Wave3GConcreteOpeningWiringCm (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups
  probeFuel rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe
  groupOutcomes SetupScales SetupOpened)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan Stage1Point
  streamOfList covers_streamOfList covers_prefix_of_append
  Stage1ProbeBudgets SplitAuxDecodeHyp
  retimedMainRoom retimedMain_replyFits
  splitGroupedStart splitAuxDecodeHyp_of_splitPlan draw_exec_unique
  splitQuery_mainRates splitQuery_index
  castFamily castTuple castTuple_read transport_degree
  hMainDeg_eq hMainHeight_eq hMainFields_eq
  hGrpHeight_eq hGrpFields_eq hWideGeom_eq exactBits_split readPrefix_streamOfList
  hMWideLe_aux mGrp_le_self archiveRows_eq_archive
  afterPriv_eq_bank setupLink_get_afterPriv afterFirst_eq_bank afterGrouped_eq_bank
  splitGrouped_same_start descending_nonempty)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData)
open Wave3GConcreteGoldenStage2InstCm (treeIO_tape_inj)
open Wave3GConcreteGoldenStage4ExecPackCm (projectedPayload)
open private stage1_main_budgets_auto stage1_grp_budgets_auto stage1_wide_budgets_auto
  from Wave3GConcreteGoldenStage1Cm
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalNativePrivateLandingCm (preludeStart groupedStart firstStart firstRest groupedRest preludeRest)
open private flag live stop from AddressPoolCm
open FreshAuxAfterMainCm (restore)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 178000
set_option linter.style.haveILetI false

attribute [local irreducible] AddressPoolCm.layout
  CofinalSplitPrivateColumnPlanCm.literal WideEnumeratedCofinalPlanCm.plan
  WideLiteralFreshSeedCm.actual BitYBaseCalls.initBody
  Wave3GCompactProbeMount.encoded FreshAddressTapeCm.header SharedSlotTapeCm.header
  RetimedMainNoiseSlotCm.header AddressPoolCm.seed
  LiveSharedPoolCm.price Wave3GExactAuxDegree.degree
  PlannedCompactSetupCm.index CofinalMainResidentFeedCm.block
  CofinalWideSetupCm.block CofinalGroupedAuxCm.block CofinalAuxInputCm.output

/-! ## Modular Literal Stage-1 Bundles (Main, GroupedAux, Wide) -/

private theorem retimed_main_literal_exec_packed
    (q : ProbePlanNumbersCm.Query) [NeZero q.N]
    (padding k : ℕ) (hkIdx : PlannedCompactSetupCm.index q padding = k)
    {N : ℕ} (hqN : q.N = N)
    (a b : ℕ) (positive : 0 < b) (B : ℚ) (floor : B = ScheduledThresholdCm.coefficient a b)
    (restPlan : T) (rates : q.tail.right.left = .pair (num a) (.pair (num b) restPlan))
    (oneField : RetimedMainCofinalResumeCm.fields q = 1)
    {Q r W L V probeBudget H : ℕ}
    {afterA midMain afterMainPool wordMain afterMainProbe : List Bool}
    (P : FieldSlot 0 → Proposal q.N (RetimedMainCofinalResumeCm.degree q))
    (ok : Correct)
    (big : 64 ≤ q.N.size) (dimension : 2 * (RetimedMainCofinalResumeCm.degree q + 2) ≤ q.N.size)
    (coeff : ∀ i j, ((P i).form j).natAbs ≤ q.N)
    {leaf : Accepted (RetimedMainCofinalResumeCm.degree q)} {yMainLit : T}
    (hYEq : WideLiteralSetupArchiveCm.rowTree leaf.Q leaf.r leaf.coefficients leaf.field = yMainLit)
    (fit : ∀ built, BitYBaseCalls.Coefficients q.N (RetimedMainCofinalResumeCm.degree q) built →
      RetimedMainNoiseSlotCm.ReplyFits (RetimedMainExactSetupCm.sigma q.N B) q.N
        (RetimedMainCofinalResumeCm.degree q) Q r 1
        (BitYBaseCalls.initCost q.N (RetimedMainCofinalResumeCm.degree q) Q r)
        (BitYBaseCalls.fee q.N (RetimedMainCofinalResumeCm.degree q) Q r + 60)
        (.pair (.lam BitYBaseCalls.initBody)
          (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree q) built)) W)
    (address : (FreshAddressTapeCm.reader q.N (RetimedMainCofinalResumeCm.height q)).read afterA =
      some (.row (Q, r), midMain))
    (slotHit : (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma q.N B) q.N
      (RetimedMainCofinalResumeCm.degree q) Q r).read midMain = some (.row leaf, afterMainPool))
    (tables : ∀ payload,
      RL (BitYSetup.PricedRow (RetimedMainCofinalResumeCm.degree q)
          (BitYProbeCount.access (RetimedMainCofinalResumeCm.degree q + 3) + 20))
        [leaf] payload →
      Resident P (fun i => (P i).form) (fun _ => rfl)
        (fun i => numbers (P i) (LateUniformProbeFamily.width q.N)) (fun _ => rfl) ok
        (RetimedMainCofinalResumeCm.probes q)
        (SharedProbeTablesCm.degrees q.N (RetimedMainCofinalResumeCm.degree q) payload)
        (SharedProbeTablesCm.proposals q.N (RetimedMainCofinalResumeCm.degree q) payload)
        (SharedProbeTablesCm.coeffs q.N (RetimedMainCofinalResumeCm.degree q) payload)
        (SharedProbeTablesCm.sizes q.N (RetimedMainCofinalResumeCm.degree q) payload) L V)
    (fees : ∀ i, BitYProbeCount.fieldPrice q.N (RetimedMainCofinalResumeCm.degree q)
      (RetimedMainCofinalResumeCm.probes q) (P i).form
      (numbers (P i) (LateUniformProbeFamily.width q.N)) 220 V ≤ probeBudget)
    (source : ∀ i, BitProbePaidCursor.fieldCap (RetimedMainCofinalResumeCm.probes q) q.N
      (P i).form (numbers (P i) (LateUniformProbeFamily.width q.N)) ≤ H)
    (enough : Wave3GCompactProbeMount.cap q.N 0 L probeBudget H ≤
      RetimedMainCofinalResumeCm.fuel q)
    (hWordLen : wordMain.length = RetimedMainCofinalResumeCm.fuel q)
    (hAfterPoolSplit : afterMainPool = wordMain ++ afterMainProbe) :
    ∃ (outSetupLit : Store PlannedCompactSetupCm.Tape Cell)
      (cMainLit : List Bool) (wMainLit : ℕ),
      afterA = cMainLit ++ afterMainProbe ∧
      RetimedMainPlannedSetupCm.block.Exec (ScheduledCompactSetupCm.begin q padding) outSetupLit cMainLit wMainLit ∧
      outSetupLit (.inr (.inl ())) = tape (ProbePlanNumbersCm.saved q) ∧
      outSetupLit (.inl (.inl (.inl .x))) = Compact.bin N ∧
      outSetupLit (.inl (.inl (.inl .j))) = Compact.bin (ScheduledNativeClockCm.packedIndex k N) ∧
      outSetupLit (.inl (.inl (.inl .f))) = Compact.bin (ScheduledNativeClockCm.cutoff k N) ∧
      outSetupLit (.inl (.inl (.inl .flag))) = [] ∧
      outSetupLit (.inl (.inl (.inr (.inr none)))) = LiveSharedPoolCm.archiveRows [yMainLit] [] := by
  obtain ⟨usedMain, pbMain, _, _, wMainLit, hSpMain0, hPBMain0, _, _, hMainSetupExec0⟩ :=
    retimed_main_literal_exec q padding a b positive B floor restPlan rates oneField
      (streamOfList afterA) P ok big dimension coeff fit
      (covers_streamOfList afterA) address slotHit tables fees source enough
  have hPBMainEq : pbMain = wordMain := by
    have hSp : afterA = usedMain ++ wordMain ++ afterMainProbe :=
      hSpMain0.trans ((congrArg (usedMain ++ ·) hAfterPoolSplit).trans (List.append_assoc _ _ _).symm)
    have hLen : RetimedMainCofinalResumeCm.fuel q = wordMain.length := hWordLen.symm
    exact hPBMain0.trans ((congrArg (fun bs => BitZFair.readPrefix (RetimedMainCofinalResumeCm.fuel q)
      (Fair.drop usedMain.length (streamOfList bs))) hSp).trans
      (by rw [hLen]; exact readPrefix_streamOfList usedMain wordMain afterMainProbe))
  have hAfterSplitMain : afterA = (usedMain ++ pbMain) ++ afterMainProbe := by
    rw [hPBMainEq]
    exact hSpMain0.trans ((congrArg (usedMain ++ ·) hAfterPoolSplit).trans (List.append_assoc _ _ _).symm)
  have hFlag0 : Compact.bin 0 = [] := by
    have hs := Compact.bin_len 0
    rw [Nat.size_zero] at hs
    exact List.length_eq_zero_iff.mp hs
  have hX : Compact.bin q.N = Compact.bin N := congrArg Compact.bin hqN
  have hJ : Compact.bin (ScheduledNativeClockCm.packedIndex
        (PlannedCompactSetupCm.index q padding) q.N) =
      Compact.bin (ScheduledNativeClockCm.packedIndex k N) :=
    (congrArg (fun idx => Compact.bin (ScheduledNativeClockCm.packedIndex idx q.N)) hkIdx).trans
      (congrArg (fun m => Compact.bin (ScheduledNativeClockCm.packedIndex k m)) hqN)
  have hF : Compact.bin (ScheduledNativeClockCm.cutoff
        (PlannedCompactSetupCm.index q padding) q.N) =
      Compact.bin (ScheduledNativeClockCm.cutoff k N) :=
    (congrArg (fun idx => Compact.bin (ScheduledNativeClockCm.cutoff idx q.N)) hkIdx).trans
      (congrArg (fun m => Compact.bin (ScheduledNativeClockCm.cutoff k m)) hqN)
  exact ⟨_, usedMain ++ pbMain, wMainLit, hAfterSplitMain, hMainSetupExec0, rfl, hX,
    hJ, hF, hFlag0, congrArg (fun y => LiveSharedPoolCm.archiveRows [y] []) hYEq⟩

private theorem st1_main_lit_bundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k padding : ℕ)
    (hk : k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding)
    (bMain :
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
    ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
      letI : Fact (2 < pt.u) := pt.hu
      letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      let qSplit := splitQuery column privateRates margin (pt.u * pt.v) pt.pos
      let yMainLit := WideLiteralSetupArchiveCm.rowTree
        pt.opened.main.leafMain.Q pt.opened.main.leafMain.r
        pt.opened.main.leafMain.coefficients pt.opened.main.leafMain.field
      ∃ (outSetupLit : Store PlannedCompactSetupCm.Tape Cell)
        (cMainLit : List Bool) (wMainLit : ℕ),
        pt.afterA = cMainLit ++ pt.opened.main.afterMainProbe ∧
        RetimedMainPlannedSetupCm.block.Exec
          (ScheduledCompactSetupCm.begin qSplit padding) outSetupLit cMainLit wMainLit ∧
        outSetupLit (.inr (.inl ())) = tape (ProbePlanNumbersCm.saved qSplit) ∧
        outSetupLit (.inl (.inl (.inl .x))) = Compact.bin (pt.u * pt.v) ∧
        outSetupLit (.inl (.inl (.inl .j))) =
          Compact.bin (ScheduledNativeClockCm.packedIndex k (pt.u * pt.v)) ∧
        outSetupLit (.inl (.inl (.inl .f))) =
          Compact.bin (ScheduledNativeClockCm.cutoff k (pt.u * pt.v)) ∧
        outSetupLit (.inl (.inl (.inl .flag))) = [] ∧
        outSetupLit (.inl (.inl (.inr (.inr none)))) =
          LiveSharedPoolCm.archiveRows [yMainLit] [] := by
  intro X
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  have hBcolEq : B column =
      ScheduledThresholdCm.coefficient column.base.numerator column.base.denominator := by
    unfold CofinalPrivateSizeRatesCm.B ScheduledThresholdCm.coefficient; rfl
  have hMainEnough := FixedCompactProbeBudgetCm.enough
    (Wave3GConcreteAuxWideSetupBoundsCm.cap_rate_62 ((Rate.c 0).widen (by norm_num))
      bMain.hL bMain.hB bMain.hH)
  filter_upwards [
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    NativeProbeActualMetadata.degree_half_eventually (δ := Wave3GPrivateTenMainInputs.δ)
      (by unfold Wave3GPrivateTenMainInputs.δ; rw [TenScreenSchedule.delta_10]; norm_num),
    bMain.hTables, bMain.hFees, bMain.hSource, hMainEnough] with
    N h64 hHalfMain hTabM hFeM hSrcM hEnM
  intro pt
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, setupOut⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, setupOut⟩
  let qSplit := splitQuery column privateRates margin (u * v) pos
  have hkIdx : PlannedCompactSetupCm.index qSplit padding = k :=
    (splitQuery_index column privateRates margin padding (u * v) pos).trans hk.symm
  have hMainD : RetimedMainCofinalResumeCm.degree qSplit = nMain (u * v) :=
    hMainDeg_eq rh grh column privateRates margin k (u * v) pt'
  have hMainH : RetimedMainCofinalResumeCm.height qSplit = MMain (u * v) :=
    hMainHeight_eq rh grh column privateRates margin k (u * v) pt'
  have hMainF : RetimedMainCofinalResumeCm.fields qSplit = 1 :=
    hMainFields_eq rh grh column privateRates margin k (u * v) pt'
  letI : NeZero qSplit.N := ⟨pos.ne'⟩
  let PMainCast : FieldSlot 0 → Proposal qSplit.N (RetimedMainCofinalResumeCm.degree qSplit) :=
    castFamily hMainD.symm setupOut.main.PMain
  let leafMainCast : Accepted (RetimedMainCofinalResumeCm.degree qSplit) :=
    hMainD.symm ▸ setupOut.main.leafMain
  let yMainLit := WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q setupOut.main.leafMain.r
    setupOut.main.leafMain.coefficients setupOut.main.leafMain.field
  have hYMainCastEq :
      WideLiteralSetupArchiveCm.rowTree leafMainCast.Q leafMainCast.r
        leafMainCast.coefficients leafMainCast.field = yMainLit :=
    rowTree_cast_accepted hMainD.symm setupOut.main.leafMain
  have hDeg2Main : 2 * (RetimedMainCofinalResumeCm.degree qSplit + 2) ≤ (u * v).size := by
    rw [hMainD]
    have h3 : 3 ≤ Wave3GPrivateTenMainInputs.degree (u * v) := (ActualFieldDegree.rounding _).2.1
    unfold nMain Wave3GPrivateTenMainInputs.degree at h3 ⊢; omega
  have hAddrMain :
      (FreshAddressTapeCm.reader qSplit.N (RetimedMainCofinalResumeCm.height qSplit)).read afterA =
      some (.row (setupOut.main.QMain, setupOut.main.rMain), setupOut.main.midMain) := by
    rw [hMainH]; exact setupOut.main.hMainAddr
  have hSlotMain :
      (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma qSplit.N (B column))
        qSplit.N (RetimedMainCofinalResumeCm.degree qSplit)
        setupOut.main.QMain setupOut.main.rMain).read setupOut.main.midMain =
      some (.row leafMainCast, setupOut.main.afterMainPool) :=
    transport_degree hMainD.symm setupOut.main.PMain setupOut.main.leafMain
      (fun d _ lf => (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma (u * v) (B column))
        (u * v) d setupOut.main.QMain setupOut.main.rMain).read setupOut.main.midMain =
        some (.row lf, setupOut.main.afterMainPool))
      setupOut.main.hMainSlot
  obtain ⟨hWordMainLen, hAfterMainPoolSplit⟩ := exactBits_split (probeFuel (u * v))
    setupOut.main.afterMainPool setupOut.main.wordMain setupOut.main.afterMainProbe setupOut.main.hMainExact
  let restPlanMain : T := .pair .nil
    (WideEnumeratedContextPlanCm.table (WideEnumeratedCofinalPlanCm.rates column margin)).tree
  exact retimed_main_literal_exec_packed qSplit padding k hkIdx rfl
    column.base.numerator column.base.denominator column.base.positive (B column) hBcolEq restPlanMain
    (splitQuery_mainRates column privateRates margin (u * v) pos) hMainF
    PMainCast ok h64 hDeg2Main
    (transport_degree hMainD.symm setupOut.main.PMain setupOut.main.leafMain
      (fun _ P _ => ∀ i j, ((P i).form j).natAbs ≤ u * v) (fun i j => setupOut.main.hPMainCoeff i j))
    hYMainCastEq
    (W := retimedMainRoom (RetimedMainExactSetupCm.sigma qSplit.N (B column)) qSplit.N
      (RetimedMainCofinalResumeCm.degree qSplit) setupOut.main.QMain setupOut.main.rMain)
    (fun _ hB => by
      obtain ⟨_, _, _, hQ, hR, hBc⟩ := FreshSeedMountCm.callbacks hB setupOut.main.QMain setupOut.main.rMain
      exact retimedMain_replyFits hQ hR hBc)
    hAddrMain hSlotMain
    (transport_degree hMainD.symm setupOut.main.PMain setupOut.main.leafMain
      (fun d P lf => ∀ payload,
        RL (BitYSetup.PricedRow d (BitYProbeCount.access (d + 3) + 20)) [lf] payload →
        Resident P (fun i => (P i).form) (fun _ => rfl)
          (fun i => numbers (P i) (LateUniformProbeFamily.width (u * v))) (fun _ => rfl) ok
          (RetimedMainCofinalResumeCm.probes qSplit)
          (SharedProbeTablesCm.degrees (u * v) d payload)
          (SharedProbeTablesCm.proposals (u * v) d payload)
          (SharedProbeTablesCm.coeffs (u * v) d payload)
          (SharedProbeTablesCm.sizes (u * v) d payload) (bMain.L (u * v) pt') (bMain.V (u * v) pt'))
      (hTabM pt'))
    (transport_degree hMainD.symm setupOut.main.PMain setupOut.main.leafMain
      (fun d P _ => ∀ i,
        BitYProbeCount.fieldPrice (u * v) d (RetimedMainCofinalResumeCm.probes qSplit)
          (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) 220 (bMain.V (u * v) pt') ≤
        bMain.B (u * v) pt')
      (hFeM pt'))
    (transport_degree hMainD.symm setupOut.main.PMain setupOut.main.leafMain
      (fun _ P _ => ∀ i,
        BitProbePaidCursor.fieldCap (RetimedMainCofinalResumeCm.probes qSplit) (u * v)
          (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) ≤ bMain.H (u * v) pt')
      (hSrcM pt'))
    (hEnM pt') hWordMainLen hAfterMainPoolSplit

private theorem st1_grp_lit_bundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100)
    (hAuxDec : SplitAuxDecodeHyp column privateRates margin)
    (bGrp :
      let X := Stage1Point rh grh column privateRates k
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      Stage1ProbeBudgets (X := X)
        (fun N pt => CofinalGroupedAuxCm.cutoff
          (stockAuxPlan column margin N (pt.huv ▸ pt.pos)))
        (fun N _ => nGrp N)
        (fun _ pt =>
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
            (groupOutcomes (pt.u * pt.v) (nGrp (pt.u * pt.v)))).reverse.map
            (fun o => pt.huv ▸ o)))) :
    let X := Stage1Point rh grh column privateRates k
    ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
      letI : Fact (2 < pt.u) := pt.hu
      letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      let qSplit := splitQuery column privateRates margin (pt.u * pt.v) pt.pos
      let pStock := stockAuxPlan column margin (pt.u * pt.v) pt.pos
      let outsGrpCanon :=
        (pt.opened.groupedPool.gs.flatMap (groupOutcomes (pt.u * pt.v) (nGrp (pt.u * pt.v)))).reverse
      let grpRowsLit := outsGrpCanon.map literalOutcomeTree
      ∃ (outAuxLit : Store GroupedAuxAfterMainCm.Aux Cell)
        (grpTapeLit : Store GroupedAuxProbeMountCm.Tape Cell)
        (cGrpLit : List Bool) (wGrpLit : ℕ),
        pt.opened.main.afterMainProbe = cGrpLit ++ pt.opened.groupedProbe.afterGroupedProbe ∧
        CofinalGroupedAuxCm.block.Exec
          (splitGroupedStart (ProbePlanNumbersCm.saved qSplit) pStock
            (ScheduledNativeClockCm.packedIndex k (pt.u * pt.v))
            (ScheduledNativeClockCm.cutoff k (pt.u * pt.v)))
          outAuxLit cGrpLit wGrpLit ∧
        outAuxLit (.inl (.inl (.inl (.inl .saved)))) = tape (ProbePlanNumbersCm.saved qSplit) ∧
        outAuxLit (.inl (.inl (.inl (.inl .bands)))) = tape (CofinalAuxInputCm.output pStock).left ∧
        outAuxLit (.inl (FreshAuxAfterMainCm.auxPublic .x)) = Compact.bin (pt.u * pt.v) ∧
        outAuxLit (.inl (FreshAuxAfterMainCm.auxPublic .j)) =
          Compact.bin (ScheduledNativeClockCm.packedIndex k (pt.u * pt.v)) ∧
        outAuxLit (.inl (FreshAuxAfterMainCm.auxPublic .f)) =
          Compact.bin (ScheduledNativeClockCm.cutoff k (pt.u * pt.v)) ∧
        (∀ i, outAuxLit (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) =
          grpTapeLit i) ∧
        List.Forall₂ (OutcomeR (pt.u * pt.v) (Strong (nGrp (pt.u * pt.v))))
          outsGrpCanon grpRowsLit ∧
        grpTapeLit (GroupedAuxProbeMountCm.basePort (.inr none)) =
          FieldArchiveDecodeCm.archive (grpRowsLit.map fun y => .pair y .nil) := by
  intro X
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  obtain ⟨_, hDecSpec⟩ := hAuxDec
  have hmGrpRate : Rate (13 / 100) (fun N (pt : X N) =>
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
  have hGrpEnough := FixedCompactProbeBudgetCm.enough
    (Wave3GConcreteAuxWideSetupBoundsCm.cap_rate_62 hmGrpRate bGrp.hL bGrp.hB bGrp.hH)
  filter_upwards [
    eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
      (by linarith only [Coppersmith.kappa_u_bounds.1]),
    bGrp.hTables, bGrp.hFees, bGrp.hSource, hGrpEnough] with
    N hNpos h64 hHalfGrp hTabG hFeG hSrcG hEnG
  intro pt
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, setupOut⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, setupOut⟩
  let qSplit := splitQuery column privateRates margin (u * v) pos
  let pStock := stockAuxPlan column margin (u * v) pos
  have hGrpH : CofinalGroupedAuxCm.height pStock = MGrp (u * v) :=
    hGrpHeight_eq rh grh column privateRates margin k (u * v) pt'
  have hGrpF : CofinalGroupedAuxCm.fields pStock = auxCount column (u * v) :=
    hGrpFields_eq rh grh column privateRates margin k (u * v) pt'
  have hMGrpLe : CofinalGroupedAuxCm.height pStock ≤ u * v := by
    rw [hGrpH]; exact mGrp_le_self (u * v) pos
  have hReadGrpPool := setupOut.groupedPool.hGroupedPool
  unfold rGroupedPool at hReadGrpPool
  rw [← hGrpH, ← hGrpF] at hReadGrpPool
  obtain ⟨xsGrp, hXsLen, hXsOut, hXsRows, hXsSp, hXsRowLen⟩ :=
    grouped_pool_receipts_literal
      (WideLiteralFreshSeedCm.build (u * v) (nGrp (u * v)) (CofinalGroupedAuxCm.height pStock)).1
      hMGrpLe hReadGrpPool
  let outsGrpCanon := (setupOut.groupedPool.gs.flatMap (groupOutcomes (u * v) (nGrp (u * v)))).reverse
  let grpRowsLit := outsGrpCanon.map literalOutcomeTree
  let grpCoins := xsGrp.flatMap NarrowGroupedStripChronologyCm.Receipt.coins
  have hTrGrp0 := NarrowGroupedStripChronologyCm.trace xsGrp []
    (streamOfList setupOut.main.afterMainProbe)
    (covers_prefix_of_split hXsSp)
  rw [hXsLen, archiveRows_eq_archive, hXsRows, ← List.map_reverse] at hTrGrp0
  have hTypedGrpLit : List.Forall₂ (OutcomeR (u * v) (Strong (nGrp (u * v)))) outsGrpCanon grpRowsLit := by
    have hR := NarrowGroupedStripChronologyCm.rows xsGrp
    rw [hXsOut, hXsRows, ← List.map_reverse] at hR
    exact hR
  have hDeg2Grp : 2 * (CofinalGroupedAuxCm.n pStock + 2) ≤ (u * v).size := by
    change 2 * (Wave3GExactAuxDegree.degree (u * v) - 2 + 2) ≤ (u * v).size
    have h3 : 3 ≤ ActualFieldDegree.degree Coppersmith.kappa_u (u * v) := (ActualFieldDegree.rounding _).2.1
    rw [Wave3GExactAuxDegree.exact (u * v) hNpos]; omega
  obtain ⟨outAuxLit, grpTapeLit, wGrpLit, hGrpSetupExec0, hGrpSav, hGrpBnd, hGrpX0, hGrpJ0, hGrpF0,
      hGrpPort, hGrpArchLit⟩ :=
    split_grouped_literal_exec (ProbePlanNumbersCm.saved qSplit) pStock (u * v) rfl
      (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v))
      (streamOfList setupOut.main.afterMainProbe) (hDecSpec (u * v) pos)
      outsGrpCanon grpRowsLit setupOut.groupedProbe.PGrp ok grpCoins
      h64 hDeg2Grp hTrGrp0 hTypedGrpLit
      (by
        have h1 : grpRowsLit.length = (xsGrp.flatMap NarrowGroupedStripChronologyCm.Receipt.rows).length := by
          rw [hXsRows]; simp [grpRowsLit, outsGrpCanon]
        rw [h1]; exact hXsRowLen)
      (by
        have h1 := congrArg List.length setupOut.groupedPool.hGroupedFields
        unfold Wave3GConcreteOpeningWiringCm.groupedAcceptedFields at h1
        rw [List.length_cons] at h1
        exact h1)
      (by
        have h0 := hTabG pt'
        dsimp only [pt'] at h0
        have hMapId : List.map (fun o => o) outsGrpCanon = outsGrpCanon :=
          List.map_id' outsGrpCanon
        rw [hMapId] at h0
        exact h0)
      (hFeG pt') (hSrcG pt') (fun i t => setupOut.groupedProbe.hPGrpCoeff i t) (hEnG pt')
  obtain ⟨hWordGrpLen, hGrpPoolSplit⟩ := exactBits_split (probeFuel (u * v))
    setupOut.groupedPool.afterGroupedPool setupOut.groupedProbe.wordGrp
    setupOut.groupedProbe.afterGroupedProbe setupOut.groupedProbe.hGroupedExact
  have hPBGrpEq : BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u * v))
      (Fair.drop grpCoins.length (streamOfList setupOut.main.afterMainProbe)) =
      setupOut.groupedProbe.wordGrp := by
    have hSp : setupOut.main.afterMainProbe = grpCoins ++ setupOut.groupedProbe.wordGrp ++
        setupOut.groupedProbe.afterGroupedProbe :=
      hXsSp.trans ((congrArg (grpCoins ++ ·) hGrpPoolSplit).trans (List.append_assoc _ _ _).symm)
    have hLen : FixedCompactProbeBudgetCm.fuel (u * v) = setupOut.groupedProbe.wordGrp.length := hWordGrpLen.symm
    exact (congrArg (fun bs => BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u * v))
      (Fair.drop grpCoins.length (streamOfList bs))) hSp).trans
      (by rw [hLen]; exact readPrefix_streamOfList grpCoins setupOut.groupedProbe.wordGrp setupOut.groupedProbe.afterGroupedProbe)
  let cGrpLit := grpCoins ++ setupOut.groupedProbe.wordGrp
  have hGrpSetupExec : CofinalGroupedAuxCm.block.Exec
      (splitGroupedStart (ProbePlanNumbersCm.saved qSplit) pStock
        (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v)))
      outAuxLit cGrpLit wGrpLit := by
    dsimp only [cGrpLit]; rw [← hPBGrpEq]; exact hGrpSetupExec0
  have hAfterSplitGrp : setupOut.main.afterMainProbe = cGrpLit ++ setupOut.groupedProbe.afterGroupedProbe :=
    hXsSp.trans ((congrArg (grpCoins ++ ·) hGrpPoolSplit).trans (List.append_assoc _ _ _).symm)
  exact ⟨outAuxLit, grpTapeLit, cGrpLit, wGrpLit, hAfterSplitGrp, hGrpSetupExec,
    hGrpSav, hGrpBnd, hGrpX0, hGrpJ0, hGrpF0, hGrpPort, hTypedGrpLit, hGrpArchLit⟩

private theorem st1_wide_lit_bundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (colEq : value column.base = room.common)
    (bWide :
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
          [.row (pt.huv ▸ pt.opened.wide.leafWide)])) :
    let X := Stage1Point rh grh column privateRates k
    ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
      letI : Fact (2 < pt.u) := pt.hu
      letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      let qSplit := splitQuery column privateRates margin (pt.u * pt.v) pt.pos
      let yWideLit := WideLiteralSetupArchiveCm.rowTree
        pt.opened.wide.leafWide.Q pt.opened.wide.leafWide.r
        pt.opened.wide.leafWide.coefficients pt.opened.wide.leafWide.field
      ∃ (outWideLit : Store CofinalGroupedAndWideCm.Wide Cell)
        (wideTapeLit : Store FreshAuxProbeMountCm.Tape Cell)
        (cWideLit : List Bool) (wWideLit : ℕ),
        pt.opened.groupedProbe.afterGroupedProbe = cWideLit ++ pt.opened.wide.afterWideProbe ∧
        CofinalWideSetupCm.block.Exec
          (CofinalWideSetupCm.initial qSplit
            (ScheduledNativeClockCm.packedIndex k (pt.u * pt.v))
            (ScheduledNativeClockCm.cutoff k (pt.u * pt.v)))
          outWideLit cWideLit wWideLit ∧
        outWideLit FreshAuxAfterMainCm.auxSaved = tape (ProbePlanNumbersCm.saved qSplit) ∧
        outWideLit (FreshAuxAfterMainCm.auxPublic .x) = Compact.bin (pt.u * pt.v) ∧
        outWideLit (FreshAuxAfterMainCm.auxPublic .j) =
          Compact.bin (ScheduledNativeClockCm.packedIndex k (pt.u * pt.v)) ∧
        outWideLit (FreshAuxAfterMainCm.auxPublic .f) =
          Compact.bin (ScheduledNativeClockCm.cutoff k (pt.u * pt.v)) ∧
        (∀ i, outWideLit (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) =
          wideTapeLit i) ∧
        wideTapeLit (.inl (.inr none)) =
          FieldArchiveDecodeCm.archive ([yWideLit].map fun y => .pair y .nil) := by
  intro X
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  have hWideDegPos : (0 : ℝ) < RetimedWideGeometryCm.degreeRate (B column) := by
    unfold RetimedWideGeometryCm.degreeRate
    have hBpos : (0 : ℝ) < (B column : ℝ) := by
      change (0 : ℝ) < (value column.base : ℝ); rw [colEq]
      linarith [Coppersmith.b_copp_pos, room.narrowLower, room.wider]
    have hBle : (B column : ℝ) ≤ 24 / 25 := by
      change (value column.base : ℝ) ≤ 24 / 25; rw [colEq]; exact room.commonCap
    linarith
  have hWideEnough := FixedCompactProbeBudgetCm.enough
    (Wave3GConcreteAuxWideSetupBoundsCm.cap_rate_62 ((Rate.c 0).widen (by norm_num))
      bWide.hL bWide.hB bWide.hH)
  filter_upwards [
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    NativeProbeActualMetadata.degree_half_eventually hWideDegPos.le,
    bWide.hTables, bWide.hFees, bWide.hSource, hWideEnough] with
    N h64 hHalfWide hTabW hFeW hSrcW hEnW
  intro pt
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, setupOut⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, setupOut⟩
  let qSplit := splitQuery column privateRates margin (u * v) pos
  have hWG : CofinalWideNumericCm.level qSplit = nWide (B column) (u * v) ∧
      CofinalWideNumericCm.height qSplit = MWide (B column) (u * v) :=
    hWideGeom_eq rh grh column privateRates margin k (u * v) pt'
  let nW := CofinalWideNumericCm.level qSplit
  let hW := CofinalWideNumericCm.height qSplit
  have hWG1 : nW = nWide (B column) (u * v) := hWG.1
  let uWLit := T.pair (.lam BitYBaseCalls.initBody)
    (FreshSeedMountCm.config nW (WideLiteralFreshSeedCm.actual (u * v) nW hW))
  let leafWideCast : Accepted nW := hWG1.symm ▸ setupOut.wide.leafWide
  let yWideLit := WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
    setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field
  have hYWideCastEq :
      WideLiteralSetupArchiveCm.rowTree leafWideCast.Q leafWideCast.r
        leafWideCast.coefficients leafWideCast.field = yWideLit :=
    rowTree_cast_accepted hWG1.symm setupOut.wide.leafWide
  have hAddrWide :
      (FreshAddressTapeCm.reader (u * v) hW).read setupOut.groupedProbe.afterGroupedProbe =
      some (.row (setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.midWide) := by
    dsimp only [hW]; rw [hWG.2]; exact setupOut.wide.hWideAddr
  have hMWle : hW ≤ u * v := by
    dsimp only [hW]; rw [hWG.2]; exact hMWideLe_aux column (u * v)
  have hQRWide := WideSetupArchiveWidthRateCm.accepted_addresses hMWle hAddrWide
  obtain ⟨_, _, _, hQW, hRW, hBW⟩ := FreshSeedMountCm.callbacks
    (WideLiteralFreshSeedCm.build (u * v) nW hW).1 setupOut.wide.QWide setupOut.wide.rWide
  have hFitWide : SharedSlotTapeCm.ReplyFits (u * v) nW setupOut.wide.QWide setupOut.wide.rWide 1
      (BitYBaseCalls.initCost (u * v) nW setupOut.wide.QWide setupOut.wide.rWide)
      (BitYBaseCalls.fee (u * v) nW setupOut.wide.QWide setupOut.wide.rWide + 60) uWLit
      (NarrowGroupedArchiveRateCm.physicalRoom (u * v) nW) :=
    fun w hw actual ran =>
      (WideSetupReplyBoundCm.replyFits hQW hRW hBW w hw actual ran).trans
        (NarrowGroupedArchiveRateCm.room_mono (n := nW) hQRWide.1 hQRWide.2)
  have hSlotWide : SharedRootDrawCm.slotRun (N := u * v) (baseForm (u * v) nW)
      setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.midWide =
      some (.row leafWideCast, setupOut.wide.afterWidePool) :=
    transport_degree hWG1.symm setupOut.wide.PWide setupOut.wide.leafWide
      (fun d _ lf => SharedRootDrawCm.slotRun (N := u * v) (baseForm (u * v) d)
        setupOut.wide.QWide setupOut.wide.rWide setupOut.wide.midWide =
        some (.row lf, setupOut.wide.afterWidePool))
      setupOut.wide.hWideSlotRun
  have hPoolWide1 : SharedRootDrawCm.poolRun (N := u * v) (baseForm (u * v) nW)
      setupOut.wide.QWide setupOut.wide.rWide 1 setupOut.wide.midWide =
      some ([.row leafWideCast], setupOut.wide.afterWidePool) := by
    unfold SharedRootDrawCm.poolRun; rw [hSlotWide]; rfl
  obtain ⟨addrCoinsW, hSpAW, _, hMountedW⟩ := AddressPoolCm.mounted_address nW 1 uWLit hAddrWide
  obtain ⟨usedCoinsW, hSpPW, _, hWidthsW, hFieldRunW⟩ :=
    pool_exec_literal hQW hRW hBW hFitWide [] hPoolWide1
  have hFitsWide :
      (LiveSharedPoolCm.entry
        (literalOutcomeTree (Outcome.row leafWideCast : Outcome (u * v) (Accepted nW)))).length ≤
      NarrowGroupedArchiveRateCm.physicalRoom (u * v) nW :=
    hWidthsW _ List.mem_cons_self
  let rawCastW := WideLiteralSetupArchiveCm.rowTree leafWideCast.Q leafWideCast.r
    leafWideCast.coefficients leafWideCast.field
  let midW := AddressPoolCm.bank (Pair.setup [] [] [] (Compact.bin 1))
    (ScanReader.buffer (SharedSlotTapeCm.header (u * v) nW setupOut.wide.QWide setupOut.wide.rWide uWLit) []) 1 []
  let blankW := LiveSharedPoolCm.idle
    (SharedSlotTapeCm.header (u * v) nW setupOut.wide.QWide setupOut.wide.rWide uWLit) 1 []
  have wipeW := Block.clear_exec (.inl .second : LiveSharedPoolCm.Tape) (m := midW) (s := blankW)
    (a := Compact.bin 1) rfl rfl (by
      rintro (port | (_ | b)) other
      · cases port <;> first | rfl | exact (other rfl).elim
      · rfl
      · cases b <;> rfl)
  have hFieldRunW' : LiveSharedPoolCm.block.Exec blankW
      (LiveSharedPoolCm.idle (SharedSlotTapeCm.header (u * v) nW setupOut.wide.QWide setupOut.wide.rWide uWLit) 0
        (LiveSharedPoolCm.entry rawCastW)) usedCoinsW
      (LiveSharedPoolCm.price (u * v) nW setupOut.wide.QWide setupOut.wide.rWide 1
        (BitYBaseCalls.initCost (u * v) nW setupOut.wide.QWide setupOut.wide.rWide)
        (BitYBaseCalls.fee (u * v) nW setupOut.wide.QWide setupOut.wide.rWide + 60)
        (NarrowGroupedArchiveRateCm.physicalRoom (u * v) nW) 1 uWLit) := by
    have hA1 :
        LiveSharedPoolCm.archiveRows
          (([Outcome.row leafWideCast] : List (Outcome (u * v) (Accepted nW))).map literalOutcomeTree) [] =
        LiveSharedPoolCm.entry rawCastW := by
      simp [LiveSharedPoolCm.archiveRows, literalOutcomeTree, rawCastW]
    rw [← hA1]; exact hFieldRunW
  have aheadW := wipeW.draw.seq hFieldRunW'
  rw [List.nil_append] at aheadW
  have hExecWPool : AddressPoolCm.block.Exec
      (AddressPoolCm.bank (ScanReader.waiting (FreshAddressTapeCm.header (u * v) hW) [])
        (AddressPoolCm.seed (u * v) nW uWLit) 1 [])
      (LiveSharedPoolCm.idle (SharedSlotTapeCm.header (u * v) nW setupOut.wide.QWide setupOut.wide.rWide uWLit) 0
        (LiveSharedPoolCm.entry rawCastW))
      (addrCoinsW ++ usedCoinsW) _ :=
    hMountedW.seq (Draw.Block.choose_yes (P := live) (D := stop) (cond := flag) rfl aheadW)
  let wideCoins := addrCoinsW ++ usedCoinsW
  have hSplitWPool : setupOut.groupedProbe.afterGroupedProbe = wideCoins ++ setupOut.wide.afterWidePool :=
    hSpAW.trans (by rw [hSpPW, ← List.append_assoc])
  let roomBW :=
    width (ScanReader.buffer (SharedSlotTapeCm.header (u * v) nW setupOut.wide.QWide setupOut.wide.rWide uWLit) []) +
      NarrowGroupedArchiveRateCm.physicalRoom (u * v) nW + 2
  have hRoomFitsW : ∀ i,
      (LiveSharedPoolCm.idle (SharedSlotTapeCm.header (u * v) nW setupOut.wide.QWide setupOut.wide.rWide uWLit) 0
        (LiveSharedPoolCm.entry rawCastW) i).length ≤ roomBW := by
    intro i
    have h1 := liveSharedPool_idle_room (N := u * v) (n := nW)
      (Q := setupOut.wide.QWide) (r := setupOut.wide.rWide) uWLit [rawCastW] i
    simp only [LiveSharedPoolCm.archiveRows, List.reverse_singleton, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at h1
    have h2 : (LiveSharedPoolCm.entry rawCastW).length ≤ NarrowGroupedArchiveRateCm.physicalRoom (u * v) nW :=
      hFitsWide
    exact h1.trans (by dsimp only [roomBW]; omega)
  have hCovW : Draw.Covers (streamOfList setupOut.groupedProbe.afterGroupedProbe) 0 wideCoins :=
    covers_prefix_of_split hSplitWPool
  have hTrWide : FreshAuxPoolCm.Trace
      (tape (ScanReader.buffer (FreshAddressTapeCm.header (u * v) hW) []))
      (tape (AddressPoolCm.seed (u * v) nW uWLit))
      1 [] (LiveSharedPoolCm.entry rawCastW ++ [])
      (streamOfList setupOut.groupedProbe.afterGroupedProbe) (wideCoins ++ []) _ :=
    FreshAuxPoolCm.Trace.step hExecWPool hRoomFitsW hCovW (FreshAuxPoolCm.Trace.stop _ _)
  simp only [List.append_nil] at hTrWide
  have hArchEqW : LiveSharedPoolCm.entry rawCastW =
      FieldArchiveDecodeCm.archive ([rawCastW].map fun y => .pair y .nil) := by
    simp [LiveSharedPoolCm.entry, FieldArchiveDecodeCm.archive]
  rw [hArchEqW] at hTrWide
  have hDeg2Wide : 2 * (nW + 2) ≤ (u * v).size := by
    dsimp only [nW]; rw [hWG.1]
    have h3 : 3 ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) (u * v) :=
      (ActualFieldDegree.rounding _).2.1
    unfold nWide; omega
  let PWideCast : FieldSlot 0 → Proposal (u * v) nW := castFamily hWG1.symm setupOut.wide.PWide
  obtain ⟨outWideLit, wideTapeLit, wWideLit, hWideSetupExec0, hWideSav, hWideX, hWideJ, hWideF,
      hWidePort, hWideArchLit0⟩ :=
    wide_literal_exec qSplit (u * v) rfl
      (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v))
      (streamOfList setupOut.groupedProbe.afterGroupedProbe) leafWideCast PWideCast ok wideCoins
      h64 hDeg2Wide hTrWide
      (transport_degree hWG1.symm setupOut.wide.PWide setupOut.wide.leafWide
        (fun d P lf => ∀ payload,
          RL (BitYSetup.PricedRow d (BitYProbeCount.access (d + 3) + 20)) [lf] payload →
          Resident P (fun i => (P i).form) (fun _ => rfl)
            (fun i => numbers (P i) (LateUniformProbeFamily.width (u * v))) (fun _ => rfl) ok
            (CofinalWideNumericCm.probeWidth qSplit)
            (SharedProbeTablesCm.degrees (u * v) d payload)
            (SharedProbeTablesCm.proposals (u * v) d payload)
            (SharedProbeTablesCm.coeffs (u * v) d payload)
            (SharedProbeTablesCm.sizes (u * v) d payload) (bWide.L (u * v) pt') (bWide.V (u * v) pt'))
        (hTabW pt'))
      (transport_degree hWG1.symm setupOut.wide.PWide setupOut.wide.leafWide
        (fun d P _ => ∀ i,
          BitYProbeCount.fieldPrice (u * v) d (CofinalWideNumericCm.probeWidth qSplit)
            (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) 220 (bWide.V (u * v) pt') ≤
          bWide.B (u * v) pt')
        (hFeW pt'))
      (transport_degree hWG1.symm setupOut.wide.PWide setupOut.wide.leafWide
        (fun _ P _ => ∀ i,
          BitProbePaidCursor.fieldCap (CofinalWideNumericCm.probeWidth qSplit) (u * v)
            (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) ≤ bWide.H (u * v) pt')
        (hSrcW pt'))
      (transport_degree hWG1.symm setupOut.wide.PWide setupOut.wide.leafWide
        (fun _ P _ => ∀ i t, ((P i).form t).natAbs ≤ u * v) (fun i t => setupOut.wide.hPWideCoeff i t))
      (hEnW pt')
  obtain ⟨hWordWideLen, hWidePoolSplit⟩ := exactBits_split (probeFuel (u * v))
    setupOut.wide.afterWidePool setupOut.wide.wordWide setupOut.wide.afterWideProbe setupOut.wide.hWideExact
  have hPBWideEq : BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u * v))
      (Fair.drop wideCoins.length (streamOfList setupOut.groupedProbe.afterGroupedProbe)) =
      setupOut.wide.wordWide := by
    have hSp : setupOut.groupedProbe.afterGroupedProbe = wideCoins ++ setupOut.wide.wordWide ++
        setupOut.wide.afterWideProbe :=
      hSplitWPool.trans ((congrArg (wideCoins ++ ·) hWidePoolSplit).trans (List.append_assoc _ _ _).symm)
    have hLen : FixedCompactProbeBudgetCm.fuel (u * v) = setupOut.wide.wordWide.length := hWordWideLen.symm
    exact (congrArg (fun bs => BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u * v))
      (Fair.drop wideCoins.length (streamOfList bs))) hSp).trans
      (by rw [hLen]; exact readPrefix_streamOfList wideCoins setupOut.wide.wordWide setupOut.wide.afterWideProbe)
  let cWideLit := wideCoins ++ setupOut.wide.wordWide
  have hWideSetupExec : CofinalWideSetupCm.block.Exec
      (CofinalWideSetupCm.initial qSplit
        (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v)))
      outWideLit cWideLit wWideLit := by
    dsimp only [cWideLit]; rw [← hPBWideEq]; exact hWideSetupExec0
  have hAfterSplitWide : setupOut.groupedProbe.afterGroupedProbe = cWideLit ++ setupOut.wide.afterWideProbe :=
    hSplitWPool.trans ((congrArg (wideCoins ++ ·) hWidePoolSplit).trans (List.append_assoc _ _ _).symm)
  have hWideArchLit : wideTapeLit (.inl (.inr none)) =
      FieldArchiveDecodeCm.archive ([yWideLit].map fun y => .pair y .nil) := by
    rw [hWideArchLit0, hYWideCastEq]
  exact ⟨outWideLit, wideTapeLit, cWideLit, wWideLit, hAfterSplitWide, hWideSetupExec,
    hWideSav, hWideX, hWideJ, hWideF, hWidePort, hWideArchLit⟩

/-! ## Master Literal Characterization Theorem (`st1_literal_rows_and_key`) -/

/-- Exact literal characterization of Stage-1 rows, `projectedPayload`, `aKey.key`, `qSplit`,
`pStock.bands`, and `firstJob :: restJobs` on ANY `st1 : Stage1BridgeData ...`, depending ONLY on
`(column, privateRates, margin, k, u, v, pos, setupOut.main.leafMain, setupOut.main.PMain,
  setupOut.main.bookMain, setupOut.wide.leafWide, setupOut.groupedPool.a0Grp,
  setupOut.groupedPool.aTailGrp)`! -/
theorem st1_literal_rows_and_key
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k padding : ℕ)
    (_zp : 0 < (z : ℝ)) (_zSmall : (z : ℝ) ≤ 1 / 4000)
    (_mp : 0 < (margin : ℝ)) (_mr : (margin : ℝ) ≤ room.reserve) (_mSmall : (margin : ℝ) ≤ 1 / 10000)
    (_k15 : 15 ≤ k)
    (hk : k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding)
    (_hgen : gen k = g)
    (colEq : value column.base = room.common)
    (_colSlack : value column.slack = z)
    (_privateSlack : value privateRates.slack = z)
    (_marginBase : (value column.base : ℝ) < value privateRates.base)
    (descEq : column.descending = room.parameters.descending)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (_algColEq : column.algebraic = room.parameters.algebraic)
    (_hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] (_huv : u * v = N)
        (odd : Odd (u * v)) (pos : 0 < u * v)
        (s : ConcreteSetup rh grh column privateRates margin k odd pos)
        (_hSc : SetupScales rh grh column k (u * v))
        (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
          (s.toAdmitted.before + s.toAdmitted.fresh))
        (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
        (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
        (wFirst wGrouped wPrelude wFeed : ℕ)
        (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
          wFirst wGrouped wPrelude wFeed),
        letI : NeZero (u * v) := ⟨pos.ne'⟩
        st1.rowsMain =
          [WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q setupOut.main.leafMain.r
            setupOut.main.leafMain.coefficients setupOut.main.leafMain.field] ∧
        st1.rowsWide =
          [WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
            setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field] ∧
        projectedPayload st1.outsGrp st1.rowsGrp =
          BitYPrivate.listTree
            (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
            (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp) ∧
        st1.aKey.key =
          literalMainKey column privateRates margin k (u * v) pos
            setupOut.main.leafMain setupOut.main.PMain setupOut.main.bookMain ∧
        st1.qSplit = splitQuery column privateRates margin (u * v) pos ∧
        ProbePlanNumbersCm.saved st1.qSplit =
          ProbePlanNumbersCm.saved (splitQuery column privateRates margin (u * v) pos) ∧
        st1.pStock.N = u * v ∧
        st1.pStock.bands = column.descending ∧
        ExactAuxJobListCm.jobs st1.pStock.numeric st1.pStock.bands =
          ExactAuxJobListCm.jobs (stockAuxPlan column margin (u * v) pos).numeric
            (stockAuxPlan column margin (u * v) pos).bands ∧
        st1.firstJob :: st1.restJobs =
          column.descending.map
            (ExactAuxJobCodecCm.job (stockAuxPlan column margin (u * v) pos).numeric) := by
  let X := Stage1Point rh grh column privateRates k
  obtain ⟨headBand, restBands, hDesc⟩ := descending_nonempty room column descEq
  have hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxColEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  filter_upwards [
    st1_main_lit_bundle rh grh column privateRates margin k padding hk
      (stage1_main_budgets_auto rh grh column privateRates margin k),
    st1_grp_lit_bundle rh grh column privateRates margin k hAuxLe
      (splitAuxDecodeHyp_of_splitPlan column privateRates margin)
      (stage1_grp_budgets_auto rh grh column privateRates margin k hAuxLe),
    st1_wide_lit_bundle rh grh room column privateRates margin k colEq
      (stage1_wide_budgets_auto rh grh room column privateRates margin k colEq)] with
    N hMainEv hGrpEv hWideEv
  intro u v hu hv huv odd pos s hSc x hA afterA setupOut wFirst wGrouped wPrelude wFeed st1
  subst huv
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, s.toAdmitted.before, s.toAdmitted.fresh,
    hSc, x, hA, afterA, setupOut⟩
  let qSplit := splitQuery column privateRates margin (u * v) pos
  let pStock := stockAuxPlan column margin (u * v) pos
  let start := source privateRates k pos
  let outPrivA := privateOut column privateRates margin k pos (classEquiv.symm x.1) hA
  let yMainLit := WideLiteralSetupArchiveCm.rowTree setupOut.main.leafMain.Q setupOut.main.leafMain.r
    setupOut.main.leafMain.coefficients setupOut.main.leafMain.field
  let yWideLit := WideLiteralSetupArchiveCm.rowTree setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
    setupOut.wide.leafWide.coefficients setupOut.wide.leafWide.field
  let outsGrpCanon := (setupOut.groupedPool.gs.flatMap (groupOutcomes (u * v) (nGrp (u * v)))).reverse
  let grpRowsLit := outsGrpCanon.map literalOutcomeTree
  -- Unpack the three opaque literal stage witnesses at `pt`
  obtain ⟨outSetupLit, cMainLit, wMainLit, hAfterSplitMain, hMainSetupExec,
      hSetupSav, hSetupX, hSetupJ, hSetupF, hSetupFlag, hSetupArch⟩ := hMainEv pt
  obtain ⟨outAuxLit, grpTapeLit, cGrpLit, wGrpLit, hAfterSplitGrp, hGrpSetupExec,
      hGrpSav, hGrpBnd, hGrpX0, hGrpJ0, hGrpF0, hGrpPort, hTypedGrpLit, hGrpArchLit⟩ := hGrpEv pt
  obtain ⟨outWideLit, wideTapeLit, cWideLit, wWideLit, hAfterSplitWide, hWideSetupExec,
      hWideSav, hWideX, hWideJ, hWideF, hWidePort, hWideArchLit⟩ := hWideEv pt
  dsimp only [pt] at hAfterSplitMain hMainSetupExec hSetupSav hSetupX hSetupJ hSetupF hSetupArch
  dsimp only [pt] at hAfterSplitGrp hGrpSetupExec hGrpSav hGrpBnd hGrpX0 hGrpJ0 hGrpF0 hTypedGrpLit hGrpArchLit
  dsimp only [pt] at hAfterSplitWide hWideSetupExec hWideSav hWideX hWideJ hWideF hWideArchLit
  -- Step 1: `firstRest` determinism (`st1.outFirstOf hA = outFirstLit`)
  let outFirstLit := overlay setupLink (PrivateThenSetupCm.bank outPrivA (fun _ => [])) outSetupLit
  have hFirstLitExec : firstRest.Exec (overlay privateLink (firstStart start) outPrivA)
      outFirstLit cMainLit (wMainLit + 2) := by
    have hEqBank := afterPriv_eq_bank start outPrivA
    have hReady : PrivateThenSetupCm.ready (peek (overlay privateLink (firstStart start) outPrivA)) = true := by
      rw [hEqBank]
      exact Wave3GConcretePrivateSourceCm.privateOut_bank_ready column privateRates margin k pos (classEquiv.symm x.1) hA
    have hGet : setupLink.get (overlay privateLink (firstStart start) outPrivA) =
        ScheduledCompactSetupCm.begin qSplit padding :=
      setupLink_get_afterPriv column privateRates margin padding k hk pos (classEquiv.symm x.1) hA
    have hRun := Wave3GStage1OpeningBridgeCm.private_choose_yes hReady (by rw [hGet]; exact hMainSetupExec)
    simpa only [hEqBank] using hRun
  have hAfterSplitSt1 : afterA = st1.cFirst ++ (st1.cGrouped ++ st1.cPrelude ++ setupOut.wide.afterWideProbe) := by
    have h0 := st1.hAfterSplit
    simp only [List.append_assoc] at h0 ⊢
    exact h0
  obtain ⟨hOutFirstEq, hCFirstEq⟩ := draw_exec_unique (st1.hExecH hA).1 hFirstLitExec
    (covers_prefix_of_split hAfterSplitSt1)
    (covers_prefix_of_split hAfterSplitMain)
  have hAfterMainEq : setupOut.main.afterMainProbe =
      st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe) := by
    have hAssocTail :
        (st1.cGrouped ++ st1.cPrelude) ++ setupOut.wide.afterWideProbe =
        st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe) :=
      List.append_assoc _ _ _
    have hBoth : cMainLit ++ setupOut.main.afterMainProbe =
        cMainLit ++ (st1.cGrouped ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe)) :=
      hAfterSplitMain.symm.trans
        (hAfterSplitSt1.trans (congrArg₂ (· ++ ·) hCFirstEq hAssocTail))
    exact List.append_cancel_left hBoth
  -- Step 2: `groupedRest` determinism (`st1.outGroupedOf hA = outGroupedLit`)
  have hSavedFirst : outFirstLit FreshAuxAfterMainCm.saved = tape (ProbePlanNumbersCm.saved qSplit) :=
    (overlay_at setupLink _ _ (i := .inr (.inl ())) rfl).trans hSetupSav
  have hFirstX : outFirstLit (FreshAuxAfterMainCm.original .x) = Compact.bin (u * v) :=
    (overlay_at setupLink _ _ (i := .inl (.inl (.inl .x))) rfl).trans hSetupX
  have hFirstJ : outFirstLit (FreshAuxAfterMainCm.original .j) =
      Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)) :=
    (overlay_at setupLink _ _ (i := .inl (.inl (.inl .j))) rfl).trans hSetupJ
  have hFirstF : outFirstLit (FreshAuxAfterMainCm.original .f) =
      Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)) :=
    (overlay_at setupLink _ _ (i := .inl (.inl (.inl .f))) rfl).trans hSetupF
  have hFirstFlag : outFirstLit (FreshAuxAfterMainCm.original .flag) = [] :=
    (overlay_at setupLink _ _ (i := .inl (.inl (.inl .flag))) rfl).trans hSetupFlag
  have hGrpAdm : GroupedAuxAfterMainCm.admitted (peek (GroupedAuxAfterMainCm.bank outFirstLit)) = true := by
    unfold GroupedAuxAfterMainCm.admitted FreshAuxAfterMainCm.admitted
    have h1 : peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl FreshAuxAfterMainCm.saved)) =
        (tape (ProbePlanNumbersCm.saved qSplit)).head? := by
      simp [peek, GroupedAuxAfterMainCm.bank, FreshAuxAfterMainCm.bank, hSavedFirst]
    have h2 : peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl (FreshAuxAfterMainCm.original .f))) =
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head? := by
      simp [peek, GroupedAuxAfterMainCm.bank, FreshAuxAfterMainCm.bank, hFirstF]
    have h3 : peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl (FreshAuxAfterMainCm.original .flag))) = none := by
      simp [peek, GroupedAuxAfterMainCm.bank, FreshAuxAfterMainCm.bank, hFirstFlag]
    change (peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl FreshAuxAfterMainCm.saved))).isSome &&
      (peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl (FreshAuxAfterMainCm.original .f)))).isSome &&
      !(peek (GroupedAuxAfterMainCm.bank outFirstLit) (.inl (.inl (FreshAuxAfterMainCm.original .flag))) ==
        some (.bit true)) = true
    rw [h1, h2, h3]
    have hNe1 : (tape (ProbePlanNumbersCm.saved qSplit)).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by intro hn; exact tape_nonempty_lit _ (List.head?_eq_none_iff.mp hn))
    have hNe2 : (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by
        intro hn; exact compact_bin_nonempty_lit (ScheduledNativeClockCm.cutoff_pos k (u * v))
          (List.head?_eq_none_iff.mp hn))
    simp [hNe1, hNe2]
  let outGroupedLit := overlay aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
  have hGrpLitExec : groupedRest.Exec (overlay front (groupedStart start) outFirstLit)
      outGroupedLit cGrpLit (wGrpLit + 2) := by
    rw [afterFirst_eq_bank]
    have hGet := splitGrouped_same_start (ProbePlanNumbersCm.saved qSplit) pStock
      (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v))
      outFirstLit hSavedFirst hFirstX hFirstJ hFirstF
    exact Wave3GStage1OpeningBridgeCm.grouped_choose_yes hGrpAdm (by rw [hGet]; exact hGrpSetupExec)
  have hSt1GrpExec := (st1.hExecH hA).2.1
  rw [hOutFirstEq] at hSt1GrpExec
  obtain ⟨hOutGroupedEq, hCGroupedEq⟩ := draw_exec_unique hSt1GrpExec hGrpLitExec
    (covers_prefix_of_split hAfterMainEq)
    (covers_prefix_of_split hAfterSplitGrp)
  have hAfterGrpEq : setupOut.groupedProbe.afterGroupedProbe =
      st1.cPrelude ++ setupOut.wide.afterWideProbe := by
    have hBoth : cGrpLit ++ setupOut.groupedProbe.afterGroupedProbe =
        cGrpLit ++ (st1.cPrelude ++ setupOut.wide.afterWideProbe) :=
      hAfterSplitGrp.symm.trans (hAfterMainEq.trans (by rw [hCGroupedEq]))
    exact List.append_cancel_left hBoth
  -- Step 3: `preludeRest` determinism (`st1.outPreludeOf hA = outPreludeLit`)
  have hSavedGrp : outGroupedLit (.inl (.inl FreshAuxAfterMainCm.saved)) = tape (ProbePlanNumbersCm.saved qSplit) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
      (i := .inl FreshAuxAfterMainCm.auxSaved) rfl).trans hGrpSav
  have hGrpX : outGroupedLit (.inl (.inl (FreshAuxAfterMainCm.original .x))) = Compact.bin (u * v) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
      (i := .inl (FreshAuxAfterMainCm.auxPublic .x)) rfl).trans hGrpX0
  have hGrpJ : outGroupedLit (.inl (.inl (FreshAuxAfterMainCm.original .j))) =
      Compact.bin (ScheduledNativeClockCm.packedIndex k (u * v)) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
      (i := .inl (FreshAuxAfterMainCm.auxPublic .j)) rfl).trans hGrpJ0
  have hGrpF' : outGroupedLit (.inl (.inl (FreshAuxAfterMainCm.original .f))) =
      Compact.bin (ScheduledNativeClockCm.cutoff k (u * v)) :=
    (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
      (i := .inl (FreshAuxAfterMainCm.auxPublic .f)) rfl).trans hGrpF0
  have hGrpFlag : outGroupedLit (.inl (.inl (FreshAuxAfterMainCm.original .flag))) = [] := by
    have hRes : restore (.inl (FreshAuxAfterMainCm.original .flag)) = none := rfl
    change overlay aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
      (GroupedAuxAfterMainCm.mainPort (FreshAuxAfterMainCm.original .flag)) = []
    rw [CofinalMainSourcePortsCm.grouped_preserved outFirstLit outAuxLit _ hRes, hFirstFlag]
  have hPrelAdm : CofinalGroupedAndWideCm.admitted (peek (CofinalGroupedAndWideCm.bank outGroupedLit)) = true := by
    unfold CofinalGroupedAndWideCm.admitted GroupedAuxAfterMainCm.admitted FreshAuxAfterMainCm.admitted
    have h1 : peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl FreshAuxAfterMainCm.saved))) =
        (tape (ProbePlanNumbersCm.saved qSplit)).head? := by
      simp [peek, CofinalGroupedAndWideCm.bank, hSavedGrp]
    have h2 : peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f)))) =
        (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head? := by
      simp [peek, CofinalGroupedAndWideCm.bank, hGrpF']
    have h3 : peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) = none := by
      simp [peek, CofinalGroupedAndWideCm.bank, hGrpFlag]
    change (peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl FreshAuxAfterMainCm.saved)))).isSome &&
      (peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .f))))).isSome &&
      !(peek (CofinalGroupedAndWideCm.bank outGroupedLit) (.inl (.inl (.inl (FreshAuxAfterMainCm.original .flag)))) ==
        some (.bit true)) = true
    rw [h1, h2, h3]
    have hNe1 : (tape (ProbePlanNumbersCm.saved qSplit)).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by intro hn; exact tape_nonempty_lit _ (List.head?_eq_none_iff.mp hn))
    have hNe2 : (Compact.bin (ScheduledNativeClockCm.cutoff k (u * v))).head?.isSome = true :=
      Option.isSome_iff_ne_none.mpr (by
        intro hn; exact compact_bin_nonempty_lit (ScheduledNativeClockCm.cutoff_pos k (u * v))
          (List.head?_eq_none_iff.mp hn))
    simp [hNe1, hNe2]
  let outPreludeLit := overlay wide (CofinalGroupedAndWideCm.bank outGroupedLit) outWideLit
  have hPrelLitExec : preludeRest.Exec (overlay oldLink (preludeStart start) outGroupedLit)
      outPreludeLit cWideLit (wWideLit + 2) := by
    rw [afterGrouped_eq_bank]
    have hGet : wide.get (CofinalGroupedAndWideCm.bank outGroupedLit) =
        CofinalWideSetupCm.initial qSplit
          (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v)) := by
      funext i
      exact (CofinalGroupedAndWideCm.same_start qSplit
        (ScheduledNativeClockCm.packedIndex k (u * v)) (ScheduledNativeClockCm.cutoff k (u * v))
        outGroupedLit hSavedGrp hGrpX hGrpJ hGrpF' i).symm
    exact Wave3GStage1OpeningBridgeCm.prelude_choose_yes hPrelAdm (by rw [hGet]; exact hWideSetupExec)
  have hSt1PrelExec := (st1.hExecH hA).2.2.1
  rw [hOutGroupedEq] at hSt1PrelExec
  obtain ⟨hOutPreludeEq, _⟩ := draw_exec_unique hSt1PrelExec hPrelLitExec
    (covers_prefix_of_split hAfterGrpEq)
    (covers_prefix_of_split hAfterSplitWide)
  -- Step 4: Extract `rowsMain`, `rowsWide`, `rowsGrp` / `projectedPayload`, `qSplit`, `pStock`, `aKey.key`!
  have hMainArchBoth :
      FieldArchiveDecodeCm.archive (st1.rowsMain.map fun y => .pair y .nil) =
      FieldArchiveDecodeCm.archive ([yMainLit].map fun y => .pair y .nil) := by
    have hL := ((st1.hPhasePortH hA (.inr none)).trans st1.hMainArch).symm
    have hR : outPreludeLit (CofinalMainSignedMountCm.phasePort (.inr none)) =
        FieldArchiveDecodeCm.archive ([yMainLit].map fun y => .pair y .nil) := by
      dsimp only [outPreludeLit, outGroupedLit]
      rw [(CofinalMainSourcePortsCm.both outFirstLit outAuxLit outWideLit).2 (.inr none)]
      change overlay setupLink _ _ (PrivateThenSetupCm.setupPort (.inl (.inl (.inr (.inr none))))) = _
      rw [overlay_at setupLink _ _ (i := .inl (.inl (.inr (.inr none)))) rfl, hSetupArch]
      simp [LiveSharedPoolCm.archiveRows, LiveSharedPoolCm.entry, FieldArchiveDecodeCm.archive]
      rfl
    exact hL.trans ((congrFun hOutPreludeEq (CofinalMainSignedMountCm.phasePort (.inr none))).trans hR)
  have hRowsMainEq : st1.rowsMain = [yMainLit] := archive_pair_nil_inj hMainArchBoth
  have hWideArchBoth :
      FieldArchiveDecodeCm.archive (st1.rowsWide.map fun y => .pair y .nil) =
      FieldArchiveDecodeCm.archive ([yWideLit].map fun y => .pair y .nil) := by
    have hL := ((st1.hWideTapePortH hA (.inl (.inr none))).trans st1.hWideArchiveTape).symm
    have hR : outPreludeLit (CofinalGroupedAndWideCm.widePort
        (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort (.inl (.inr none))))) =
        FieldArchiveDecodeCm.archive ([yWideLit].map fun y => .pair y .nil) := by
      dsimp only [outPreludeLit]
      have h0 := (overlay_at wide (CofinalGroupedAndWideCm.bank outGroupedLit) outWideLit
        (i := CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort (.inl (.inr none)))) rfl).trans
        (hWidePort (.inl (.inr none)))
      rw [h0, hWideArchLit]
    exact hL.trans ((congrFun hOutPreludeEq _).trans hR)
  have hRowsWideEq : st1.rowsWide = [yWideLit] := archive_pair_nil_inj hWideArchBoth
  have hGrpArchBoth :
      FieldArchiveDecodeCm.archive (st1.rowsGrp.map fun y => .pair y .nil) =
      FieldArchiveDecodeCm.archive (grpRowsLit.map fun y => .pair y .nil) := by
    have hL := ((st1.hGrpTapePortH hA (GroupedAuxProbeMountCm.basePort (.inr none))).trans
      st1.hGrpArchiveTape).symm
    have hR : outPreludeLit (.inl (GroupedAuxAfterMainCm.entryPort
        (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort
          (GroupedAuxProbeMountCm.basePort (.inr none)))))) =
        FieldArchiveDecodeCm.archive (grpRowsLit.map fun y => .pair y .nil) := by
      dsimp only [outPreludeLit]
      rw [overlay_off wide _ _ (wide_fromSlot_grpAux_none_lit _)]
      exact ((overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
        (i := CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort
          (GroupedAuxProbeMountCm.basePort (.inr none)))) rfl).trans (hGrpPort _)).trans hGrpArchLit
    exact hL.trans ((congrFun hOutPreludeEq _).trans hR)
  have hRowsGrpEq : st1.rowsGrp = grpRowsLit := archive_pair_nil_inj hGrpArchBoth
  have hProjGrpEq :
      projectedPayload st1.outsGrp st1.rowsGrp =
        BitYPrivate.listTree
          (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
          (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp) := by
    have hTypedSt1 := st1.hTypedGrp
    have hGF := setupOut.groupedPool.hGroupedFields
    unfold Wave3GConcreteOpeningWiringCm.groupedAcceptedFields at hGF
    rw [hRowsGrpEq] at hTypedSt1 ⊢
    rw [projectedPayload_eq_of_typed_same_rows hTypedSt1 hTypedGrpLit,
      projectedPayload_map_literalOutcomeTree, hGF]
  have hSavedBoth : ProbePlanNumbersCm.saved st1.qSplit = ProbePlanNumbersCm.saved qSplit := by
    have hL := (st1.hExecH hA).2.2.2.2.2.1.symm
    have hR : outPreludeLit CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved qSplit) :=
      (overlay_at wide (CofinalGroupedAndWideCm.bank outGroupedLit) outWideLit
        (i := FreshAuxAfterMainCm.auxSaved) rfl).trans hWideSav
    exact treeIO_tape_inj (hL.trans ((congrFun hOutPreludeEq _).trans hR))
  have hQSplitEq : st1.qSplit = qSplit := saved_query_inj hSavedBoth
  have hPStockLeftEq : (CofinalAuxInputCm.output st1.pStock).left =
      (CofinalAuxInputCm.output pStock).left := by
    have hL := (st1.hExecH hA).2.2.2.2.2.2.1.symm
    have hR : outPreludeLit (.inl (GroupedAuxAfterMainCm.entryPort (.inl (.inl (.inl (.inl .bands)))))) =
        tape (CofinalAuxInputCm.output pStock).left := by
      change outPreludeLit (.inl (.inl (.inr (.inl (.inl (.inl .bands)))))) = _
      dsimp only [outPreludeLit]
      rw [overlay_off wide _ _ wide_fromSlot_bands_none_lit]
      exact (overlay_at aux (GroupedAuxAfterMainCm.bank outFirstLit) outAuxLit
        (i := .inl (.inl (.inl (.inl .bands)))) rfl).trans hGrpBnd
    exact treeIO_tape_inj (hL.trans ((congrFun hOutPreludeEq _).trans hR))
  obtain ⟨hPStockN, hPStockBands, hJobsEq⟩ := jobs_eq_of_aux_output_left_eq hPStockLeftEq
  have hFirstRestEq :
      st1.firstJob :: st1.restJobs =
        column.descending.map (ExactAuxJobCodecCm.job pStock.numeric) :=
    st1.hJobs.symm.trans hJobsEq
  have hKeyEq :
      st1.aKey.key =
        literalMainKey column privateRates margin k (u * v) pos
          setupOut.main.leafMain setupOut.main.PMain setupOut.main.bookMain :=
    st1_aKey_eq_literalMainKey rh grh column privateRates margin k odd pos s x hA afterA
      setupOut st1 headBand restBands hDesc hQSplitEq hPStockLeftEq
  exact ⟨hRowsMainEq, hRowsWideEq, hProjGrpEq, hKeyEq, hQSplitEq, hSavedBoth,
    hPStockN, hPStockBands, hJobsEq, hFirstRestEq⟩

end Wave3GConcreteGoldenStage1LiteralCm

#print axioms Wave3GConcreteGoldenStage1LiteralCm.literalMainBase
#print axioms Wave3GConcreteGoldenStage1LiteralCm.literalMainData
#print axioms Wave3GConcreteGoldenStage1LiteralCm.literalMainKey
#print axioms Wave3GConcreteGoldenStage1LiteralCm.st1_aKey_eq_literalMainKey
#print axioms Wave3GConcreteGoldenStage1LiteralCm.st1_literal_rows_and_key
