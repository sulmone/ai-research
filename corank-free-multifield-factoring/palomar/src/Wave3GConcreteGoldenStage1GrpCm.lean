/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1GrpPoolCm
public import PrivateThenSetupCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all BitSeedSelection
import all AddressPoolCm
public import FreshAuxAfterMainCm
import all Wave3GConcreteGoldenStage1PoolsCm

@[expose] public section

/-! Golden Witness Part 1 — GroupedAux Full Setup (`Rate (15 / 8)`). -/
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
  CofinalGroupedAuxCm.block CofinalAuxInputCm.output

/-! ##### Bundle 2b: GroupedAux Full Setup (`Rate (15 / 8)`) -/

theorem stage1_grouped_bundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100)
    (hAuxDec : SplitAuxDecodeHyp column privateRates margin)
    (hGrpBudgets :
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
            (fun o => pt.huv ▸ o)))) :
    let X := Stage1Point rh grh column privateRates k
    ∃ (wGrpSetup : Cost X)
      (cGrpFn : ∀ N, X N → List Bool)
      (outAuxFn : ∀ N, X N → Store GroupedAuxAfterMainCm.Aux Cell)
      (grpTapeFn : ∀ N, X N → Store GroupedAuxProbeMountCm.Tape Cell)
      (grpRowsFn : ∀ N, X N → List T),
      Rate (15 / 8) wGrpSetup ∧
      ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        let q := qFam rh grh column privateRates margin k N pt
        let p := pFam rh grh column privateRates margin k N pt
        let j := ScheduledNativeClockCm.packedIndex k N
        let f := ScheduledNativeClockCm.cutoff k N
        pt.opened.main.afterMainProbe = cGrpFn N pt ++ pt.opened.groupedProbe.afterGroupedProbe ∧
        CofinalGroupedAuxCm.block.Exec (splitGroupedStart (ProbePlanNumbersCm.saved q) p j f)
          (outAuxFn N pt) (cGrpFn N pt) (wGrpSetup N pt) ∧
        outAuxFn N pt (.inl FreshAuxAfterMainCm.auxSaved) = tape (ProbePlanNumbersCm.saved q) ∧
        outAuxFn N pt (.inl (.inl (.inl (.inl .bands)))) = tape (CofinalAuxInputCm.output p).left ∧
        outAuxFn N pt (.inl (FreshAuxAfterMainCm.auxPublic .x)) = Compact.bin N ∧
        outAuxFn N pt (.inl (FreshAuxAfterMainCm.auxPublic .j)) = Compact.bin j ∧
        outAuxFn N pt (.inl (FreshAuxAfterMainCm.auxPublic .f)) = Compact.bin f ∧
        (∀ i, outAuxFn N pt (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) = grpTapeFn N pt i) ∧
        List.Forall₂ (OutcomeR (pt.u * pt.v) (Strong (nGrp (pt.u * pt.v))))
          (pt.opened.groupedPool.gs.flatMap
            (Wave3GConcreteOpeningWiringCm.groupOutcomes (pt.u * pt.v) (nGrp (pt.u * pt.v)))).reverse
          (grpRowsFn N pt) ∧
        grpTapeFn N pt (GroupedAuxProbeMountCm.basePort (.inr none)) =
          FieldArchiveDecodeCm.archive ((grpRowsFn N pt).map fun y => .pair y .nil) ∧
        (∀ i, grpTapeFn N pt (GroupedAuxProbeMountCm.basePort (.inl (.inl i))) =
          ScanReader.state pt.opened.groupedProbe.wordGrp
            (Wave3GCompactProbeMount.encoded pt.opened.groupedProbe.PGrp
              (some pt.opened.groupedProbe.bookGrp)) false i) ∧
        grpTapeFn N pt (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
          tape (CompactSourceArchivePlanCm.savedHeader (pt.u * pt.v) (nGrp (pt.u * pt.v)) 0 0
            (WideActualFreshSetupGeometryCm.closure (pt.u * pt.v)
              (nGrp (pt.u * pt.v)) (MGrp (pt.u * pt.v)))) := by
  intro X
  obtain ⟨grpRows, grpCoins, grpFieldWork, hGrpFieldsRate, hGrpCellsRate, hGrpFieldWorkRate, hPoolAll⟩ :=
    stage1_grouped_pool_bundle rh grh column privateRates margin k hAuxLe
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  let qF := qFam rh grh column privateRates margin k
  let pF := pFam rh grh column privateRates margin k
  have hpN := pFam_N rh grh column privateRates margin k
  have hGrpFields := hGrpFields_eq rh grh column privateRates margin k
  let jFam : Cost X := fun N _ => ScheduledNativeClockCm.packedIndex k N
  let fFam : Cost X := fun N _ => ScheduledNativeClockCm.cutoff k N
  let wGrpStream : ∀ N, X N → Stream := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    streamOfList pt.opened.main.afterMainProbe
  let builtGrp : ∀ N, X N → T := fun N pt =>
    WideLiteralFreshSeedCm.actual N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt))
  let mGrpFam : Cost X := fun N pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.groupedPool.aTailGrp.length
  let PGrpFam : ∀ N (pt : X N), FieldSlot (mGrpFam N pt) → Proposal N (nGrp N) := fun N pt i =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
    pt.huv ▸ pt.opened.groupedProbe.PGrp i
  let outsGrpFam : ∀ N (pt : X N), List (Outcome N (Accepted (nGrp N))) := fun N pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
    ((pt.opened.groupedPool.gs.flatMap
      (Wave3GConcreteOpeningWiringCm.groupOutcomes (pt.u * pt.v) (nGrp (pt.u * pt.v)))).reverse.map
      (fun o => pt.huv ▸ o))
  have hSavedW : Rate 0 (fun N pt => width (ProbePlanNumbersCm.saved (qF N pt))) := by
    have hLit : ∀ N (pt : X N), ProbePlanNumbersCm.saved (qF N pt) =
        EnumeratedScheduleCm.packet N (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) :=
      fun N pt => splitQuery_saved column privateRates margin N (pt.huv ▸ pt.pos)
    apply (((Rate.c 4).left Rate.bits).add
      (Rate.c (width (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) + 20))).mono
    exact Eventually.of_forall fun N pt => by
      rw [hLit N pt]; unfold EnumeratedScheduleCm.packet; rw [TreeIO.pair_width]
      have := Genus.width_num N; omega
  have hStockW : Rate 0 (fun N pt => width (CofinalAuxInputCm.input (pF N pt))) := by
    have hLit : ∀ N (pt : X N), CofinalAuxInputCm.input (pF N pt) =
        EnumeratedScheduleCm.packet N (WideEnumeratedCofinalPlanCm.plan column margin) :=
      fun N pt => stockAuxPlan_input column margin N (pt.huv ▸ pt.pos)
    apply (((Rate.c 4).left Rate.bits).add
      (Rate.c (width (WideEnumeratedCofinalPlanCm.plan column margin) + 20))).mono
    exact Eventually.of_forall fun N pt => by
      rw [hLit N pt]; unfold EnumeratedScheduleCm.packet; rw [TreeIO.pair_width]
      have := Genus.width_num N; omega
  have hmGrpRate : Rate (13 / 100) mGrpFam := by
    have hGroups : Rate (X := X) 0 (fun N _ => GroupedAuxNumeralsCm.groups N) := (Rate.c 8).left Rate.bits
    apply (hGroups.left hGrpFieldsRate).mono
    exact Eventually.of_forall fun N pt => by
      rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
      letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
      have hb := opened.groupedPool.hmGrpBound
      rw [← hGrpFields (u * v) ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩] at hb
      exact hb
  obtain ⟨decExp, hDecSpec⟩ := hAuxDec
  have hGrpNFun : (fun N (pt : X N) => CofinalGroupedAuxCm.n (pF N pt)) = (fun N _ => nGrp N) := by
    funext N pt
    exact congrArg (fun m => Wave3GExactAuxDegree.degree m - 2) (hpN N pt)
  have hGrpTransport :
      ∀ (nFn : Cost X), (fun N pt => CofinalGroupedAuxCm.n (pF N pt)) = nFn →
      ∀ (outs : ∀ N (pt : X N), List (Outcome N (Accepted (nFn N pt))))
        (mFn : Cost X)
        (P : ∀ N (pt : X N), FieldSlot (mFn N pt) → Proposal N (nFn N pt))
        (hB : Stage1ProbeBudgets (X := X) (fun N pt => CofinalGroupedAuxCm.cutoff (pF N pt))
          nFn mFn P ok outs),
        Rate (13 / 100) mFn →
        (∀ᶠ N : ℕ in atTop, ∀ pt : X N,
          GroupedAuxPoolCm.Trace
            (tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (pF N pt))) []))
            (tape (AddressPoolCm.seed N (nFn N pt)
              (WideActualFreshSetupGeometryCm.closure N (nFn N pt) (CofinalGroupedAuxCm.height (pF N pt)))))
            (CofinalGroupedAuxCm.fields (pF N pt)) (GroupedAuxNumeralsCm.groups N)
            [] (FieldArchiveDecodeCm.archive ((grpRows N pt).map fun y => .pair y .nil))
            (wGrpStream N pt) (grpCoins N pt) (grpFieldWork N pt)) →
        (∀ᶠ N : ℕ in atTop, ∀ pt : X N,
          List.Forall₂ (OutcomeR N (Strong (nFn N pt))) (outs N pt) (grpRows N pt)) →
        (∀ᶠ N : ℕ in atTop, ∀ pt : X N,
          (grpRows N pt).length ≤ GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields (pF N pt)) →
        (∀ᶠ N : ℕ in atTop, ∀ pt : X N, (AcceptedFieldArchiveCm.accepted (outs N pt)).length = mFn N pt + 1) →
        (∀ᶠ N : ℕ in atTop, ∀ pt : X N, ∀ i t, ((P N pt i).form t).natAbs ≤ N) →
        ∃ fee : Cost X, Rate (15 / 8) fee ∧
          ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
            let h := CofinalGroupedAuxCm.height (pF N pt)
            let built := WideLiteralFreshSeedCm.actual N (nFn N pt) h
            let retained := FieldArchiveDecodeCm.archive ((grpRows N pt).map fun y => .pair y .nil)
            let word := BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N)
              (Fair.drop (grpCoins N pt).length (wGrpStream N pt))
            ∃ out : Store CofinalGroupedAuxCm.Carrier Cell,
              ∃ s : Store GroupedAuxProbeMountCm.Tape Cell,
              ∃ book tail,
              CofinalGroupedAuxCm.block.Exec (splitGroupedStart (ProbePlanNumbersCm.saved (qF N pt)) (pF N pt) (jFam N pt) (fFam N pt))
                out (grpCoins N pt ++ word) (fee N pt) ∧
              Draw.Covers (wGrpStream N pt) 0 (grpCoins N pt ++ word) ∧
              BitYBaseCalls.Coefficients N (nFn N pt) built ∧
              out (.inl (.inl (.inl (.inl .saved)))) = tape (ProbePlanNumbersCm.saved (qF N pt)) ∧
              out (.inl (.inl (.inl (.inl .bands)))) = tape (CofinalAuxInputCm.output (pF N pt)).left ∧
              out (.inl (FreshAuxAfterMainCm.auxPublic .x)) = Compact.bin N ∧
              out (.inl (FreshAuxAfterMainCm.auxPublic .j)) = Compact.bin (jFam N pt) ∧
              out (.inl (FreshAuxAfterMainCm.auxPublic .f)) = Compact.bin (fFam N pt) ∧
              (∀ i, out (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) = s i) ∧
              s (GroupedAuxProbeMountCm.basePort (.inr none)) = retained ∧
              (FreshProbeTapeCm.reader (P N pt) ok).read word = some (book, tail) ∧
              (∀ i, s (GroupedAuxProbeMountCm.basePort (.inl (.inl i))) =
                ScanReader.state word (Wave3GCompactProbeMount.encoded (P N pt) book) false i) ∧
              s (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
                tape (ScanReader.buffer (SharedSlotTapeCm.header N (nFn N pt) 0 0
                  (WideActualFreshSetupGeometryCm.closure N (nFn N pt) h)) []) := by
    rintro _ rfl outs mFn P hB hmR hTr hVal hLen hNE hCo
    exact split_grouped_setup_rate_bounded
      (fun N pt => ProbePlanNumbersCm.saved (qF N pt)) pF hpN
      hSavedW hStockW hGrpFieldsRate decExp
      (Eventually.of_forall fun N (pt : X N) => hDecSpec N (pt.huv ▸ pt.pos))
      jFam fFam wGrpStream mFn hmR outs grpRows P ok hB grpCoins grpFieldWork
      hGrpFieldWorkRate hGrpCellsRate hTr hVal hLen hNE hCo
  obtain ⟨wGrpSetup, hWGrpSetupRate, hGrpExecEv⟩ :=
    hGrpTransport (fun N _ => nGrp N) hGrpNFun
      outsGrpFam mGrpFam PGrpFam hGrpBudgets hmGrpRate
      (Eventually.of_forall fun N pt => (hPoolAll N pt).1)
      (Eventually.of_forall fun N pt => (hPoolAll N pt).2.1)
      (Eventually.of_forall fun N pt => (hPoolAll N pt).2.2.1)
      (Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        simpa only [outsGrpFam, mGrpFam, List.map_id', groupedAcceptedFields, List.length_cons] using
          congrArg List.length opened.groupedPool.hGroupedFields)
      (Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        intro i t
        exact opened.groupedProbe.hPGrpCoeff i t)
  let grpEvProp (N : ℕ) (pt : X N) : Prop :=
    ∃ (outAux : Store GroupedAuxAfterMainCm.Aux Cell) (s : Store GroupedAuxProbeMountCm.Tape Cell)
      (book : Option (LateUniformProbeFamily.Tuple (PGrpFam N pt)))
      (tail : List Bool),
      CofinalGroupedAuxCm.block.Exec (splitGroupedStart (ProbePlanNumbersCm.saved (qF N pt)) (pF N pt) (jFam N pt) (fFam N pt))
        outAux (grpCoins N pt ++ BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N) (Fair.drop (grpCoins N pt).length (wGrpStream N pt)))
        (wGrpSetup N pt) ∧
      Draw.Covers (wGrpStream N pt) 0 (grpCoins N pt ++ BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N) (Fair.drop (grpCoins N pt).length (wGrpStream N pt))) ∧
      BitYBaseCalls.Coefficients N (nGrp N) (builtGrp N pt) ∧
      outAux (.inl FreshAuxAfterMainCm.auxSaved) = tape (ProbePlanNumbersCm.saved (qF N pt)) ∧
      outAux (.inl (.inl (.inl (.inl .bands)))) = tape (CofinalAuxInputCm.output (pF N pt)).left ∧
      outAux (.inl (FreshAuxAfterMainCm.auxPublic .x)) = Compact.bin N ∧
      outAux (.inl (FreshAuxAfterMainCm.auxPublic .j)) = Compact.bin (jFam N pt) ∧
      outAux (.inl (FreshAuxAfterMainCm.auxPublic .f)) = Compact.bin (fFam N pt) ∧
      (∀ i, outAux (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) = s i) ∧
      s (GroupedAuxProbeMountCm.basePort (.inr none)) = FieldArchiveDecodeCm.archive ((grpRows N pt).map fun y => .pair y .nil) ∧
      (FreshProbeTapeCm.reader (PGrpFam N pt) ok).read
        (BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N) (Fair.drop (grpCoins N pt).length (wGrpStream N pt))) =
        some (book, tail) ∧
      (∀ i, s (GroupedAuxProbeMountCm.basePort (.inl (.inl i))) =
        ScanReader.state (BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N) (Fair.drop (grpCoins N pt).length (wGrpStream N pt)))
          (Wave3GCompactProbeMount.encoded (PGrpFam N pt) book) false i) ∧
      s (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
        tape (ScanReader.buffer (SharedSlotTapeCm.header N (nGrp N) 0 0
          (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt)))) [])
  let outAuxFn : ∀ N, X N → Store GroupedAuxAfterMainCm.Aux Cell := fun N pt =>
    if h : grpEvProp N pt then h.choose else fun _ => []
  let grpTapeFn : ∀ N, X N → Store GroupedAuxProbeMountCm.Tape Cell := fun N pt =>
    if h : grpEvProp N pt then h.choose_spec.choose else fun _ => []
  let cGrpFn : ∀ N, X N → List Bool := fun N pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    grpCoins N pt ++ pt.opened.groupedProbe.wordGrp
  refine ⟨wGrpSetup, cGrpFn, outAuxFn, grpTapeFn, grpRows, hWGrpSetupRate, ?_⟩
  filter_upwards [hGrpExecEv] with N hGE pt
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  have hGP : grpEvProp (u * v) pt' := hGE pt'
  have hAuxEq : outAuxFn (u * v) pt' = hGP.choose := dite_eq_left_of_eq_true (eq_true hGP)
  have hTapeEq : grpTapeFn (u * v) pt' = hGP.choose_spec.choose := dite_eq_left_of_eq_true (eq_true hGP)
  have ⟨hGrpExG, _, _, hGrpSavG, hGrpBndG, hGrpXG, hGrpJG, hGrpFG,
      hGrpPortG, hGrpArchG, hGrpReadG, hGrpScanG, hGrpHdrG⟩ :=
    hGP.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hWordGrpLen, hGrpPoolSplit⟩ := exactBits_split (probeFuel (u * v))
    opened.groupedPool.afterGroupedPool opened.groupedProbe.wordGrp
    opened.groupedProbe.afterGroupedProbe opened.groupedProbe.hGroupedExact
  have hPBGrpEq : BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u * v))
      (Fair.drop (grpCoins (u * v) pt').length (wGrpStream (u * v) pt')) = opened.groupedProbe.wordGrp := by
    have hSp : opened.main.afterMainProbe = grpCoins (u * v) pt' ++ opened.groupedProbe.wordGrp ++
        opened.groupedProbe.afterGroupedProbe :=
      (hPoolAll (u * v) pt').2.2.2.trans
        ((congrArg (grpCoins (u * v) pt' ++ ·) hGrpPoolSplit).trans (List.append_assoc _ _ _).symm)
    have hLen : FixedCompactProbeBudgetCm.fuel (u * v) = opened.groupedProbe.wordGrp.length := by
      rw [hWordGrpLen]
    change BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u * v))
      (Fair.drop (grpCoins (u * v) pt').length (streamOfList opened.main.afterMainProbe)) =
      opened.groupedProbe.wordGrp
    exact (congrArg (fun bs => BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u * v))
      (Fair.drop (grpCoins (u * v) pt').length (streamOfList bs))) hSp).trans
      (by rw [hLen]; exact readPrefix_streamOfList (grpCoins (u * v) pt') opened.groupedProbe.wordGrp opened.groupedProbe.afterGroupedProbe)
  have hSplitG : opened.main.afterMainProbe = cGrpFn (u * v) pt' ++ opened.groupedProbe.afterGroupedProbe :=
    (hPoolAll (u * v) pt').2.2.2.trans
      ((congrArg (grpCoins (u * v) pt' ++ ·) hGrpPoolSplit).trans (List.append_assoc _ _ _).symm)
  have hRowsRel : List.Forall₂ (OutcomeR (u * v) (Strong (nGrp (u * v))))
      (opened.groupedPool.gs.flatMap
        (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse
      (grpRows (u * v) pt') := by
    have hR := (hPoolAll (u * v) pt').2.1
    dsimp only [pt'] at hR
    simpa only [List.map_id'] using hR
  refine ⟨hSplitG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRowsRel, ?_, ?_, ?_⟩
  · rw [hAuxEq]
    change CofinalGroupedAuxCm.block.Exec _ hGP.choose (grpCoins (u * v) pt' ++ opened.groupedProbe.wordGrp) _
    rw [← hPBGrpEq]
    exact hGrpExG
  · rw [hAuxEq]; exact hGrpSavG
  · rw [hAuxEq]; exact hGrpBndG
  · rw [hAuxEq]; exact hGrpXG
  · rw [hAuxEq]; exact hGrpJG
  · rw [hAuxEq]; exact hGrpFG
  · intro i; rw [hAuxEq, hTapeEq]; exact hGrpPortG i
  · rw [hTapeEq]; exact hGrpArchG
  · intro i
    rw [hTapeEq]
    have hRd1 : (FreshProbeTapeCm.reader opened.groupedProbe.PGrp ok).read opened.groupedProbe.wordGrp =
        some (hGP.choose_spec.choose_spec.choose, hGP.choose_spec.choose_spec.choose_spec.choose) :=
      (congrArg (FreshProbeTapeCm.reader opened.groupedProbe.PGrp ok).read hPBGrpEq).symm.trans hGrpReadG
    have hBkEq : hGP.choose_spec.choose_spec.choose = some opened.groupedProbe.bookGrp :=
      congrArg Prod.fst (Option.some.inj (hRd1.symm.trans opened.groupedProbe.hGroupedProbeRead))
    refine (hGrpScanG i).trans ?_
    exact (congrArg (fun w => ScanReader.state w
      (Wave3GCompactProbeMount.encoded opened.groupedProbe.PGrp hGP.choose_spec.choose_spec.choose) false i) hPBGrpEq).trans
      (congrArg (fun bk => ScanReader.state opened.groupedProbe.wordGrp
        (Wave3GCompactProbeMount.encoded opened.groupedProbe.PGrp bk) false i) hBkEq)
  · rw [hTapeEq]
    have hHtGrp : CofinalGroupedAuxCm.height (pF (u * v) pt') = MGrp (u * v) := by
      exact (ExactAuxDegreeMountCm.exact (pF (u * v) pt').numeric).2
    simpa only [CompactSourceArchivePlanCm.savedHeader, hHtGrp] using hGrpHdrG

end Wave3GConcreteGoldenStage1Cm
