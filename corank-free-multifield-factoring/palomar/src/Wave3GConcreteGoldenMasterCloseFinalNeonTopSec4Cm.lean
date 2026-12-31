/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopSec3Cm
import all CofinalWinningDriverCm
public import CofinalNativePrivateLandingCm
import all CofinalHistoryJobsMountCm
import all CofinalPostNarrowRecipeSlotsCm
import all CofinalWideFirstHistoryCm
import all CofinalNativeMixedReachedCm
import all CofinalHistoryResidentMountCm
import all Wave3GRealizedCRTViewCm
import all CompactFactorReturnCm

@[expose] public section

/-! Section 4 of `TopHelperCm`:
1. `screenFlags`, `screens_complete_visits_with_flags`, `screenFlags_eq_of_match`, and
   `fibre_stage12_coupled_source`: coupled Stage-1 screen visits + bounded Stage-2 rows across
   every `t : Fibre start (endpointClasses start draws)`, giving `PreTrimSource t 0 cap ssT`,
   `srcT.flags = flagsA`, `(reconstructOriginal ...).Sublist ssT`, and `rowsT0 = rowsA0` on
   `selfFibre start draws`.
2. `hPeelOut_of_peelBands_and_certs`: combines `concretePeelLimit_le_cap` with
   `CofinalCRTPeeledAtomSupportCm.preserved` using `mainCert`, `wideCert`, and `narrowCert` to
   discharge `hPeelOut` for `hPostPeelFlags_of_concrete`.
3. `mPrepExplicit_extra_ports` & `canonicalBand0_source0_len_bounds`: discharges all auxiliary
   Stage-2/3/4 port equalities on `mPrepExplicit` / `postScan2MirroredStore` and the port-length
   bounds on `canonicalBand0` / `canonicalSource0` for `erasureMaxCap_of_exec`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopSec4Cm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open RamifiedTranslation
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GRealizedCRTViewCm (selfFibre)
open CofinalIdealWinningFloorCm (Seeded)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (source)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open RoughInitializedSetupPacket (Accepted)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open CorrectedRuntimeBandQueueCm (Job)
open LaterBandTargetLatchCm (missed latch)
open ReachedNarrowMultiRuleFramesCm (Multi)
open PrivateMixedDriverTailCm (Ledger)
open ReachedBandPrivateDriverCm (Bands)
open CofinalWinningDriverCm (Tape finishPort receipt)
open NativeMixedLedger (Family FieldSlot slotID)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide SetupOpened)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData)
open Wave3GConcreteGoldenStage2ReadyCm (preludeSetupBank initialSeedFirst)
open Wave3GConcreteGoldenWideExecBridgeCm (mWideOfPrep mWideOfPrep_end mWideOfPrep_other receiptOfWideItem)
open Wave3GConcreteGoldenOddNarrowReachCm
  (TwoPassOddNarrowData buildOddNarrowReach historyPort_inl_eq_historyAt returned_oddNarrow_stage4_ports)
open Wave3GConcreteGoldenStage3InstCm (afterNarrowRules afterNarrowRecipes)
open Wave3GConcreteGoldenStage4InstCm (SetupProposalsMatched concreteFamilyOfOpened)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert concretePeelLimit)
open Wave3GConcreteGoldenFibreMemberCm (preTrimSource_of_stage2)
open Wave3GConcreteGoldenStage4ViewBridgeCm
  (postScan2MirroredStore returned_other mirrored_other nStoreOfMix wideStoreOfMix)
open Wave3GConcreteGoldenFibreCloseBridgeCm (reduced_a_lt_mul installedWrittenPorts wideCertPort)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec3Cm

open private publicOrPrivate from CofinalWinningDriverCm
open CofinalNativePrivateLandingCm (searchStart)
open private history runtime from CofinalHistoryJobsMountCm

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 4.1. Coupled Fibre Screen Visits & `PreTrimSource` -/

def screenFlags (rh : RiemannHypothesis) (cg : CharacterAbel.GRH) {N : ℕ}
    (seed : KalaiClassLaw.Reduced N) :
    ∀ {n : ℕ}, (Fin n → KalaiClassLaw.Reduced N) → List Bool → List Bool
  | 0, _, _ => []
  | _ + 1, draws, bits =>
    match BitTape.Private.Endpoint.result seed (draws 0) with
    | .factor _ => []
    | .accepted r =>
      if hPos : 0 < r.endpoint.a then
        match (NumericPrivatePlanLawCm.screen rh cg r hPos).read bits with
        | none => []
        | some (rep, tail) => rep.isSome :: screenFlags rh cg seed (fun j => draws j.succ) tail
      else []

private theorem endpoint_a_le_mul_of_accepted
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (seed draw : KalaiClassLaw.Reduced (u * v))
    {row0 : PrivateChronological.Row (u * v)}
    (hEp : BitTape.Private.Endpoint.result seed draw = .accepted row0) :
    row0.endpoint.a ≤ u * v := by
  have hDiscEq : KalaiClassLaw.disc (u * v) = PrivateChronological.orderDisc u v := by
    unfold KalaiClassLaw.disc PrivateChronological.orderDisc; push_cast; ring
  let seedO : KalaiAcceptedIdeal.Accepted (PrivateChronological.orderDisc u v) := hDiscEq ▸ seed
  let drawO : KalaiAcceptedIdeal.Accepted (PrivateChronological.orderDisc u v) := hDiscEq ▸ draw
  obtain ⟨Y, hY, _, _, _, _, _⟩ :=
    PrivateCanonicalProduct.exactEndpoint (PrivateChronological.orderNegative (u := u) (v := v)) seedO drawO
  have hStep : PrivateChronological.stepCore (u * v) (PrivateChronological.orderDisc u v)
      (.ofAccepted seedO) (.ofAccepted drawO) = .accepted row0 := by
    have h1 : PrivateChronological.stepCore (u * v) (KalaiClassLaw.disc (u * v))
        (.ofAccepted seed) (.ofAccepted draw) = .accepted row0 := hEp
    have hOf : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (x : KalaiAcceptedIdeal.Accepted d₁),
        PrivateCanonicalProduct.PairCode.ofAccepted (h ▸ x) =
          PrivateCanonicalProduct.PairCode.ofAccepted x := by
      intro d₁ d₂ h x; subst h; rfl
    dsimp only [seedO, drawO]
    rw [hOf hDiscEq seed, hOf hDiscEq draw, ← hDiscEq]
    exact h1
  unfold PrivateChronological.stepCore at hStep
  cases hG1 : PrivateChronological.guard (u * v) drawO.a with
  | some _ =>
    change (match PrivateChronological.guard (u * v) drawO.a with | some d => _ | none => _) = _ at hStep
    rw [hG1] at hStep; cases hStep
  | none =>
    change (match PrivateChronological.guard (u * v) drawO.a with | some d => _ | none => _) = _ at hStep
    rw [hG1] at hStep; dsimp only at hStep; rw [hY] at hStep
    cases hG2 : PrivateChronological.guard (u * v) Y.a with
    | some _ =>
      change (match PrivateChronological.guard (u * v) Y.a with | some d => _ | none => _) = _ at hStep
      rw [hG2] at hStep; cases hStep
    | none =>
      change (match PrivateChronological.guard (u * v) Y.a with | some d => _ | none => _) = _ at hStep
      rw [hG2] at hStep
      have hEqRow := PrivateChronological.Slot.accepted.inj hStep
      have hEndEq : row0.endpoint = .ofAccepted Y := congrArg PrivateChronological.Row.endpoint hEqRow.symm
      rw [hEndEq]
      have hCastA : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (x : KalaiAcceptedIdeal.Accepted d₁),
          (h ▸ x).a = x.a := by
        intro d₁ d₂ h x; subst h; rfl
      let hYRed : KalaiAcceptedIdeal.Accepted (KalaiClassLaw.disc (u * v)) := hDiscEq.symm ▸ Y
      have hYA : (PrivateCanonicalProduct.PairCode.ofAccepted Y).a = hYRed.a :=
        (hCastA hDiscEq.symm Y).symm
      rw [hYA]
      exact (reduced_a_lt_mul (hYRed : KalaiClassLaw.Reduced (u * v))).le

theorem screens_complete_visits_with_flags
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (seed : KalaiClassLaw.Reduced (u * v)) :
    ∀ {n : ℕ} (draws : Fin n → KalaiClassLaw.Reduced (u * v))
      (hist0 : History) (bits after : List Bool) (hEnd : History),
      (screens rh cg seed draws hist0).read bits = some (.complete hEnd, after) →
      ∃ (visits : List (ScheduledPrivateTraceCm.Visit seed))
        (rows : List (Row (u * v))),
        visits.map ScheduledPrivateTraceCm.Visit.draw = List.ofFn draws ∧
        hist0.after visits = hEnd ∧
        visits.map (fun v => v.response.isSome) = screenFlags rh cg seed draws bits ∧
        rows.map (fun r => FullPrivateParityCm.augmented r.retained) =
          NumericFullPrivateTraceCm.rows visits ∧
        rows.map Row.original = visits.filterMap (fun v => v.response.map (fun _ => v.row)) := by
  intro n
  induction n with
  | zero =>
    intro draws hist0 bits after hEnd hRead
    simp only [screens, Reader.read, Option.some.injEq, Prod.mk.injEq,
      CofinalIdealPrivatePrefixCm.Result.complete.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    exact ⟨[], [], rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    intro draws hist0 bits after hEnd hRead
    simp only [screens] at hRead
    cases hEp : BitTape.Private.Endpoint.result seed (draws 0) with
    | factor _ =>
      rw [hEp] at hRead; simp [Reader.read] at hRead
    | accepted row0 =>
      rw [hEp] at hRead; dsimp only at hRead
      by_cases hPos0 : 0 < row0.endpoint.a
      · rw [dite_eq_left hPos0, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
        obtain ⟨reply0, mid, hScr0, hRest⟩ := hRead
        obtain ⟨vTail, rTail, hvDraws, hvHist, hvFlags, hrAug, hrOrig⟩ :=
          ih (fun i => draws i.succ) (hist0.record row0 reply0) mid after hEnd hRest
        have hRow0Le : row0.endpoint.a ≤ u * v := endpoint_a_le_mul_of_accepted seed (draws 0) hEp
        have hFlagStep : screenFlags rh cg seed draws bits =
            reply0.isSome :: screenFlags rh cg seed (fun j => draws j.succ) mid := by
          simp [screenFlags, hEp, hPos0, hScr0]
        have hFoldFit : ∀ (es : List (SparseParityRuns.Entry MultiFieldAlignmentCm.Column)) (e),
            e ∈ es → e.1.code.size ≤ es.foldr (fun e acc => max e.1.code.size acc) 0 := by
          intro es e he
          induction es with
          | nil => cases he
          | cons hd tl iht =>
            rcases List.mem_cons.mp he with rfl | htl
            · exact le_max_left _ _
            · exact (iht htl).trans (le_max_right _ _)
        cases reply0 with
        | none =>
          let v0 : ScheduledPrivateTraceCm.Visit seed :=
            ⟨0, 0, MainPrivateScreenScan.zeroCounts, draws 0, row0, hEp, hPos0, hRow0Le,
              none, 0, fun _ h => nomatch h⟩
          refine ⟨v0 :: vTail, rTail,
            by rw [List.map_cons, hvDraws, List.ofFn_succ],
            hvHist,
            by rw [List.map_cons, hvFlags, hFlagStep],
            by rw [hrAug]; rfl,
            by
              change rTail.map Row.original = vTail.filterMap (fun v => v.response.map (fun _ => v.row))
              exact hrOrig⟩
        | some st =>
          let pWidth : ℕ :=
            (TenScreenPrivateParityCm.entries st.factors).foldr (fun e acc => max e.1.code.size acc) 0
          let v0 : ScheduledPrivateTraceCm.Visit seed :=
            ⟨0, 0, MainPrivateScreenScan.zeroCounts, draws 0, row0, hEp, hPos0, hRow0Le,
              some st, pWidth, fun _ hEq e he => by cases Option.some.inj hEq; exact hFoldFit _ e he⟩
          have hScan0 : ConfigurablePrivateScreensCm.scan rh cg (u * v)
              (List.ofFn (TenScreenNumericCm.window (u * v)))
              (MainPrivateScreenReports.initial row0.endpoint.a hPos0) bits = some (some st, mid) := by
            rw [← ConfigurablePrivateScreenReaderCm.scan_eq]; exact hScr0
          let newRow : Row (u * v) := Row.fromScreen rh cg row0 hScan0
          refine ⟨v0 :: vTail, newRow :: rTail,
            by rw [List.map_cons, hvDraws, List.ofFn_succ],
            hvHist,
            by rw [List.map_cons, hvFlags, hFlagStep],
            by rw [List.map_cons, hrAug]; rfl,
            by
              change row0 :: rTail.map Row.original = row0 :: vTail.filterMap (fun v => v.response.map (fun _ => v.row))
              rw [hrOrig]⟩
      · rw [dite_eq_right hPos0] at hRead; simp [Reader.read] at hRead

theorem screenFlags_eq_of_match
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (seed : KalaiClassLaw.Reduced N) :
    ∀ {n : ℕ} (drawsA drawsT : Fin n → KalaiClassLaw.Reduced N)
      (initA : History) (bits afterA : List Bool) (hA : History),
      (screens rh cg seed drawsA initA).read bits = some (.complete hA, afterA) →
      (∀ i : Fin n, ∀ rA,
        BitTape.Private.Endpoint.result seed (drawsA i) = .accepted rA →
        ∃ rT, BitTape.Private.Endpoint.result seed (drawsT i) = .accepted rT ∧
          rT.endpoint = rA.endpoint) →
      screenFlags rh cg seed drawsT bits = screenFlags rh cg seed drawsA bits := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro drawsA drawsT initA bits afterA hA hReadA hMatch
    cases hrA : BitTape.Private.Endpoint.result seed (drawsA 0) with
    | factor _ => simp [screens, hrA, Reader.read] at hReadA
    | accepted rA =>
      obtain ⟨rT, hrT, hEndEq⟩ := hMatch 0 rA hrA
      rcases rA with ⟨ep, sx⟩
      rcases rT with ⟨ep', sy⟩
      change ep' = ep at hEndEq; subst ep'
      by_cases ha : 0 < ep.a
      · simp only [screens, hrA, dite_eq_left ha, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hReadA
        obtain ⟨rep, tail, hsc, hRest⟩ := hReadA
        have hsame : NumericPrivatePlanLawCm.screen rh cg (N := N) ⟨ep, sy⟩ ha =
            NumericPrivatePlanLawCm.screen rh cg (N := N) ⟨ep, sx⟩ ha := rfl
        have hTailEq := ih (fun j => drawsA j.succ) (fun j => drawsT j.succ)
          (initA.record ⟨ep, sx⟩ rep) tail afterA hA hRest (fun j rA' hj => hMatch j.succ rA' hj)
        simp only [screenFlags, hrT, hrA, dite_eq_left ha, hsame, hsc, hTailEq]
      · simp [screens, hrA, dite_eq_right ha, Reader.read] at hReadA

private theorem fromVisits_map_row
    {u v rawLen : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {startClass : Classes u v} {ends : Fin rawLen → Classes u v}
    (seed : KalaiClassLaw.Reduced (u * v))
    (vs : List (ScheduledPrivateTraceCm.Visit seed))
    (bound : vs.length ≤ rawLen)
    (initial : classEquiv seed = startClass)
    (t : Fibre startClass ends)
    (classes : ∀ i : Fin vs.length, classEquiv (vs.get i).draw = (t (Fin.castLE bound i)).val) :
    (ReachedNarrowCRTTraceCm.fromVisits vs bound startClass initial t classes).map (fun r => r.row) =
      vs.filterMap (fun v => v.response.map (fun _ => v.row)) := by
  unfold ReachedNarrowCRTTraceCm.fromVisits ScheduledPrivateFibreCm.exposed
  rw [List.map_map, List.map_filterMap]
  have h1 : (List.finRange vs.length).filterMap
      (fun i => Option.map ((fun r => r.row) ∘ fun p => ReachedNarrowCRTTraceCm.capture vs bound startClass initial t classes p.1)
        (((vs.get i).kept).map fun row => (i, row))) =
      (List.finRange vs.length).filterMap (fun i => (vs.get i).response.map (fun _ => (vs.get i).row)) := by
    apply List.filterMap_congr
    intro i _
    simp only [Function.comp_def, ScheduledPrivateTraceCm.Visit.kept, Option.map_map]
    rfl
  rw [h1]
  have hGets : (List.finRange vs.length).map vs.get = vs := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  calc (List.finRange vs.length).filterMap (fun i => (vs.get i).response.map (fun _ => (vs.get i).row))
      = ((List.finRange vs.length).map vs.get).filterMap (fun v => v.response.map (fun _ => v.row)) := by
          simp only [List.filterMap_map, Function.comp_def]
    _ = vs.filterMap (fun v => v.response.map (fun _ => v.row)) := by rw [hGets]

private theorem canonicalCompleted0_sublist_reconstruct {N : ℕ}
    (lo hi minRows : ℕ)
    (rows : List (Row N)) (numbered : List (Record N)) (receipts : List T)
    (hLen : rows.length = numbered.length)
    (hNumIdx : numbered.map Prod.fst = List.range' 0 rows.length)
    (hPrinted : receipts = numbered.map (frame lo hi)) :
    let ss := canonicalCompleted0 rows numbered
    let flags := MainOutcomeBitsCm.flags numbered
    let mainRecs := (((numbered.zip flags).filter Prod.snd).take (2 * minRows)).map Prod.fst
    (reconstructOriginal rows mainRecs).Sublist ss := by
  intro ss flags mainRecs
  obtain ⟨hRows, hIdx, hRecs⟩ := canonicalCompleted0_spec lo hi rows numbered receipts hLen hNumIdx hPrinted
  have hEq := reconstructOriginal_eq_picked_zeroWork lo hi minRows rows ss numbered hRows hIdx
    (hRecs.trans hPrinted)
  rw [hEq]
  have hZeroId : ∀ r ∈ ss, zeroWorkRow r = r := by
    have go : ∀ (rs : List (Row N)) (ns : List (Record N)) (r : ReachedRow N),
        r ∈ canonicalCompleted0 rs ns → zeroWorkRow r = r := by
      intro rs
      induction rs with
      | nil => intro _ _ h; simp [canonicalCompleted0] at h
      | cons r0 rtl ih =>
        intro ns r h
        cases ns with
        | nil => simp [canonicalCompleted0] at h
        | cons _ ntl =>
          rcases List.mem_cons.mp h with rfl | htl
          · rfl
          · exact ih ntl r htl
    exact go rows numbered
  have hSub0 := Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist ss flags (2 * minRows)
  have hMapId : ∀ (xs : List (ReachedRow N)), (∀ r ∈ xs, zeroWorkRow r = r) → xs.map zeroWorkRow = xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hM
      simp only [List.map_cons, hM a List.mem_cons_self, ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))]
  rw [hMapId _ (fun r hr => hZeroId r (hSub0.subset hr))]
  exact hSub0

/-- Master coupled Stage-1/2 fibre trace & `PreTrimSource` package across all
`t : Fibre start (endpointClasses start draws)`. -/
theorem fibre_stage12_coupled_source
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v rawLen : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (start : Classes u v) (draws : Fin rawLen → Classes u v)
    (bits afterA : List Bool) (hA : History)
    (hreadA : (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm start) (fun i => classEquiv.symm (draws i)) empty).read bits =
        some (.complete hA, afterA))
    (hunit : IsUnit ((canonical start).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      start * T ^ 2 = start * (draws i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    (cap lo hi minRows : ℕ)
    (rowsA0 : List (Row (u * v)))
    (hCapA0 : rowsA0.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (numberedA0 : List (Record (u * v))) (receipts : List T)
    (hNumIdxA0 : numberedA0.map Prod.fst = List.range' 0 rowsA0.length)
    (hPrintedA0 : receipts = numberedA0.map (frame lo hi)) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let flagsA := screenFlags rh cg (classEquiv.symm start) (fun i => classEquiv.symm (draws i)) bits
    let mainRecs := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    ∀ t : Fibre start (endpointClasses start draws),
      ∃ (hT : History) (rowsT0 : List (Row (u * v))) (ssT : List (ReachedRow (u * v)))
        (srcT : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ssT),
        (screens rh cg (classEquiv.symm start) (fun i => classEquiv.symm (t i).val) empty).read bits =
          some (.complete hT, afterA) ∧
        ReachedNarrowCRTPrivatePrefixCm.observed hT = ReachedNarrowCRTPrivatePrefixCm.observed hA ∧
        rowsT0.map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap ∧
        rowsT0.length = rowsA0.length ∧
        (∀ row ∈ rowsT0, row.original.endpoint.a ≤ u * v ∧ width row.archive ≤ stage2ArchWCap (u * v)) ∧
        srcT.flags = flagsA ∧
        (reconstructOriginal rowsT0 mainRecs).Sublist ssT ∧
        (t = selfFibre start draws → rowsT0 = rowsA0) := by
  intro cg flagsA mainRecs t
  have h4 : 4 ≤ u * v := by
    have hu : 2 < u := Fact.out
    have hv : 2 < v := Fact.out
    nlinarith
  have hMatchT : ∀ (i : Fin rawLen) (rA : PrivateChronological.Row (u * v)),
      BitTape.Private.Endpoint.result (classEquiv.symm start) (classEquiv.symm (draws i)) =
        .accepted rA →
      ∃ rT, BitTape.Private.Endpoint.result (classEquiv.symm start) (classEquiv.symm (t i).val) =
        .accepted rT ∧ rT.endpoint = rA.endpoint := by
    intro i rA hrA
    have heq : start * (t i).val ^ 2 = start * (draws i) ^ 2 := by
      simpa only [KalaiCompositeRow.canonical_represents, Function.comp_apply,
        endpointClasses] using (t i).property
    exact Wave3GConcreteFibreEndpointMatchCm.fibre_endpoint_match_of_units
      start (endpointClasses start draws) (selfFibre start draws) t hunit i
      (hnoEarlySlot i (t i).val heq) rA hrA
  obtain ⟨hT, hReadT, hObsT⟩ :=
    Wave3GConcreteFibreAllCompleteCm.screens_complete_of_units
      rh cg (classEquiv.symm start) rawLen
      (fun i => classEquiv.symm (draws i)) (fun i => classEquiv.symm (t i).val)
      empty empty bits afterA hA rfl hreadA hMatchT
  obtain ⟨visitsT, rowsFullT, hvDrT, hAfT, hvFlagsT, hAugT, hOrigT⟩ :=
    screens_complete_visits_with_flags rh cg (classEquiv.symm start)
      (fun i => classEquiv.symm (t i).val) empty bits afterA hT hReadT
  obtain ⟨rowsBndT, hAugBndT, hBndT⟩ :=
    stage2_rows_of_history_bounded rh cg h4 (classEquiv.symm start)
      (fun i => classEquiv.symm (t i).val) bits afterA hT hReadT
  have hHTRows : hT.rows = NumericFullPrivateTraceCm.rows visitsT := by
    have h1 := CofinalPrivateHistoryPlanCm.after_rows empty visitsT
    rw [hAfT] at h1
    simpa [empty] using h1
  have hFullEqBnd : rowsFullT = rowsBndT :=
    (List.map_injective_iff.mpr row_augmented_inj) (hAugT.trans (hHTRows.symm.trans hAugBndT.symm))
  let rowsT0 := rowsFullT.take cap
  have hCapT0 : rowsT0.map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap := by
    dsimp only [rowsT0]
    rw [List.map_take, hAugT, ← hHTRows]
  have hRowsLenEq : rowsT0.length = rowsA0.length := by
    have hObsRows : (hT.rows.map ReachedNarrowCRTPrivatePrefixCm.row).length =
        (hA.rows.map ReachedNarrowCRTPrivatePrefixCm.row).length :=
      congrArg (fun p => p.1.length) hObsT
    simp only [List.length_map] at hObsRows
    have hL1 := congrArg List.length hCapT0
    have hL2 := congrArg List.length hCapA0
    simp only [List.length_map, List.length_take, hObsRows] at hL1 hL2
    omega
  have hNumLenA : rowsA0.length = numberedA0.length := by
    have h1 := congrArg List.length hNumIdxA0
    rw [List.length_map, List.length_range'] at h1; exact h1.symm
  have hNumLenT : rowsT0.length = numberedA0.length := hRowsLenEq.trans hNumLenA
  have hNumIdxT : numberedA0.map Prod.fst = List.range' 0 rowsT0.length := by
    rw [hRowsLenEq]; exact hNumIdxA0
  let ssT := canonicalCompleted0 rowsT0 numberedA0
  obtain ⟨hSSRowsT, hSSIdxT, _⟩ :=
    canonicalCompleted0_spec lo hi rowsT0 numberedA0 receipts hNumLenT hNumIdxT hPrintedA0
  have hSSLenT : ssT.length = rowsT0.length := by
    have := congrArg List.length hSSRowsT
    simpa only [List.length_map] using this
  have hVisitsLenT : visitsT.length = rawLen := by
    have := congrArg List.length hvDrT
    simpa only [List.length_map, List.length_ofFn] using this
  have hInit : classEquiv (classEquiv.symm start) = start := classEquiv.apply_symm_apply start
  have hClassesT : ∀ i : Fin visitsT.length,
      classEquiv (visitsT.get i).draw = (t (Fin.castLE hVisitsLenT.le i)).val := by
    intro i
    have hGet : (visitsT.get i).draw = classEquiv.symm (t (Fin.castLE hVisitsLenT.le i)).val := by
      have h1 := List.getElem_of_eq hvDrT (i := i.val) (by simp)
      simpa only [List.getElem_map, List.getElem_ofFn, Fin.castLE, List.get_eq_getElem] using h1
    rw [hGet, classEquiv.apply_symm_apply]
  have hPayloadT : ssT.map (fun r => r.row.original) =
      ((ReachedNarrowCRTTraceCm.fromVisits visitsT hVisitsLenT.le start hInit t hClassesT).take cap).map
        (fun r => r.row) := by
    have h1 : ssT.map (fun r => r.row.original) = rowsT0.map Row.original := by
      rw [← hSSRowsT, List.map_map]; rfl
    rw [h1]
    dsimp only [rowsT0]
    rw [List.map_take, hOrigT, List.map_take, fromVisits_map_row]
  let srcT := preTrimSource_of_stage2 t (classEquiv.symm start) visitsT hVisitsLenT hInit hClassesT
    ssT (hSSLenT.symm ▸ hSSIdxT) hPayloadT
  have hSrcFlags : srcT.flags = flagsA :=
    hvFlagsT.trans (screenFlags_eq_of_match rh cg (classEquiv.symm start)
      (fun i => classEquiv.symm (draws i)) (fun i => classEquiv.symm (t i).val)
      empty bits afterA hA hreadA hMatchT)
  have hSubT : (reconstructOriginal rowsT0 mainRecs).Sublist ssT :=
    canonicalCompleted0_sublist_reconstruct lo hi minRows rowsT0 numberedA0 receipts
      hNumLenT hNumIdxT hPrintedA0
  have hBndT0 : ∀ row ∈ rowsT0, row.original.endpoint.a ≤ u * v ∧ width row.archive ≤ stage2ArchWCap (u * v) := by
    intro row hrow
    have hMemFull : row ∈ rowsFullT := List.mem_of_mem_take hrow
    exact hBndT row (hFullEqBnd ▸ hMemFull)
  have hSelfEq : t = selfFibre start draws → rowsT0 = rowsA0 := by
    intro hTEq
    subst hTEq
    have hDrawsSame : (fun i => classEquiv.symm ((selfFibre start draws i).val)) =
        (fun i => classEquiv.symm (draws i)) := rfl
    rw [hDrawsSame] at hReadT
    have hHTEq : hT = hA :=
      CofinalIdealPrivatePrefixCm.Result.complete.inj (Prod.mk.inj (Option.some.inj (hReadT.symm.trans hreadA))).1
    rw [hHTEq] at hCapT0
    exact (List.map_injective_iff.mpr row_augmented_inj) (hCapT0.trans hCapA0.symm)
  exact ⟨hT, rowsT0, ssT, srcT, hReadT, hObsT, hCapT0, hRowsLenEq, hBndT0, hSrcFlags, hSubT, hSelfEq⟩

/-! ### Section 4.2. Post-Peel Prime Support (`hPeelOut_of_peelBands_and_certs`) -/

private theorem wideTerms_atom_mem_s4 {occ ord : ℕ} :
    ∀ (ws : Word) {sa : StampedAtom} {e : ℤ},
      (Sum.inr sa, e) ∈ WideAuxSignedCm.terms occ ord ws →
      ∃ a ∈ ws, sa = ⟨occ, ord, a⟩ := by
  intro ws sa e hIn
  cases ws with
  | nil => cases hIn
  | cons hd tl =>
    simp only [WideAuxSignedCm.terms, List.mem_append] at hIn
    rcases hIn with hHd | hTl
    · simp only [WideAuxSignedCm.headTerms, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hHd
      rcases hHd with h1 | h2 | hFac | hAt
      · cases h1
      · cases h2
      · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hFac; cases hEq
      · exact ⟨hd, List.mem_cons_self, Sum.inr.inj (congrArg Prod.fst hAt)⟩
    · obtain ⟨b, hbIn, hTerm⟩ := List.mem_flatMap.mp hTl
      simp only [InitialMainSignedRowCm.terms, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hTerm
      rcases hTerm with h1 | h2 | hFac | hAt
      · cases h1
      · cases h2
      · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hFac; cases hEq
      · exact ⟨b, List.mem_cons_of_mem _ hbIn, Sum.inr.inj (congrArg Prod.fst hAt)⟩

private theorem narrowWords_atom_mem_s4 :
    ∀ (archs : List BandArchiveRationalParityCm.Archive) (i : ℕ) {sa : StampedAtom} {z : ℤ},
      (Sum.inr sa, z) ∈ NarrowOddRuleWordsCm.words i archs →
      ∃ arch ∈ archs, ∃ ord, sa = ⟨arch.field, ord, Wave3GCRTArchiveCorrection.atom arch⟩
  | [], _, _, _, h => by cases h
  | arch :: rest, i, sa, z, h => by
    rw [NarrowOddRuleWordsCm.words] at h
    rcases List.mem_append.mp h with hHead | hTail
    · simp only [InitialMainSignedRowCm.terms, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hHead
      rcases hHead with h1 | h2 | hFac | hAtom
      · cases h1
      · cases h2
      · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hFac; cases hEq
      · exact ⟨arch, List.mem_cons_self, i, Sum.inr.inj (congrArg Prod.fst hAtom)⟩
    · obtain ⟨a', ha', ord, hSa⟩ := narrowWords_atom_mem_s4 rest (i + 1) hTail
      exact ⟨a', List.mem_cons_of_mem _ ha', ord, hSa⟩

private theorem narrowRules_mem_rule_s4 {base : ℕ} :
    ∀ {ms : List Multi} {rule : OrderedPhysicalPeelCm.Rule StampedAtom},
      rule ∈ ReachedNarrowMultiRuleFramesCm.rules base ms →
      ∃ mRule ∈ ms, ∃ i, rule = mRule.rule i
  | [], _, h => by cases h
  | mRule :: rest, rule, h => by
    rcases List.mem_cons.mp h with rfl | hTail
    · exact ⟨mRule, List.mem_cons_self, base, rfl⟩
    · obtain ⟨m', hm', i, hi⟩ := narrowRules_mem_rule_s4 (base := base + mRule.archives.length) hTail
      exact ⟨m', List.mem_cons_of_mem _ hm', i, hi⟩

theorem hPeelOut_of_peelBands_and_certs
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (M rowCount wideWordCap narArchCap : ℕ)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (report : List Bool)
    (original : List (ReachedRow (u * v))) (mask : List Bool)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems)
    (peelBands : List (ℕ × List (OrderedPhysicalPeelCm.Rule StampedAtom)))
    (hPeelBands :
      let allRules := WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
        ReachedNarrowMultiRuleFramesCm.rules rowCount ms
      let codeSz := 8 * (max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
        (setupOut.groupedPool.aTailGrp.length + 3).size) + 40
      let atomW := 4 * max M (max wideWordCap narArchCap) +
        8 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
        8 * (setupOut.groupedPool.aTailGrp.length + 3).size + 100
      let ruleMaxW := max
        ((wideWordCap + 1) * (wideWordCap + 4) *
          (20 * wideWordCap + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
            4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 81) +
          8 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 22)
        (((narArchCap + 1) * (narArchCap + 4) + 1) * (16 * codeSz + 2 * atomW + 4 * narArchCap + 100) + 16 * codeSz + 200)
      let maxRuleLen := max ((wideWordCap + 1) * (wideWordCap + 4)) ((narArchCap + 1) * (narArchCap + 4))
      let maxRuleExp := max (u * v).size (max wideWordCap narArchCap) + (u * v).size + 4
      peelBands.length = 1 + column.descending.length ∧
      allRules = peelBands.flatMap Prod.snd ∧
      (∀ b ∈ peelBands, ∀ r ∈ b.2,
        (∃ p, r.1 = .prime p ∧ b.1 < p) ∧
        width (OrderedPhysicalPeelCm.ruleTree atomTree r) ≤ ruleMaxW ∧
        r.2.length ≤ maxRuleLen ∧
        (∀ w ∈ r.2, w.2.natAbs ≤ maxRuleExp) ∧
        (∀ w ∈ r.2, ∀ q, w.1 = .inl (.prime q) → q ≤ b.1) ∧
        (LiteralPublicRational.code r.1).size ≤ codeSz ∧
        (∀ w ∈ r.2, (∀ k, w.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ a, w.1 = .inr a → width (atomTree a) ≤ atomW))) ∧
      (∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
        ∀ row, raw.sparse 0 = some row →
          width row.identity ≤ M ∧
          row.entries.length ≤ (M + 1) * (M + 4) ∧
          (∀ e ∈ row.entries, e.2.natAbs ≤ (u * v).size + M + 4 ∧
            (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
            (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW)))) :
    let allRules := WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
      ReachedNarrowMultiRuleFramesCm.rules rowCount ms
    let codeSz := 8 * (max (FifthOwnRationalPopulation.rationalCutoff (u * v)).size
      (setupOut.groupedPool.aTailGrp.length + 3).size) + 40
    let atomW := 4 * max M (max wideWordCap narArchCap) +
      8 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
      8 * (setupOut.groupedPool.aTailGrp.length + 3).size + 100
    let ruleMaxW := max
      ((wideWordCap + 1) * (wideWordCap + 4) *
        (20 * wideWordCap + 4 * (WideAuxJobInputCm.origin rowCount (u * v) + wideItems.length).size +
          4 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 81) +
        8 * (FifthOwnRationalPopulation.rationalCutoff (u * v)).size + 22)
      (((narArchCap + 1) * (narArchCap + 4) + 1) * (16 * codeSz + 2 * atomW + 4 * narArchCap + 100) + 16 * codeSz + 200)
    let maxRuleLen := max ((wideWordCap + 1) * (wideWordCap + 4)) ((narArchCap + 1) * (narArchCap + 4))
    let maxRuleExp := max (u * v).size (max wideWordCap narArchCap) + (u * v).size + 4
    concretePeelLimit allRules (DescendantExpandedSparseCm.selected original mask) ≤
      peelLimitCap (1 + column.descending.length) ruleMaxW maxRuleLen maxRuleExp
        ((M + 1) * (M + 4)) ((u * v).size + M + 4) M codeSz atomW ∧
    (∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, raw.sparse 0 = some row →
        let peeled := SignedPeelingSubstitutionCm.peel allRules row.entries
        peeled.length ≤ maxRuleLen ^ (1 + column.descending.length) * ((M + 1) * (M + 4)) ∧
        ∀ e ∈ peeled, e.2.natAbs ≤ maxRuleExp ^ (1 + column.descending.length) * ((u * v).size + M + 4) ∧
          (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ sa, e.1 = .inr sa → width (atomTree sa) ≤ atomW ∧ ∀ pe ∈ sa.atom.algebraic, pe.1.Prime)) := by
  intro allRules codeSz atomW ruleMaxW maxRuleLen maxRuleExp
  obtain ⟨hBLen, hRsEq, hBands, hOrig⟩ := hPeelBands
  have hLenPos : 1 ≤ maxRuleLen := by
    have h1 : 1 ≤ (wideWordCap + 1) * (wideWordCap + 4) := by nlinarith
    exact h1.trans (le_max_left _ _)
  have hExpPos : 1 ≤ maxRuleExp := by
    have hAr : ∀ a b : ℕ, 1 ≤ a + b + 4 := by intros; omega
    exact hAr _ _
  obtain ⟨hLimCap, hOutBounds⟩ := concretePeelLimit_le_cap original mask peelBands allRules hRsEq
    ruleMaxW maxRuleLen maxRuleExp ((M + 1) * (M + 4)) ((u * v).size + M + 4) M codeSz atomW
    hLenPos hExpPos hBands hOrig
  rw [hBLen] at hLimCap hOutBounds
  let P : SignedPeelingSubstitutionCm.Key StampedAtom → Prop :=
    Sum.elim (fun _ => True) (fun sa => ∀ pe ∈ sa.atom.algebraic, pe.1.Prime)
  have hRepPrime : ∀ rule ∈ allRules, ∀ e ∈ rule.2, P e.1 := by
    intro rule hRule e he
    rcases e with ⟨(rk | sa), z⟩
    · trivial
    · change ∀ pe ∈ sa.atom.algebraic, pe.1.Prime
      rcases List.mem_append.mp hRule with hInWide | hInNar
      · have hAllW : rule ∈ WideReachedQueueArchiveCm.rules wideItems := by
          unfold WideCompletionGateCm.eligible at hInWide
          split at hInWide
          · cases hInWide
          · exact hInWide
        obtain ⟨it, hit, hItRule⟩ := List.mem_filterMap.mp hAllW
        cases hRep : it.reply with
        | failed => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hItRule
        | factor _ _ => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hItRule
        | row w =>
          have hRuleEq : WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w = rule :=
            Option.some.inj (by simpa [WideReachedQueueArchiveCm.Item.rule, hRep] using hItRule)
          subst hRuleEq
          obtain ⟨a, ha, rfl⟩ := wideTerms_atom_mem_s4 w he
          obtain ⟨_, ⟨_, _, _, hAcc⟩, _, _⟩ := wideCert.atomCert it hit w hRep a ha
          exact fun pe hpe => (hAcc.2.1 pe hpe).1
      · obtain ⟨mRule, hmMem, idx0, rfl⟩ := narrowRules_mem_rule_s4 hInNar
        obtain ⟨arch, hArchIn, ord0, rfl⟩ := narrowWords_atom_mem_s4 mRule.archives idx0 he
        have hArchFlat : arch ∈ ms.flatMap Multi.archives :=
          List.mem_flatMap.mpr ⟨mRule, hmMem, hArchIn⟩
        rw [← narrowCert.archivesEq] at hArchFlat
        obtain ⟨it, hit, hItArch⟩ := List.mem_map.mp hArchFlat
        change it.job.archive = arch at hItArch
        subst hItArch
        obtain ⟨h2Le, hLtMax, _, _, hVNOf⟩ := narrowCert.itemCert it hit
        let jSlot : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2) :=
          some ⟨it.job.archive.field - 1, by omega⟩
        have hSlotEq : it.job.archive.field = slotID jSlot := by
          dsimp only [jSlot, slotID]; omega
        obtain ⟨_, _, _, hAcc⟩ := hVNOf jSlot hSlotEq
        intro pe hpe
        have hInFull : pe ∈ (CofinalNarrowIdealCoverCm.fullAtom it.job).algebraic := by
          change pe ∈ BandArchiveIdealParityCm.factors it.job.archive
          unfold BandArchiveIdealParityCm.factors
          split_ifs
          · exact List.mem_cons_of_mem _ hpe
          · exact hpe
        exact (hAcc.2.1 pe hInFull).1
  refine ⟨hLimCap, fun raw hrSel row hSp => ?_⟩
  obtain ⟨hPLen, hPEach, _⟩ := hOutBounds raw hrSel row hSp
  have hOrigPrime : ∀ e ∈ row.entries, P e.1 := by
    intro e he
    rcases e with ⟨(rk | sa), z⟩
    · trivial
    · change ∀ pe ∈ sa.atom.algebraic, pe.1.Prime
      have hRec := mainCert.receiptOf raw hrSel
      have hSpEq : raw.sparse 0 = some (InitialMainSignedRowCm.signedRow 0 raw.index hRec.records) := by
        simp [ReachedRow.sparse, hRec.saved]
      have hRowEq : row = InitialMainSignedRowCm.signedRow 0 raw.index hRec.records :=
        Option.some.inj (hSp.symm.trans hSpEq)
      subst hRowEq
      change (Sum.inr sa, z) ∈ InitialMainSignedRowCm.entries 0 raw.index hRec.records at he
      obtain ⟨line, hline, hWord⟩ := List.mem_flatMap.mp he
      obtain ⟨a, ha, hTerm⟩ := List.mem_flatMap.mp hWord
      simp only [InitialMainSignedRowCm.terms, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hTerm
      rcases hTerm with h1 | h2 | hFac | hAtom
      · cases h1
      · cases h2
      · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hFac; cases hEq
      · have hSaEq : sa = ⟨0, raw.index, a⟩ := Sum.inr.inj (congrArg Prod.fst hAtom)
        subst hSaEq
        obtain ⟨⟨_, _, _, hAcc⟩, _, _⟩ := mainCert.atomCert raw hrSel hRec.records hRec.saved line hline a ha
        exact fun pe hpe => (hAcc.2.1 pe hpe).1
  have hPres := CofinalCRTPeeledAtomSupportCm.preserved P allRules row.entries hOrigPrime hRepPrime
  refine ⟨hPLen, fun e he => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hPEach e he
  exact ⟨h1, h2, fun sa hsa => ⟨h3 sa hsa, by
    have hPe := hPres e he
    rw [hsa] at hPe
    exact hPe⟩⟩

/-! ### Section 4.3. Auxiliary Stage-2/3/4 Port & Erasure-Input Bounds -/

/-- Discharges `preludeSetupBank (st1.outPreludeOf h)` on `{archivePort, headerPort, bookPort}`! -/
theorem preludeSetupBank_eq_canonicalLiteralGrpStore
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k wFirst wGrouped wPrelude wFeed : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {odd : Odd (u * v)} {pos : 0 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin k odd pos}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : SetupOpened rh grh column x hA afterA}
    (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (hQN : st1.QN = 0) (hrN : st1.rN = 0)
    (hRowsGrpEq : st1.rowsGrp = ((setupOut.groupedPool.gs.flatMap
      (Wave3GConcreteOpeningWiringCm.groupOutcomes (u * v) (nGrp (u * v)))).reverse).map
      Wave3GConcreteGoldenStage1LiteralCm.literalOutcomeTree)
    (h : History) :
    let sGrp := preludeSetupBank (st1.outPreludeOf h)
    let canon := canonicalLiteralGrpStore setupOut.groupedPool.gs setupOut.groupedProbe.PGrp
      setupOut.groupedProbe.bookGrp
    sGrp CompactSourcePlanCm.archivePort = canon CompactSourcePlanCm.archivePort ∧
    sGrp CompactSourcePlanCm.headerPort = canon CompactSourcePlanCm.headerPort ∧
    sGrp CompactSourcePlanCm.bookPort = canon CompactSourcePlanCm.bookPort := by
  intro sGrp canon
  have hBase : ∀ i : FreshSetupPhaseCm.Tape,
      sGrp (.inl (.inr i)) = st1.grpTape (GroupedAuxProbeMountCm.basePort i) :=
    fun i => st1.hGrpTapePortH h (GroupedAuxProbeMountCm.basePort i)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hBase (.inr none)).trans st1.hGrpArchiveTape
    have hCanon : canon CompactSourcePlanCm.archivePort =
        FieldArchiveDecodeCm.archive (st1.rowsGrp.map NarrowAcceptedOrdinalCm.raw) := by
      dsimp only [canon, canonicalLiteralGrpStore]
      rw [ite_eq_left rfl, ← hRowsGrpEq]
    exact h1.trans hCanon.symm
  · have h1 := (hBase (.inl (.inr (some false)))).trans st1.hGrpHdr
    rw [hQN, hrN] at h1
    have hCanon : canon CompactSourcePlanCm.headerPort =
        tape (CompactSourceArchivePlanCm.savedHeader (u * v) (nGrp (u * v)) 0 0
          (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) (MGrp (u * v)))) := by
      dsimp only [canon, canonicalLiteralGrpStore]
      rw [ite_eq_right (by nofun), ite_eq_left rfl]
    exact h1.trans hCanon.symm
  · have h1 := (hBase (.inl (.inl .x))).trans (st1.hGrpScanTape .x)
    have hCanon : canon CompactSourcePlanCm.bookPort =
        tape (Wave3GCompactProbeMount.encoded setupOut.groupedProbe.PGrp (some setupOut.groupedProbe.bookGrp)) := by
      dsimp only [canon, canonicalLiteralGrpStore]
      rw [ite_eq_right (by nofun), ite_eq_right (by nofun), ite_eq_left rfl]
    exact h1.trans hCanon.symm

/-- Auxiliary blank & Stage-3/4 port readouts on `mPrepExplicit`, `mWideOfPrep`, and
`postScan2MirroredStore` needed for `PostStage2Stage3Inputs`, `build_scan12_views`,
`mInst_startOn_and_outBlank_of_mMir`, `mMix_erasure_and_keptBand`, and `FibreBillWitnessCore`! -/
theorem mPrepExplicit_and_mirrored_extra_ports {N : ℕ}
    (start : Store Compact.Stack Cell)
    (outMain : Store CofinalMainSignedSchedulerCm.Tape Cell)
    (recTape : List Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query)
    (lo hi minRows rowCount : ℕ)
    (firstJob : Job) (restJobs : List Job)
    (numbered : List (Record N)) (completed : List (ReachedRow N)) :
    let mS := overlay CofinalWinningDriverCm.main (searchStart start) outMain
    let mRec := overlay receipt mS (CofinalMainReceiptMountCm.installed (fun p => mS (.inr p)) recTape)
    let mPrep := mPrepExplicit mRec outPrelude q lo hi minRows rowCount firstJob restJobs numbered completed
    mPrep (CofinalOddNarrowRunCm.historyPort (.inr ())) = [] ∧
    (∀ i : NarrowHistoryResultTransferCm.Item,
      mPrep (CofinalOddNarrowRunCm.narrowPort (NarrowHistoryResultTransferCm.target i)) = []) ∧
    (∀ p : Walk.Port, p ≠ .ctx →
      mPrep (CofinalWinningMixedDriverCm.factorAt (.inr p)) = []) ∧
    (∀ p : WideQualifiedMaskCm.Mask,
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt →
      (∀ q' ∈ installedWrittenPorts, CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p))) ≠ q') →
      mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inl p)))) = []) ∧
    (∀ p : WideQualifiedMaskCm.Demand,
      (∀ i, p ≠ .inl i) →
      CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p)))) ≠ CofinalWinningSurveyMountCm.maskAt →
      mPrep (CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p))))) = []) := by
  intro mS mRec mPrep
  have hHistOff : ∀ {tp : Tape},
      (∀ j, CofinalHistoryJobsMountCm.historyAt j ≠ tp) →
      (∀ j, CofinalHistoryJobsMountCm.runtimeAt j ≠ tp) →
      (∀ (b : Bool) (j : CofinalHistoryResidentMountCm.Setup), CofinalHistoryResidentMountCm.target b j ≠ tp) →
      tp ≠ CofinalPrepareReceiptsCm.solverSigned →
      tp ≠ CofinalPrepareReceiptsCm.stockReceipt →
      tp ≠ CofinalPrepareReceiptsCm.solverQuota →
      tp ≠ CofinalWinningSurveyMountCm.wideAt →
      tp ≠ CofinalWinningSurveyMountCm.maskAt →
      tp ≠ CofinalPrepareReceiptsCm.ruleCtxAt →
      tp ≠ CofinalPrepareReceiptsCm.certCtxAt →
      tp ≠ CofinalPrepareReceiptsCm.scanCtxAt →
      tp ≠ CofinalPrepareReceiptsCm.maskWalkCtxAt →
      tp ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt →
      tp ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt →
      tp ≠ CofinalWidePortsMountCm.planAt →
      tp ≠ CofinalWidePortsMountCm.stampAt →
      tp ≠ CofinalOversampleMainTrimCm.driverSignedAt →
      tp ≠ CofinalOversampleMainTrimCm.driverHistoryAt →
      tp ≠ CofinalOversampleMainTrimCm.driverWideAt →
      (∃ i, tp = .inr (.inr i)) →
      mPrep tp = [] := by
    intro tp hH hR hT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⟨i0, hInr⟩
    dsimp only [mPrep]
    unfold mPrepExplicit
    rw [CofinalPrepareReceiptsCm.prepared_other _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9]
    unfold CofinalWidePortsMountCm.installed CofinalWidePortsMountCm.write
    rw [ite_eq_right h13, ite_eq_right h12, ite_eq_right h11, ite_eq_right h10]
    rw [show ∀ m h, CofinalHistoryJobsMountCm.historyOut m h tp = m tp from
          fun m h => overlay_off history m h (injection_off CofinalHistoryJobsMountCm.historyAt _ hH),
      show ∀ m r, CofinalHistoryJobsMountCm.loadedWith m r tp = m tp from
          fun m r => overlay_off runtime m r (injection_off CofinalHistoryJobsMountCm.runtimeAt _ hR),
      CofinalHistoryResidentMountCm.aside _ true (hT true),
      CofinalHistoryResidentMountCm.aside _ false (hT false)]
    unfold CofinalOversampleMainTrimCm.installed
    rw [ite_eq_right h14, ite_eq_right (by rintro (h | h); exact h15 h; exact h16 h)]
    have hRecEq : mRec tp = mS tp := by
      rw [hInr] at h15 h16 ⊢
      dsimp only [mRec]
      rw [overlay_at receipt mS _ (i := .inr i0) rfl]
      unfold CofinalMainReceiptMountCm.installed
      rw [ite_eq_right (by rintro (h | h); exact h15 (congrArg Sum.inr h); exact h16 (congrArg Sum.inr h))]
    rw [hRecEq]
    dsimp only [mS]
    have hOffM : CofinalWinningDriverCm.main.fromSlot tp = none := by
      cases hf : CofinalWinningDriverCm.main.fromSlot tp with
      | none => rfl
      | some j =>
        have hb := CofinalWinningDriverCm.main.backward _ _ hf
        rw [hInr] at hb
        have hne : CofinalWinningDriverCm.mainPort j ≠ .inr (.inr i0) := by
          unfold CofinalWinningDriverCm.mainPort publicOrPrivate; split_ifs <;> nofun
        exact (hne (Option.some.inj hb)).elim
    rw [overlay_off _ _ _ hOffM, hInr]
    rfl
  have hNeRecInr : ∀ {r₁ r₂ : WideQualifiedMaskCm.Port ⊕ PrivateMixedDriverTailCm.Tape},
      r₁ ≠ r₂ → CofinalPrepareReceiptsCm.recoveryAt (.inr r₁) ≠ CofinalPrepareReceiptsCm.recoveryAt (.inr r₂) := by
    intro r₁ r₂ h hEq
    unfold CofinalPrepareReceiptsCm.recoveryAt NarrowWideFactorMountCm.tailAt at hEq
    exact h (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hEq))))))))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hEq : CofinalOddNarrowRunCm.historyPort (.inr ()) = .inr (.inr (.inl (.inr ()))) := by
      unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate
      have hNot : ¬ ∃ k' : Compact.Stack, CofinalNarrowWideStageCm.compactAt k' = .inl (.inr ()) := by
        rintro ⟨k', hk'⟩; cases hk'
      rw [dite_eq_right hNot]
    rw [hEq]
    exact hHistOff (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at h; cases h)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      ⟨_, rfl⟩
  · intro i
    have hEq : CofinalOddNarrowRunCm.narrowPort (NarrowHistoryResultTransferCm.target i) =
        .inr (.inr (.inr (.inl (.inl (.inl (NarrowHistoryResultTransferCm.target i)))))) := by
      unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate
      have hNot : ¬ ∃ k' : Compact.Stack, CofinalNarrowWideStageCm.compactAt k' =
          .inr (CofinalNarrowWideStageCm.narrowAt (NarrowHistoryResultTransferCm.target i)) := by
        rintro ⟨k', hk'⟩; cases hk'
      rw [dite_eq_right hNot]; rfl
    rw [hEq]
    exact hHistOff (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at h; cases h)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      ⟨_, rfl⟩
  · intro p hp
    have hEq : CofinalWinningMixedDriverCm.factorAt (.inr p) = .inr (.inr (.inr (.inl (.inr p)))) := by
      unfold CofinalWinningMixedDriverCm.factorAt finishPort publicOrPrivate
      have hNot : ¬ ∃ k' : Compact.Stack, CofinalNarrowWideStageCm.compactAt k' = .inr (.inl (.inr p)) := by
        rintro ⟨k', hk'⟩; cases hk'
      rw [dite_eq_right hNot]
    rw [hEq]
    exact hHistOff (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by unfold CofinalHistoryResidentMountCm.target CofinalHistoryJobsMountCm.runtimeAt at h; cases h)
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      (fun h => hp (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))))
      (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
      ⟨_, rfl⟩
  · intro p hNeWalk _
    exact mPrepExplicit_blank_recovery_inr start outMain recTape outPrelude q lo hi minRows rowCount
      firstJob restJobs numbered completed (.inl (.inl p))
      (hNeRecInr (by nofun)) (hNeRecInr (by nofun)) (hNeRecInr (by nofun)) (hNeRecInr (by nofun)) hNeWalk
  · intro p hNotBase hNeMask
    have hNeStock : CofinalPrepareReceiptsCm.recoveryAt (.inr (.inl (.inr (.inl p)))) ≠
        CofinalPrepareReceiptsCm.stockReceipt := by
      intro hEq
      unfold CofinalPrepareReceiptsCm.stockReceipt at hEq
      have hSame : (.inl (.inr (.inl p)) : WideQualifiedMaskCm.Port ⊕ PrivateMixedDriverTailCm.Tape) =
          .inl (.inr (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort))) := by
        by_contra hNe
        exact hNeRecInr hNe hEq
      exact hNotBase CappedPrivateDescendantBatchCm.descendantPort
        (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj hSame)))
    exact mPrepExplicit_blank_recovery_inr start outMain recTape outPrelude q lo hi minRows rowCount
      firstJob restJobs numbered completed (.inl (.inr (.inl p)))
      (hNeRecInr (by nofun)) hNeStock (hNeRecInr (by nofun)) hNeMask (hNeRecInr (by nofun))

/-- Stage-3/4 post-`wideRun` & post-`oddNarrow` port preservation for `rawInst`, `ctxInst`,
`build_scan12_views`, `src wideSource`, `mMir wideCertPort`, and `nStoreOfMix mMir firstMiss`! -/
theorem stage34_wide_and_narrow_ports {N : ℕ}
    (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (loInst hiInst : ℕ) (rsInst : List (WideNarrowReceiptCm.Receipt N))
    (d : TwoPassOddNarrowData N)
    (base accCount : ℕ)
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
            CofinalWideFirstHistoryCm.ledger)) :
    let mWide := mWideOfPrep mPrep wideDone
    let mMir0 := CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
      (mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mNar := CofinalOddNarrowRunCm.returned d.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
    let src := afterNarrowRecipes mNar base d.firstMulti d.laterMulti accCount
    let mMir := postScan2MirroredStore d base accCount
    mMir0 CofinalWideFirstHistoryCm.rawSource = wideDone (.inr WideReachedMainErasureCm.replyPort) ∧
    mMir0 CofinalWideFirstHistoryCm.contextSource = mPrep CofinalWideFirstHistoryCm.contextSource ∧
    (∀ p : Walk.Port, mNar (CofinalWinningMixedDriverCm.factorAt (.inr p)) =
      mWide (CofinalWinningMixedDriverCm.factorAt (.inr p))) ∧
    mNar (CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl WideReachedMainErasureCm.replyPort)))) =
      wideDone (.inr WideReachedMainErasureCm.replyPort) ∧
    src CofinalPostNarrowRulesCm.wideSource = wideDone (.inr WideReachedMainErasureCm.rulesPort) ∧
    mMir wideCertPort = wideDone (.inr WideReachedMainErasureCm.certPort) ∧
    wideStoreOfMix mMir WideReachedMainErasureCm.certPort =
      wideDone (.inr WideReachedMainErasureCm.certPort) ∧
    nStoreOfMix mMir NarrowTwoPassCommitCm.firstMiss = latch d.firstBad := by
  intro mWide mMir0 mNar src mMir
  have hDirInr : ∀ (q : NarrowWideFactorMountCm.Wide),
      finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inr q))) =
        .inr (.inr (.inr (.inl (NarrowWideFactorMountCm.wideAt q)))) := by
    intro q
    unfold finishPort publicOrPrivate
    have hNot : ¬ ∃ k' : Compact.Stack,
        CofinalNarrowWideStageCm.compactAt k' =
          .inr (NarrowWideDirectRecoveryCm.directPort (.inr q)) := by
      rintro ⟨k', hk'⟩; cases hk'
    rw [dite_eq_right hNot]; rfl
  have hWideReply : mWide CofinalWideFirstHistoryCm.rawSource =
      wideDone (.inr WideReachedMainErasureCm.replyPort) := by
    unfold CofinalWideFirstHistoryCm.rawSource
    rw [← hDirInr WideReachedMainErasureCm.replyPort]
    exact (mWideOfPrep_end mPrep wideDone (.inr WideReachedMainErasureCm.replyPort)).symm
  have hMir0Raw : mMir0 CofinalWideFirstHistoryCm.rawSource =
      wideDone (.inr WideReachedMainErasureCm.replyPort) := by
    dsimp only [mMir0]; unfold CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun)]; exact hWideReply
  have hMir0Ctx : mMir0 CofinalWideFirstHistoryCm.contextSource =
      mPrep CofinalWideFirstHistoryCm.contextSource := by
    dsimp only [mMir0]; unfold CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun)]
    refine (mWideOfPrep_other mPrep wideDone _ (fun i => ?_)).symm
    unfold CofinalWideFirstHistoryCm.contextSource finishPort publicOrPrivate
    split_ifs <;> nofun
  have hNarWalk : ∀ p : Walk.Port,
      mNar (CofinalWinningMixedDriverCm.factorAt (.inr p)) =
        mWide (CofinalWinningMixedDriverCm.factorAt (.inr p)) := by
    intro p
    have hFactorEq : CofinalWinningMixedDriverCm.factorAt (.inr p) =
        .inr (.inr (.inr (.inl (.inr p)))) := by
      unfold CofinalWinningMixedDriverCm.factorAt finishPort publicOrPrivate
      have hNot : ¬ ∃ k' : Compact.Stack, CofinalNarrowWideStageCm.compactAt k' = .inr (.inl (.inr p)) := by
        rintro ⟨k', hk'⟩; cases hk'
      rw [dite_eq_right hNot]
    dsimp only [mNar]
    rw [hMInst, returned_other _ _ _
      (fun k' => by rw [hFactorEq]; unfold CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate; split_ifs <;> nofun)
      (fun k' => by rw [hFactorEq]; unfold CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    rw [hFactorEq]
    unfold CofinalWideUniformDemandAppendCm.write CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
  have hReplyEqRaw : CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl WideReachedMainErasureCm.replyPort))) =
      CofinalWideFirstHistoryCm.rawSource := by
    unfold CofinalWinningMixedDriverCm.factorAt finishPort publicOrPrivate
    have hNot : ¬ ∃ k' : Compact.Stack, CofinalNarrowWideStageCm.compactAt k' =
        .inr (.inl (.inl (.inr (.inl WideReachedMainErasureCm.replyPort)))) := by
      rintro ⟨k', hk'⟩; cases hk'
    rw [dite_eq_right hNot]; rfl
  have hNarReply : mNar (CofinalWinningMixedDriverCm.factorAt (.inl (.inr (.inl WideReachedMainErasureCm.replyPort)))) =
      wideDone (.inr WideReachedMainErasureCm.replyPort) := by
    rw [hReplyEqRaw]
    dsimp only [mNar]
    rw [hMInst, returned_other _ _ _
      (fun k' => by unfold CofinalWideFirstHistoryCm.rawSource CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate; split_ifs <;> nofun)
      (fun k' => by unfold CofinalWideFirstHistoryCm.rawSource CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    unfold CofinalWideUniformDemandAppendCm.write
    rw [ite_eq_right (by nofun)]
    exact hMir0Raw
  have hSrcWide : src CofinalPostNarrowRulesCm.wideSource =
      wideDone (.inr WideReachedMainErasureCm.rulesPort) := by
    have h1 := (postScan2MirroredStore_nonblank_ports d mPrep wideDone loInst hiInst rsInst
      base accCount hMInst).2.2.2.2.2.2.2.2.2.1
    dsimp only [postScan2MirroredStore] at h1
    unfold CofinalNativeMixedReachedCm.mirrored CofinalWidePortsMountCm.write at h1
    rw [ite_eq_left rfl] at h1
    exact h1
  have hMirCert : mMir wideCertPort = wideDone (.inr WideReachedMainErasureCm.certPort) := by
    dsimp only [mMir, postScan2MirroredStore]
    rw [mirrored_other _ _ (by nofun)]
    unfold afterNarrowRecipes afterNarrowRules CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun), hMInst]
    rw [returned_other _ _ _
      (fun k' => by unfold wideCertPort CofinalOddNarrowRunCm.historyPort finishPort publicOrPrivate; split_ifs <;> nofun)
      (fun k' => by unfold wideCertPort CofinalOddNarrowRunCm.narrowPort finishPort publicOrPrivate; split_ifs <;> nofun)]
    unfold CofinalWideUniformDemandAppendCm.write CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    have hCP : wideCertPort = finishPort (.inr (NarrowWideDirectRecoveryCm.directPort (.inr WideReachedMainErasureCm.certPort))) :=
      (hDirInr WideReachedMainErasureCm.certPort).symm
    rw [hCP]
    exact (mWideOfPrep_end mPrep wideDone (.inr WideReachedMainErasureCm.certPort)).symm
  have hWideStoreCert : wideStoreOfMix mMir WideReachedMainErasureCm.certPort =
      wideDone (.inr WideReachedMainErasureCm.certPort) :=
    (Wave3GConcreteGoldenFibreCloseBridgeCm.wideStoreOfMix_certPort mMir).trans hMirCert
  have hFirstMiss : nStoreOfMix mMir NarrowTwoPassCommitCm.firstMiss = latch d.firstBad := by
    have h1 := (postScan2MirroredStore_nonblank_ports d mPrep wideDone loInst hiInst rsInst
      base accCount hMInst).2.2.2.2.2.2.2.2.2.2.2.2 mMir (fun _ _ => rfl)
      NarrowTwoPassCommitCm.firstMiss
    exact h1.trans (returned_oddNarrow_stage4_ports d).2.2.2.2.1
  exact ⟨hMir0Raw, hMir0Ctx, hNarWalk, hNarReply, hSrcWide, hMirCert, hWideStoreCert, hFirstMiss⟩

/-- Port-length bounds on `canonicalBand0` and `canonicalSource0` for `erasureMaxCap_of_exec`! -/
theorem canonicalBand0_source0_len_bounds {N : ℕ}
    (firstLo firstHi M narCertW : ℕ)
    (mainRecs : List (Record N))
    (firstMulti laterMulti : List Multi)
    (hMainW : ∀ r ∈ mainRecs, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ M)
    (hNarCertW : ∀ c ∈ (firstMulti ++ laterMulti).map Multi.certificate,
      width (PrivateCompletionDictionaryCm.record c) ≤ narCertW) :
    (∀ b : LiveDescendantRadixMaskCm.Live,
      (canonicalBand0 firstLo firstHi mainRecs firstMulti laterMulti b).length ≤
        mainRecs.length * (M + 1) +
          ((firstMulti ++ laterMulti).map Multi.certificate).length * (narCertW + 1) + 1) ∧
    (∀ b : WideMainDemandCm.Base,
      (canonicalSource0 firstLo firstHi mainRecs b).length ≤ mainRecs.length * (M + 1)) := by
  have hMainBatch : (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) mainRecs).length ≤
      mainRecs.length * (M + 1) :=
    batch_length _ mainRecs hMainW
  have hFirstCerts : (ReachedNarrowMultiRuleFramesCm.certificates firstMulti).length ≤
      ((firstMulti ++ laterMulti).map Multi.certificate).length * (narCertW + 1) := by
    have h1 := batch_length PrivateCompletionDictionaryCm.record
      (firstMulti.map Multi.certificate)
      (fun c hc => hNarCertW c (by rw [List.map_append]; exact List.mem_append_left _ hc))
    have h2 : (firstMulti.map Multi.certificate).length ≤
        ((firstMulti ++ laterMulti).map Multi.certificate).length := by
      simp [List.length_append]
    simpa only [ReachedNarrowMultiRuleFramesCm.certificates, PrivateCompletionDictionaryCm.frames]
      using h1.trans (Nat.mul_le_mul_right _ h2)
  have hLaterCerts : (ReachedNarrowMultiRuleFramesCm.certificates laterMulti).length ≤
      ((firstMulti ++ laterMulti).map Multi.certificate).length * (narCertW + 1) := by
    have h1 := batch_length PrivateCompletionDictionaryCm.record
      (laterMulti.map Multi.certificate)
      (fun c hc => hNarCertW c (by rw [List.map_append]; exact List.mem_append_right _ hc))
    have h2 : (laterMulti.map Multi.certificate).length ≤
        ((firstMulti ++ laterMulti).map Multi.certificate).length := by
      simp [List.length_append]
    simpa only [ReachedNarrowMultiRuleFramesCm.certificates, PrivateCompletionDictionaryCm.frames]
      using h1.trans (Nat.mul_le_mul_right _ h2)
  refine ⟨fun b => ?_, fun b => ?_⟩
  · unfold canonicalBand0
    split_ifs
    · rw [List.length_reverse]; omega
    · rw [List.length_reverse]; omega
    · unfold latch; split_ifs <;> simp
    · rw [List.length_reverse]; omega
    · simp
  · unfold canonicalSource0
    split_ifs
    · rw [List.length_reverse]; exact hMainBatch
    · simp

end Wave3GConcreteGoldenMasterCloseFinalNeonTopSec4Cm
