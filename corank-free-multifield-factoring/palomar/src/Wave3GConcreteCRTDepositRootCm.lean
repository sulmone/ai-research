/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteAnchorDirectPackageCm
public import Wave3GConcreteCRTDepositCm
public import Wave3GConcreteMultiMixedExecCm
public import Wave3GConcreteMixedWorkBoundsCm
public import Wave3GConcreteNarrowAndSparseClosedCm
public import Wave3GSparseQuotaInstCm
public import Wave3GConcreteEarlyShortcutCm
public import Wave3GConcreteRunsFromLandingCm
public import Wave3GConcreteStages23ExecCm
public import ReachedNarrowCRTSelectedDepositCm
public import ReachedNarrowCRTMemberMountCm
public import ReachedNarrowCRTWideRulesCm
public import CofinalAcceptedPrimitiveFieldCm
public import CofinalOddIndexedColumnRunCm
public import CofinalMainSignedStockTraceCm
public import NarrowErasureRunCm
public import MixedResidentFamilyCm
public import Batteries.Tactic.OpenPrivate
public import PrivateMixedErasureDriverCm
public import CofinalWinningMixedDriverCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all Wave3GRealizedCRTViewCm
import all ReachedNarrowDriverCm
import all CofinalMainSignedSchedulerCm
import all MixedResidentFamilyCm
import all PrivateThenSetupCm
import all CofinalGroupedAndWideCm
import all GroupedAuxAfterMainCm

public section

/-! Bridge the Stage-4 mixed store (`installed fields u` produced by
`Wave3GConcreteMultiMixedExecCm.wide_first_mixed_exec` and
`Wave3GConcreteMixedWorkBoundsCm.native_resume_returned_exact`) when no early
factor was found at Stage 1 / Stage 2 / `scan1` / `scan2` to:
1. `CofinalActualOddRankSurplusCm.Binding` and
   `CofinalOddFieldExtrasRateCm.AcceptedBook` witnesses feeding
   `Wave3GConcreteNarrowAndSparseClosedCm.room_sparse_quota_eventual` to produce
   `CofinalFormedSparseQuotaCm.Quota l.records l.count`;
2. `ReachedNarrowCRTMemberMountCm.Wire` on the mixed store so
   `ReachedNarrowDriverCm.continued` / `ReachedNarrowCRTMemberMountCm.member`
   runs `ReachedNarrowDriverCm.fixedBlock` with explicit `Rate 0` (and general
   `Rate a`) work bounds and connects directly to `native_resume_returned_exact`;
3. `ReachedNarrowCRTSelectedDepositCm.Root` (with `budget := (u * v).size` or
   any fold budget `budget` used by `MultiFieldFoldCm.outcome`) when
   `(DescendantExpandedSparseCm.sparseAnswer ...).isSome = true` and
   `ReachedNarrowDriverCm` did not already emit a proper factor
   (`Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs`). -/

noncomputable section
namespace Wave3GConcreteCRTDepositRootCm

open Filter BitTape BitXCode BitYBackend BitTape.Packing
open NativeMixedLedger (Family FieldSlot slotID)
open NativeInitializedField (Proposal)
open PrivateMixedDriverTailCm (Ledger SolveFit RecoverFit Exit chosen drawBits)
open ReachedNarrowCRTMemberMountCm (Wire)
open ReachedNarrowCRTSelectedDepositCm (Root)
open ReachedNarrowCRTLiveReceiptCm (Published Member)
open ReachedNarrowCRTLiveSquareCm (MainReceipt)
open ReachedNarrowCRTRuleBookCm (Paid)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTPublicCm (Common publicResult)
open ReachedNarrowCRTFieldProductsCm (residue slot_exact selectedField)
open ReachedBandPrivateDriverCm (Bands compactAt tagAt bandFailure erasureBand)
open CofinalWinningDriverCm (Tape receipt canContinue)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open CofinalPublicWinningTailCm (Full)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GRealizedCRTViewCm (FibrePackage)
open Wave3GActualStoreCm (actualStore)
open Wave3GFloorReductionCm (admitOn)
open PrivateChronological (canonPair)
open RamifiedTranslation
open MainInternalChildLoop (Outcome)
open PrivateMixedErasureDriverCm (start)
open CofinalWinningMixedDriverCm (resume)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open scoped Classical BigOperators Polynomial

set_option autoImplicit false
set_option maxRecDepth 40500
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 180000

/-! ## Section 1. Odd Rank Surplus `Binding`, `AcceptedBook`, and Sparse `Quota` -/

/-- Build a `CofinalOddPeeledColumnWeightCm.Geometry` directly from an accepted
`NativeInitializedField.Proposal N n` whose sampled form has unit content and
whose leading coefficient divides `bad ≠ 0`. -/
@[expose] def geometryOfProposal {N n : ℕ} (P : Proposal N n)
    (primitive : PhysicalFieldSetup.content P.form = 1)
    (bad : ℤ) (badNonzero : bad ≠ 0) (leading : P.A ∣ bad) :
    CofinalOddPeeledColumnWeightCm.Geometry where
  degree := n + 2
  F := P.form
  primitive := primitive
  lead := P.leading_ne_zero
  bad := bad
  badNonzero := badNonzero
  leading := leading
  probes := NativeProbeIdealField.count P

/-- Build a `CofinalOddFieldExtrasRateCm.AcceptedBook` witness for
`geometryOfProposal` from the degree room `2 * (n + 2) ≤ N.size` and
coefficient height bound `∀ i, (P.form i).natAbs ≤ N`. -/
@[expose] def acceptedBookOfProposal {N n : ℕ} (P : Proposal N n)
    (primitive : PhysicalFieldSetup.content P.form = 1)
    (bad : ℤ) (badNonzero : bad ≠ 0) (leading : P.A ∣ bad)
    (room : 2 * (n + 2) ≤ N.size)
    (height : ∀ i, (P.form i).natAbs ≤ N) :
    CofinalOddFieldExtrasRateCm.AcceptedBook N
      (geometryOfProposal P primitive bad badNonzero leading) where
  n := n
  field := P
  exactDegree := rfl
  exactBook := rfl
  room := room
  height := height

/-- Extract `PhysicalFieldSetup.content P.form = 1` from an accepted rough setup
packet `RoughInitializedSetupPacket.finish base (.row (Q, r)) coefficients = .row a`
whose printed form matches `P.form`, yielding an `AcceptedBook`. -/
@[expose] def acceptedBook_of_rough_finish {N n : ℕ} [NeZero N] [Nontrivial (ZMod N)]
    (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ)
    (coefficients : List (Option ℤ)) {a : RoughInitializedSetupPacket.Accepted n}
    (written : RoughInitializedSetupPacket.finish (N := N) base (.row (Q, r))
      coefficients = .row a)
    (P : Proposal N n) (hForm : P.form = a.field)
    (bad : ℤ) (badNonzero : bad ≠ 0) (leading : P.A ∣ bad)
    (room : 2 * (n + 2) ≤ N.size)
    (height : ∀ i, (P.form i).natAbs ≤ N) :
    CofinalOddFieldExtrasRateCm.AcceptedBook N
      (geometryOfProposal P
        (by rw [hForm]; exact (CofinalAcceptedPrimitiveFieldCm.guards base Q r coefficients written).1)
        bad badNonzero leading) :=
  acceptedBookOfProposal P
    (by rw [hForm]; exact (CofinalAcceptedPrimitiveFieldCm.guards base Q r coefficients written).1)
    bad badNonzero leading room height

/-- Every `GoodRows` public archive list automatically satisfies
`SelectedPeeledParityCm.ArchiveOnly` on each entry. -/
theorem archiveOnly_of_goodRows {xs : List CorrectedPrivateSurveyCm.Public}
    (hgood : CofinalNativeCorrectedArchivesCm.GoodRows xs) :
    ∀ r ∈ xs, SelectedPeeledParityCm.ArchiveOnly r := by
  intro r hr
  have hg := hgood r hr
  cases r with
  | terminal _ _ _ => exact True.intro
  | archive req B fit =>
    obtain ⟨w, rfl⟩ := hg
    exact CorrectedArchiveFrameCm.archive_only w

/-- Assemble per-row `CofinalActualOddColumnSupportCm.RowEvidence` on the
Stage-4 mixed store from the Main/Wide terminal cancellations and the
ordered rational book coverage. -/
theorem rowEvidence_of_mixed {N W : ℕ}
    (l : Ledger N) (hField0 : l.windows.field = 0)
    (F : CofinalActualOddColumnSupportCm.Fields) (Y A : ℕ)
    {wideMount : RelaxedDispatchCm.Mount N}
    (wideReady : WideDirectCoefficientCm.Ready wideMount W)
    (wideGeom : RelaxedTerminalParityCm.Geometry wideMount)
    (wideLead : wideMount.field.F (Fin.last wideMount.field.d) ∣ wideMount.field.bad)
    (hWideBase : wideMount.field.S.base ≤ Y)
    (hWideBad : F.wide.bad = wideMount.field.bad)
    (ps : List ℕ) (b : WideReachedQueueBookCm.Book wideMount ps)
    (ordinal : ℕ)
    (wideRead : l.resident.wide =
      WideReachedQueueArchiveCm.rules
        (WideReachedQueueArchiveCm.items 1 ordinal ps
          (WideReachedQueueBookCm.outcome wideMount ps b)))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (narrowRead : l.resident.narrow =
      ReachedNarrowMultiRuleFramesCm.rules l.resident.probes.base ms)
    (numbered : l.original.map InitialMainSignedLedgerCm.ReachedRow.index =
      List.range' 0 l.original.length)
    (stock : ∀ v ∈ l.original,
      CofinalMainStockReceiptCm.StockRecord
        (FifthOwnRationalPopulation.rationalCutoff N) v.answer)
    (seenMask : l.resident.erasure WideQualifiedMaskCm.maskPort =
      BitTape.bits (SuccessfulDescendantMaskCm.mask
        (CofinalActualBookRationalOrderCm.mainRecords l)
        (WideCompletionGateCm.qualified l.report
          (WideReachedQueueArchiveCm.certificates
            (WideReachedQueueArchiveCm.items 1 ordinal ps
              (WideReachedQueueBookCm.outcome wideMount ps b)))
          (ms.map ReachedNarrowMultiRuleFramesCm.Multi.certificate))
        Y (FifthOwnRationalPopulation.rationalCutoff N)))
    (ordered : PairedBandRuleSemanticsCm.OrderedCoverage Y
      (WideCompletionGateCm.eligible l.report l.resident.wide ++ l.resident.narrow))
    {r : ReachedMixedLedgerCm.Ready (N := N) l.resident l.windows.field l.report l.peelLimit}
    (retained : r ∈ l.retained)
    (data : PrivateWordProduct.Records)
    (received : r.source.answer = .row data)
    (mainAbove : ∀ (p : ℕ) (s : ZMod p), p.Prime → Y < p → ¬ (p : ℤ) ∣ F.main.bad →
      ∀ rec ∈ data, MainWordIdealParity.word rec.2 p s = 0)
    (mainChecks : CofinalOddPeeledColumnWeightCm.TerminalChecks r 0 F.main)
    (wideChecks : CofinalOddPeeledColumnWeightCm.TerminalChecks r 1 F.wide)
    (initialBelow : CofinalOddPeeledColumnWeightCm.Below r.signed.entries)
    (wideBelow : ∀ x ∈ WideCompletionGateCm.eligible l.report l.resident.wide,
      CofinalOddPeeledColumnWeightCm.Below x.2)
    (origPrimes : ∀ e ∈ r.signed.entries, CofinalLiveRationalFrontierCm.PrimeKey e.1)
    (replPrimes : ∀ x ∈ WideCompletionGateCm.eligible l.report l.resident.wide ++ l.resident.narrow,
      ∀ e ∈ x.2, CofinalLiveRationalFrontierCm.PrimeKey e.1)
    (denomLive : ∀ i z, (Sum.inl (.denominator i), z) ∈
      (OrderedPhysicalPeelCm.peeled r.signed
        (WideCompletionGateCm.eligible l.report l.resident.wide ++ l.resident.narrow)).entries →
      i ∈ F.live)
    (directProbes : ∀ (a : ExpandedSignedSplitCm.SignedAtom)
      (m : MainExpandedFlagsCm.Mounted l.resident.probes.mixed a),
      a ∈ ExpandedSignedSplitCm.atomPart
        (OrderedPhysicalPeelCm.peeled r.signed
          (WideCompletionGateCm.eligible l.report l.resident.wide ++ l.resident.narrow)).entries →
      a.1.field < 2 →
      m.input.source.count ≤ (F.terminal a.1.field).probes)
    (narrowArchive : ∀ (a : ExpandedSignedSplitCm.SignedAtom)
      (m : MixedExpandedFlagsCm.Narrow l.resident.probes a)
      (req : CorrectedArchiveFrameCm.Request),
      a ∈ ExpandedSignedSplitCm.atomPart
        (OrderedPhysicalPeelCm.peeled r.signed
          (WideCompletionGateCm.eligible l.report l.resident.wide ++ l.resident.narrow)).entries →
      m.request = CorrectedArchiveFrameCm.request req →
      req.archive.field ∈ F.narrowFields ∧
        MainReturnedNormFactors.ValidNorm (F.narrowField req.archive.field).F
          (CofinalNarrowIdealCoverCm.fullAtom req) ∧
        req.count ≤ (F.narrowField req.archive.field).probes) :
    CofinalActualOddColumnSupportCm.RowEvidence F Y A r := by
  have hMainRec := CofinalMainSignedStockTraceCm.installed_from_mask l
    (WideReachedQueueArchiveCm.certificates
      (WideReachedQueueArchiveCm.items 1 ordinal ps
        (WideReachedQueueBookCm.outcome wideMount ps b)))
    (ms.map ReachedNarrowMultiRuleFramesCm.Multi.certificate)
    numbered stock seenMask
  have hRatStart := CofinalActualBookRationalOrderCm.original l
    (WideReachedQueueArchiveCm.items 1 ordinal ps
      (WideReachedQueueBookCm.outcome wideMount ps b))
    ms hMainRec wideRead narrowRead r retained
  let r0 : ReachedMixedLedgerCm.Ready (N := N) l.resident 0 l.report l.peelLimit :=
    { r with valid := hField0 ▸ r.valid }
  have hMainZero : ∀ (p : ℕ) (s : ZMod p), p.Prime → Y < p → ¬ (p : ℤ) ∣ F.main.bad →
      CofinalSignedWordIdealWeightCm.weight 0 p s r.signed.entries = 0 := by
    intro p s hp hYp hnbad
    exact CofinalNativeTerminalCancellationCm.main_word r0 data received 0 p s
      (fun _ => mainAbove p s hp hYp hnbad)
  have hMainWideZero : ∀ (p : ℕ) (s : ZMod p), p.Prime → Y < p → ¬ (p : ℤ) ∣ F.main.bad →
      ∀ x ∈ WideCompletionGateCm.eligible l.report l.resident.wide,
        CofinalSignedWordIdealWeightCm.weight 0 p s x.2 = 0 := by
    intro p s _ _ _
    rw [wideRead]
    exact CofinalNativeTerminalCancellationCm.wide_rules wideReady wideGeom wideLead
      ps b ordinal l.report 0 p s (fun h => by cases h)
  have hWideMainZero : ∀ (p : ℕ) (s : ZMod p), p.Prime → Y < p → ¬ (p : ℤ) ∣ F.wide.bad →
      CofinalSignedWordIdealWeightCm.weight 1 p s r.signed.entries = 0 := by
    intro p s _ _ _
    exact CofinalNativeTerminalCancellationCm.main_word r0 data received 1 p s
      (fun h => by cases h)
  have hWideZero : ∀ (p : ℕ) (s : ZMod p), p.Prime → Y < p → ¬ (p : ℤ) ∣ F.wide.bad →
      ∀ x ∈ WideCompletionGateCm.eligible l.report l.resident.wide,
        CofinalSignedWordIdealWeightCm.weight 1 p s x.2 = 0 := by
    intro p s hp hYp hnbad
    rw [wideRead]
    rw [hWideBad] at hnbad
    exact CofinalNativeTerminalCancellationCm.wide_rules wideReady wideGeom wideLead
      ps b ordinal l.report 1 p s (fun _ => ⟨hp, Nat.lt_of_le_of_lt hWideBase hYp, hnbad⟩)
  exact {
    main := ⟨mainChecks, hMainZero, hMainWideZero⟩
    wide := ⟨wideChecks, hWideMainZero, hWideZero⟩
    initial := initialBelow
    wideFields := wideBelow
    rationalStart := hRatStart
    rationalOrder := ordered
    originalPrimes := origPrimes
    replacementPrimes := replPrimes
    denominator := denomLive
    directProbes := directProbes
    narrowArchive := narrowArchive
  }

/-- Build `CofinalActualOddRankSurplusCm.Binding` from the Stage-4 mixed store
archive book (`GoodRows`), indexed multi-rule certificates (`first ++ later`),
and per-row `RowEvidence`. -/
@[expose] def bindingOfMixedStore {N : ℕ}
    (l : Ledger N) (F : CofinalActualOddColumnSupportCm.Fields) (Y A : ℕ)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive)
    (first later : List ReachedNarrowMultiRuleFramesCm.Multi)
    (order : l.resident.probes.archive.map PairedBandOrdinalCm.archiveAt =
      ((first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).map some)
    (stop : l.resident.probes.wideBase =
      l.resident.probes.base +
        ((first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length)
    (typed : ∀ a ∈ (first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives,
      2 ≤ a.field)
    (shells : ∀ m ∈ first ++ later, CofinalOddIndexedColumnRunCm.Raw A m)
    (rulesRead : l.resident.narrow =
      ReachedNarrowMultiRuleFramesCm.rules l.resident.probes.base (first ++ later))
    (rows : ∀ r ∈ l.retained, CofinalActualOddColumnSupportCm.RowEvidence F Y A r) :
    CofinalActualOddRankSurplusCm.Binding l F Y A where
  book := CofinalNativeCorrectedArchivesCm.resident l.resident.probes goodRows
  certificates := first ++ later
  actual := CofinalOddIndexedColumnRunCm.run
    (CofinalOddIndexedColumnRunCm.actual_access l.resident.probes (first ++ later)
      (CofinalNativeCorrectedArchivesCm.resident l.resident.probes goodRows)
      order stop typed)
    shells
  rulesRead := rulesRead
  rows := rows

/-- Feed the Stage-4 `Binding` and `AcceptedBook` witnesses into
`Wave3GConcreteNarrowAndSparseClosedCm.room_sparse_quota_eventual` to produce
`CofinalFormedSparseQuotaCm.Quota (l N x).records (l N x).count` eventually. -/
theorem mixed_store_sparse_quota_eventual {X : ℕ → Type} {target : ℝ} {g : ℕ}
    (room : CofinalGeneratedRoomCm.Room target g)
    (column privateRates : Parameters)
    (colEq : RationalBandSpecsCm.value column.base = room.common)
    (marginBase : (RationalBandSpecsCm.value column.base : ℝ) <
      RationalBandSpecsCm.value privateRates.base)
    (l : ∀ N, X N → Ledger N)
    (F : ∀ N, X N → CofinalActualOddColumnSupportCm.Fields)
    (badCap : Cost X) (badRate : Rate 0 badCap)
    (fieldsRate : Rate (room.auxiliaryCount : ℝ)
      (fun N x => (F N x).narrowFields.card))
    (books : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      64 ≤ N.size ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (F N x).main) ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (F N x).wide) ∧
      (∀ j ∈ (F N x).narrowFields,
        Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N ((F N x).narrowField j))) ∧
      (F N x).main.bad.natAbs.size ≤ badCap N x ∧
      (F N x).wide.bad.natAbs.size ≤ badCap N x ∧
      (∀ j ∈ (F N x).narrowFields,
        ((F N x).narrowField j).bad.natAbs.size ≤ badCap N x))
    (mixedBindings : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      CofinalNativeCorrectedArchivesCm.GoodRows (l N x).resident.probes.archive ∧
      ∃ first later : List ReachedNarrowMultiRuleFramesCm.Multi,
        (l N x).resident.probes.archive.map PairedBandOrdinalCm.archiveAt =
          ((first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).map some ∧
        (l N x).resident.probes.wideBase =
          (l N x).resident.probes.base +
            ((first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length ∧
        (∀ a ∈ (first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives,
          2 ≤ a.field) ∧
        (∀ m ∈ first ++ later,
          CofinalOddIndexedColumnRunCm.Raw
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N) m) ∧
        (l N x).resident.narrow =
          ReachedNarrowMultiRuleFramesCm.rules (l N x).resident.probes.base (first ++ later) ∧
        (∀ r ∈ (l N x).retained,
          CofinalActualOddColumnSupportCm.RowEvidence (F N x)
            (LatePrivateCutoffs.units (B column) N)
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N) r))
    (mainDeg : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (F N x).main.poly.natDegree ≤ ActualFieldDegree.degree (83 / 100) N)
    (wideDeg : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (F N x).wide.poly.natDegree ≤
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N)
    (retained : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      32 * LatePrivateCutoffs.units (B privateRates) N ≤ (l N x).count) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      CofinalFormedSparseQuotaCm.Quota (l N x).records (l N x).count := by
  have physical : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Nonempty (CofinalActualOddRankSurplusCm.Binding (l N x) (F N x)
        (LatePrivateCutoffs.units (B column) N)
        (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N)) := by
    filter_upwards [mixedBindings] with N hN x
    obtain ⟨hgood, first, later, hord, hstop, htyp, hshells, hrules, hrows⟩ := hN x
    exact ⟨bindingOfMixedStore (l N x) (F N x) _ _ hgood first later
      hord hstop htyp hshells hrules hrows⟩
  exact Wave3GConcreteNarrowAndSparseClosedCm.room_sparse_quota_eventual
    room column privateRates colEq marginBase l F badCap badRate fieldsRate
    books physical mainDeg wideDeg retained

/-! ## Section 2. `ReachedNarrowCRTMemberMountCm.Wire`, Explicit `Rate 0` Work Bounds & Resume -/

/-- Exact column-call fee produced by `MixedResidentFamilyCm.ready` for a mixed
family with `k` narrow fields, core call bound `C`, and probe-count cap `B`. -/
@[expose] def wireColumns (k C B : ℕ) : ℕ :=
  MixedFamilyRouteCm.routeFee k C +
    (BitYProbeCount.access (k + 2) + 15 + BitYProbeCount.access B)

/-- `BitYProbeCount.access` preserves `Rate 0`. -/
theorem probe_access_rate_zero {X : ℕ → Type} {m : Cost X} (hm : Rate 0 m) :
    Rate 0 (fun N x => BitYProbeCount.access (m N x)) := by
  have hFactor : Rate 0 (fun N x => 15 * (m N x).size + 30) :=
    ((Rate.c 15).left hm.size).add (Rate.c 30)
  exact (hm.right hFactor).mono (Eventually.of_forall fun _ _ => le_rfl)

/-- `wireColumns` has `Rate 0` whenever the field count `k`, core fee `C`, and
probe cap `B` have `Rate 0`. -/
theorem wireColumns_rate_zero {X : ℕ → Type} {k C B : Cost X}
    (hk : Rate 0 k) (hC : Rate 0 C) (hB : Rate 0 B) :
    Rate 0 (fun N x => wireColumns (k N x) (C N x) (B N x)) := by
  have hk2 : Rate 0 (fun N x => k N x + 2) := hk.add (Rate.c 2)
  have hRoute : Rate 0 (fun N x => MixedFamilyRouteCm.routeFee (k N x) (C N x)) :=
    (hC.add ((Rate.c 45).left hk2.size)).add (Rate.c 65)
  have hAccK := probe_access_rate_zero hk2
  have hAccB := probe_access_rate_zero hB
  exact (hRoute.add ((hAccK.add (Rate.c 15)).add hAccB)).mono
    (Eventually.of_forall fun _ _ => le_rfl)

/-- Construct `ReachedNarrowCRTMemberMountCm.Wire` on the post-install mixed
store (`NarrowErasureRunCm.bandOf n oldBand`), wiring `BitYFlag.Ready` directly
from `MixedResidentFamilyCm.ready` when supplied or any `BitYFlag.Ready` witness. -/
@[expose] def wireOfMixedStore {N k : ℕ} [NeZero N]
    (F : Family N k) (f : T) (big : 1 < N)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (scratch : ReachedRecoverStageCm.Scratch)
    (n : Store NarrowErasureInputsCm.Narrow Cell)
    (oldBand : Store Bands Cell)
    (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell)
    (wideStore : Store NarrowWideFactorMountCm.Wide Cell)
    (first later : List PrivateCompletionMaskCm.Certificate)
    (eraseCost columns solverLimit recoveryLimit : ℕ)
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
    (ready : BitYFlag.Ready F f columns)
    (solveFits : SolveFit l solverLimit)
    (recoverFits : RecoverFit l p slots big recoveryLimit) :
    Wire F f big l p slots where
  scratch := scratch
  band := NarrowErasureRunCm.bandOf n oldBand
  mask := mask
  requests := requests
  wide := wideStore WideReachedMainErasureCm.certPort
  firstMiss := n NarrowTwoPassCommitCm.firstMiss
  first := first
  later := later
  eraseCost := eraseCost
  clear := by
    have h1 : ReachedBandPrivateDriverCm.bandFailure ≠
        .inl PrivateSeededPairedBandsCm.firstKeyPort := by nofun
    have h2 : ReachedBandPrivateDriverCm.bandFailure ≠
        .inl PrivateSeededPairedBandsCm.laterKeyPort := by nofun
    simp [NarrowErasureRunCm.bandOf, h1, h2, clear]
  readFirst := by simp [NarrowErasureRunCm.bandOf, readFirst]
  readLater := by
    have h1 : (.inl PrivateSeededPairedBandsCm.laterKeyPort : Bands) ≠
        .inl PrivateSeededPairedBandsCm.firstKeyPort := by nofun
    simp [NarrowErasureRunCm.bandOf, h1, readLater]
  sameBand := sameBand
  keptBand := keptBand
  erased := erased
  columns := columns
  solverLimit := solverLimit
  recoveryLimit := recoveryLimit
  ready := ready
  solveFits := solveFits
  recoverFits := recoverFits

/-- The pre-resume `NarrowWideFactorMountCm.Base` store sitting on the Stage-4
mixed tape before `NarrowErasureInputsCm.block` copies the narrow/wide
certificates into the driver ports. -/
@[expose] def preResumeBase {N k : ℕ} [NeZero N]
    {F : Family N k} {f : T}
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (scratch : ReachedRecoverStageCm.Scratch)
    (n : Store NarrowErasureInputsCm.Narrow Cell)
    (wideStore : Store NarrowWideFactorMountCm.Wide Cell)
    (oldBand : Store Bands Cell)
    (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell)
    (seed : ZMod N) (q : ℕ) : Store NarrowWideFactorMountCm.Base Cell :=
  let s := PrivateMixedLiveEchoCm.waiting p scratch seed slots
  let driver := start l s q (fun _ => []) (fun _ => [])
  NarrowErasureInputsCm.bank n wideStore
    (ReachedNarrowCertificatesCm.place oldBand mask requests [] [] [] [] driver)

/-- After `NarrowErasureInputsCm.installed` copies the certificates into
`preResumeBase`, its `CofinalNativeResumeCm.tailView` is definitionally equal
to `(wireOfMixedStore ...).input seed q`, and all five destination logs in
`preResumeBase` start empty when `oldBand` has empty key/failure ports. -/
theorem tailView_installed_eq_wire_input {N k : ℕ} [NeZero N]
    {F : Family N k} {f : T} {big : 1 < N}
    {l : Ledger N} {p : PrivateMixedRationalTailCm.Caps}
    {slots : List (ResidentRecipeQueueCm.Source N k F f)}
    (scratch : ReachedRecoverStageCm.Scratch)
    (n : Store NarrowErasureInputsCm.Narrow Cell)
    (oldBand : Store Bands Cell)
    (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell)
    (wideStore : Store NarrowWideFactorMountCm.Wide Cell)
    (first later : List PrivateCompletionMaskCm.Certificate)
    (eraseCost columns solverLimit recoveryLimit : ℕ)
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
    (ready : BitYFlag.Ready F f columns)
    (solveFits : SolveFit l solverLimit)
    (recoverFits : RecoverFit l p slots big recoveryLimit)
    (blankFirst : oldBand (.inl PrivateSeededPairedBandsCm.firstKeyPort) = [])
    (blankLater : oldBand (.inl PrivateSeededPairedBandsCm.laterKeyPort) = [])
    (blankFail : oldBand bandFailure = [])
    (seed : ZMod N) (q : ℕ) :
    let b := preResumeBase l p slots scratch n wideStore oldBand mask requests seed q
    let w := wireOfMixedStore F f big l p slots scratch n oldBand mask requests wideStore
      first later eraseCost columns solverLimit recoveryLimit clear readFirst readLater
      sameBand keptBand erased ready solveFits recoverFits
    b NarrowErasureInputsCm.firstLog = [] ∧
    b NarrowErasureInputsCm.laterLog = [] ∧
    b NarrowErasureInputsCm.firstLatch = [] ∧
    b NarrowErasureInputsCm.laterLatch = [] ∧
    b NarrowErasureInputsCm.wideLog = [] ∧
    CofinalNativeResumeCm.tailView
      (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort) =
      w.input seed q := by
  intro b w
  have hData := NarrowErasureRunCm.data n wideStore WideReachedMainErasureCm.certPort
    oldBand mask requests
    (start l (PrivateMixedLiveEchoCm.waiting p scratch seed slots) q (fun _ => []) (fun _ => []))
  refine ⟨blankFirst, blankLater, rfl, blankFail, rfl, ?_⟩
  change CofinalNativeResumeCm.tailView
    (NarrowErasureInputsCm.installed
      (NarrowErasureInputsCm.bank n wideStore
        (ReachedNarrowCertificatesCm.place oldBand mask requests [] [] [] [] _))
      WideReachedMainErasureCm.certPort) = w.input seed q
  rw [hData]
  rfl

/-- Explicit `Rate 0` bound for `Wave3GConcreteMultiMixedExecCm.preWorkBound`
when `room`, `ruleCount`, and `fields` have `Rate 0` (and general `Rate a`
when `ruleCount` and `fields` have `Rate a` and `room` has `Rate 0`). -/
theorem preWorkBound_rate {X : ℕ → Type} {a : ℝ} {room ruleCount fields : Cost X}
    (hRoom : Rate 0 room) (hRules : Rate a ruleCount) (hFields : Rate a fields) :
    Rate a (fun N x =>
      Wave3GConcreteMultiMixedExecCm.preWorkBound (room N x) (ruleCount N x) (fields N x)) := by
  have hOneA : Rate (X := X) a (fun _ _ => (1 : ℕ)) := (Rate.c (X := X) 1).widen hRules.sign
  have hTerm1 : Rate a (fun N x => (room N x + 1) * (ruleCount N x + 1)) :=
    (hRoom.add (Rate.c 1)).left (hRules.add hOneA)
  have hTerm2 : Rate a (fun N x => 3 * (fields N x + 1)) :=
    (Rate.c 3).left (hFields.add hOneA)
  have hTerm3 : Rate a (fun N x => 2 * fields N x) := (Rate.c 2).left hFields
  exact (((hTerm1.add hTerm2).add hTerm3).add ((Rate.c 16).widen hRules.sign)).mono
    (Eventually.of_forall fun _ _ => by
      unfold Wave3GConcreteMultiMixedExecCm.preWorkBound; omega)

theorem preWorkBound_rate_zero {X : ℕ → Type} {room ruleCount fields : Cost X}
    (hRoom : Rate 0 room) (hRules : Rate 0 ruleCount) (hFields : Rate 0 fields) :
    Rate 0 (fun N x =>
      Wave3GConcreteMultiMixedExecCm.preWorkBound (room N x) (ruleCount N x) (fields N x)) :=
  preWorkBound_rate hRoom hRules hFields

/-- Explicit `Rate a` (and `Rate 0` at `a = 0`) work bound for
`Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound`. -/
theorem wideFirstMixedWorkBound_rate_of {X : ℕ → Type} {a : ℝ}
    (source : ∀ N, X N → Store Tape Cell) {firstWork work : Cost X}
    (hFirst : Rate a firstWork)
    (hWide : Rate a (fun N x => ((source N x) CofinalPostNarrowRulesCm.wideSource).length))
    (hWork : Rate a work) :
    Rate a (fun N x =>
      Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
        (source N x) (firstWork N x) (work N x)) := by
  have hMir : Rate a (fun N x =>
      Wave3GConcreteMultiMixedExecCm.mirrorWorkBound (source N x)) :=
    (((Rate.c 3).left hWide).add ((Rate.c 4).widen hFirst.sign)).mono
      (Eventually.of_forall fun _ _ => by
        unfold Wave3GConcreteMultiMixedExecCm.mirrorWorkBound; omega)
  have hMix : Rate a (fun N x =>
      Wave3GConcreteMultiMixedExecCm.mixedWorkBound (work N x)) :=
    (((Rate.c 2).left hWork).add ((Rate.c 2).widen hFirst.sign)).mono
      (Eventually.of_forall fun _ _ => by
        unfold Wave3GConcreteMultiMixedExecCm.mixedWorkBound; omega)
  have hOne : Rate (X := X) a (fun _ _ => (1 : ℕ)) := (Rate.c (X := X) 1).widen hFirst.sign
  exact (((hFirst.add hOne).add hMir).add hOne).add hMix |>.mono
    (Eventually.of_forall fun _ _ => by
      unfold Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound; omega)

theorem wideFirstMixedWorkBound_rate_zero {X : ℕ → Type}
    (source : ∀ N, X N → Store Tape Cell) {firstWork work : Cost X}
    (hFirst : Rate 0 firstWork)
    (hWide : Rate 0 (fun N x => ((source N x) CofinalPostNarrowRulesCm.wideSource).length))
    (hWork : Rate 0 work) :
    Rate 0 (fun N x =>
      Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
        (source N x) (firstWork N x) (work N x)) :=
  wideFirstMixedWorkBound_rate_of source hFirst hWide hWork

/-- Explicit `Rate a` (and `Rate 0` at `a = 0`) bound for the Stage-4 resume
work `copyWorkBound WideReachedMainErasureCm.certPort b + 1 + driverWork`
produced by `Wave3GConcreteMixedWorkBoundsCm.native_resume_returned_exact`. -/
theorem resume_work_rate {X : ℕ → Type} {a : ℝ}
    (b : ∀ N, X N → Store NarrowWideFactorMountCm.Base Cell)
    {cap driverWork : Cost X}
    (hCap : Rate a cap)
    (hDriver : Rate a driverWork)
    (hCopies : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ((b N x) (.inl NarrowTwoPassCommitCm.firstKeys)).length ≤ cap N x ∧
      ((b N x) (.inl NarrowTwoPassCommitCm.laterKeys)).length ≤ cap N x ∧
      ((b N x) (.inl NarrowTwoPassCommitCm.firstMiss)).length ≤ cap N x ∧
      ((b N x) (.inl NarrowTwoPassCommitCm.laterMiss)).length ≤ cap N x ∧
      ((b N x) (.inr (.inl WideReachedMainErasureCm.certPort))).length ≤ cap N x) :
    Rate a (fun N x =>
      Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
        WideReachedMainErasureCm.certPort (b N x) + 1 + driverWork N x) := by
  have hBound : Rate a (fun N x => 15 * cap N x + 25 + driverWork N x) :=
    (((Rate.c 15).left hCap).add ((Rate.c 25).widen hCap.sign)).add hDriver
  refine hBound.mono ?_
  filter_upwards [hCopies] with N hN x
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN x
  have hCopy := Wave3GConcreteMixedWorkBoundsCm.copyWorkBound_rate
    WideReachedMainErasureCm.certPort (b N x) (cap N x) h1 h2 h3 h4 h5
  omega

theorem resume_work_rate_zero {X : ℕ → Type}
    (b : ∀ N, X N → Store NarrowWideFactorMountCm.Base Cell)
    {cap driverWork : Cost X}
    (hCap : Rate 0 cap)
    (hDriver : Rate 0 driverWork)
    (hCopies : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ((b N x) (.inl NarrowTwoPassCommitCm.firstKeys)).length ≤ cap N x ∧
      ((b N x) (.inl NarrowTwoPassCommitCm.laterKeys)).length ≤ cap N x ∧
      ((b N x) (.inl NarrowTwoPassCommitCm.firstMiss)).length ≤ cap N x ∧
      ((b N x) (.inl NarrowTwoPassCommitCm.laterMiss)).length ≤ cap N x ∧
      ((b N x) (.inr (.inl WideReachedMainErasureCm.certPort))).length ≤ cap N x) :
    Rate 0 (fun N x =>
      Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
        WideReachedMainErasureCm.certPort (b N x) + 1 + driverWork N x) :=
  resume_work_rate b hCap hDriver hCopies

/-- Run `ReachedNarrowDriverCm.fixedBlock` via `ReachedNarrowDriverCm.continued`
from `w : Wire F f big l p slots` (`w.input seed q`), producing:
1. `ReachedNarrowDriverCm.fixedBlock.Exec (w.input seed q) out coins work`,
2. `Published` via `ReachedNarrowCRTMemberMountCm.published`,
3. exact `resume.Exec` via `Wave3GConcreteMixedWorkBoundsCm.native_resume_returned_exact`
   writing `Compact.output N (chosen l p budget q positive seed slots fair cursor).answer`
   to the public Compact ports! -/
theorem wire_driver_and_resume_exec {N k : ℕ} [NeZero N]
    {F : Family N k} {f : T} {big : 1 < N}
    {l : Ledger N} {p : PrivateMixedRationalTailCm.Caps}
    {slots : List (ResidentRecipeQueueCm.Source N k F f)}
    (w : Wire F f big l p slots)
    (budget q : ℕ) (positive : 0 < q) (seed : ZMod N)
    (fair : Stream) (cursor : ℕ)
    (mMix : Store Tape Cell)
    (b : Store NarrowWideFactorMountCm.Base Cell)
    (scanScratch : Store Walk.Port Cell)
    (before : CofinalNativeResumeCm.view mMix = NarrowWideFactorMountCm.bank b scanScratch)
    (firstLog : b NarrowErasureInputsCm.firstLog = [])
    (laterLog : b NarrowErasureInputsCm.laterLog = [])
    (firstMiss : b NarrowErasureInputsCm.firstLatch = [])
    (laterMiss : b NarrowErasureInputsCm.laterLatch = [])
    (wideLog : b NarrowErasureInputsCm.wideLog = [])
    (hInput : CofinalNativeResumeCm.tailView
      (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort) =
      w.input seed q) :
    let outcome := chosen l p budget q positive seed slots fair cursor
    let coins := drawBits l q fair cursor
    ∃ (out : Store ReachedBandPrivateDriverCm.Tape Cell) (driverWork : ℕ),
      let done := CofinalNativeResumeCm.installed mMix
        (CofinalNativeResumeCm.tailOut
          (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort)
          scanScratch out)
      ReachedNarrowDriverCm.fixedBlock.Exec (w.input seed q) out coins driverWork ∧
      Draw.Covers fair cursor coins ∧
      out tagAt = [outcome.tag] ∧
      (∀ i, out (compactAt i) = Compact.output N outcome.answer i) ∧
      (∀ d, outcome.answer = some d → BitXHeap.Safe N d) ∧
      Nonempty (Published F f big l p budget q positive seed slots fair cursor out) ∧
      resume.Exec mMix done coins
        (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
          WideReachedMainErasureCm.certPort b + 1 + driverWork) ∧
      (∀ i, done (.inl i) = Compact.output N outcome.answer i) := by
  intro outcome coins
  obtain ⟨out, driverWork, ran, covered, tag, compactProof, _, safe⟩ :=
    ReachedNarrowDriverCm.continued big F f l p seed w.scratch slots budget q
      w.solverLimit w.recoveryLimit positive fair cursor w.band w.mask w.requests
      w.wide w.firstMiss w.first w.later w.clear w.readFirst w.readLater
      w.sameBand w.keptBand w.erased w.ready w.solveFits w.recoverFits
  have ranFixed : ReachedNarrowDriverCm.fixedBlock.Exec (w.input seed q) out coins driverWork :=
    ran
  have hPub := ReachedNarrowCRTMemberMountCm.published w budget q positive seed fair cursor
    ranFixed covered
  have ranTail : ReachedNarrowDriverCm.fixedBlock.Exec
      (CofinalNativeResumeCm.tailView
        (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort))
      out coins driverWork := by
    rw [hInput]
    exact ranFixed
  obtain ⟨hRes, hDonePub⟩ :=
    Wave3GConcreteMixedWorkBoundsCm.native_resume_returned_exact
      before firstLog laterLog firstMiss laterMiss wideLog ranTail compactProof
  exact ⟨out, driverWork, ranFixed, covered, tag, compactProof, safe, hPub, hRes, hDonePub⟩

/-- Lift `wire_driver_and_resume_exec` to `ReachedNarrowCRTMemberMountCm.member`
on a composite modulus `u * v` for any fibre element `t : Fibre startClass ends`. -/
theorem wire_member_and_resume_exec {u v rawCount k : ℕ}
    [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {ends : Fin rawCount → Classes u v} {startClass : Classes u v}
    (t : Fibre startClass ends) (address : ℕ → ℕ)
    (reference ledger : Ledger (u * v))
    {F : Family (u * v) k} {body : T} {large : 1 < u * v}
    {caps : PrivateMixedRationalTailCm.Caps}
    {slots : List (ResidentRecipeQueueCm.Source (u * v) k F body)}
    (w : Wire F body large ledger caps slots)
    (budget q : ℕ) (positive : 0 < q)
    (commonFair fair : Stream) (commonCursor cursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair)
    (same : Common reference ledger)
    (original : Aligned startClass t address ledger)
    (mMix : Store Tape Cell)
    (b : Store NarrowWideFactorMountCm.Base Cell)
    (scanScratch : Store Walk.Port Cell)
    (before : CofinalNativeResumeCm.view mMix = NarrowWideFactorMountCm.bank b scanScratch)
    (firstLog : b NarrowErasureInputsCm.firstLog = [])
    (laterLog : b NarrowErasureInputsCm.laterLog = [])
    (firstMiss : b NarrowErasureInputsCm.firstLatch = [])
    (laterMiss : b NarrowErasureInputsCm.laterLatch = [])
    (wideLog : b NarrowErasureInputsCm.wideLog = [])
    (hInput : CofinalNativeResumeCm.tailView
      (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort) =
      w.input ((canonPair startClass).a : A u v) q) :
    let outcome := chosen ledger caps budget q positive
      ((canonPair startClass).a : A u v) slots fair cursor
    let coins := drawBits ledger q fair cursor
    ∃ (out : Store ReachedBandPrivateDriverCm.Tape Cell) (driverWork : ℕ),
      let done := CofinalNativeResumeCm.installed mMix
        (CofinalNativeResumeCm.tailOut
          (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort)
          scanScratch out)
      ReachedNarrowDriverCm.fixedBlock.Exec
        (w.input ((canonPair startClass).a : A u v) q) out coins driverWork ∧
      Nonempty (Member startClass t address reference F body large caps
        budget q positive slots commonFair commonCursor out) ∧
      resume.Exec mMix done coins
        (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
          WideReachedMainErasureCm.certPort b + 1 + driverWork) ∧
      (∀ i, done (.inl i) = Compact.output (u * v) outcome.answer i) ∧
      (∀ d, outcome.answer = some d → BitXHeap.Safe (u * v) d) := by
  intro outcome coins
  obtain ⟨out, driverWork, ranFixed, covered, _, _, safe, _, hRes, hDonePub⟩ :=
    wire_driver_and_resume_exec w budget q positive
      ((canonPair startClass).a : A u v) fair cursor mMix b scanScratch
      before firstLog laterLog firstMiss laterMiss wideLog hInput
  have hMem := ReachedNarrowCRTMemberMountCm.member address reference ledger w
    budget q positive commonFair fair commonCursor cursor suffix same original
    ranFixed covered
  exact ⟨out, driverWork, ranFixed, hMem, hRes, hDonePub, safe⟩

/-! ## Section 3. `ReachedNarrowCRTSelectedDepositCm.Root` & Early-Factor Exclusion -/

/-- When `GoodRows l.resident.probes.archive` holds, `(sparseAnswer ...).isSome = true`,
and every selected rational key is a unit in `ZMod N` (e.g. via
`CofinalCRTSelectedRationalUnitsCm.assembled`), the rational evaluator
`(PrivateMixedRationalTailCm.eval p F l.signed reply).1` is guaranteed to return
`.row a` for an explicit `a : ZMod N`. -/
theorem rational_eval_row_of_goodRows_and_units {N k : ℕ} [NeZero N]
    (F : Family N k) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q) (quota : q ≤ l.count)
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive)
    (rationalUnits : ∀ e ∈ ReachedSignedEvaluatorCm.signed
      (PrivateMixedRationalTailCm.picked l.signed
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)),
      IsUnit (F.keyResidue e.1)) :
    ∃ a : ZMod N,
      (PrivateMixedRationalTailCm.eval p F l.signed
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)).1 = .row a := by
  let ans := DescendantExpandedSparseCm.sparseAnswer l.records
    (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor
  obtain ⟨dep, _, _, kernel, exactReply⟩ :=
    ReachedNarrowCRTDependencyCm.live l q positive quota fair cursor accepted
  have hArch := archiveOnly_of_goodRows goodRows
  let reply : Pick.Answer := some (SparseSequentialProducts.coordinates dep)
  let rowEntries := fun r : ReachedMixedLedgerCm.Ready (N := N) l.resident
      l.windows.field l.report l.peelLimit =>
    ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries
  let view := l.retained.map rowEntries
  have parity : ∀ key, Even (PrintedPublicMatrixLayout.exponentVector
      (SelectedRationalRootsCm.selectedEntries view reply) key) := by
    have got := PrivateMixedSelectedParityCm.selected l.retained hArch dep kernel
    rw [List.map_map] at got
    exact got
  have nativeRows : (ReachedSignedRationalArchiveCm.rows l.signed).map
      ReachedSignedEvaluatorCm.entries = view := by
    simp only [ReachedSignedRationalArchiveCm.rows, Ledger.signed, List.map_map]
    rfl
  have word : ReachedSignedEvaluatorCm.signed (PrivateMixedRationalTailCm.picked l.signed reply) =
      SelectedRationalRootsCm.selectedEntries view reply := by
    rw [PrivateMixedRationalTailCm.picked, ← ReachedSignedEndpointCm.entries_eq, nativeRows]
  have rationalUnits' : ∀ e ∈ SelectedRationalRootsCm.selectedEntries view reply,
      F.keyResidue e.1 = (F.keyValue e.1 : ZMod N) := by
    intro e he
    rw [← word] at he
    have hu : IsUnit (F.keyResidue e.1) := by
      have h1 := rationalUnits e
      rw [exactReply] at h1
      exact h1 he
    exact (GuardedPublicDependency.unitOrOne_spec hu).symm
  let e := PrintedPublicMatrixLayout.exponentVector
    (SelectedRationalRootsCm.selectedEntries view reply)
  have hScan := LiteralPublicRationalEval.run_exact F.keyResidue F.keyValue
    (SelectedRationalRootsCm.selectedEntries view reply) rationalUnits' parity e.support (by rfl)
  refine ⟨((∏ key ∈ e.support, F.keyValue key ^ (e key / 2) : (ZMod N)ˣ) : ZMod N), ?_⟩
  rw [exactReply]
  unfold PrivateMixedRationalTailCm.eval PrivateMixedRationalTailCm.picked
  rw [ReachedSignedEndpointCm.evaluator_value, nativeRows,
    SelectedRationalRootsCm.publicOutcome,
    BitPublicBackendClock.rational_value _ (Nat.pos_of_ne_zero (NeZero.ne N)), hScan]

/-- If `q ≤ l.count` and `(sparseAnswer ...).isSome = true`, then any `.factor d good`
emitted either by `PrivateMixedRationalTailCm.eval` or by `MultiFieldFoldCm.outcome`
causes `PrivateMixedDriverTailCm.chosen` to output `answer = some d` with
`BitXHeap.Safe N d`. -/
theorem chosen_eq_some_of_eval_or_fold_factor {N k : ℕ} [NeZero N]
    {F : Family N k} {f : T}
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (budget q : ℕ) (positive : 0 < q) (quota : q ≤ l.count)
    (seed : ZMod N)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true)
    {d : ℕ}
    (hFactor :
      let reply := DescendantExpandedSparseCm.sparseAnswer l.records
        (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor
      (∃ good, (PrivateMixedRationalTailCm.eval p F l.signed reply).1 = .factor d good) ∨
      (∃ a good, (PrivateMixedRationalTailCm.eval p F l.signed reply).1 = .row a ∧
        MultiFieldFoldCm.outcome budget
          (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots)
            l.signed reply) a = .factor d good)) :
    (chosen l p budget q positive seed slots fair cursor).answer = some d ∧
    BitXHeap.Safe N d := by
  let reply := DescendantExpandedSparseCm.sparseAnswer l.records
    (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor
  rcases hFactor with ⟨good, hRat⟩ | ⟨a, good, hRat, hFold⟩
  · refine ⟨?_, good⟩
    rw [chosen, dite_eq_left quota]
    dsimp only
    rw [ite_eq_left accepted]
    simp only [Exit.answer, PrivateMixedRecoveryTailCm.result, hRat]
  · have hAns : (chosen l p budget q positive seed slots fair cursor).answer =
        MultiFieldFactorCm.result budget (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply)
          (.factor d good) := by
      rw [chosen, dite_eq_left quota]
      dsimp only
      rw [ite_eq_left accepted]
      simp only [Exit.answer, PrivateMixedRecoveryTailCm.result, hRat, hFold]
      rfl
    have hRes : MultiFieldFactorCm.result budget
        (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply) (.factor d good) = some d :=
      rfl
    exact ⟨hAns.trans hRes, MultiFieldFactorCm.safe budget _ (.factor d good) d hRes⟩

/-- Stage-4 early-factor exclusion: if `ReachedNarrowDriverCm` reaches a proper
factor `some d` (from rational evaluation, multi-field fold, or the final
CRT square/GCD guard) within `publicBudget k (u * v)`, then
`Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs` yields `False`
against `∃ p, nativeFault p x`. -/
theorem driver_factor_contradicts_nativeFault
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k kFam : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : History) (afterA tail : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (screens rh cg (classEquiv.symm x.1)
        (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
          some (.complete hA, afterA))
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mEnd : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cPrep : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep : ℕ}
    {F : Family (u * v) kFam} {body : T}
    {l : Ledger (u * v)} {p : PrivateMixedRationalTailCm.Caps}
    {slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body)}
    {budget q d : ℕ} {positive : 0 < q}
    {seed : ZMod (u * v)} {fair : Stream} {cursor : ℕ}
    (hAns : (chosen l p budget q positive seed slots fair cursor).answer = some d)
    (hSafe : BitXHeap.Safe (u * v) d)
    (hFirst : firstRest.Exec
      (ExpandedRadixRecoveryCm.overlay privateLink
        (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec
      (ExpandedRadixRecoveryCm.overlay front
        (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec
      (ExpandedRadixRecoveryCm.overlay oldLink
        (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec
      (ExpandedRadixRecoveryCm.overlay link
        (mainStart (source privateRates k pos)) outPrelude)
      outMain cMain wMain)
    (hCont : canContinue (peek
      (ExpandedRadixRecoveryCm.overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates k pos)) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (ExpandedRadixRecoveryCm.overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates k pos)) outMain) mRec wRec)
    (lo hi M : ℕ) (rows : List (CappedPrivateDescendantDemandCm.Record (u * v)))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep cPrep wPrep)
    (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mPrep mEnd)
    (hPub : ∀ i, mEnd (.inl i) =
      Compact.output (u * v) (chosen l p budget q positive seed slots fair cursor).answer i)
    (hCut : afterA =
      (cFirst ++ cGrouped ++ cPrelude ++ cMain ++
        (cPrep ++ Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr)) ++ tail)
    (hBillFits : Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
      (Wave3GConcreteRunsFromLandingCm.privMaxLen
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      (wFirst + wGrouped + wPrelude + wMain +
        ((wRec + 1 +
          ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
            (((wPrep + 1 + Wave3GConcreteG2PostMainCm.wideNarrowWork wnTr) + 2) + 1 +
              ((TreeIO.tape T.nil).length + 2)))) + 2)) ≤
      publicBudget k (u * v)) :
    False := by
  have hPubSome : ∀ i, mEnd (.inl i) = Compact.output (u * v) (some d) i := by
    intro i
    rw [hPub i, hAns]
  obtain ⟨state, sw, hsw, hst, hran⟩ :=
    Wave3GConcreteStages23ExecCm.stage23_non_early_runs_of_stages
      (source privateRates k pos)
      (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA)
      (Wave3GConcretePrivateSourceCm.source_x_eq privateRates k pos)
      (fun d' hd' => Option.some.inj hd' ▸ hSafe)
      hFirst hGrouped hPrelude hMain hCont hRec lo hi M rows fits read absent
      hPrep wnTr hPubSome
  exact Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs
    odd pos s x hfault hA afterA _ tail state sw d hcomp hCut
    (hsw.trans hBillFits) hst hran

/-- A prepared resident-recipe packet `pkt = (ResidentFieldRecipeCm.recipe F j).packet rows reply`
whose proposal has unit `Q` and `A` mod `N`, unit selected atom residues,
nonzero derivative evaluation `delta ≠ 0`, and `(recoverPrepared low pkt.product).isSome`
never returns `.failed`: it returns either `.row z` (when `IsUnit delta`) or
`.factor d h` (when `¬ IsUnit delta`). Note `pkt.answer budget` is independent
of `budget` (so this holds in particular at `budget := N.size`). -/
theorem recipe_packet_row_or_factor {N k : ℕ} [NeZero N]
    (F : Family N k) (j : FieldSlot k)
    (rows : List SelectedExpandedFieldCm.SignedRow) (reply : Pick.Answer)
    (budget : ℕ)
    (hQ : IsUnit ((F.proposal j).Q : ZMod N))
    (hA : IsUnit ((F.proposal j).A : ZMod N))
    (hUnits : ∀ o ∈ ExpandedSignedFieldPacketCm.occurrences
      (SelectedExpandedFieldCm.selected rows (slotID j) reply),
      IsUnit (residue F o.1))
    (hDeltaNeZero : LiteralPublicFieldRoot.evaluate
      (((F.proposal j).A : ZMod N) * (F.proposal j).m)
      (LiteralPublicSquare.derivativeWord (LiteralPhysicalFieldData.low (F.proposal j))) ≠ 0)
    (hRecover : (LiteralPublicSquare.recoverPrepared
      (LiteralPhysicalFieldData.low (F.proposal j))
      ((ResidentFieldRecipeCm.recipe F j).packet rows reply).product).isSome = true) :
    let pkt := (ResidentFieldRecipeCm.recipe F j).packet rows reply
    (∃ z, pkt.answer budget = .row z) ∨ (∃ d h, pkt.answer budget = .factor d h) := by
  intro pkt
  let P := F.proposal j
  let low := LiteralPhysicalFieldData.low P
  let pt : ZMod N := (P.A : ZMod N) * P.m
  have hPos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hAnsEq : pkt.answer budget =
      LiteralPublicFieldRoot.answer low pkt.product pkt.denominator pt := by
    change (BitPublicModularClock.answerRun budget pkt.modulus pkt.product
      pkt.denominator pkt.root).1 = _
    exact BitPublicModularClock.answer_value budget hPos low pkt.product pkt.denominator pt
  have hModEq : LiteralPublicOrder.modulus low = P.g :=
    LiteralPhysicalFieldData.modulus_eq P
  have hRootPoly : Polynomial.aeval pt (LiteralPublicOrder.modulus low) = 0 := by
    rw [hModEq]
    exact P.modularRoot hQ hA
  have hRootWord : LiteralPublicFieldRoot.evaluate pt (low ++ [1]) = 0 := by
    rw [LiteralPublicFieldRoot.evaluate_eq, LiteralPublicOrder.value_append,
      Polynomial.C_1, mul_one]
    exact hRootPoly
  -- Show denominator evaluation is a unit
  let denWords := ExpandedSignedFieldPacketCm.denominatorWords low P.A
    (SelectedExpandedFieldCm.selected rows (slotID j) reply)
  have hDenEval : LiteralPublicFieldRoot.evaluate pt pkt.denominator =
      (denWords.map (LiteralPublicFieldRoot.evaluate pt)).prod := by
    let denPkt : MultiFieldFoldCm.Packet N := {
      modulus := low
      factors := denWords
      denominator := low
      root := pt
      positive := pkt.positive
      nonempty := (ResidentFieldRecipeCm.recipe F j).denNonempty rows reply
    }
    exact Wave3GCRTRecoveredSquare.packet_evaluated_product denPkt hRootPoly
  have hListProdUnit : ∀ ws : List (ZMod N), (∀ x ∈ ws, IsUnit x) → IsUnit ws.prod := by
    intro ws
    induction ws with
    | nil =>
      intro _
      simpa only [List.prod_nil] using (isUnit_one : IsUnit (1 : ZMod N))
    | cons x xs ih =>
      intro hxs
      rw [List.prod_cons]
      exact (hxs x List.mem_cons_self).mul
        (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
  have hDenUnit : IsUnit (LiteralPublicFieldRoot.evaluate pt pkt.denominator) := by
    rw [hDenEval]
    apply hListProdUnit
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hw
    rw [ExpandedSignedFieldPacketCm.denominator_sample low P.A P.m o pkt.positive]
    refine hA.mul ?_
    cases hneg : o.2
    · simp only [Bool.false_eq_true, ite_false]
      exact isUnit_one
    · simp only [ite_true]
      have hu := hUnits o ho
      unfold ReachedNarrowCRTFieldProductsCm.residue at hu
      rwa [selectedField rows (slotID j) reply o ho, slot_exact] at hu
  let delta := LiteralPublicFieldRoot.evaluate pt (LiteralPublicSquare.derivativeWord low)
  by_cases hDeltaUnit : IsUnit delta
  · left
    cases hRec : LiteralPublicSquare.recoverPrepared low pkt.product with
    | none =>
      rw [hRec] at hRecover
      cases hRecover
    | some w =>
      refine ⟨LiteralPublicFieldRoot.evaluate pt w * delta⁻¹ *
        (LiteralPublicFieldRoot.evaluate pt pkt.denominator)⁻¹, ?_⟩
      rw [hAnsEq, LiteralPublicFieldRoot.answer, ite_eq_left hRootWord,
        LiteralPublicFieldRoot.unitGuard_unit _ _ hDeltaUnit,
        LiteralPublicFieldRoot.unitGuard_unit _ _ hDenUnit, hRec]
  · right
    obtain ⟨hdvd, h1lt, hltN⟩ := PublicComplete.guard delta hDeltaNeZero hDeltaUnit
    have hne1 : delta.val.gcd N ≠ 1 := Nat.ne_of_gt h1lt
    have hproper : 1 < delta.val.gcd N ∧ delta.val.gcd N < N ∧ delta.val.gcd N ∣ N :=
      ⟨h1lt, hltN, hdvd⟩
    refine ⟨delta.val.gcd N, hproper, ?_⟩
    rw [hAnsEq, LiteralPublicFieldRoot.answer, ite_eq_left hRootWord]
    unfold LiteralPublicFieldRoot.unitGuard
    dsimp only [delta] at hne1 hproper ⊢
    rw [ite_eq_right hne1, dite_eq_left hproper]

/-- Any packet list `ps` whose packets each return `.row` or `.factor` folds via
`MultiFieldFoldCm.outcome budget ps a` to either `.row pub` or `.factor d h`
(never `.failed`). -/
theorem multifield_fold_row_or_factor {N : ℕ} (budget : ℕ)
    (ps : List (MultiFieldFoldCm.Packet N)) (a : ZMod N)
    (each : ∀ pkt ∈ ps,
      (∃ z, pkt.answer budget = .row z) ∨ (∃ d h, pkt.answer budget = .factor d h)) :
    (∃ pub, MultiFieldFoldCm.outcome budget ps a = .row pub) ∨
    (∃ d h, MultiFieldFoldCm.outcome budget ps a = .factor d h) := by
  induction ps generalizing a with
  | nil => exact Or.inl ⟨a, rfl⟩
  | cons pkt rest ih =>
    rcases each pkt List.mem_cons_self with ⟨z, hz⟩ | ⟨d, h, hf⟩
    · simp only [MultiFieldFoldCm.outcome, hz]
      exact ih (a * z) (fun q hq => each q (List.mem_cons_of_mem _ hq))
    · right
      refine ⟨d, h, ?_⟩
      simp only [MultiFieldFoldCm.outcome, hf]

/-- Assemble `ReachedNarrowCRTSelectedDepositCm.Root` on the Stage-4 mixed store
(at any fold budget `budget`, and in particular `budget := N.size`) from:
- `GoodRows l.resident.probes.archive`,
- `(sparseAnswer ...).isSome = true`,
- unit denominators `∀ j, IsUnit ((F.proposal j).Q : ZMod N)` and leading terms,
- rough rational primes (`CofinalCRTSelectedRationalUnitsCm.assembled`),
- Main row receipts and replacement atom units (`CofinalCRTPeeledAtomSupportCm`),
- Wide and Narrow rule payment (`CofinalCRTMultiRulesCm.compiled`),
- and non-failure of each slot packet + exclusion of `.factor` from the fold! -/
@[expose] def depositRoot_of_mixed_store {N k : ℕ} [NeZero N]
    (F : Family N k) {f : T} (l : Ledger N)
    (p : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (budget q : ℕ) (positive : 0 < q) (quota : q ≤ l.count)
    (fair : Stream) (cursor : ℕ)
    (_accepted : (DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true)
    (hMainField : l.windows.field = 0)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive)
    (unitQ : ∀ j : FieldSlot k, IsUnit ((F.proposal j).Q : ZMod N))
    (unique : (slots.map ResidentRecipeQueueCm.Source.id).Nodup)
    (cover : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ e ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field ∈ slots.map (fun s => slotID s.id))
    (leading : ∀ s ∈ slots, IsUnit ((F.proposal s.id).A : ZMod N))
    (prime : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr.Prime)
    (cutoff : ℕ)
    (bounded : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr ≤ cutoff)
    (rough : ∀ pr : ℕ, pr.Prime → pr ≤ cutoff → ¬ pr ∣ N)
    (original : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      MainReceipt F none r.source)
    (replacementUnits : ∀ rule ∈ ReachedNarrowCRTLiveSquareCm.rules l,
      ∀ a e, (Sum.inr a, e) ∈ rule.2 → IsUnit (residue F a))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (narrowWire : l.resident.narrow =
      ReachedNarrowMultiRuleFramesCm.rules l.resident.probes.base ms)
    (widePaid : ∀ t ∈ WideCompletionGateCm.eligible l.report l.resident.wide, Paid F t)
    (sourcePaid : ∀ m ∈ ms, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms m.source.field i 1
          (Wave3GCRTArchiveCorrection.atom m.source)) =
      F.keyValue (.prime m.source.parent))
    (bulkPaid : ∀ m ∈ ms, ∀ a ∈ m.bulk, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms a.field i 1
          (Wave3GCRTArchiveCorrection.atom a)) = 1)
    {a pub : ZMod N}
    (rational : (PrivateMixedRationalTailCm.eval p F l.signed
      (DescendantExpandedSparseCm.sparseAnswer l.records
        (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)).1 = .row a)
    (folded : MultiFieldFoldCm.outcome budget
      (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)) a = .row pub) :
    Root F l p slots budget
      (DescendantExpandedSparseCm.sparseAnswer l.records
        (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor) a pub := by
  let reply := DescendantExpandedSparseCm.sparseAnswer l.records
    (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor
  have hRatUnits := CofinalCRTSelectedRationalUnitsCm.assembled F l reply
    unitQ prime cutoff bounded rough
  have hOrigUnits : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained reply,
      ∀ atom power, (Sum.inr atom, power) ∈ r.signed.entries → IsUnit (residue F atom) :=
    fun r hr => CofinalCRTPeeledAtomSupportCm.main_units F none l r hMainField (original r hr)
  have hAllUnits := CofinalCRTPeeledAtomSupportCm.units F l reply hOrigUnits replacementUnits
  have hRulesPaid := CofinalCRTMultiRulesCm.compiled F l l.resident.probes.base ms
    narrowWire widePaid sourcePaid bulkPaid
  exact {
    main := none
    mainField := hMainField
    denominator := unitQ none
    archive := archiveOnly_of_goodRows goodRows
    unique := unique
    cover := cover
    leading := leading
    units := fun s hs o ho => hAllUnits (slotID s.id) o ho
    rationalUnits := hRatUnits
    rational := rational
    folded := folded
    original := original
    ruleValues := hRulesPaid
  }

/-- Produce `∃ a pub, Nonempty (Root F l p slots N.size reply a pub)` together
with `publicResult ... = .row pub` and `pub ^ 2 = ...` at `budget := N.size`
whenever no `.factor` was emitted by `MultiFieldFoldCm.outcome` and every slot
packet is prepared (`hDeltaNeZero` and `hRecover`). -/
theorem depositRoot_at_bitSize_of_no_factor {N k : ℕ} [NeZero N]
    (F : Family N k) {f : T} (l : Ledger N)
    (p : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (q : ℕ) (positive : 0 < q) (quota : q ≤ l.count)
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true)
    (hMainField : l.windows.field = 0)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive)
    (unitQ : ∀ j : FieldSlot k, IsUnit ((F.proposal j).Q : ZMod N))
    (unique : (slots.map ResidentRecipeQueueCm.Source.id).Nodup)
    (cover : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ e ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field ∈ slots.map (fun s => slotID s.id))
    (leading : ∀ s ∈ slots, IsUnit ((F.proposal s.id).A : ZMod N))
    (prime : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr.Prime)
    (cutoff : ℕ)
    (bounded : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr ≤ cutoff)
    (rough : ∀ pr : ℕ, pr.Prime → pr ≤ cutoff → ¬ pr ∣ N)
    (original : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      MainReceipt F none r.source)
    (replacementUnits : ∀ rule ∈ ReachedNarrowCRTLiveSquareCm.rules l,
      ∀ a e, (Sum.inr a, e) ∈ rule.2 → IsUnit (residue F a))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (narrowWire : l.resident.narrow =
      ReachedNarrowMultiRuleFramesCm.rules l.resident.probes.base ms)
    (widePaid : ∀ t ∈ WideCompletionGateCm.eligible l.report l.resident.wide, Paid F t)
    (sourcePaid : ∀ m ∈ ms, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms m.source.field i 1
          (Wave3GCRTArchiveCorrection.atom m.source)) =
      F.keyValue (.prime m.source.parent))
    (bulkPaid : ∀ m ∈ ms, ∀ a ∈ m.bulk, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms a.field i 1
          (Wave3GCRTArchiveCorrection.atom a)) = 1)
    (hDeltaNeZero : ∀ s ∈ slots,
      LiteralPublicFieldRoot.evaluate
        (((F.proposal s.id).A : ZMod N) * (F.proposal s.id).m)
        (LiteralPublicSquare.derivativeWord
          (LiteralPhysicalFieldData.low (F.proposal s.id))) ≠ 0)
    (hRecover : ∀ s ∈ slots,
      (LiteralPublicSquare.recoverPrepared
        (LiteralPhysicalFieldData.low (F.proposal s.id))
        ((ResidentFieldRecipeCm.recipe F s.id).packet l.signed
          (DescendantExpandedSparseCm.sparseAnswer l.records
            (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)).product).isSome = true)
    (hNoFoldFactor : ∀ a d good,
      (PrivateMixedRationalTailCm.eval p F l.signed
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)).1 = .row a →
      MultiFieldFoldCm.outcome N.size
        (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed
          (DescendantExpandedSparseCm.sparseAnswer l.records
            (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)) a ≠ .factor d good) :
    let reply := DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor
    ∃ a pub : ZMod N,
      Nonempty (Root F l p slots N.size reply a pub) ∧
      publicResult l p F N.size (ResidentRecipeRecoveryMountCm.ready slots) reply = .row pub ∧
      pub ^ 2 = ((SelectedRationalRootsCm.chosen l.retained reply).map
        (fun r => (r.source.row.original.endpoint.a : ZMod N))).prod := by
  intro reply
  have hRatUnits := CofinalCRTSelectedRationalUnitsCm.assembled F l reply
    unitQ prime cutoff bounded rough
  obtain ⟨a, hRat⟩ := rational_eval_row_of_goodRows_and_units F l p q positive quota
    fair cursor accepted goodRows hRatUnits
  have hOrigUnits : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained reply,
      ∀ atom power, (Sum.inr atom, power) ∈ r.signed.entries → IsUnit (residue F atom) :=
    fun r hr => CofinalCRTPeeledAtomSupportCm.main_units F none l r hMainField (original r hr)
  have hAllUnits := CofinalCRTPeeledAtomSupportCm.units F l reply hOrigUnits replacementUnits
  let ps := PrivateMixedRecoveryQueueCm.packets
    (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
  have hEach : ∀ pkt ∈ ps,
      (∃ z, pkt.answer N.size = .row z) ∨ (∃ d h, pkt.answer N.size = .factor d h) := by
    intro pkt hpkt
    have hOrder : ps = slots.reverse.map
        (fun s => (ResidentFieldRecipeCm.recipe F s.id).packet l.signed reply) := by
      simp only [ps, PrivateMixedRecoveryQueueCm.packets, ResidentRecipeRecoveryMountCm.ready,
        ← List.map_reverse, List.map_map, Function.comp_def]
    rw [hOrder] at hpkt
    obtain ⟨s, hsRev, rfl⟩ := List.mem_map.mp hpkt
    have hs := List.mem_reverse.mp hsRev
    exact recipe_packet_row_or_factor F s.id l.signed reply N.size
      (unitQ s.id) (leading s hs)
      (fun o ho => hAllUnits (slotID s.id) o ho)
      (hDeltaNeZero s hs) (hRecover s hs)
  rcases multifield_fold_row_or_factor N.size ps a hEach with ⟨pub, hFold⟩ | ⟨d, good, hFactor⟩
  · let root := depositRoot_of_mixed_store F l p slots N.size q positive quota fair cursor
      accepted hMainField goodRows unitQ unique cover leading prime cutoff bounded rough
      original replacementUnits ms narrowWire widePaid sourcePaid bulkPaid hRat hFold
    exact ⟨a, pub, ⟨root⟩, root.output,
      ReachedNarrowCRTSelectedDepositCm.square q positive quota fair cursor accepted root⟩
  · exact False.elim (hNoFoldFactor a d good hRat hFactor)

/-- Assemble `Wave3GRealizedCRTViewCm.FibrePackage` directly from
`ReachedNarrowCRTSelectedDepositCm.Root F reference caps slots budget reply ratRoot pub`
for arbitrary rational root `ratRoot : ZMod (u * v)` (generalizing
`Wave3GConcreteAnchorDirectPackageCm.fibrePackage_of_root_and_direct_members`
from `(0 : ZMod (u * v))` to the actual unit rational root `ratRoot`) and
`Wave3GConcreteAnchorDirectPackageCm.DirectMemberWitness`es across the fibre. -/
def fibrePackage_of_general_root_and_direct_members
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (k kFam : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (before fresh budget : ℕ) (mask : List Bool → Mask (u * v))
    (x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hA : History) (afterA : List Bool)
    (hadmit : CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates) before fresh mask x)
    (hcompA : (screens rh cg (classEquiv.symm x.1)
      (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
        some (.complete hA, afterA))
    (hunit : IsUnit ((canonical x.1).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (original : Aligned x.1 (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1) address reference)
    (presents : ∀ r ∈ reference.origins,
      ∃ i ∈ (Finset.univ : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates)))),
        i.val = address r.index)
    (F : Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q) (quota : q ≤ reference.count)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor).isSome = true)
    (ratRoot pub : A u v)
    (depositRoot : Root F reference caps slots budget
      (DescendantExpandedSparseCm.sparseAnswer reference.records
        (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)
      ratRoot pub)
    (memberOf : ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
      Wave3GConcreteAnchorDirectPackageCm.DirectMemberWitness
        column privateRates margin k kFam pos rh cg x.1
        (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
        address reference F body caps budget q positive slots fair cursor) :
    FibrePackage checked privateRates (publicBudget k (u * v)) budget
      (actualStore column privateRates margin k pos rh cg)
      (admitOn rh cg (B privateRates) (ζ privateRates) fresh mask) x.1
      (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) := by
  let anchor : Fibre x.1 (endpointClasses x.1 x.2.1) :=
    Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1
  have root : publicResult reference caps F budget
      (ResidentRecipeRecoveryMountCm.ready slots)
      (DescendantExpandedSparseCm.sparseAnswer reference.records
        (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor) = .row pub :=
    depositRoot.output
  have square : pub ^ 2 =
      ((SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)).map
        (fun r => (r.source.row.original.endpoint.a : A u v))).prod :=
    ReachedNarrowCRTSelectedDepositCm.square q positive quota fair cursor accepted depositRoot
  have hmatch : ∀ (t' : Fibre x.1 (endpointClasses x.1 x.2.1))
      (i : Fin (raw (u * v) (B privateRates) (ζ privateRates)))
      (rA : PrivateChronological.Row (u * v)),
      BitTape.Private.Endpoint.result (classEquiv.symm x.1)
        (classEquiv.symm (x.2.1 i)) = .accepted rA →
      ∃ rT, BitTape.Private.Endpoint.result (classEquiv.symm x.1)
        (classEquiv.symm (t' i).val) = .accepted rT ∧
        rT.endpoint = rA.endpoint := by
    intro t' i rA hrA
    have heq : x.1 * (t' i).val ^ 2 = x.1 * (x.2.1 i) ^ 2 := by
      simpa only [KalaiCompositeRow.canonical_represents, Function.comp_apply,
        endpointClasses] using (t' i).property
    exact Wave3GConcreteFibreEndpointMatchCm.fibre_endpoint_match_of_units
      x.1 (endpointClasses x.1 x.2.1) anchor t' hunit i (hnoEarlySlot i (t' i).val heq) rA hrA
  refine {
    kFam := kFam
    address := address
    reference := reference
    anchor := anchor
    original := original
    unit := hunit
    visited := Finset.univ
    presents := presents
    F := F
    body := body
    caps := caps
    q := q
    positive := positive
    quota := quota
    slots := slots
    fair := fair
    cursor := cursor
    accepted := accepted
    pub := pub
    root := root
    square := square
    land := fun t =>
      CofinalOversampledWideFirstCoreCm.landing
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) (memberOf t).h)
    word := fun t => (memberOf t).after
    early := fun _ => False
    earlyReturn := fun _ h => False.elim h
    visitedEndpoint := fun t _ i _ => by
      obtain ⟨_, hcap⟩ :=
        Wave3GConcreteFibreCompleteBridgeCm.fibre_all_complete_and_captured
          rh cg x.1 x.2.1 (List.ofFn x.2.2) afterA hA hcompA hmatch t
      exact hcap i
    ran := fun t _ => (memberOf t).toMember
    admitAll := fun t => by
      obtain ⟨⟨hT, hreadT, _⟩, _⟩ :=
        Wave3GConcreteFibreCompleteBridgeCm.fibre_all_complete_and_captured
          rh cg x.1 x.2.1 (List.ofFn x.2.2) afterA hA hcompA hmatch t
      have hreadA : (CofinalChronologicalCleanAdmissionCm.screen_prefix rh cg
          (Fin.cons x.1 (fun i => (anchor i).val))).read (List.ofFn x.2.2) =
            some (.complete hA, afterA) := hcompA
      have htr := Wave3GConcreteG4FibreSpillCm.admitOn_transfer_non_early
        rh cg (B privateRates) (ζ privateRates) (mask (afterA.take fresh))
        x.1 (endpointClasses x.1 x.2.1) anchor t hunit (List.ofFn x.2.2)
        afterA afterA hA hT hreadA hreadT
      refine ⟨.complete hT, afterA, hreadT, ?_⟩
      rw [htr.1, htr.2]
      obtain ⟨res', tail', hread', hhit'⟩ := hadmit
      have hreadA' : (CofinalChronologicalCleanAdmissionCm.screen_prefix rh cg
          (Fin.cons x.1 x.2.1)).read (List.ofFn x.2.2) =
            some (.complete hA, afterA) := hcompA
      change (CofinalChronologicalCleanAdmissionCm.screen_prefix rh cg
        (Fin.cons x.1 x.2.1)).read (List.ofFn x.2.2) = some (res', tail') at hread'
      rw [hreadA'] at hread'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hread')
      exact hhit'
  }

end Wave3GConcreteCRTDepositRootCm

#print axioms Wave3GConcreteCRTDepositRootCm.geometryOfProposal
#print axioms Wave3GConcreteCRTDepositRootCm.acceptedBookOfProposal
#print axioms Wave3GConcreteCRTDepositRootCm.acceptedBook_of_rough_finish
#print axioms Wave3GConcreteCRTDepositRootCm.archiveOnly_of_goodRows
#print axioms Wave3GConcreteCRTDepositRootCm.rowEvidence_of_mixed
#print axioms Wave3GConcreteCRTDepositRootCm.bindingOfMixedStore
#print axioms Wave3GConcreteCRTDepositRootCm.mixed_store_sparse_quota_eventual
#print axioms Wave3GConcreteCRTDepositRootCm.probe_access_rate_zero
#print axioms Wave3GConcreteCRTDepositRootCm.wireColumns_rate_zero
#print axioms Wave3GConcreteCRTDepositRootCm.wireOfMixedStore
#print axioms Wave3GConcreteCRTDepositRootCm.tailView_installed_eq_wire_input
#print axioms Wave3GConcreteCRTDepositRootCm.preWorkBound_rate
#print axioms Wave3GConcreteCRTDepositRootCm.preWorkBound_rate_zero
#print axioms Wave3GConcreteCRTDepositRootCm.wideFirstMixedWorkBound_rate_of
#print axioms Wave3GConcreteCRTDepositRootCm.wideFirstMixedWorkBound_rate_zero
#print axioms Wave3GConcreteCRTDepositRootCm.resume_work_rate
#print axioms Wave3GConcreteCRTDepositRootCm.resume_work_rate_zero
#print axioms Wave3GConcreteCRTDepositRootCm.wire_driver_and_resume_exec
#print axioms Wave3GConcreteCRTDepositRootCm.wire_member_and_resume_exec
#print axioms Wave3GConcreteCRTDepositRootCm.rational_eval_row_of_goodRows_and_units
#print axioms Wave3GConcreteCRTDepositRootCm.chosen_eq_some_of_eval_or_fold_factor
#print axioms Wave3GConcreteCRTDepositRootCm.driver_factor_contradicts_nativeFault
#print axioms Wave3GConcreteCRTDepositRootCm.recipe_packet_row_or_factor
#print axioms Wave3GConcreteCRTDepositRootCm.multifield_fold_row_or_factor
#print axioms Wave3GConcreteCRTDepositRootCm.depositRoot_of_mixed_store
#print axioms Wave3GConcreteCRTDepositRootCm.depositRoot_at_bitSize_of_no_factor
#print axioms Wave3GConcreteCRTDepositRootCm.fibrePackage_of_general_root_and_direct_members
