/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage3ExecPackCm_draft
public import Wave3GConcreteGoldenStage4ExecPackCm_draft
public import NarrowOddHistoryCallbackCm
public import WideDirectReturnedColumnsCm
public import CofinalCRTMultiRulesCm
public import CofinalOddArchiveRootReceiptCm
public import Batteries.Tactic.OpenPrivate
public import CofinalCRTResidentContextsCm
import all CofinalCRTResidentContextsCm
public import ReachedNarrowCRTArchiveRulesCm
import all ReachedNarrowCRTArchiveRulesCm
public import AuxiliaryReturnedProduct
import all AuxiliaryReturnedProduct
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm

public section

/-! Concrete Stage-3 -> Stage-4 Execution Instantiation (`Wave3GConcreteGoldenExecInstCm`):
Bridges `Wave3GConcreteGoldenStage3ExecPackCm` (`stage3_exec_to_mixed`,
`stage3_aux_to_count_and_no_miss`, `stage23_fibre_executed_replay`,
`pfxOfTail_concreteTailS_read`) directly into `Wave3GConcreteGoldenStage4ExecPackCm`
(`ConcreteStage4WitnessPack` and `stage4_witness_pack_fibrePackage`):
1. Automatic `MainExpandedFlagsCm.Mounted` constructor (`concreteMountedOfSlot`) from
   `BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns` via `counts_call_of_ready`
   and `concreteSourceBook_eq`.
2. Stamp-level atom routing (`StampRouted`) preserved by `CofinalCRTPeeledAtomSupportCm.preserved`,
   automatic `OrderedPhysicalPeelCm.Fits` (`peelFits_of_peelStepMax_le`), automatic
   `MixedExpandedFlagsCm.Trace` (`trace_of_all_routed`), and automatic `buildConcreteLedger`
   constructing the concrete `PrivateMixedDriverTailCm.Ledger (u * v)` (with unconditional
   `concreteLedger_recoverFit`, `hMainField = rfl`, `hArchiveRows = rfl`, `hMixedBook = rfl`,
   and `narrowWire = rfl`).
3. Complete discharge of `hFieldLt`, `prime`, `bounded`, `originalMain`, `replacementUnits`,
   `narrowWire`, `widePaid`, `sourcePaid`, `bulkPaid`, `hDirectNormBox`, and `hNarrowNormBox`
   (including 2-slot-shifted `NarrowOddHistoryCallbackCm.shiftedBook` alignment via
   `shiftedBook_slot_eq_concreteMergedBook`) from Stage-2 Main, Stage-3 Wide (`bookWide`), and
   Stage-3 Narrow multi-rule certificates (`concreteLedger_crt_certified`).
4. Per-fibre `ExactMemberStage4Inputs` (`memberOf` & `anchorLedgerEq`) and master constructor
   `buildConcreteStage4WitnessPack` -> `stage34_exec_inst_fibrePackage` returning
   `Nonempty (Wave3GRealizedCRTViewCm.FibrePackage checked ...)`. -/
noncomputable section
namespace Wave3GConcreteGoldenExecInstCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay)
open NativeMixedLedger (Family FieldSlot slotID)
open NativeInitializedField (Proposal)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalIdealWinningFloorCm (Seeded)
open CofinalOversampleProductionObservedCm (checked source privateOut failed)
open CofinalWinningDriverCm (Tape receipt canContinue)
open CofinalWinningMixedCm (FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed)
open PrivateMixedDriverTailCm (Ledger SolveFit RecoverFit Exit chosen drawBits)
open ReachedNarrowCRTMemberMountCm (Wire)
open ReachedNarrowCRTLiveSquareCm (MainReceipt)
open ReachedNarrowCRTRuleBookCm (Paid)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTPublicCm (Common)
open ReachedBandPrivateDriverCm (Bands compactAt tagAt bandFailure erasureBand)
open PhysicalSignedPeelingCm (StampedAtom Row atomTree)
open OrderedPhysicalPeelCm (Rule ruleTree peeled)
open SignedPeelingSubstitutionCm (Key Entry peel)
open ExpandedSignedSplitCm (SignedAtom atomPart)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantDemandCm (Record frame)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GRealizedCRTViewCm (FibrePackage)
open Wave3GActualStoreCm (actualStore)
open Wave3GFloorReductionCm (admitOn)
open PrivateChronological (canonPair)
open RamifiedTranslation (A)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nWide MWide nGrp auxCount auxGroups setupCoinsCap
   SetupOpened pfxOfTail pfxAfterSetup)
open Wave3GConcreteGoldenStages23Cm (cleanExcl admitOnTail Stage23Executed)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns concreteAuxBad
   afterNarrowRules afterNarrowRecipes)
open Wave3GConcreteGoldenStage4InstCm
  (sparseTailBudget concreteSparseBad
   concreteFamilyOfOpened concreteKeepFn concreteMergedBook SetupProposalsMatched
   concreteFamily_slot_guards concreteRecipeSlots)
open Wave3GConcreteGoldenStage3ExecPackCm
  (PhysicalStage34Readers SetupTailOut NarrowTailOut
   concreteTailN concreteTailS concreteStage34RawReaders
   pfxOfTail_concreteTailS_read Stage12ToStage3Bridge
   stage3_exec_from_stage12 stage3_aux_to_count_and_no_miss
   stage3_exec_to_mixed stage23_fibre_executed_replay)
open Wave3GConcreteGoldenStage4ExecPackCm
  (shiftedBook_slot_eq_concreteMergedBook projectedPayload
   wide_first_mixed_exec_exact concreteBodyOfOpened concreteFamily_ready
   concreteCaps concreteSolverLimit concreteSolveFit
   concreteRecoveryLimit concreteRecoverFit
   ledger_records_len_le_of_trim covers_take_streamOfBits drawBits_eq_take_streamOfBits
   sharedAddress_presents narrow_multi_source_and_bulk_paid
   ExactMemberStage4Inputs ConcreteStage4WitnessPack stage4_witness_pack_fibrePackage)
open private numericSlot countBody from CofinalCRTResidentContextsCm
open private atom_residue ordered from ReachedNarrowCRTArchiveRulesCm
open private atomProduct from AuxiliaryReturnedProduct
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40500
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

/-! ## Section 1. Concrete `MainExpandedFlagsCm.Mounted`, `MixedExpandedFlagsCm.Trace`,
    and Automatic `buildConcreteLedger` -/

/-- Step budget covering `Call (CofinalCRTResidentContextsCm.counts body) (num (slotID j))`
for every slot `j : FieldSlot (m + 2)` when `BitYFlag.Ready F body columns` holds. -/
@[expose] def concreteCountCall (m columns : ℕ) : ℕ :=
  columns + 15 * (m + 3).size + 60

/-- Evaluate `CofinalCRTResidentContextsCm.counts body` on `num (slotID j)` for any slot `j`. -/
theorem counts_call_of_ready {N m columns : ℕ}
    {F : Family N (m + 2)} {body : T}
    (ready : BitYFlag.Ready F body columns)
    (j : FieldSlot (m + 2)) :
    Call (CofinalCRTResidentContextsCm.counts body) (num (slotID j))
      (num (F.probeCount j)) (concreteCountCall m columns) := by
  obtain ⟨s⟩ := MixedFamilyReadyCm.from_ready ready j
  apply Call.body
  let ρ := TreeIO.frame countBody (num (slotID j)) body.right.right.right.left
  have hOuter : Within .outer ρ body.right.right.right.left 3 := Within.outer
  cases j with
  | none =>
    have hArg : Within .arg ρ .nil 2 := Within.arg
    have hSlot : Within numericSlot ρ (BitYFamily.slot (none : FieldSlot (m + 2))) 6 :=
      (hArg.no Within.literal).mono (by decide)
    exact (s.count.run hOuter hSlot).mono (by unfold concreteCountCall; omega)
  | some idx =>
    have hArg : Within .arg ρ (num (idx.val + 1)) 2 := Within.arg
    have hPred : Within (.app predCode .arg) ρ (num idx.val)
        (2 + 15 * (idx.val + 1).size + 6) := by
      simpa only [Nat.add_sub_cancel] using BitYPre.pred_visit hArg
    have hSlot : Within numericSlot ρ (BitYFamily.slot (some idx)) _ :=
      Within.positive hArg (Nat.succ_pos _) (hPred.mk (Within.literal (y := T.nil)))
    have hSizeLe : (idx.val + 1).size ≤ (m + 3).size :=
      Nat.size_le_size (by have := idx.isLt; omega)
    exact (s.count.run hOuter hSlot).mono (by unfold concreteCountCall; omega)

/-- Per-slot polynomial degree matching `concreteFamilyOfOpened setupOut`. -/
@[expose] def concreteSourceDegree
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) :
    FieldSlot (setupOut.groupedPool.aTailGrp.length + 2) → ℕ
  | none => nMain (u * v)
  | some i =>
    Fin.cases (nWide (B column) (u * v))
      (fun j1 => Fin.cases (nGrp (u * v)) (fun _ => nGrp (u * v)) j1) i

/-- Per-slot `Proposal` family matching `concreteFamilyOfOpened setupOut`. -/
@[expose] def concreteSourceFields
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) :
    ∀ j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2),
      Proposal (u * v) (concreteSourceDegree setupOut j)
  | none => setupOut.main.PMain none
  | some i =>
    Fin.cases (motive := fun idx =>
        Proposal (u * v) (concreteSourceDegree setupOut (some idx)))
      (setupOut.wide.PWide none)
      (fun j1 =>
        Fin.cases (motive := fun idx1 =>
            Proposal (u * v) (concreteSourceDegree setupOut (some idx1.succ)))
          (setupOut.groupedProbe.PGrp none)
          (fun r => setupOut.groupedProbe.PGrp (some r)) j1)
      i

/-- Per-slot `LateUniformProbeFamily.Tuple` matching `concreteMergedBook setupOut`. -/
@[expose] def concreteSourceProbes
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) :
    LateUniformProbeFamily.Tuple (concreteSourceFields setupOut)
  | none => setupOut.main.bookMain none
  | some i =>
    Fin.cases (motive := fun idx =>
        NativeProbeIdealField.Tuple (concreteSourceFields setupOut (some idx))
          (LateUniformProbeFamily.width (u * v)))
      (setupOut.wide.bookWide none)
      (fun j1 =>
        Fin.cases (motive := fun idx1 =>
            NativeProbeIdealField.Tuple (concreteSourceFields setupOut (some idx1.succ))
              (LateUniformProbeFamily.width (u * v)))
          (setupOut.groupedProbe.bookGrp none)
          (fun r => setupOut.groupedProbe.bookGrp (some r)) j1)
      i

theorem concreteSourceCount_eq
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)) :
    NativeProbeIdealField.count (concreteSourceFields setupOut j) =
      (concreteFamilyOfOpened setupOut).probeCount j := by
  cases j with
  | none => rfl
  | some i =>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun _ => ?_) j1) i
    · rfl
    · rfl
    · rfl

theorem concreteSourceBook_eq
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA) :
    Wave3GCompactProbeBook.packed (concreteSourceFields setupOut)
      (concreteSourceProbes setupOut) =
    (concreteMergedBook setupOut).left.left := by
  have hLive : (concreteMergedBook setupOut).left.left =
      BitTape.Probe.Cache.bank
        (MixedProbeBooksCm.order
          (MixedResidentFamilyCm.slotTape setupOut.main.PMain setupOut.main.bookMain none)
          (MixedResidentFamilyCm.slotTape setupOut.wide.PWide setupOut.wide.bookWide none)
          (MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp
            setupOut.groupedProbe.bookGrp none)
          (fun i => MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp
            setupOut.groupedProbe.bookGrp (some i))) :=
    MixedResidentFamilyCm.live_order
      setupOut.main.PMain setupOut.wide.PWide setupOut.groupedProbe.PGrp
      setupOut.main.bookMain setupOut.wide.bookWide setupOut.groupedProbe.bookGrp
  rw [hLive]
  unfold Wave3GCompactProbeBook.packed
  apply congrArg BitTape.Probe.Cache.bank
  funext j
  cases j with
  | none => rfl
  | some i =>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun _ => ?_) j1) i
    · rfl
    · rfl
    · rfl

/-- Construct `MainExpandedFlagsCm.Mounted cfg a` automatically for any slot `j` whenever `cfg`
is the post-mixed resident probe header `(concreteMergedBook setupOut).left.left` +
`CofinalCRTResidentContextsCm.counts body` with `concreteCountCall ≤ cfg.cost`. -/
@[expose] def concreteMountedOfSlot
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    {body : T} {columns : ℕ}
    (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    {cfg : MainExpandedFlagsCm.Resident}
    (hBook : cfg.book = (concreteMergedBook setupOut).left.left)
    (hCounts : cfg.counts = CofinalCRTResidentContextsCm.counts body)
    (hCost : concreteCountCall setupOut.groupedPool.aTailGrp.length columns ≤ cfg.cost)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    (a : SignedAtom)
    (hField : a.1.field = slotID j) :
    MainExpandedFlagsCm.Mounted cfg a where
  source :=
    { N := u * v
      slots := setupOut.groupedPool.aTailGrp.length + 2
      degree := concreteSourceDegree setupOut
      fields := concreteSourceFields setupOut
      probes := concreteSourceProbes setupOut
      key := ⟨a.1.field, a.1.ordinal, 1⟩
      field := j
      sameField := hField }
  field := hField
  book := hBook.trans (concreteSourceBook_eq setupOut).symm
  count := by
    rw [hCounts]
    change Call (CofinalCRTResidentContextsCm.counts body) (num a.1.field)
      (num (NativeProbeIdealField.count (concreteSourceFields setupOut j))) cfg.cost
    rw [hField, concreteSourceCount_eq setupOut j]
    exact (counts_call_of_ready ready j).mono hCost

/-! ### Automatic `OrderedPhysicalPeelCm.Fits` & `MixedExpandedFlagsCm.Trace` Builders -/

/-- Exact maximum step width/fee encountered while peeling `row` across `steps`. -/
@[expose] def peelStepMax {Atom : Type} (encode : Atom → T) :
    List (Rule Atom) → Row Atom → ℕ
  | [], _ => 0
  | r :: rs, row =>
    max (width (ruleTree encode r))
      (max (width (row.tree encode))
        (max (width ((row.after r.1 r.2).tree encode))
          (max (OrderedPhysicalPeelCm.fee r row)
            (peelStepMax encode rs (row.after r.1 r.2)))))

theorem peelFits_of_peelStepMax_le {Atom : Type} (encode : Atom → T) :
    ∀ (steps : List (Rule Atom)) (row : Row Atom) (limit : ℕ),
      peelStepMax encode steps row ≤ limit →
      OrderedPhysicalPeelCm.Fits encode limit steps row
  | [], row, _, _ => .done row
  | r :: rs, row, limit, hle => by
    let t4 := max (OrderedPhysicalPeelCm.fee r row) (peelStepMax encode rs (row.after r.1 r.2))
    let t3 := max (width ((row.after r.1 r.2).tree encode)) t4
    let t2 := max (width (row.tree encode)) t3
    have hEq : peelStepMax encode (r :: rs) row = max (width (ruleTree encode r)) t2 := rfl
    rw [hEq] at hle
    have hW1 : width (ruleTree encode r) ≤ limit :=
      (le_max_left (width (ruleTree encode r)) t2).trans hle
    have hT2 : t2 ≤ limit := (le_max_right (width (ruleTree encode r)) t2).trans hle
    have hW2 : width (row.tree encode) ≤ limit :=
      (le_max_left (width (row.tree encode)) t3).trans hT2
    have hT3 : t3 ≤ limit := (le_max_right (width (row.tree encode)) t3).trans hT2
    have hW3 : width ((row.after r.1 r.2).tree encode) ≤ limit :=
      (le_max_left (width ((row.after r.1 r.2).tree encode)) t4).trans hT3
    have hT4 : t4 ≤ limit := (le_max_right (width ((row.after r.1 r.2).tree encode)) t4).trans hT3
    have hFee : OrderedPhysicalPeelCm.fee r row ≤ limit :=
      (le_max_left (OrderedPhysicalPeelCm.fee r row) _).trans hT4
    have hRest : peelStepMax encode rs (row.after r.1 r.2) ≤ limit :=
      (le_max_right (OrderedPhysicalPeelCm.fee r row) _).trans hT4
    exact .next hW1 hW2 hW3 hFee (peelFits_of_peelStepMax_le encode rs (row.after r.1 r.2) limit hRest)

/-- Exponent-independent routing witness on `sa : StampedAtom` (preserved across `peel` by
`CofinalCRTPeeledAtomSupportCm.preserved`!). -/
@[expose] def StampRouted (c : MixedExpandedFlagsCm.Resident) (sa : StampedAtom) : Prop :=
  (sa.ordinal < c.base ∧ sa.field = 0 ∧
    Nonempty (MainExpandedFlagsCm.Mounted c.mixed (sa, 1))) ∨
  (c.base ≤ sa.ordinal ∧ c.wideBase ≤ sa.ordinal ∧ sa.field = 1 ∧
    Nonempty (MainExpandedFlagsCm.Mounted c.mixed (sa, 1))) ∨
  Nonempty (MixedExpandedFlagsCm.Narrow c (sa, 1))

private def transportMounted {cfg : MainExpandedFlagsCm.Resident} {sa : StampedAtom}
    (m : MainExpandedFlagsCm.Mounted cfg (sa, 1)) (z : ℤ) :
    MainExpandedFlagsCm.Mounted cfg (sa, z) where
  source := m.source
  field := m.field
  book := m.book
  count := m.count

private def transportNarrow {c : MixedExpandedFlagsCm.Resident} {sa : StampedAtom}
    (n : MixedExpandedFlagsCm.Narrow c (sa, 1)) (z : ℤ) :
    MixedExpandedFlagsCm.Narrow c (sa, z) where
  request := n.request
  bound := n.bound
  fit := n.fit
  slot := n.slot
  attached := n.attached
  belowWide := n.belowWide
  archived := n.archived
  field := n.field
  canonical := n.canonical
  atom := n.atom

theorem trace_of_all_routed (c : MixedExpandedFlagsCm.Resident) :
    ∀ (as : List SignedAtom),
      (∀ a ∈ as, StampRouted c a.1) →
      ∃ terms visits, MixedExpandedFlagsCm.Trace c as terms visits
  | [], _ => ⟨[], 8, .done⟩
  | a :: rest, hAll => by
    obtain ⟨out, spent, tail⟩ :=
      trace_of_all_routed c rest (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
    rcases hAll a List.mem_cons_self with
      ⟨hBefore, hF0, hM0⟩ | ⟨hAfter, hLater, hF1, hM1⟩ | hN0
    · obtain ⟨m0⟩ := hM0
      exact ⟨_, _, .main hBefore hF0 (transportMounted m0 a.2) tail⟩
    · obtain ⟨m1⟩ := hM1
      exact ⟨_, _, .wide hAfter hLater hF1 (transportMounted m1 a.2) tail⟩
    · obtain ⟨n0⟩ := hN0
      exact ⟨_, _, .narrow (transportNarrow n0 a.2) tail⟩

/-- Every archive stamped by `ReachedNarrowMultiRuleFramesCm.rules c.base ms` is `StampRouted c`
and has `sa.field < maxField` whenever `NarrowOddCertificateSurveyCm.archives (pastItems ++ frontItems)
= ms.flatMap Multi.archives` and `c.base + (pastItems ++ frontItems).length ≤ c.wideBase`. -/
theorem narrow_rules_stampRouted (c : MixedExpandedFlagsCm.Resident) (maxField : ℕ)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (hArchiveRows : c.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems)
    (hArchivesEq : NarrowOddCertificateSurveyCm.archives (pastItems ++ frontItems) =
      ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives)
    (hBelowWide : c.base + (pastItems ++ frontItems).length ≤ c.wideBase)
    (hItemFields : ∀ it ∈ pastItems ++ frontItems,
      2 ≤ it.job.archive.field ∧ it.job.archive.field < maxField) :
    ∀ rule ∈ ReachedNarrowMultiRuleFramesCm.rules c.base ms,
      ∀ sa e, (Sum.inr sa, e) ∈ rule.2 →
        StampRouted c sa ∧ sa.field < maxField := by
  let allItems := pastItems ++ frontItems
  have hWordsAux : ∀ (archs : List BandArchiveRationalParityCm.Archive) (offset : ℕ),
      (∀ k (hk : k < archs.length),
        (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives)[offset + k]? = some archs[k]) →
      offset + archs.length ≤ (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length →
      ∀ sa e, (Sum.inr sa, e) ∈ NarrowOddRuleWordsCm.words (c.base + offset) archs →
        StampRouted c sa ∧ sa.field < maxField := by
    intro archs
    induction archs with
    | nil =>
      intro _ _ _ _ _ hIn
      cases hIn
    | cons arch rest ih =>
      intro offset hAt hLen sa e hIn
      rw [NarrowOddRuleWordsCm.words] at hIn
      rcases List.mem_append.mp hIn with hHead | hTail
      · simp only [InitialMainSignedRowCm.terms, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hHead
        rcases hHead with h1 | h2 | hFac | hAtom
        · cases h1
        · cases h2
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hFac
          cases hEq
        · have hSaEq : sa = ⟨arch.field, c.base + offset, Wave3GCRTArchiveCorrection.atom arch⟩ :=
            Sum.inr.inj (congrArg Prod.fst hAtom)
          subst hSaEq
          have hAt0 := hAt 0 (Nat.succ_pos _)
          rw [Nat.add_zero] at hAt0
          change (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives)[offset]? =
            some arch at hAt0
          rw [← hArchivesEq] at hAt0
          unfold NarrowOddCertificateSurveyCm.archives at hAt0
          rw [List.getElem?_map] at hAt0
          cases hItGet : allItems[offset]? with
          | none =>
            rw [hItGet] at hAt0
            cases hAt0
          | some it =>
            rw [hItGet] at hAt0
            have hItRaw : it.job.archive = arch := Option.some.inj hAt0
            have hItMem : it ∈ allItems := List.mem_of_getElem? hItGet
            have hOffLt : offset < allItems.length := (List.getElem?_eq_some_iff.mp hItGet).1
            obtain ⟨h2Le, hLtMax⟩ := hItemFields it hItMem
            rw [hItRaw] at h2Le hLtMax
            have hArchAt : c.archive[offset]? =
                some (.archive (CorrectedArchiveFrameCm.request it.job) it.bound it.fit) := by
              have hMap : c.archive = allItems.map NarrowOddCertificateSurveyCm.Item.row := by
                rw [hArchiveRows]
                unfold NarrowOddCertificateSurveyCm.rows
                exact (List.map_append).symm
              rw [hMap, List.getElem?_map, hItGet]
              rfl
            refine ⟨Or.inr (Or.inr ⟨{
              request := CorrectedArchiveFrameCm.request it.job
              bound := it.bound
              fit := it.fit
              slot := offset
              attached := rfl
              belowWide := by dsimp only [allItems] at hOffLt ⊢; omega
              archived := hArchAt
              field := by
                rw [CorrectedArchiveFrameCm.archive_exact, hItRaw]
              canonical := h2Le
              atom := by
                rw [CorrectedArchiveFrameCm.archive_exact, hItRaw]
            }⟩), hLtMax⟩
      · have hOrdEq : c.base + offset + 1 = c.base + (offset + 1) := by omega
        rw [hOrdEq] at hTail
        exact ih (offset + 1)
          (fun k hk => by
            have hIdx : offset + 1 + k = offset + (k + 1) := by omega
            rw [hIdx]
            exact hAt (k + 1) (Nat.succ_lt_succ hk))
          (by simp only [List.length_cons] at hLen; omega)
          sa e hTail
  have hRulesAux : ∀ (rem : List ReachedNarrowMultiRuleFramesCm.Multi) (offset : ℕ)
      (pref : List BandArchiveRationalParityCm.Archive),
      pref.length = offset →
      pref ++ rem.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives =
        ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives →
      ∀ rule ∈ ReachedNarrowMultiRuleFramesCm.rules (c.base + offset) rem,
        ∀ sa e, (Sum.inr sa, e) ∈ rule.2 →
          StampRouted c sa ∧ sa.field < maxField := by
    intro rem
    induction rem with
    | nil =>
      intro _ _ _ _ _ hR
      cases hR
    | cons mRule tail ih =>
      intro offset pref hPrefLen hSplit rule hRule sa e hIn
      rcases List.mem_cons.mp hRule with rfl | hLater
      · have hTotalLen : (ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length =
            allItems.length := by
          rw [← hArchivesEq]
          unfold NarrowOddCertificateSurveyCm.archives
          exact List.length_map _
        refine hWordsAux mRule.archives offset (fun k hk => ?_) ?_ sa e hIn
        · rw [← hSplit, List.getElem?_append_right (by omega)]
          have hSub : offset + k - pref.length = k := by omega
          rw [hSub, List.flatMap_cons, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
        · have hSplitLen := congrArg List.length hSplit
          simp only [List.length_append, List.flatMap_cons] at hSplitLen
          omega
      · have hNextEq : c.base + offset + mRule.archives.length =
            c.base + (offset + mRule.archives.length) := by omega
        rw [hNextEq] at hLater
        exact ih (offset + mRule.archives.length) (pref ++ mRule.archives)
          (by rw [List.length_append, hPrefLen])
          (by rw [List.append_assoc, ← List.flatMap_cons]; exact hSplit)
          rule hLater sa e hIn
  have hBase0 : c.base = c.base + 0 := (Nat.add_zero c.base).symm
  intro rule hRule sa e hIn
  rw [hBase0] at hRule
  exact hRulesAux ms 0 [] rfl (List.nil_append _) rule hRule sa e hIn

/-- Automatic scalar window limit satisfying `scalarRoom`, `scalarContext`, and `scalar` for every
`r ∈ original` (so `concreteRecoverFit` holds with ZERO extra hypotheses!). -/
@[expose] def concreteWindowsLimit (N : ℕ) (big : 1 < N) (field lo hi : ℕ)
    (original : List (ReachedRow N)) : ℕ :=
  max (N.size + 2)
    (max (TreeIO.width (num N.size))
      (original.foldr (fun (r : ReachedRow N) (acc : ℕ) =>
        max (TreeIO.width (r.output field lo hi))
          (max (RetainedScalarViewCm.emitted
            ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length acc)) 0))

private theorem foldr_max_ge_nat {α : Type} (f : α → ℕ) :
    ∀ (ls : List α) {a : α}, a ∈ ls → f a ≤ ls.foldr (fun x acc => max (f x) acc) 0
  | [], _, h => by cases h
  | _ :: ls, _, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact (foldr_max_ge_nat f ls hmem).trans (le_max_right _ _)

theorem concreteWindowsLimit_fits {N : ℕ} (big : 1 < N) (field lo hi : ℕ)
    (original : List (ReachedRow N)) :
    let lim := concreteWindowsLimit N big field lo hi original
    N.size + 2 ≤ lim ∧
    TreeIO.width (num N.size) ≤ lim ∧
    ∀ r ∈ original,
      TreeIO.width (r.output field lo hi) ≤ lim ∧
      (RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length ≤ lim := by
  intro lim
  have hFoldMono : ∀ (ls : List (ReachedRow N)),
      ls.foldr (fun (r : ReachedRow N) (acc : ℕ) =>
        max (max (TreeIO.width (r.output field lo hi))
          (RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length)
          acc) 0 ≤
      ls.foldr (fun (r : ReachedRow N) (acc : ℕ) =>
        max (TreeIO.width (r.output field lo hi))
          (max (RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length
            acc)) 0 := by
    intro ls
    induction ls with
    | nil => exact le_rfl
    | cons hd tl ih =>
      dsimp only [List.foldr]
      exact max_le
        (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
        (ih.trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), fun r hr => ?_⟩
  have hFoldLeLim : original.foldr (fun (r : ReachedRow N) (acc : ℕ) =>
      max (TreeIO.width (r.output field lo hi))
        (max (RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, r⟩).length
          acc)) 0 ≤ lim :=
    (le_max_right (TreeIO.width (num N.size)) _).trans (le_max_right (N.size + 2) _)
  have hCap := ((foldr_max_ge_nat
    (fun row : ReachedRow N =>
      max (TreeIO.width (row.output field lo hi))
        (RetainedScalarViewCm.emitted ⟨N, Nat.zero_lt_of_lt big, field, lo, hi, row⟩).length)
    original hr).trans (hFoldMono original)).trans hFoldLeLim
  exact ⟨(le_max_left _ _).trans hCap, (le_max_right _ _).trans hCap⟩

/-- Exact `Ready.fits` obligation on `(signed, steps, limit)`.
With `open PhysicalSignedPeelingCm (Row StampedAtom atomTree)` in
`repairs/a1_patches/ReachedMixedLedgerCm.lean`, `Ready.fits` is
`OrderedPhysicalPeelCm.Fits atomTree limit steps signed`, discharged unconditionally by
`concretePeelLimit_fits` (`peelFits_of_peelStepMax_le atomTree steps signed limit`)! -/
abbrev ReadyPeelFits (limit : ℕ) (steps : List (Rule StampedAtom))
    (signed : Row StampedAtom) : Prop :=
  OrderedPhysicalPeelCm.Fits atomTree limit steps signed

theorem readyPeelFits_nil (limit : ℕ) (signed : Row StampedAtom) :
    ReadyPeelFits limit [] signed :=
  .done signed

/-- Concrete `peelLimit` discharging `OrderedPhysicalPeelCm.Fits atomTree peelLimit allRules row`
for every kept row via `peelFits_of_peelStepMax_le atomTree` once `ReachedMixedLedgerCm.lean`
opens `PhysicalSignedPeelingCm.atomTree`! -/
@[expose] def concretePeelLimit {N : ℕ}
    (allRules : List (Rule StampedAtom))
    (kept : List (ReachedRow N)) : ℕ :=
  kept.foldr (fun (r : ReachedRow N) (acc : ℕ) =>
    match r.sparse 0 with
    | some row => max (peelStepMax atomTree allRules row) acc
    | none => acc) 0

theorem concretePeelLimit_fits {N : ℕ}
    (allRules : List (Rule StampedAtom))
    (kept : List (ReachedRow N))
    {r : ReachedRow N} (hr : r ∈ kept)
    {row : Row StampedAtom} (hSp : r.sparse 0 = some row) :
    OrderedPhysicalPeelCm.Fits atomTree (concretePeelLimit allRules kept) allRules row := by
  apply peelFits_of_peelStepMax_le atomTree allRules row
  have hAux : ∀ (ls : List (ReachedRow N)), r ∈ ls →
      peelStepMax atomTree allRules row ≤ concretePeelLimit allRules ls := by
    intro ls
    induction ls with
    | nil => intro h; cases h
    | cons hd tl ih =>
      intro hMem
      rcases List.mem_cons.mp hMem with rfl | hTl
      · unfold concretePeelLimit
        dsimp only [List.foldr]
        rw [hSp]
        exact le_max_left _ _
      · unfold concretePeelLimit
        dsimp only [List.foldr]
        cases hd.sparse 0 with
        | none => exact ih hTl
        | some rowHd => exact (ih hTl).trans (le_max_right _ _)
  exact hAux kept hr

/-- Construct a `ReachedMixedLedgerCm.Ready` automatically for any kept `src : ReachedRow N`
with `src.sparse field = some signed`, `ReadyPeelFits`, and `StampRouted c.probes` on all
peeled atoms. -/
def buildConcreteReady {N : ℕ}
    (c : MixedMainFrameCallbackCm.Resident)
    (field peelLimit : ℕ) (report : List Bool)
    (src : ReachedRow N) (signed : Row StampedAtom)
    (hValid : src.sparse field = some signed)
    (hPeel : ReadyPeelFits peelLimit
      (WideCompletionGateCm.eligible report c.wide ++ c.narrow) signed)
    (hRouted : ∀ a ∈ atomPart (peeled signed
        (WideCompletionGateCm.eligible report c.wide ++ c.narrow)).entries,
      StampRouted c.probes a.1) :
    ReachedMixedLedgerCm.Ready (N := N) c field report peelLimit :=
  let trEx := trace_of_all_routed c.probes
    (atomPart (peeled signed (WideCompletionGateCm.eligible report c.wide ++ c.narrow)).entries)
    hRouted
  let terms := Classical.choose trEx
  let visits := Classical.choose (Classical.choose_spec trEx)
  let reached := Classical.choose_spec (Classical.choose_spec trEx)
  let expRow := ExpandedSignedParityCm.expanded
    (peeled signed (WideCompletionGateCm.eligible report c.wide ++ c.narrow))
    (RetainedMainSignedJobCm.identity src) true (MainExpandedFlagsCm.terms terms)
    (fun _ h => MainExpandedFlagsCm.terms_positive _ h)
  { source := src
    signed := signed
    valid := hValid
    fits := hPeel
    terms := terms
    visits := visits
    reached := reached
    width := expRow.terms.foldr (fun e acc => max e.1.size acc) 0
    bounded := fun _ he => foldr_max_ge_nat (fun x : SparseParityRuns.Entry ℕ => x.1.size)
      expRow.terms he }

/-- Automatic concrete `PrivateMixedDriverTailCm.Ledger N` constructor from the post-mixed
resident store data, kept Main rows, Wide rules, and Narrow multi-rules! -/
def buildConcreteLedger {N : ℕ} (big : 1 < N)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wide : List (Rule StampedAtom))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (aux ctx : T)
    (probes : MixedExpandedFlagsCm.Resident)
    (lo hi peelLimit : ℕ)
    (report : List Bool)
    (original : List (ReachedRow N))
    (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hKeptSparse : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      (r.sparse 0).isSome = true)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report wide ++
            ReachedNarrowMultiRuleFramesCm.rules probes.base ms) row)
    (hOrigRouted : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ∀ sa e, (Sum.inr sa, e) ∈ row.entries → StampRouted probes sa)
    (hRuleRouted : ∀ rule ∈ WideCompletionGateCm.eligible report wide ++
        ReachedNarrowMultiRuleFramesCm.rules probes.base ms,
      ∀ sa e, (Sum.inr sa, e) ∈ rule.2 → StampRouted probes sa) :
    Ledger N :=
  let narrow := ReachedNarrowMultiRuleFramesCm.rules probes.base ms
  let c : MixedMainFrameCallbackCm.Resident :=
    { erasure := erasure
      wide := wide
      narrow := narrow
      aux := aux
      probes := probes }
  let allRules := WideCompletionGateCm.eligible report wide ++ narrow
  let kept := DescendantExpandedSparseCm.selected original mask
  let signedOf : ∀ r ∈ kept, { row : Row StampedAtom // r.sparse 0 = some row } :=
    fun r hr =>
      match hSp : r.sparse 0 with
      | some row => ⟨row, rfl⟩
      | none => False.elim (by
          have hSome := hKeptSparse r hr
          rw [hSp] at hSome
          cases hSome)
  let mkReady : { r // r ∈ kept } → ReachedMixedLedgerCm.Ready (N := N) c 0 report peelLimit :=
    fun ⟨r, hr⟩ =>
      buildConcreteReady c 0 peelLimit report r (signedOf r hr).1 (signedOf r hr).2
        (hPeelFits r hr (signedOf r hr).1 (signedOf r hr).2)
        (fun a ha => by
          obtain ⟨e, hInPeel, hSome⟩ := List.mem_filterMap.mp ha
          rcases e with ⟨(rk | sa), z⟩
          · cases hSome
          · have hEq : (sa, z) = a := Option.some.inj hSome
            subst hEq
            have hPres := CofinalCRTPeeledAtomSupportCm.preserved
              (Sum.elim (fun _ => True) (StampRouted probes))
              allRules (signedOf r hr).1.entries
              (fun ent hEnt => by
                rcases ent with ⟨(rk0 | sa0), z0⟩
                · exact True.intro
                · exact hOrigRouted r hr (signedOf r hr).1 (signedOf r hr).2 sa0 z0 hEnt)
              (fun rl hRl ent hEnt => by
                rcases ent with ⟨(rk0 | sa0), z0⟩
                · exact True.intro
                · exact hRuleRouted rl hRl sa0 z0 hEnt)
            exact hPres (Sum.inr sa, z) hInPeel)
  let retained : List (ReachedMixedLedgerCm.Ready (N := N) c 0 report peelLimit) :=
    kept.attach.map mkReady
  let signedTape : Store InitialMainSignedLedgerCm.Port Cell :=
    fun p =>
      if p = CappedPrivateDescendantBatchCm.descendantPort then
        (batch (ReachedRow.output 0 lo hi) original).reverse
      else []
  { resident := c
    context := ctx
    windows := ⟨0, lo, hi, concreteWindowsLimit N big 0 lo hi original⟩
    peelLimit := peelLimit
    report := report
    original := original
    mask := mask
    retained := retained
    latch := hLatch
    signedTape := signedTape
    shape := hShape
    actualMask := hActualMask
    selected := by
      dsimp only [retained]
      rw [List.map_map]
      have hComp : ReachedMixedLedgerCm.Ready.source ∘ mkReady = Subtype.val := by
        funext ⟨_, _⟩
        rfl
      rw [hComp, List.attach_map_subtype_val]
    actualSigned := ite_eq_left rfl }

/-- Unconditional `RecoverFit` for any `ledger` built by `buildConcreteLedger` sharing `Common`
with `reference`! -/
theorem buildConcreteLedger_recoverFit {N k : ℕ} {F : Family N k} (body : T)
    (reference : Ledger N)
    (slots : List (ResidentRecipeQueueCm.Source N k F body))
    (big : 1 < N)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wide : List (Rule StampedAtom))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (aux ctx : T)
    (probes : MixedExpandedFlagsCm.Resident)
    (lo hi peelLimit : ℕ)
    (report : List Bool)
    (original : List (ReachedRow N))
    (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hKeptSparse : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      (r.sparse 0).isSome = true)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report wide ++
            ReachedNarrowMultiRuleFramesCm.rules probes.base ms) row)
    (hOrigRouted : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ∀ sa e, (Sum.inr sa, e) ∈ row.entries → StampRouted probes sa)
    (hRuleRouted : ∀ rule ∈ WideCompletionGateCm.eligible report wide ++
        ReachedNarrowMultiRuleFramesCm.rules probes.base ms,
      ∀ sa e, (Sum.inr sa, e) ∈ rule.2 → StampRouted probes sa)
    (hCommon : Common reference
      (buildConcreteLedger big erasure wide ms aux ctx probes lo hi peelLimit report original mask
        hLatch hShape hActualMask hKeptSparse hPeelFits hOrigRouted hRuleRouted)) :
    let ledger := buildConcreteLedger big erasure wide ms aux ctx probes lo hi peelLimit report
      original mask hLatch hShape hActualMask hKeptSparse hPeelFits hOrigRouted hRuleRouted
    RecoverFit ledger (concreteCaps F reference) slots big (concreteRecoveryLimit body slots) := by
  intro ledger
  obtain ⟨hRoom, hCtx, hOrig⟩ := concreteWindowsLimit_fits big 0 lo hi original
  exact concreteRecoverFit body reference ledger slots big hCommon hRoom hCtx hOrig

/-! ## Section 2. Concrete Stage-2 Main, Stage-3 Wide, and Stage-3 Narrow Certificates
    Discharging All 12 CRT Ledger Invariants on `buildConcreteLedger` -/

/-- Stage-2 Main certificate on kept rows `r ∈ DescendantExpandedSparseCm.selected original mask`
(delivered by `MainHybridReturnedNormCm.source_norm`, `MainHybridReturnedRationalCm.source_factors`,
`CofinalMainSignedStockTraceCm.walked`, and `CappedPrivateDescendantSlotCm.result`). -/
structure ConcreteMainOriginCert
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ)
    (original : List (ReachedRow (u * v)))
    (mask : List Bool) where
  indexLt : ∀ r ∈ DescendantExpandedSparseCm.selected original mask, r.index < rowCount
  receiptOf : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
    MainReceipt (concreteFamilyOfOpened setupOut) none r
  atomCert : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
    ∀ records, r.answer = .row records →
      ∀ line ∈ records, ∀ a ∈ line.2,
        MainReturnedNormFactors.ValidNorm (setupOut.main.PMain none).form a ∧
        NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.point ∧
        ∀ pe ∈ a.rational,
          pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)

/-- Stage-3 Wide queue certificate on `wideItems : List (WideReachedQueueArchiveCm.Item (u * v))`
(buildable directly from `WideReachedQueueBookCm.Book` via `wideItemsCert_of_book` below!). -/
structure ConcreteWideItemsCert
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v))) : Prop where
  occurrenceOne : ∀ it ∈ wideItems, ∀ w, it.reply = .row w → it.occurrence = 1
  ordinalGe : ∀ it ∈ wideItems, ∀ w, it.reply = .row w →
    WideAuxJobInputCm.origin rowCount (u * v) ≤ it.ordinal
  rulePaid : ∀ it ∈ wideItems, ∀ w, it.reply = .row w →
    Paid (concreteFamilyOfOpened setupOut) (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w)
  atomCert : ∀ it ∈ wideItems, ∀ w, it.reply = .row w →
    ∀ a ∈ w,
      IsUnit (ReachedNarrowCRTFieldProductsCm.residue (concreteFamilyOfOpened setupOut)
        ⟨1, it.ordinal, a⟩) ∧
      MainReturnedNormFactors.ValidNorm (setupOut.wide.PWide none).form a ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.point ∧
      ∀ pe ∈ a.rational,
        pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)

private theorem items_mem_props {N : ℕ} (occ : ℕ) :
    ∀ (ord : ℕ) (ps : List ℕ) (os : List (Outcome N Word))
      {it : WideReachedQueueArchiveCm.Item N},
      it ∈ WideReachedQueueArchiveCm.items occ ord ps os →
      it.occurrence = occ ∧ ord ≤ it.ordinal ∧ it.prime ∈ ps
  | _, [], _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h
  | ord, p :: ps, o :: os, it, h => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact ⟨rfl, le_rfl, List.mem_cons_self⟩
    · obtain ⟨hOcc, hOrd, hP⟩ := items_mem_props occ (ord + 1) ps os hrest
      exact ⟨hOcc, (Nat.le_succ ord).trans hOrd, List.mem_cons_of_mem _ hP⟩

private theorem validNorm_of_heq {d1 d2 : ℕ}
    {F1 : FieldIncidences.Form d1} {F2 : FieldIncidences.Form d2} {a : Atom}
    (hd : d1 = d2) (hF : HEq F1 F2)
    (h : MainReturnedNormFactors.ValidNorm F1 a) :
    MainReturnedNormFactors.ValidNorm F2 a := by
  subst hd
  cases eq_of_heq hF
  exact h

/-- Construct `ConcreteWideItemsCert` directly from the Stage-3 `bookWide : WideReachedQueueBookCm.Book`
using `WideDirectReturnedColumnsCm.item_read`, `RelaxedReturnedColumnsCm.root_verified`,
`WideRelaxedAuxValueCm.product`, and `ReachedNarrowCRTWideRulesCm.paid`! -/
theorem wideItemsCert_of_book
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (rowCount : ℕ)
    (cMount : RelaxedDispatchCm.Mount (u * v))
    (hMountQ : (setupOut.wide.PWide none).Q = cMount.field.Q)
    (hMountR : (setupOut.wide.PWide none).r = cMount.field.r)
    (hMountD : cMount.field.d = nWide (B column) (u * v) + 2)
    (hMountF : HEq cMount.field.F (setupOut.wide.PWide none).form)
    (hRatCut : cMount.rational ≤ FifthOwnRationalPopulation.rationalCutoff (u * v))
    (ps : List ℕ)
    (hPsCut : ∀ p ∈ ps, p ≤ FifthOwnRationalPopulation.rationalCutoff (u * v))
    (hOneCut : 1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v))
    (hRoughCut : ∀ q : ℕ, q.Prime →
      q ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ q ∣ u * v)
    (book : WideReachedQueueBookCm.Book cMount ps)
    (hBox : ∀ p ∈ ps, ∀ bits tail w, cMount.top p bits = some (.row w, tail) →
      ∀ a ∈ w, NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.point) :
    ConcreteWideItemsCert setupOut rowCount
      (WideReachedQueueArchiveCm.items 1 (WideAuxJobInputCm.origin rowCount (u * v)) ps
        (WideReachedQueueBookCm.outcome cMount ps book)) := by
  let F := concreteFamilyOfOpened setupOut
  let jWide : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2) := some 0
  have hUnitWide : IsUnit (cMount.field.Q : ZMod (u * v)) := by
    have hUW := (concreteFamily_slot_guards setupOut hMatch jWide).2.1
    change IsUnit ((setupOut.wide.PWide none).Q : ZMod (u * v)) at hUW
    rwa [hMountQ] at hUW
  obtain ⟨_, hBookRead⟩ := WideReachedQueueBookCm.book_read cMount ps book
  refine {
    occurrenceOne := fun it hit _ _ => (items_mem_props 1 _ ps _ hit).1
    ordinalGe := fun it hit _ _ => (items_mem_props 1 _ ps _ hit).2.1
    rulePaid := ?_
    atomCert := ?_
  }
  · intro it hit w hReply
    obtain ⟨hOcc, _, hPIn⟩ := items_mem_props 1 _ ps _ hit
    obtain ⟨bits, left, hTop⟩ :=
      WideDirectReturnedColumnsCm.item_read ps 1 (WideAuxJobInputCm.origin rowCount (u * v))
        hBookRead it hit
    rw [hReply] at hTop
    have hCapMax : max cMount.rational (max it.prime 1) ≤
        FifthOwnRationalPopulation.rationalCutoff (u * v) :=
      max_le hRatCut (max_le (hPsCut it.prime hPIn) hOneCut)
    have hRoughP : ReachedNarrowCRTWideRulesCm.Rough cMount it.prime :=
      fun q hq hle => hRoughCut q hq (hle.trans hCapMax)
    rw [hOcc]
    exact ReachedNarrowCRTWideRulesCm.paid F jWide cMount hMountQ hMountR
      hUnitWide it.prime it.ordinal hRoughP hTop
  · intro it hit w hReply a ha
    obtain ⟨_, _, hPIn⟩ := items_mem_props 1 _ ps _ hit
    obtain ⟨bits, left, hTop⟩ :=
      WideDirectReturnedColumnsCm.item_read ps 1 (WideAuxJobInputCm.origin rowCount (u * v))
        hBookRead it hit
    rw [hReply] at hTop
    have hCapMax : max cMount.rational (max it.prime 1) ≤
        FifthOwnRationalPopulation.rationalCutoff (u * v) :=
      max_le hRatCut (max_le (hPsCut it.prime hPIn) hOneCut)
    have hRoughP : ReachedNarrowCRTWideRulesCm.Rough cMount it.prime :=
      fun q hq hle => hRoughCut q hq (hle.trans hCapMax)
    obtain ⟨hVN0, hVR⟩ := RelaxedReturnedColumnsCm.root_verified hTop a ha
    have hVN := validNorm_of_heq hMountD hMountF hVN0
    have hEvalUnit := (WideRelaxedAuxValueCm.product cMount it.prime hUnitWide hRoughP hTop).1 a ha
    have hResUnit : IsUnit (ReachedNarrowCRTFieldProductsCm.residue F ⟨1, it.ordinal, a⟩) := by
      have hEq : ReachedNarrowCRTFieldProductsCm.residue F ⟨slotID jWide, it.ordinal, a⟩ =
          FifthRationalLedger.evalAtom (u * v) cMount.field.Q cMount.field.r a := by
        unfold ReachedNarrowCRTFieldProductsCm.residue
        rw [ReachedNarrowCRTFieldProductsCm.slot_exact]
        unfold Wave3GCRTFieldPacketLink.atAtom FifthRationalLedger.evalAtom
        change _ - _ * PublicAnchorGuards.point (u * v) (setupOut.wide.PWide none).r
          (setupOut.wide.PWide none).Q = _
        rw [hMountQ, hMountR]
      exact hEq.symm ▸ hEvalUnit
    refine ⟨hResUnit, hVN, hBox it.prime hPIn bits left w hTop a ha, fun pe hpe => ?_⟩
    obtain ⟨hPr, hLe, _⟩ := hVR.2.1 pe hpe
    exact ⟨hPr, hLe.trans hCapMax⟩

/-- Stage-3 Two-Pass Odd-Narrow multi-rule & survey-item certificate on `ms`, `pastItems`, and
`frontItems` (with `savedBook it.job = NarrowOddHistoryCallbackCm.shiftedBook grpBook`!). -/
structure ConcreteNarrowMultiCert
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ)
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item) : Prop where
  archivesEq : NarrowOddCertificateSurveyCm.archives (pastItems ++ frontItems) =
    ms.flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives
  belowWide : rowCount + (pastItems ++ frontItems).length ≤
    WideAuxJobInputCm.origin rowCount (u * v)
  itemCert : ∀ it ∈ pastItems ++ frontItems,
    2 ≤ it.job.archive.field ∧
    it.job.archive.field < setupOut.groupedPool.aTailGrp.length + 3 ∧
    CorrectedArchiveBookMountCm.savedBook it.job =
      NarrowOddHistoryCallbackCm.shiftedBook
        (MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp) ∧
    NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) it.job.archive.point ∧
    ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
      it.job.archive.field = slotID j →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
        (CofinalNarrowIdealCoverCm.fullAtom it.job)
  ruleCert : ∀ mRule ∈ ms,
    ∃ (jSrc : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)) (cutoffSrc : ℕ),
      mRule.source.field = slotID jSrc ∧
      mRule.source.bulk = false ∧
      mRule.source.parent.Prime ∧
      ¬ mRule.source.parent ∣ u * v ∧
      mRule.source.parent ∣
        ReachedNarrowCRTArchiveRulesCm.magnitude
          ((concreteFamilyOfOpened setupOut).proposal jSrc).Q
          ((concreteFamilyOfOpened setupOut).proposal jSrc).r mRule.source ∧
      cutoffSrc ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
      FifthPrintedGateWiring.accepts cutoffSrc
        (ReachedNarrowCRTArchiveRulesCm.magnitude
          ((concreteFamilyOfOpened setupOut).proposal jSrc).Q
          ((concreteFamilyOfOpened setupOut).proposal jSrc).r mRule.source / mRule.source.parent)
        mRule.source.rational.factors ∧
      (∀ a ∈ mRule.bulk,
        ∃ (jBlk : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)) (cutoffBlk : ℕ),
          a.field = slotID jBlk ∧
          a.bulk = true ∧
          cutoffBlk ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
          FifthPrintedGateWiring.accepts cutoffBlk
            (ReachedNarrowCRTArchiveRulesCm.magnitude
              ((concreteFamilyOfOpened setupOut).proposal jBlk).Q
              ((concreteFamilyOfOpened setupOut).proposal jBlk).r a)
            a.rational.factors)

private theorem wideTerms_entry_cases {occ ord : ℕ} :
    ∀ {w : Word} {ent : Entry StampedAtom},
      ent ∈ WideAuxSignedCm.terms occ ord w →
      (ent.1 = .inl .sign) ∨
      (ent.1 = .inl (.denominator occ)) ∨
      (∃ a ∈ w, ∃ q m, ent.1 = .inl (.prime q) ∧ (q, m) ∈ a.rational) ∨
      (∃ a ∈ w, ent.1 = .inr ⟨occ, ord, a⟩)
  | [], _, h => by cases h
  | a :: rest, ent, h => by
    unfold WideAuxSignedCm.terms WideAuxSignedCm.headTerms at h
    rcases List.mem_append.mp h with hHead | hRest
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hHead
      rcases hHead with rfl | rfl | hFac | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨⟨q, m⟩, hMemTail, hEq⟩ := List.mem_map.mp hFac
        exact Or.inr (Or.inr (Or.inl
          ⟨a, List.mem_cons_self, q, m, (congrArg Prod.fst hEq).symm,
            List.mem_of_mem_tail hMemTail⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, List.mem_cons_self, rfl⟩))
    · obtain ⟨a', ha', hTerm⟩ := List.mem_flatMap.mp hRest
      simp only [InitialMainSignedRowCm.terms, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hTerm
      rcases hTerm with rfl | rfl | hFac | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨⟨q, m⟩, hMemRat, hEq⟩ := List.mem_map.mp hFac
        exact Or.inr (Or.inr (Or.inl
          ⟨a', List.mem_cons_of_mem _ ha', q, m, (congrArg Prod.fst hEq).symm, hMemRat⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a', List.mem_cons_of_mem _ ha', rfl⟩))

private theorem narrowRules_mem_rule {base : ℕ} :
    ∀ {ms : List ReachedNarrowMultiRuleFramesCm.Multi} {rule : Rule StampedAtom},
      rule ∈ ReachedNarrowMultiRuleFramesCm.rules base ms →
      ∃ mRule ∈ ms, ∃ i, rule = mRule.rule i
  | [], _, h => by cases h
  | mRule :: rest, rule, h => by
    rcases List.mem_cons.mp h with rfl | hTail
    · exact ⟨mRule, List.mem_cons_self, base, rfl⟩
    · obtain ⟨m', hm', i, hi⟩ := narrowRules_mem_rule (base := base + mRule.archives.length) hTail
      exact ⟨m', List.mem_cons_of_mem _ hm', i, hi⟩

private theorem narrowWords_atom_mem :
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
      · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hFac
        cases hEq
      · exact ⟨arch, List.mem_cons_self, i, Sum.inr.inj (congrArg Prod.fst hAtom)⟩
    · obtain ⟨a', ha', ord, hSa⟩ := narrowWords_atom_mem rest (i + 1) hTail
      exact ⟨a', List.mem_cons_of_mem _ ha', ord, hSa⟩

/-- Canonical `MixedExpandedFlagsCm.Resident` installed by `CofinalMixedInstallExecCm.installed`
at `base = rowCount`, `wideBase = WideAuxJobInputCm.origin rowCount (u * v)`,
`book = (concreteMergedBook setupOut).left.left`, `counts = CofinalCRTResidentContextsCm.counts body`,
and `archive = NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems`. -/
@[expose] def concreteProbesOfOpened
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (body : T) (countCall rowCount : ℕ)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item) :
    MixedExpandedFlagsCm.Resident :=
  { mixed :=
      { book := (concreteMergedBook setupOut).left.left
        counts := CofinalCRTResidentContextsCm.counts body
        cost := countCall }
    base := rowCount
    wideBase := WideAuxJobInputCm.origin rowCount (u * v)
    archive := NarrowOddCertificateSurveyCm.rows pastItems ++
      NarrowOddCertificateSurveyCm.rows frontItems }

/-- Build the concrete post-Stage-3 `Ledger (u * v)` directly from `(ConcreteMainOriginCert,
ConcreteWideItemsCert, ConcreteNarrowMultiCert)`! -/
def buildStage4ConcreteLedger
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (big : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (body : T) (columns countCall : ℕ)
    (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (hCost : concreteCountCall setupOut.groupedPool.aTailGrp.length columns ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi rowCount peelLimit : ℕ)
    (report : List Bool)
    (original : List (ReachedRow (u * v)))
    (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems) :
    Ledger (u * v) :=
  let probes := concreteProbesOfOpened setupOut body countCall rowCount pastItems frontItems
  buildConcreteLedger big erasure (WideReachedQueueArchiveCm.rules wideItems) ms aux ctx probes
    lo hi peelLimit report original mask hLatch hShape hActualMask
    (fun r hr => by
      have hRec := mainCert.receiptOf r hr
      simp [ReachedRow.sparse, hRec.saved])
    hPeelFits
    (fun r hr row hSp sa e hEnt => by
      have hRec := mainCert.receiptOf r hr
      have hSpEq : r.sparse 0 = some (InitialMainSignedRowCm.signedRow 0 r.index hRec.records) := by
        simp [ReachedRow.sparse, hRec.saved]
      have hRowEq : row = InitialMainSignedRowCm.signedRow 0 r.index hRec.records :=
        Option.some.inj (hSp.symm.trans hSpEq)
      subst hRowEq
      change (Sum.inr sa, e) ∈ InitialMainSignedRowCm.entries 0 r.index hRec.records at hEnt
      obtain ⟨_, _, hWord⟩ := List.mem_flatMap.mp hEnt
      obtain ⟨a, _, hTerm⟩ := List.mem_flatMap.mp hWord
      simp only [InitialMainSignedRowCm.terms, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hTerm
      rcases hTerm with h1 | h2 | hFac | hAtom
      · cases h1
      · cases h2
      · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hFac
        cases hEq
      · have hSaEq : sa = ⟨0, r.index, a⟩ :=
          Sum.inr.inj (congrArg Prod.fst hAtom)
        subst hSaEq
        exact Or.inl ⟨mainCert.indexLt r hr, rfl,
          ⟨concreteMountedOfSlot setupOut ready rfl rfl hCost none _ rfl⟩⟩)
    (fun rule hRule sa e hEnt => by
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
          rcases wideTerms_entry_cases hEnt with hS | hD | ⟨_, _, _, _, hPr, _⟩ | ⟨a, _, hAt⟩
          · cases hS
          · cases hD
          · cases hPr
          · have hOcc1 := wideCert.occurrenceOne it hit w hRep
            have hOrdGe := wideCert.ordinalGe it hit w hRep
            have hSaEq : sa = ⟨1, it.ordinal, a⟩ := Sum.inr.inj (hAt.trans (hOcc1 ▸ rfl))
            subst hSaEq
            have hBaseLe : rowCount ≤ WideAuxJobInputCm.origin rowCount (u * v) := by
              have := narrowCert.belowWide
              omega
            exact Or.inr (Or.inl ⟨hBaseLe.trans hOrdGe, hOrdGe, rfl,
              ⟨concreteMountedOfSlot setupOut ready rfl rfl hCost (some 0) _ rfl⟩⟩)
      · exact (narrow_rules_stampRouted probes (setupOut.groupedPool.aTailGrp.length + 3)
          pastItems frontItems ms rfl narrowCert.archivesEq narrowCert.belowWide
          (fun it hit => ⟨(narrowCert.itemCert it hit).1, (narrowCert.itemCert it hit).2.1⟩)
          rule hInNar sa e hEnt).1)

private theorem mem_of_mem_chosen_list {α : Type} {xs : List α} {ans : Pick.Answer} {y : α}
    (hy : y ∈ SelectedRationalRootsCm.chosen xs ans) : y ∈ xs := by
  unfold SelectedRationalRootsCm.chosen Pick.chosen at hy
  obtain ⟨p, hpZip, hIf⟩ := List.mem_filterMap.mp hy
  by_cases h1 : p.2.2 = 1
  · rw [ite_eq_left h1] at hIf
    have hEq : p.1 = y := Option.some.inj hIf
    rw [← hEq]
    exact (List.of_mem_zip hpZip).1
  · rw [ite_eq_right h1] at hIf
    cases hIf

/-- Direct `Type`-level `MainReceipt` extractor on `buildStage4ConcreteLedger` (no `Classical.choice`!). -/
def concreteLedger_originalMain
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (big : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (body : T) (columns countCall : ℕ)
    (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (hCost : concreteCountCall setupOut.groupedPool.aTailGrp.length columns ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi rowCount peelLimit : ℕ)
    (report : List Bool)
    (original : List (ReachedRow (u * v)))
    (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems)
    {ans : Pick.Answer}
    (r : ReachedMixedLedgerCm.Ready
      (buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
        erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report
        original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert).resident
      (buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
        erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report
        original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert).windows.field
      (buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
        erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report
        original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert).report
      (buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
        erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report
        original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert).peelLimit)
    (hrChosen : r ∈ SelectedRationalRootsCm.chosen
      (buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
        erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report
        original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert).retained ans) :
    MainReceipt (concreteFamilyOfOpened setupOut) none r.source :=
  mainCert.receiptOf r.source (by
    let l := buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
      erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report
      original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
    have hr : r ∈ l.retained := mem_of_mem_chosen_list hrChosen
    have hMemMap : r.source ∈ l.retained.map ReachedMixedLedgerCm.Ready.source :=
      List.mem_map_of_mem hr
    rwa [l.selected] at hMemMap)

/-- Master CRT invariance & certification theorem on `buildStage4ConcreteLedger`:
simultaneously discharges `hMainField`, `hArchiveRows`, `hMixedBook`, `hFieldLt`, `prime`,
`bounded`, `Nonempty MainReceipt`, `replacementUnits`, `narrowWire`, `widePaid`, `sourcePaid`,
`bulkPaid`, `hDirectNormBox`, AND `hNarrowNormBox` (with 2-slot-shifted `shiftedBook`!)! -/
theorem concreteLedger_crt_certified
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (big : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    (body : T) (columns countCall : ℕ)
    (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (hCost : concreteCountCall setupOut.groupedPool.aTailGrp.length columns ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi rowCount peelLimit : ℕ)
    (report : List Bool)
    (original : List (ReachedRow (u * v)))
    (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems) :
    let l := buildStage4ConcreteLedger big setupOut body columns countCall ready hCost
      erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit report
      original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
    let F := concreteFamilyOfOpened setupOut
    l.windows.field = 0 ∧
    l.resident.probes.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems ∧
    l.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left ∧
    (∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen l.retained ans,
      ∀ e ∈ atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field < setupOut.groupedPool.aTailGrp.length + 3) ∧
    (∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen l.retained ans,
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr.Prime) ∧
    (∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen l.retained ans,
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries →
        pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)) ∧
    (∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen l.retained ans,
      Nonempty (MainReceipt F none r.source)) ∧
    (∀ rule ∈ ReachedNarrowCRTLiveSquareCm.rules l,
      ∀ a e, (Sum.inr a, e) ∈ rule.2 →
        IsUnit (ReachedNarrowCRTFieldProductsCm.residue F a)) ∧
    l.resident.narrow = ReachedNarrowMultiRuleFramesCm.rules l.resident.probes.base ms ∧
    (∀ t ∈ WideCompletionGateCm.eligible l.report l.resident.wide, Paid F t) ∧
    (∀ m ∈ ms, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms m.source.field i 1
          (Wave3GCRTArchiveCorrection.atom m.source)) =
      F.keyValue (.prime m.source.parent)) ∧
    (∀ m ∈ ms, ∀ a ∈ m.bulk, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms a.field i 1
          (Wave3GCRTArchiveCorrection.atom a)) = 1) ∧
    (∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen l.retained ans,
      ∀ a ∈ atomPart (PrivateMixedLedgersCm.result r).entries,
        ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
          a.1.field < 2 → a.1.field = slotID j →
          MainReturnedNormFactors.ValidNorm (F.proposal j).form a.1.atom ∧
          NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.1.atom.point) ∧
    (∀ it ∈ pastItems ++ frontItems,
      ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
        it.job.archive.field = slotID j →
        MainReturnedNormFactors.ValidNorm (F.proposal j).form
          (CofinalNarrowIdealCoverCm.fullAtom it.job) ∧
        NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) it.job.archive.point ∧
        CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook it.job) =
          CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut)) := by
  intro l F
  -- Unified key invariant preserved across `OrderedPhysicalPeelCm.peeled`
  let KeyGood : Key StampedAtom → Prop
    | .inl (.prime pr) => pr.Prime ∧ pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)
    | .inl _ => True
    | .inr sa =>
      sa.field < setupOut.groupedPool.aTailGrp.length + 3 ∧
      ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
        sa.field < 2 → sa.field = slotID j →
        MainReturnedNormFactors.ValidNorm (F.proposal j).form sa.atom ∧
        NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) sa.atom.point
  have hRetainedKept : ∀ r ∈ l.retained,
      r.source ∈ DescendantExpandedSparseCm.selected original mask := by
    intro r hr
    have hMemMap : r.source ∈ l.retained.map ReachedMixedLedgerCm.Ready.source :=
      List.mem_map_of_mem hr
    rwa [l.selected] at hMemMap
  have hOrigKeyGood : ∀ r ∈ l.retained, ∀ ent ∈ r.signed.entries, KeyGood ent.1 := by
    intro r hr ent hEnt
    have hKept := hRetainedKept r hr
    have hRec := mainCert.receiptOf r.source hKept
    have hSpEq : r.source.sparse 0 =
        some (InitialMainSignedRowCm.signedRow 0 r.source.index hRec.records) := by
      simp [ReachedRow.sparse, hRec.saved]
    have hSignedEq : r.signed = InitialMainSignedRowCm.signedRow 0 r.source.index hRec.records :=
      Option.some.inj (r.valid.symm.trans hSpEq)
    rw [hSignedEq] at hEnt
    rcases ent with ⟨(rk | sa), z⟩
    · cases rk with
      | sign => exact True.intro
      | denominator _ => exact True.intro
      | prime pr =>
        obtain ⟨line, hLine, a, ha, m, hMemRat, _⟩ := InitialMainSignedRowCm.prime_origin hEnt
        exact (mainCert.atomCert r.source hKept hRec.records hRec.saved line hLine a ha).2.2
          (pr, m) hMemRat
    · change (Sum.inr sa, z) ∈ InitialMainSignedRowCm.entries 0 r.source.index hRec.records at hEnt
      obtain ⟨line, hLine, hWord⟩ := List.mem_flatMap.mp hEnt
      obtain ⟨a, ha, hTerm⟩ := List.mem_flatMap.mp hWord
      simp only [InitialMainSignedRowCm.terms, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hTerm
      rcases hTerm with h1 | h2 | hFac | hAtom
      · cases h1
      · cases h2
      · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hFac
        cases hEq
      · have hSaEq : sa = ⟨0, r.source.index, a⟩ :=
          Sum.inr.inj (congrArg Prod.fst hAtom)
        subst hSaEq
        obtain ⟨hVN, hBox, _⟩ :=
          mainCert.atomCert r.source hKept hRec.records hRec.saved line hLine a ha
        refine ⟨by dsimp only; omega, fun j _ hSlot => ?_⟩
        cases j with
        | none => exact ⟨hVN, hBox⟩
        | some idx => simp [slotID] at hSlot
  have hWideRuleKeyAndUnits : ∀ rule ∈ WideCompletionGateCm.eligible l.report l.resident.wide,
      Paid F rule ∧
      (∀ ent ∈ rule.2, KeyGood ent.1) ∧
      (∀ sa z, (Sum.inr sa, z) ∈ rule.2 →
        IsUnit (ReachedNarrowCRTFieldProductsCm.residue F sa)) := by
    intro rule hElig
    have hInWide : rule ∈ WideReachedQueueArchiveCm.rules wideItems := by
      unfold WideCompletionGateCm.eligible at hElig
      split at hElig
      · cases hElig
      · exact hElig
    obtain ⟨it, hit, hItRule⟩ := List.mem_filterMap.mp hInWide
    cases hRep : it.reply with
    | failed => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hItRule
    | factor _ _ => simp [WideReachedQueueArchiveCm.Item.rule, hRep] at hItRule
    | row w =>
      have hRuleEq : WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w = rule :=
        Option.some.inj (by simpa [WideReachedQueueArchiveCm.Item.rule, hRep] using hItRule)
      subst hRuleEq
      have hOcc1 := wideCert.occurrenceOne it hit w hRep
      refine ⟨wideCert.rulePaid it hit w hRep, ?_, ?_⟩
      · intro ent hEnt
        rcases wideTerms_entry_cases hEnt with hS | hD | ⟨a, ha, pr, m, hPr, hMemRat⟩ | ⟨a, ha, hAt⟩
        · rw [hS]; exact True.intro
        · rw [hD]; exact True.intro
        · rw [hPr]
          exact (wideCert.atomCert it hit w hRep a ha).2.2.2 (pr, m) hMemRat
        · rw [hAt, hOcc1]
          obtain ⟨_, hVN, hBox, _⟩ := wideCert.atomCert it hit w hRep a ha
          refine ⟨by dsimp only; omega, fun j _ hSlot => ?_⟩
          cases j with
          | none => simp [slotID] at hSlot
          | some idx =>
            have hIdx0 : idx = 0 := Fin.ext (Nat.succ.inj hSlot.symm)
            subst hIdx0
            exact ⟨hVN, hBox⟩
      · intro sa z hIn
        rcases wideTerms_entry_cases hIn with hS | hD | ⟨_, _, _, _, hPr, _⟩ | ⟨a, ha, hAt⟩
        · cases hS
        · cases hD
        · cases hPr
        · have hSaEq : sa = ⟨1, it.ordinal, a⟩ := Sum.inr.inj (hAt.trans (hOcc1 ▸ rfl))
          subst hSaEq
          exact (wideCert.atomCert it hit w hRep a ha).1
  have hNarrowPaidAll : ∀ mRule ∈ ms,
      (∀ i, SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms mRule.source.field i 1
          (Wave3GCRTArchiveCorrection.atom mRule.source)) =
        F.keyValue (.prime mRule.source.parent)) ∧
      (∀ a ∈ mRule.bulk, ∀ i,
        SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
          (InitialMainSignedRowCm.terms a.field i 1
            (Wave3GCRTArchiveCorrection.atom a)) = 1) := by
    intro mRule hm
    obtain ⟨jSrc, cutoffSrc, hSF, hSM, hPr, hRP, hDiv, hCutSrc, hChkSrc, hBlkAll⟩ :=
      narrowCert.ruleCert mRule hm
    exact narrow_multi_source_and_bulk_paid setupOut hMatch mRule jSrc hSF hSM hPr hRP hDiv
      cutoffSrc hChkSrc (fun p hp hle => hRoughCut p hp (hle.trans hCutSrc))
      (fun a ha => by
        obtain ⟨jBlk, cutoffBlk, hBF, hBM, hCutBlk, hChkBlk⟩ := hBlkAll a ha
        exact ⟨jBlk, cutoffBlk, hBF, hBM, hChkBlk,
          fun p hp hle => hRoughCut p hp (hle.trans hCutBlk)⟩)
  have hNarrowRuleKeyAndUnits : ∀ rule ∈ l.resident.narrow,
      (∀ ent ∈ rule.2, KeyGood ent.1) ∧
      (∀ sa z, (Sum.inr sa, z) ∈ rule.2 →
        IsUnit (ReachedNarrowCRTFieldProductsCm.residue F sa)) := by
    intro rule hInNar
    have hRoutedLt := narrow_rules_stampRouted l.resident.probes
      (setupOut.groupedPool.aTailGrp.length + 3) pastItems frontItems ms rfl
      narrowCert.archivesEq narrowCert.belowWide
      (fun it hit => ⟨(narrowCert.itemCert it hit).1, (narrowCert.itemCert it hit).2.1⟩)
      rule hInNar
    obtain ⟨mRule, hm, ord0, rfl⟩ := narrowRules_mem_rule hInNar
    obtain ⟨jSrc, cutoffSrc, hSF, hSM, hPr, hRP, hDiv, hCutSrc, hChkSrc, hBlkAll⟩ :=
      narrowCert.ruleCert mRule hm
    refine ⟨?_, ?_⟩
    · intro ent hEnt
      rcases ent with ⟨(rk | sa), z⟩
      · cases rk with
        | sign => exact True.intro
        | denominator _ => exact True.intro
        | prime pr =>
          obtain ⟨arch, hArchIn, exp, hFactorIn⟩ :=
            NarrowOddRuleWordsCm.rational_origin mRule.archives ord0 pr z hEnt
          rcases List.mem_cons.mp hArchIn with rfl | hInBulk
          · obtain ⟨hP, hLe, _⟩ := hChkSrc.2.1 (pr, exp) hFactorIn
            exact ⟨hP, hLe.trans hCutSrc⟩
          · obtain ⟨_, cutoffBlk, _, _, hCutBlk, hChkBlk⟩ := hBlkAll arch hInBulk
            obtain ⟨hP, hLe, _⟩ := hChkBlk.2.1 (pr, exp) hFactorIn
            exact ⟨hP, hLe.trans hCutBlk⟩
      · obtain ⟨_, hLtMax⟩ := hRoutedLt sa z hEnt
        refine ⟨hLtMax, fun _ hLt2 _ => ?_⟩
        obtain ⟨arch, hArchIn, _, rfl⟩ := narrowWords_atom_mem mRule.archives ord0 hEnt
        have h2 : 2 ≤ arch.field := by
          have hInAll : arch ∈ NarrowOddCertificateSurveyCm.archives (pastItems ++ frontItems) := by
            rw [narrowCert.archivesEq]
            exact List.mem_flatMap.mpr ⟨mRule, hm, hArchIn⟩
          obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hInAll
          exact (narrowCert.itemCert it hit).1
        dsimp only at hLt2
        omega
    · intro sa z hIn
      obtain ⟨arch, hArchIn, ord, rfl⟩ := narrowWords_atom_mem mRule.archives ord0 hIn
      rcases List.mem_cons.mp hArchIn with rfl | hInBulk
      · have hUnitQ := (concreteFamily_slot_guards setupOut hMatch jSrc).2.1
        have hTarget := ReachedNarrowCRTArchiveRulesCm.prime_unit (N := u * v) hPr hRP
        have hPosMag : 0 < ReachedNarrowCRTArchiveRulesCm.magnitude
            (F.proposal jSrc).Q (F.proposal jSrc).r mRule.source :=
          Nat.pos_of_ne_zero (fun hZero => by
            have hSeen := hChkSrc.1
            change 0 < ReachedNarrowCRTArchiveRulesCm.magnitude
              (F.proposal jSrc).Q (F.proposal jSrc).r mRule.source / mRule.source.parent at hSeen
            simp [hZero] at hSeen)
        have hFactorUnits : ∀ e ∈ mRule.source.rational.factors, IsUnit (e.1 : ZMod (u * v)) := by
          intro e he
          obtain ⟨hpE, hleE, _⟩ := hChkSrc.2.1 e he
          exact ReachedNarrowCRTArchiveRulesCm.prime_unit hpE
            (hRoughCut e.1 hpE (hleE.trans hCutSrc))
        have hProdUnit := ReachedNarrowCRTArchiveRulesCm.report_unit
          mRule.source.rational.factors hFactorUnits
        have hPairUnit := (Wave3GCRTArchiveResidue.ordinary mRule.source cutoffSrc hSM
          (ordered hPosMag) hPr hDiv hChkSrc hUnitQ hTarget hProdUnit).1
        have hAtomRes : ReachedNarrowCRTFieldProductsCm.residue F
            ⟨mRule.source.field, ord, Wave3GCRTArchiveCorrection.atom mRule.source⟩ =
          PairedPeelingWordCm.residue (u * v) (F.proposal jSrc).Q (F.proposal jSrc).r
            mRule.source :=
          atom_residue F jSrc mRule.source hSF
        exact hAtomRes.symm ▸ hPairUnit
      · obtain ⟨jBlk, cutoffBlk, hBF, hBM, hCutBlk, hChkBlk⟩ := hBlkAll arch hInBulk
        have hUnitQ := (concreteFamily_slot_guards setupOut hMatch jBlk).2.1
        have hFactorUnits : ∀ e ∈ arch.rational.factors, IsUnit (e.1 : ZMod (u * v)) := by
          intro e he
          obtain ⟨hpE, hleE, _⟩ := hChkBlk.2.1 e he
          exact ReachedNarrowCRTArchiveRulesCm.prime_unit hpE
            (hRoughCut e.1 hpE (hleE.trans hCutBlk))
        have hProdUnit := ReachedNarrowCRTArchiveRulesCm.report_unit
          arch.rational.factors hFactorUnits
        have hPairUnit := (Wave3GCRTArchiveResidue.bulk arch cutoffBlk hBM
          (ordered hChkBlk.1) hChkBlk hUnitQ hProdUnit).1
        have hAtomRes : ReachedNarrowCRTFieldProductsCm.residue F
            ⟨arch.field, ord, Wave3GCRTArchiveCorrection.atom arch⟩ =
          PairedPeelingWordCm.residue (u * v) (F.proposal jBlk).Q (F.proposal jBlk).r arch :=
          atom_residue F jBlk arch hBF
        exact hAtomRes.symm ▸ hPairUnit
  have hAllPeeledGood : ∀ r ∈ l.retained,
      ∀ ent ∈ (PrivateMixedLedgersCm.result r).entries, KeyGood ent.1 := by
    intro r hr
    exact CofinalCRTPeeledAtomSupportCm.preserved KeyGood
      (ReachedNarrowCRTLiveSquareCm.rules l) r.signed.entries
      (hOrigKeyGood r hr)
      (fun rl hRl => by
        rcases List.mem_append.mp hRl with hW | hN
        · exact (hWideRuleKeyAndUnits rl hW).2.1
        · exact (hNarrowRuleKeyAndUnits rl hN).1)
  have mem_of_mem_chosen_retained : ∀ {α : Type} {xs : List α} {ans : Pick.Answer} {y : α},
      y ∈ SelectedRationalRootsCm.chosen xs ans → y ∈ xs := by
    intro α xs ans y hy
    unfold SelectedRationalRootsCm.chosen Pick.chosen at hy
    obtain ⟨p, hpZip, hIf⟩ := List.mem_filterMap.mp hy
    by_cases h1 : p.2.2 = 1
    · rw [ite_eq_left h1] at hIf
      have hEq : p.1 = y := Option.some.inj hIf
      rw [← hEq]
      exact (List.of_mem_zip hpZip).1
    · rw [ite_eq_right h1] at hIf
      cases hIf
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · -- hFieldLt
    intro ans r hrChosen a ha
    have hr : r ∈ l.retained := mem_of_mem_chosen_retained hrChosen
    obtain ⟨ent, hEnt, hSome⟩ := List.mem_filterMap.mp ha
    rcases ent with ⟨(rk | sa), z⟩
    · cases hSome
    · have hEq : (sa, z) = a := Option.some.inj hSome
      subst hEq
      exact (hAllPeeledGood r hr (Sum.inr sa, z) hEnt).1
  · -- prime
    intro ans r hrChosen pr z hIn
    have hr : r ∈ l.retained := mem_of_mem_chosen_retained hrChosen
    exact (hAllPeeledGood r hr (Sum.inl (.prime pr), z) hIn).1
  · -- bounded
    intro ans r hrChosen pr z hIn
    have hr : r ∈ l.retained := mem_of_mem_chosen_retained hrChosen
    exact (hAllPeeledGood r hr (Sum.inl (.prime pr), z) hIn).2
  · -- originalMain
    intro ans r hrChosen
    have hr : r ∈ l.retained := mem_of_mem_chosen_retained hrChosen
    exact ⟨mainCert.receiptOf r.source (hRetainedKept r hr)⟩
  · -- replacementUnits
    intro rule hRl sa z hIn
    rcases List.mem_append.mp hRl with hW | hN
    · exact (hWideRuleKeyAndUnits rule hW).2.2 sa z hIn
    · exact (hNarrowRuleKeyAndUnits rule hN).2 sa z hIn
  · -- widePaid
    intro t ht
    exact (hWideRuleKeyAndUnits t ht).1
  · -- sourcePaid
    intro m hm i
    exact (hNarrowPaidAll m hm).1 i
  · -- bulkPaid
    intro m hm a ha i
    exact (hNarrowPaidAll m hm).2 a ha i
  · -- hDirectNormBox
    intro ans r hrChosen a ha j hLt2 hSlot
    have hr : r ∈ l.retained := mem_of_mem_chosen_retained hrChosen
    obtain ⟨ent, hEnt, hSome⟩ := List.mem_filterMap.mp ha
    rcases ent with ⟨(rk | sa), z⟩
    · cases hSome
    · have hEq : (sa, z) = a := Option.some.inj hSome
      subst hEq
      exact (hAllPeeledGood r hr (Sum.inr sa, z) hEnt).2 j hLt2 hSlot
  · -- hNarrowNormBox (using `NarrowOddHistoryCallbackCm.shiftedBook` + `shiftedBook_slot_eq_concreteMergedBook`!)
    intro it hit j hSlot
    obtain ⟨h2Le, _, hSavedEq, hBox, hVN⟩ := narrowCert.itemCert it hit
    refine ⟨hVN j hSlot, hBox, ?_⟩
    rw [hSavedEq]
    unfold NarrowOddHistoryCallbackCm.shiftedBook
    exact shiftedBook_slot_eq_concreteMergedBook setupOut
      (NarrowOddHistoryCallbackCm.slot0Book
        (MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp))
      (NarrowOddHistoryCallbackCm.slot0Book
        (MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp))
      (hSlot ▸ h2Le)

/-! ## Section 3. End-to-End Stage 3 -> Stage 4 Bridge (`Stage34ExecInstBundle` ->
    `ConcreteStage4WitnessPack` -> `Nonempty (FibrePackage checked ...)`) -/

/-- Complete concrete Stage-3-to-Stage-4 execution bundle bridging `Wave3GConcreteGoldenStage3ExecPackCm`
into `Wave3GConcreteGoldenStage4ExecPackCm.ConcreteStage4WitnessPack` on `buildStage4ConcreteLedger`! -/
structure Stage34ExecInstBundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (phys : letI : NeZero (u * v) := ⟨pos.ne'⟩
      PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (hMatch : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupProposalsMatched setupOut) where
  -- Stage-1 archive `OutcomeR` witnesses
  MMainSeed : ℕ
  MWideSeed : ℕ
  MGrpSeed : ℕ
  outsMain : List (Outcome (u * v) (Accepted (nMain (u * v))))
  rowsMain : List T
  outsWide : List (Outcome (u * v) (Accepted (nWide (B column) (u * v))))
  rowsWide : List T
  outsGrp : List (Outcome (u * v) (Accepted (nGrp (u * v))))
  rowsGrp : List T
  hTypedMain : List.Forall₂ (OutcomeR (u * v) (Strong (nMain (u * v)))) outsMain rowsMain
  hAccMain : letI : NeZero (u * v) := ⟨pos.ne'⟩
    AcceptedFieldArchiveCm.accepted outsMain = [setupOut.main.leafMain]
  hTypedWide : List.Forall₂ (OutcomeR (u * v) (Strong (nWide (B column) (u * v)))) outsWide rowsWide
  hAccWide : letI : NeZero (u * v) := ⟨pos.ne'⟩
    AcceptedFieldArchiveCm.accepted outsWide = [setupOut.wide.leafWide]
  hTypedGrp : List.Forall₂ (OutcomeR (u * v) (Strong (nGrp (u * v)))) outsGrp rowsGrp
  hAccGrp : letI : NeZero (u * v) := ⟨pos.ne'⟩
    AcceptedFieldArchiveCm.accepted outsGrp =
      setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp
  -- Concrete post-Stage-3 anchor ledger components (`buildStage4ConcreteLedger`)
  countCall : ℕ
  hCountCall : letI : NeZero (u * v) := ⟨pos.ne'⟩
    concreteCountCall setupOut.groupedPool.aTailGrp.length
      (Nat.find (concreteFamily_ready setupOut hMatch MMainSeed MWideSeed MGrpSeed
        hTypedMain hAccMain hTypedWide hAccWide hTypedGrp hAccGrp)) ≤ countCall
  erasure : Store WideQualifiedMaskCm.Port Cell
  wideItems : List (WideReachedQueueArchiveCm.Item (u * v))
  firstMulti : List ReachedNarrowMultiRuleFramesCm.Multi
  laterMulti : List ReachedNarrowMultiRuleFramesCm.Multi
  pastItems : List NarrowOddCertificateSurveyCm.Item
  frontItems : List NarrowOddCertificateSurveyCm.Item
  aux : T
  ctx : T
  lo : ℕ
  hi : ℕ
  minRows : ℕ
  rowCount : ℕ
  peelLimit : ℕ
  cap : ℕ
  flags : List Bool
  report : List Bool
  original : List (ReachedRow (u * v))
  mask : List Bool
  hLatch : erasure WidePeelFromErasureCm.latchSource =
    LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report)
  hShape : original.length = mask.length
  hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask
  hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
    ∀ row, r.sparse 0 = some row →
      ReadyPeelFits peelLimit
        (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
          ReachedNarrowMultiRuleFramesCm.rules rowCount (firstMulti ++ laterMulti)) row
  hTrimLen : original.length ≤ 2 * minRows
  hMinLe : 2 * minRows ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v)
  mainCert : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ConcreteMainOriginCert setupOut rowCount original mask
  wideCert : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ConcreteWideItemsCert setupOut rowCount wideItems
  narrowCert : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ConcreteNarrowMultiCert setupOut rowCount (firstMulti ++ laterMulti) pastItems frontItems
  -- Anchor ledger quota & capped-alignment `presents`
  hQuotaRef : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ (big : 1 < u * v),
      let readyEx := concreteFamily_ready setupOut hMatch MMainSeed MWideSeed MGrpSeed
        hTypedMain hAccMain hTypedWide hAccWide hTypedGrp hAccGrp
      let ref := buildStage4ConcreteLedger big setupOut
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
        (Nat.find readyEx) countCall (Nat.find_spec readyEx) hCountCall erasure wideItems
        (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
        report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
      CofinalFormedSparseQuotaCm.Quota ref.records ref.count
  presents : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ (big : 1 < u * v),
      let readyEx := concreteFamily_ready setupOut hMatch MMainSeed MWideSeed MGrpSeed
        hTypedMain hAccMain hTypedWide hAccWide hTypedGrp hAccGrp
      let ref := buildStage4ConcreteLedger big setupOut
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
        (Nat.find readyEx) countCall (Nat.find_spec readyEx) hCountCall erasure wideItems
        (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
        report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
      ∀ r ∈ ref.origins,
        ∃ i ∈ (Finset.univ : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates)))),
          i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags r.index
  -- Stage-3 -> Stage-4 chronological coin-reader bridge (`pfxOfTail_concreteTailS_read`)
  afterWideProbe : List Bool
  afterMain : List Bool
  midN : List Bool
  midS : List Bool
  pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw
  sOut : SetupTailOut
  mainRecs : List (Record (u * v))
  wideOuts : List (Outcome (u * v) Word)
  narSum : phys.NarrowSummary
  hAfterSetup : letI : NeZero (u * v) := ⟨pos.ne'⟩
    (pfxAfterSetup rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some ((pOut, sOut), afterWideProbe)
  hMainRead : (phys.mainCascadeReader pOut sOut).read afterWideProbe = some (mainRecs, afterMain)
  hWideRead : (phys.wideQueueReader pOut sOut mainRecs).read afterMain = some (wideOuts, midN)
  hNarRead : (phys.narrowSummaryReader pOut (sOut, mainRecs, wideOuts)).read midN =
    some (narSum, midS)
  hTailSDepth : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ p, (concreteTailS column privateRates phys p).depth ≤
      sparseTailBudget column s.toAdmitted.fresh (u * v)
  hAdmitS : letI : NeZero (u * v) := ⟨pos.ne'⟩
    admitOnTail (B privateRates) (ζ privateRates)
      (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood) (x.1, x.2.1)
      (pOut, ((sOut, mainRecs, wideOuts), narSum))
  hRefEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ (big : 1 < u * v),
      let readyEx := concreteFamily_ready setupOut hMatch MMainSeed MWideSeed MGrpSeed
        hTypedMain hAccMain hTypedWide hAccWide hTypedGrp hAccGrp
      phys.ledgerOfSummary (x.1, x.2.1) (pOut, ((sOut, mainRecs, wideOuts), narSum)) =
        buildStage4ConcreteLedger big setupOut
          (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
            outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
          (Nat.find readyEx) countCall (Nat.find_spec readyEx) hCountCall erasure wideItems
          (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
          report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
  hMidSLen : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ (big : 1 < u * v),
      let readyEx := concreteFamily_ready setupOut hMatch MMainSeed MWideSeed MGrpSeed
        hTypedMain hAccMain hTypedWide hAccWide hTypedGrp hAccGrp
      let ref := buildStage4ConcreteLedger big setupOut
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
        (Nat.find readyEx) countCall (Nat.find_spec readyEx) hCountCall erasure wideItems
        (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
        report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
      Wave3GSparseFiniteLossCm.sparsePacketLen ref.records ref.count ≤ midS.length
  -- Per-fibre Stage 1–4 execution replay across all `t : Fibre x.1 (endpointClasses x.1 x.2.1)`
  memberOf : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ (big : 1 < u * v) (columns : ℕ)
      (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp) columns)
      (q : ℕ) (positive : 0 < q),
      q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      let readyEx := concreteFamily_ready setupOut hMatch MMainSeed MWideSeed MGrpSeed
        hTypedMain hAccMain hTypedWide hAccWide hTypedGrp hAccGrp
      let ref := buildStage4ConcreteLedger big setupOut
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
        (Nat.find readyEx) countCall (Nat.find_spec readyEx) hCountCall erasure wideItems
        (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
        report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
      ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
        ExactMemberStage4Inputs column privateRates margin k
          setupOut.groupedPool.aTailGrp.length pos big
          rh (Link1AcceptedClosure.production_character_grh grh)
          x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
          (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) ref
          (concreteFamilyOfOpened setupOut)
          (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
            outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
          (concreteCaps (concreteFamilyOfOpened setupOut) ref) q positive
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut)
            (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
              outsMain rowsMain outsWide rowsWide outsGrp rowsGrp) columns ready)
          (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
  anchorLedgerEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ (big : 1 < u * v) (columns : ℕ)
      (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp) columns)
      (q : ℕ) (positive : 0 < q)
      (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v)),
      let readyEx := concreteFamily_ready setupOut hMatch MMainSeed MWideSeed MGrpSeed
        hTypedMain hAccMain hTypedWide hAccWide hTypedGrp hAccGrp
      (memberOf big columns ready q positive hq
        (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)).ledger =
      buildStage4ConcreteLedger big setupOut
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
        (Nat.find readyEx) countCall (Nat.find_spec readyEx) hCountCall erasure wideItems
        (firstMulti ++ laterMulti) pastItems frontItems aux ctx lo hi rowCount peelLimit
        report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert

/-- Assemble `ConcreteStage4WitnessPack` directly from `Stage34ExecInstBundle`, automatically
constructing `reference := buildStage4ConcreteLedger ...`, chaining `pfxOfTail_concreteTailS_read`,
and discharging all 14 structural & CRT ledger invariants via `concreteLedger_crt_certified`! -/
def buildConcreteStage4WitnessPack
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    (phys : letI : NeZero (u * v) := ⟨pos.ne'⟩
      PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : Wave3GConcreteGoldenStages23Cm.WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (hMatch : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupProposalsMatched setupOut)
    (b : Stage34ExecInstBundle rh grh column privateRates margin k odd pos s phys
      x hA afterA setupOut hMatch) :
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let rdr := concreteStage34RawReaders column privateRates phys wideRawOf
    ConcreteStage4WitnessPack rh grh column privateRates margin k odd pos s
      rdr.dfltCS rdr.rawTailS rdr.rawLedgerOf x hA afterA setupOut hMatch :=
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let hBig : 1 < u * v := by
    have hu : 2 < u := Fact.out
    have hv : 2 < v := Fact.out
    have hu3 : 3 ≤ u := hu
    have hv3 : 3 ≤ v := hv
    have h9 : 9 ≤ u * v := Nat.mul_le_mul hu3 hv3
    omega
  let readyEx := concreteFamily_ready setupOut hMatch
    b.MMainSeed b.MWideSeed b.MGrpSeed
    b.hTypedMain b.hAccMain b.hTypedWide b.hAccWide b.hTypedGrp b.hAccGrp
  let cols0 := Nat.find readyEx
  let ready0 := Nat.find_spec readyEx
  let ref := buildStage4ConcreteLedger hBig setupOut
    (concreteBodyOfOpened setupOut b.MMainSeed b.MWideSeed b.MGrpSeed
      b.outsMain b.rowsMain b.outsWide b.rowsWide b.outsGrp b.rowsGrp)
    cols0 b.countCall ready0 b.hCountCall b.erasure b.wideItems
    (b.firstMulti ++ b.laterMulti) b.pastItems b.frontItems b.aux b.ctx b.lo b.hi
    b.rowCount b.peelLimit b.report b.original b.mask b.hLatch b.hShape b.hActualMask
    b.hPeelFits b.mainCert b.wideCert b.narrowCert
  let hCert := concreteLedger_crt_certified hBig setupOut hMatch hRoughCut
    (concreteBodyOfOpened setupOut b.MMainSeed b.MWideSeed b.MGrpSeed
      b.outsMain b.rowsMain b.outsWide b.rowsWide b.outsGrp b.rowsGrp)
    cols0 b.countCall ready0 b.hCountCall b.erasure b.wideItems
    (b.firstMulti ++ b.laterMulti) b.pastItems b.frontItems b.aux b.ctx b.lo b.hi
    b.rowCount b.peelLimit b.report b.original b.mask b.hLatch b.hShape b.hActualMask
    b.hPeelFits b.mainCert b.wideCert b.narrowCert
  have hRefIndep : ∀ (big' : 1 < u * v),
      buildStage4ConcreteLedger big' setupOut
        (concreteBodyOfOpened setupOut b.MMainSeed b.MWideSeed b.MGrpSeed
          b.outsMain b.rowsMain b.outsWide b.rowsWide b.outsGrp b.rowsGrp)
        cols0 b.countCall ready0 b.hCountCall b.erasure b.wideItems
        (b.firstMulti ++ b.laterMulti) b.pastItems b.frontItems b.aux b.ctx b.lo b.hi
        b.rowCount b.peelLimit b.report b.original b.mask b.hLatch b.hShape b.hActualMask
        b.hPeelFits b.mainCert b.wideCert b.narrowCert = ref := by
    intro big'
    unfold buildStage4ConcreteLedger
    rfl
  { MMainSeed := b.MMainSeed
    MWideSeed := b.MWideSeed
    MGrpSeed := b.MGrpSeed
    outsMain := b.outsMain
    rowsMain := b.rowsMain
    outsWide := b.outsWide
    rowsWide := b.rowsWide
    outsGrp := b.outsGrp
    rowsGrp := b.rowsGrp
    hTypedMain := b.hTypedMain
    hAccMain := b.hAccMain
    hTypedWide := b.hTypedWide
    hAccWide := b.hAccWide
    hTypedGrp := b.hTypedGrp
    hAccGrp := b.hAccGrp
    reference := ref
    hQuotaRef := b.hQuotaRef hBig
    minRows := b.minRows
    hTrimLen := b.hTrimLen
    hMinLe := b.hMinLe
    aS := (b.pOut, ((b.sOut, b.mainRecs, b.wideOuts), b.narSum))
    midS := b.midS
    hTailSDepth := b.hTailSDepth
    hReadS := pfxOfTail_concreteTailS_read rh grh column privateRates phys (x.1, x.2.1)
      (List.ofFn x.2.2) b.afterWideProbe b.afterMain b.midN b.midS b.pOut b.sOut
      b.mainRecs b.wideOuts b.narSum b.hAfterSetup b.hMainRead b.hWideRead b.hNarRead
    hAdmitS := b.hAdmitS
    hRefEq := b.hRefEq hBig
    hMidSLen := b.hMidSLen hBig
    cap := b.cap
    flags := b.flags
    presents := b.presents hBig
    hMainField := hCert.1
    pastItems := b.pastItems
    frontItems := b.frontItems
    hArchiveRows := hCert.2.1
    hMixedBook := hCert.2.2.1
    hFieldLt := hCert.2.2.2.1
    prime := hCert.2.2.2.2.1
    bounded := hCert.2.2.2.2.2.1
    originalMain := fun r hrChosen =>
      concreteLedger_originalMain hBig setupOut
        (concreteBodyOfOpened setupOut b.MMainSeed b.MWideSeed b.MGrpSeed
          b.outsMain b.rowsMain b.outsWide b.rowsWide b.outsGrp b.rowsGrp)
        cols0 b.countCall ready0 b.hCountCall b.erasure b.wideItems
        (b.firstMulti ++ b.laterMulti) b.pastItems b.frontItems b.aux b.ctx b.lo b.hi
        b.rowCount b.peelLimit b.report b.original b.mask b.hLatch b.hShape b.hActualMask
        b.hPeelFits b.mainCert b.wideCert b.narrowCert r hrChosen
    replacementUnits := hCert.2.2.2.2.2.2.2.1
    ms := b.firstMulti ++ b.laterMulti
    narrowWire := hCert.2.2.2.2.2.2.2.2.1
    widePaid := hCert.2.2.2.2.2.2.2.2.2.1
    sourcePaid := hCert.2.2.2.2.2.2.2.2.2.2.1
    bulkPaid := hCert.2.2.2.2.2.2.2.2.2.2.2.1
    hDirectNormBox := hCert.2.2.2.2.2.2.2.2.2.2.2.2.1
    hNarrowNormBox := hCert.2.2.2.2.2.2.2.2.2.2.2.2.2
    memberOf := fun large columns ready q positive hq t => by
      have hEq := hRefIndep large
      exact hEq ▸ b.memberOf large columns ready q positive hq t
    anchorLedgerEq := fun large columns ready q positive hq => by
      have hEq := hRefIndep large
      cases hEq
      exact b.anchorLedgerEq large columns ready q positive hq }

/-- End-to-end Stage-3 -> Stage-4 execution instantiation closure:
combines `Stage34ExecInstBundle`, `buildConcreteStage4WitnessPack`, and
`stage4_witness_pack_fibrePackage` to deliver
`Nonempty (Wave3GRealizedCRTViewCm.FibrePackage checked ...)`! -/
theorem stage34_exec_inst_fibrePackage
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    (hPktFit : letI : NeZero (u * v) := ⟨pos.ne'⟩
      ∀ l : Ledger (u * v),
        CofinalFormedSparseQuotaCm.Quota l.records l.count →
        l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v) →
        Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count ≤
          sparseTailBudget column s.toAdmitted.fresh (u * v))
    (phys : letI : NeZero (u * v) := ⟨pos.ne'⟩
      PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : Wave3GConcreteGoldenStages23Cm.WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hadmit : let cg := Link1AcceptedClosure.production_character_grh grh
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask x)
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hunit : IsUnit ((canonical x.1).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    (hnotSparse : letI : NeZero (u * v) := ⟨pos.ne'⟩
      let rdr := concreteStage34RawReaders column privateRates phys wideRawOf
      ¬ concreteSparseBad rh grh column privateRates
          s.toAdmitted.before s.toAdmitted.fresh
          (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
          rdr.dfltCS rdr.rawTailS rdr.rawLedgerOf x)
    (hA : History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (hMatch : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupProposalsMatched setupOut)
    (b : Stage34ExecInstBundle rh grh column privateRates margin k odd pos s phys
      x hA afterA setupOut hMatch)
    (hCount32 : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ b.mask.count true) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    Nonempty (FibrePackage checked privateRates (publicBudget k (u * v)) (u * v).size
      (actualStore column privateRates margin k pos rh cg)
      (admitOn rh cg (B privateRates) (ζ privateRates) s.toAdmitted.fresh s.toAdmitted.mask)
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)) := by
  intro cg
  have : NeZero (u * v) := ⟨pos.ne'⟩
  let rdr := concreteStage34RawReaders column privateRates phys wideRawOf
  let pack := buildConcreteStage4WitnessPack rh grh column privateRates margin k odd pos s
    hRoughCut phys wideRawOf x hA afterA setupOut hMatch b
  exact stage4_witness_pack_fibrePackage rh grh odd pos s hRoughCut hPktFit
    rdr.dfltCS rdr.rawTailS rdr.rawLedgerOf x hadmit hfault hunit hnoEarlySlot hnotSparse
    hA afterA setupOut hMatch pack hCount32

end Wave3GConcreteGoldenExecInstCm

#print axioms Wave3GConcreteGoldenExecInstCm.concreteCountCall
#print axioms Wave3GConcreteGoldenExecInstCm.counts_call_of_ready
#print axioms Wave3GConcreteGoldenExecInstCm.concreteSourceBook_eq
#print axioms Wave3GConcreteGoldenExecInstCm.concreteMountedOfSlot
#print axioms Wave3GConcreteGoldenExecInstCm.peelStepMax
#print axioms Wave3GConcreteGoldenExecInstCm.peelFits_of_peelStepMax_le
#print axioms Wave3GConcreteGoldenExecInstCm.StampRouted
#print axioms Wave3GConcreteGoldenExecInstCm.trace_of_all_routed
#print axioms Wave3GConcreteGoldenExecInstCm.narrow_rules_stampRouted
#print axioms Wave3GConcreteGoldenExecInstCm.concreteWindowsLimit
#print axioms Wave3GConcreteGoldenExecInstCm.concreteWindowsLimit_fits
#print axioms Wave3GConcreteGoldenExecInstCm.ReadyPeelFits
#print axioms Wave3GConcreteGoldenExecInstCm.readyPeelFits_nil
#print axioms Wave3GConcreteGoldenExecInstCm.concretePeelLimit
#print axioms Wave3GConcreteGoldenExecInstCm.concretePeelLimit_fits
#print axioms Wave3GConcreteGoldenExecInstCm.buildConcreteReady
#print axioms Wave3GConcreteGoldenExecInstCm.buildConcreteLedger
#print axioms Wave3GConcreteGoldenExecInstCm.buildConcreteLedger_recoverFit
#print axioms Wave3GConcreteGoldenExecInstCm.ConcreteMainOriginCert
#print axioms Wave3GConcreteGoldenExecInstCm.ConcreteWideItemsCert
#print axioms Wave3GConcreteGoldenExecInstCm.wideItemsCert_of_book
#print axioms Wave3GConcreteGoldenExecInstCm.ConcreteNarrowMultiCert
#print axioms Wave3GConcreteGoldenExecInstCm.concreteProbesOfOpened
#print axioms Wave3GConcreteGoldenExecInstCm.buildStage4ConcreteLedger
#print axioms Wave3GConcreteGoldenExecInstCm.concreteLedger_originalMain
#print axioms Wave3GConcreteGoldenExecInstCm.concreteLedger_crt_certified
#print axioms Wave3GConcreteGoldenExecInstCm.Stage34ExecInstBundle
#print axioms Wave3GConcreteGoldenExecInstCm.buildConcreteStage4WitnessPack
#print axioms Wave3GConcreteGoldenExecInstCm.stage34_exec_inst_fibrePackage
