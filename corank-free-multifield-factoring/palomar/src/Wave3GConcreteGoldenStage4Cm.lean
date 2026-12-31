/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteCRTDepositRootCm
public import Wave3GConcreteAuxAndSparseWiringCm
public import Wave3GConcreteSparseStageCm
public import Wave3GSparseQuotaInstCm
public import Wave3GConcretePrivMaxRateCm
public import Wave3GConcreteStages23ExecCm
public import Wave3GConcreteRunsFromLandingCm
public import Wave3GConcreteMultiMixedExecCm
public import Wave3GConcreteMixedWorkBoundsCm
public import Wave3GConcreteWideNarrowChainCm
public import CofinalAcceptedPrimitiveFieldCm
public import CofinalReachedColumnOriginsCm
public import CofinalNarrowIdealCoverCm
public import CofinalTypedTerminalAtomCm
public import NativeMixedPrepared
public import NativeProbeHeight
public import NativeRetainedField
public import SelectedFieldColumns
public import LiteralPublicFieldRoot
public import LiteralPublicSquare
public import LiteralPublicFlags
public import Batteries.Tactic.OpenPrivate
import all NativeMixedPrepared
import all NativeProbeHeight
import all NativeRetainedField
import all SelectedFieldColumns
import all LiteralPublicFieldRoot
import all LiteralPublicSquare
import all LiteralPublicFlags
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import CofinalWinningMixedDriverCm
public import ReachedSignedEndpointCm
import all ReachedSignedEndpointCm
import all Wave3GRealizedCRTViewCm
import all CofinalTypedTerminalAtomCm
import all Wave3GConcreteCRTDepositRootCm

public section

/-! Golden Witness Part 3 — Stage 4:
1. Automatic discharge of `IsUnit delta` (hence `hDeltaNeZero`), `(recoverPrepared low pkt.product).isSome = true`
   (`hRecover`), and multi-field fold non-failure (`hNoFoldFactor`) on the Stage-4 mixed store
   (`depositRoot_at_bitSize_complete`), proved from accepted field / probe certificates and the
   expanded sparse matrix dependency kernel parity (`ReachedNarrowCRTDependencyCm.live`).
2. Concrete `.sparse` phase predicate (`goldenSparseBad`), room-level eventual `.sparse` bound
   (`goldenSparseBad_room_eventual`), and deterministic non-fault unpack (`not_goldenSparseBad_accepted`).
3. End-to-end post-`scan2` execution (`multi_rules_and_recipes_exec` + `wide_first_mixed_exec_bounded` +
   `wire_member_and_resume_exec`) -> `WideNarrowTrace` -> `DirectMemberWitness` ->
   `Nonempty (Wave3GRealizedCRTViewCm.FibrePackage checked ...)` (`golden_stage4_fibrePackage`). -/

noncomputable section
namespace Wave3GConcreteGoldenStage4Cm

open Filter BitTape BitXCode BitYBackend BitTape.Packing
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open CofinalWinningDriverCm (Tape receipt canContinue)
open CofinalWinningMixedDriverCm (scan found)
open CofinalWinningPostNarrowCm (wideRun)
open CofinalPostNarrowRulesCm (mirrorMain narrowAt)
open CofinalPostNarrowRecipeSlotsCm (recipeSource)
open CofinalWidePortsMountCm (mainCursor)
open CofinalWideFirstHistoryCm (install)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateMixedDriverTailCm (Ledger Exit chosen tagAt compactAt drawBits)
open ReachedNarrowCRTSelectedDepositCm (Root)
open ReachedNarrowCRTLiveSquareCm (MainReceipt)
open ReachedNarrowCRTRuleBookCm (Paid)
open ReachedNarrowCRTPublicCm (Common publicResult)
open ReachedNarrowCRTMemberMountCm (Wire)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTFieldProductsCm (slot_exact selectedField)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open KalaiCompositeHalving
open PrivateChronological (canonPair)
open RamifiedTranslation (A)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GRealizedCRTViewCm (FibrePackage)
open Wave3GActualStoreCm (actualStore)
open Wave3GFloorReductionCm (admitOn)
open PrivateVirtualUniform (prob)
open ExpandedRadixRecoveryCm (overlay)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open CofinalWinningMixedDriverCm (resume)
open private chosenMap chosenIndices from ReachedSignedEndpointCm
open scoped Classical BigOperators Polynomial

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 180000
set_option linter.style.haveILetI false

-- Keep heavy computable definitions opaque to `whnf` during unification where safe
-- (note: `Block` values carry `.Aux` types used by `Fintype` synthesis on `.subcall`,
-- so we keep `Block` structures reducible and mark pure computable functions irreducible).
attribute [local irreducible]
  Wave3GConcretePrivMaxRateCm.sourceEnvelope
  Wave3GConcretePrivMaxRateCm.privEnvelope

/-! ## Section 1. Automatic Discharge of `IsUnit delta`, `recoverPrepared.isSome` & `depositRoot_at_bitSize_complete` -/

/-- Two `SignedCertificates.Probe`s (possibly typed over extensionally equal polynomials)
agree on their prime modulus `p` and residue root `r`. -/
@[expose] def ProbeSame {f₁ f₂ : Polynomial ℤ}
    (q₁ : SignedCertificates.Probe f₁) (q₂ : SignedCertificates.Probe f₂) : Prop :=
  ∃ hp : q₁.p = q₂.p, hp ▸ q₁.r = q₂.r

/-- Complete field-setup, probe-usability, and callback-trace certificate for
resident field slot `j : FieldSlot k` on `l : Ledger N`. -/
structure SlotTraceCertified {N k : ℕ} [NeZero N]
    (F : Family N k) (l : Ledger N)
    (keep : ℕ → Prop) (j : FieldSlot k) : Prop where
  /-- Accepted field setup derivative unit (`PhysicalFieldSetup.ValidField.derivativeUnit`). -/
  derivUnit : IsUnit (Polynomial.aeval (F.proposal j).m (Polynomial.derivative (F.proposal j).f))
  /-- Simultaneous Selmer-class probe separation (`SignedCertificates.Usable`). -/
  usable : SignedCertificates.Usable (F.proposal j).beta (F.proposal j).f
    (F.proposal j).A keep (F.probes j)
  /-- Probe primes exceed `|(F.proposal j).A|` (`ProbeBook.prime_large`). -/
  probeA : ∀ q : Fin (F.probeCount j), ((F.proposal j).A).natAbs < (F.probes j q).p
  /-- Direct Main/Wide callback visits at `slotID j` carry verified atom norms,
  probe-separated norms, and matching compact probe book entries. -/
  directVisits : ∀ (a : ExpandedSignedSplitCm.SignedAtom)
    (m : MainExpandedFlagsCm.Mounted l.resident.probes.mixed a),
    a.1.field = slotID j →
    MainReturnedNormFactors.ValidNorm (F.proposal j).form a.1.atom ∧
    (∀ q : Fin (F.probeCount j),
      FieldIncidences.norm (F.proposal j).form a.1.atom.point < (F.probes j q).p) ∧
    ∃ hc : NativeProbeIdealField.count (m.source.fields m.source.field) = F.probeCount j,
      ∀ q : Fin (F.probeCount j),
        ProbeSame (m.source.probes m.source.field (q.cast hc.symm)).val (F.probes j q)
  /-- Corrected Narrow archive rows at `slotID j` carry verified `fullAtom` norms,
  probe-separated norms, and matching compact probe book entries. -/
  narrowArchives : ∀ req : CorrectedArchiveFrameCm.Request,
    req.archive.field = slotID j →
    (∃ (bound : ℕ)
      (fit : ∀ e ∈ Wave3GCRTParityRow.entries (CorrectedArchiveFrameCm.request req),
        (Wave3GCRTParityLabels.code e.1).size ≤ bound),
      CorrectedPrivateSurveyCm.Public.archive
        (CorrectedArchiveFrameCm.request req) bound fit ∈ l.resident.probes.archive) →
    MainReturnedNormFactors.ValidNorm (F.proposal j).form
      (CofinalNarrowIdealCoverCm.fullAtom req) ∧
    (∀ q : Fin (F.probeCount j),
      FieldIncidences.norm (F.proposal j).form req.archive.point < (F.probes j q).p) ∧
    ∃ hc : NativeProbeIdealField.count (req.fields req.field) = F.probeCount j,
      ∀ q : Fin (F.probeCount j),
        ProbeSame (req.probes req.field (q.cast hc.symm)).val (F.probes j q)

/-- Extract `qUnit`, `leadUnit`, and `derivUnit` directly from `PhysicalFieldSetup.ValidField`
on `P : NativeInitializedField.Proposal N n`. -/
theorem validField_proposal_guards {N n : ℕ} [NeZero N]
    (P : NativeInitializedField.Proposal N n)
    (hValid : PhysicalFieldSetup.ValidField (N := N) P.Q P.r P.base P.tape P.form) :
    IsUnit (P.Q : ZMod N) ∧
    IsUnit (P.A : ZMod N) ∧
    IsUnit (Polynomial.aeval P.m (Polynomial.derivative P.f)) :=
  ⟨hValid.qUnit, hValid.leadUnit, hValid.derivativeUnit⟩

/-- Extract `qUnit`, `leadUnit`, and `derivUnit` directly from a `.row` return of
`PhysicalFieldSetup.run` (via `PhysicalFieldSetup.returned`). -/
theorem run_row_proposal_guards {N n : ℕ} [NeZero N]
    (P : NativeInitializedField.Proposal N n)
    (hRun : ∃ out, PhysicalFieldSetup.run (N := N) P.Q P.r P.base P.tape = .row out) :
    IsUnit (P.Q : ZMod N) ∧
    IsUnit (P.A : ZMod N) ∧
    IsUnit (Polynomial.aeval P.m (Polynomial.derivative P.f)) :=
  NativeProbeCheckedFamily.guardOfReturn P hRun

/-- Extract `probeA : ∀ q, P.A.natAbs < (F.probes j q).p` directly from a printed
`NativeMixedPrepared.Family.ProbeBook F`. -/
theorem probeA_of_probeBook {N k : ℕ}
    (F : Family N k) (T : NativeMixedPrepared.Family.ProbeBook F) (j : FieldSlot k) :
    ∀ q : Fin (F.probeCount j), ((F.proposal j).A).natAbs < (F.probes j q).p :=
  fun q => (NativeProbeHeight.leading_le (F.proposal j) _).trans_lt
    (NativeMixedPrepared.Family.ProbeBook.prime_large F T j q)

/-- `delta = evaluate ((P.A : ZMod N) * P.m) (derivativeWord (low P))` is a unit in `ZMod N`
whenever `P.A` and `aeval P.m (derivative P.f)` are units in `ZMod N`. -/
theorem delta_isUnit_of_proposal {N n : ℕ}
    (P : NativeInitializedField.Proposal N n)
    (hA : IsUnit (P.A : ZMod N))
    (hDeriv : IsUnit (Polynomial.aeval P.m (Polynomial.derivative P.f))) :
    IsUnit (LiteralPublicFieldRoot.evaluate ((P.A : ZMod N) * P.m)
      (LiteralPublicSquare.derivativeWord (LiteralPhysicalFieldData.low P))) := by
  rw [LiteralPublicFieldRoot.evaluate_eq, LiteralPublicSquare.derivative_value,
    LiteralPhysicalFieldData.modulus_eq]
  exact P.modularDerivative hA hDeriv

/-- When `1 < N`, `delta` is automatically nonzero (`hDeltaNeZero`). -/
theorem delta_ne_zero_of_proposal {N n : ℕ}
    (big : 1 < N)
    (P : NativeInitializedField.Proposal N n)
    (hA : IsUnit (P.A : ZMod N))
    (hDeriv : IsUnit (Polynomial.aeval P.m (Polynomial.derivative P.f))) :
    LiteralPublicFieldRoot.evaluate ((P.A : ZMod N) * P.m)
      (LiteralPublicSquare.derivativeWord (LiteralPhysicalFieldData.low P)) ≠ 0 := by
  haveI : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (ne_of_gt big)
  exact (delta_isUnit_of_proposal P hA hDeriv).ne_zero

private theorem zmod2_indicator_ne_zero (x : ZMod 2) :
    (if x ≠ 0 then (1 : ZMod 2) else 0) = x := by
  rcases BitYSparseCode.bits_cases x with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem expanded_algebraic_row_exact {N field limit : ℕ}
    {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : ReachedMixedLedgerCm.Ready (N := N) c field report limit)
    (col : Wave3GCRTParityLabels.Column)
    (alg : Wave3GCRTParityLabels.isAlgebraic col) :
    Wave3GCRTParityLabels.code col ∈ ExpandedLedgerSurveyCm.row r.expanded ↔
      SparseParityRuns.weight Wave3GCRTParityLabels.code col r.terms ≠ 0 := by
  have hpos : Wave3GCRTParityLabels.code col ≠ 0 :=
    (Wave3GCRTParityLabels.code_positive col).ne'
  change Wave3GCRTParityLabels.code col ∈
    0 :: ExpandedRelationParityCm.keys r.expanded.expanded ↔ _
  rw [List.mem_cons, or_iff_right hpos, ExpandedRelationParityCm.keys,
    SparseParityRuns.mem_flags id Function.injective_id]
  rw [CofinalReachedColumnOriginsCm.typed_weight r col alg]

/-- Every algebraic parity column (`ideal` or `character`) has zero sum across
the retained rows selected by a kernel vector `dep` of the materialized sparse matrix. -/
theorem expanded_algebraic_kernel_zero {N : ℕ}
    (l : Ledger N)
    (dep : Fin (ExpandedLedgerSurveyCm.rows l.records).length → ZMod 2)
    (null : (PrivateLedgerColumnCm.matrix (ExpandedLedgerSurveyCm.rows l.records)).transpose.mulVec dep = 0)
    (col : Wave3GCRTParityLabels.Column)
    (alg : Wave3GCRTParityLabels.isAlgebraic col) :
    ((SelectedRationalRootsCm.chosen l.retained
      (some (SparseSequentialProducts.coordinates dep))).map
        (fun r => SparseParityRuns.weight Wave3GCRTParityLabels.code col r.terms)).sum = 0 := by
  let table := ExpandedLedgerSurveyCm.rows l.records
  have hsize : table.length = l.retained.length := by
    simp [table, PrivateMixedDriverTailCm.Ledger.records, ExpandedLedgerSurveyCm.rows]
  let actual (i : Fin table.length) := l.retained.get (Fin.cast hsize i)
  have row_at (i : Fin table.length) :
      table.get i = ExpandedLedgerSurveyCm.row (actual i).expanded := by
    have inRaw : i.val < l.retained.length := i.isLt.trans_eq hsize
    have inMap : i.val < ((l.retained.map ReachedMixedLedgerCm.Ready.expanded).map
        ExpandedLedgerSurveyCm.row).length := by
      simpa only [List.length_map] using inRaw
    change ((l.retained.map ReachedMixedLedgerCm.Ready.expanded).map
      ExpandedLedgerSurveyCm.row)[i.val]'inMap =
      ExpandedLedgerSurveyCm.row (l.retained[i.val]'inRaw).expanded
    rw [List.getElem_map, List.getElem_map]
  let w (i : Fin table.length) : ZMod 2 :=
    SparseParityRuns.weight Wave3GCRTParityLabels.code col (actual i).terms
  have hExact (i : Fin table.length) :
      Wave3GCRTParityLabels.code col ∈ table.get i ↔ w i ≠ 0 := by
    rw [row_at]
    exact expanded_algebraic_row_exact (actual i) col alg
  let choose := (Finset.univ : Finset (Fin table.length)).filter (fun i => dep i = 1)
  have hSumZero : ∑ i ∈ choose, w i = 0 := by
    let key := Wave3GCRTParityLabels.code col
    by_cases hit : key ∈ LatePublicSparseErasure.keys id table
    · obtain ⟨cIdx, hcIdx⟩ := List.mem_iff_get.mp hit
      have v : ∑ i : Fin table.length,
          PrivateLedgerColumnCm.matrix table i cIdx * dep i = 0 := by
        simpa only [table, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
          using congrFun null cIdx
      have hEntry (i : Fin table.length) :
          PrivateLedgerColumnCm.matrix table i cIdx * dep i =
            if dep i = 1 then w i else 0 := by
        have hm1 : PrivateLedgerColumnCm.matrix table i cIdx =
            if key ∈ table.get i then (1 : ZMod 2) else 0 := by
          simp only [PrivateLedgerColumnCm.matrix,
            SparseRecordEncoder.dense_column_membership Function.injective_id table i cIdx,
            hcIdx, key]
        have hm : PrivateLedgerColumnCm.matrix table i cIdx = w i := by
          rw [hm1, if_congr (hExact i) rfl rfl]
          exact zmod2_indicator_ne_zero (w i)
        rw [hm]
        rcases BitYSparseCode.bits_cases (dep i) with h0 | h1
        · simp [h0]
        · simp [h1]
      have hSumEq : (∑ i ∈ choose, w i) =
          ∑ i : Fin table.length, PrivateLedgerColumnCm.matrix table i cIdx * dep i := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => (hEntry i).symm
      exact hSumEq.trans v
    · apply Finset.sum_eq_zero
      intro i _
      by_contra hne
      have inRow := (hExact i).mpr hne
      have inFlat : key ∈ table.flatten :=
        List.mem_flatten.mpr ⟨table.get i, List.get_mem table i, inRow⟩
      exact hit ((SparseOrderedColumns.mem_ordered id Function.injective_id table.flatten key).mpr inFlat)
  have merged : (List.finRange table.length).map actual = l.retained := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_finRange] using hsize
    · intro i h₁ h₂
      simp [actual]
  rw [← merged, chosenMap]
  change (((Pick.chosen (List.finRange table.length)
      (SparseSequentialProducts.coordinates dep)).map actual).map
        (fun r => SparseParityRuns.weight Wave3GCRTParityLabels.code col r.terms)).sum = 0
  rw [chosenIndices, List.map_map]
  change (((List.finRange table.length).filter (fun i => decide (dep i = 1))).map w).sum = 0
  rw [← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
  have hSameSet : ((List.finRange table.length).filter (fun i => decide (dep i = 1))).toFinset =
      choose := by
    ext i
    simp [choose]
  rw [hSameSet]
  exact hSumZero

private def pointIdealMult {N n : ℕ} (P : NativeInitializedField.Proposal N n)
    (p : ℕ) (s : ZMod p) (pt : FieldIncidences.Point) : ℕ :=
  if (pt.2 : ZMod p) ≠ 0 ∧ (pt.1 : ZMod p) = (pt.2 : ZMod p) * s then
    (FieldIncidences.norm P.form pt).factorization p
  else 0

private def pointProbeBit {N k : ℕ} (F : Family N k) (j : FieldSlot k)
    (q : Fin (F.probeCount j)) (pt : FieldIncidences.Point) : ℕ :=
  if (F.probes j q).symbol
      ((pt.1 : ZMod (F.probes j q).p) - (pt.2 : ZMod (F.probes j q).p) * (F.probes j q).r) = -1
  then 1 else 0

private theorem atom_idealMult_mod2 {N n : ℕ}
    (P : NativeInitializedField.Proposal N n) (p : ℕ) [Fact p.Prime] (s : ZMod p)
    (hLeadP : (P.A : ZMod p) ≠ 0)
    (full : MainInternalRequestLoop.Atom)
    (hNorm : MainReturnedNormFactors.ValidNorm P.form full) :
    MainWordIdealParity.atom full p s =
      ((pointIdealMult P p s full.point : ℕ) : ZMod 2) := by
  obtain ⟨hCop, _, y, hFac⟩ := hNorm
  have hExp := MainInternalRecognizedSearch.checkedExponent p y
    (FieldIncidences.norm P.form full.point) full.algebraic hFac
  unfold MainWordIdealParity.atom pointIdealMult
  rw [hExp]
  by_cases hOcc : (FieldIncidences.norm P.form full.point).factorization p = 0
  · simp [hOcc]
  · have hDen : (full.point.2 : ZMod p) ≠ 0 :=
      PhysicalPublicPolynomial.denominatorGood P.form full.point Fact.out hLeadP hCop hOcc
    have hSlopeIff : FifthSourceIncidence.pointSlope p full.point = s ↔
        (full.point.2 : ZMod p) ≠ 0 ∧ (full.point.1 : ZMod p) = (full.point.2 : ZMod p) * s := by
      constructor
      · intro hs
        refine ⟨hDen, ?_⟩
        rw [← hs]
        unfold FifthSourceIncidence.pointSlope
        rw [mul_comm (full.point.2 : ZMod p), mul_assoc, inv_mul_cancel₀ hDen, mul_one]
      · rintro ⟨_, hmul⟩
        unfold FifthSourceIncidence.pointSlope
        rw [hmul, mul_comm (full.point.2 : ZMod p) s, mul_assoc, mul_inv_cancel₀ hDen, mul_one]
    by_cases hs : FifthSourceIncidence.pointSlope p full.point = s
    · rw [ite_eq_left hs, ite_eq_left (hSlopeIff.mp hs)]
    · have hns : ¬ ((full.point.2 : ZMod p) ≠ 0 ∧
          (full.point.1 : ZMod p) = (full.point.2 : ZMod p) * s) :=
        fun h => hs (hSlopeIff.mpr h)
      rw [ite_eq_right hs, ite_eq_right hns, Nat.cast_zero]

private theorem probeBit_congr_mod {p₁ p₂ : ℕ} {r₁ : ZMod p₁} {r₂ : ZMod p₂}
    (hp : p₁ = p₂) (hr : hp ▸ r₁ = r₂) (pt : FieldIncidences.Point) :
    LiteralPublicFlags.probeBit ((pt.1 : ZMod p₁) - (pt.2 : ZMod p₁) * r₁) =
      LiteralPublicFlags.probeBit ((pt.1 : ZMod p₂) - (pt.2 : ZMod p₂) * r₂) := by
  subst hp
  subst hr
  rfl

private theorem probeBit_eq_pointProbeBit_mod2 {N k : ℕ} {f₁ : Polynomial ℤ}
    (F : Family N k) (j : FieldSlot k) (q : Fin (F.probeCount j))
    (p₁ : SignedCertificates.Probe f₁)
    (hSame : ProbeSame p₁ (F.probes j q))
    (pt : FieldIncidences.Point) :
    (if LiteralPublicFlags.probeBit ((pt.1 : ZMod p₁.p) - (pt.2 : ZMod p₁.p) * p₁.r)
      then (1 : ZMod 2) else 0) =
    ((pointProbeBit F j q pt : ℕ) : ZMod 2) := by
  obtain ⟨hp, hr⟩ := hSame
  unfold pointProbeBit SignedCertificates.Probe.symbol
  have hBit : LiteralPublicFlags.probeBit ((pt.1 : ZMod p₁.p) - (pt.2 : ZMod p₁.p) * p₁.r) =
      LiteralPublicFlags.probeBit
        ((pt.1 : ZMod (F.probes j q).p) - (pt.2 : ZMod (F.probes j q).p) * (F.probes j q).r) :=
    probeBit_congr_mod hp hr pt
  rw [hBit]
  letI : Fact (F.probes j q).p.Prime := ⟨(F.probes j q).prime⟩
  by_cases hb : LiteralPublicFlags.probeBit
      ((pt.1 : ZMod (F.probes j q).p) - (pt.2 : ZMod (F.probes j q).p) * (F.probes j q).r) = true
  · have hq1 : quadraticChar (ZMod (F.probes j q).p)
        ((pt.1 : ZMod (F.probes j q).p) - (pt.2 : ZMod (F.probes j q).p) * (F.probes j q).r) = -1 :=
      (LiteralPublicFlags.probe_bit _).mp hb
    rw [ite_eq_left hb, ite_eq_left hq1, Nat.cast_one]
  · have hnq1 : quadraticChar (ZMod (F.probes j q).p)
        ((pt.1 : ZMod (F.probes j q).p) - (pt.2 : ZMod (F.probes j q).p) * (F.probes j q).r) ≠ -1 :=
      fun h => hb ((LiteralPublicFlags.probe_bit _).mpr h)
    rw [ite_eq_right hb, ite_eq_right hnq1, Nat.cast_zero]

private theorem weight_absent_of_ne (k : Wave3GCRTParityLabels.Column)
    (xs : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column))
    (hne : ∀ e ∈ xs, e.1 ≠ k) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code k xs = 0 := by
  unfold SparseParityRuns.weight
  have hzero : xs.map (fun e =>
      if Wave3GCRTParityLabels.code e.1 = Wave3GCRTParityLabels.code k then e.2 else 0) =
      xs.map (fun _ => (0 : ZMod 2)) :=
    List.map_congr_left fun e he =>
      ite_eq_right fun hc => hne e he (Wave3GCRTParityLabels.code_injective hc)
  rw [hzero]
  simp

private theorem weight_ofFn_character_same (m fId idx : ℕ) (vals : Fin m → ZMod 2)
    (hIdx : idx < m) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code (.character fId idx)
      (List.ofFn (fun q' : Fin m =>
        (Wave3GCRTParityLabels.Column.character fId q'.val, vals q'))) =
      vals ⟨idx, hIdx⟩ := by
  unfold SparseParityRuns.weight
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def]
  rw [Finset.sum_eq_single (⟨idx, hIdx⟩ : Fin m)]
  · exact ite_eq_left rfl
  · intro q' _ hne
    apply ite_eq_right
    intro hc
    have hEq := Wave3GCRTParityLabels.Column.character.inj
      (Wave3GCRTParityLabels.code_injective hc)
    exact hne (Fin.ext hEq.2)
  · intro hNot
    exact False.elim (hNot (Finset.mem_univ _))

private theorem liftAlgebraic_characters_eq (r : CorrectedArchiveFrameCm.Request) :
    Wave3GCRTParityLabels.liftAlgebraic (BandArchiveCharacterParityCm.characters r) =
      List.ofFn (fun q' : Fin r.count =>
        (Wave3GCRTParityLabels.Column.character r.archive.field q'.val,
          BandArchiveCharacterParityCm.value r q')) := by
  have hMap : ∀ ls : List (Fin r.count),
      Wave3GCRTParityLabels.liftAlgebraic
        (ls.map (fun q' => (MultiFieldAlignmentCm.Column.character r.archive.field q'.val,
          BandArchiveCharacterParityCm.value r q'))) =
      ls.map (fun q' => (Wave3GCRTParityLabels.Column.character r.archive.field q'.val,
        BandArchiveCharacterParityCm.value r q')) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons q' rest ih =>
      change (Wave3GCRTParityLabels.Column.character r.archive.field q'.val,
        BandArchiveCharacterParityCm.value r q') ::
        Wave3GCRTParityLabels.liftAlgebraic _ = _
      rw [ih]
      rfl
  unfold BandArchiveCharacterParityCm.characters
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  exact hMap (List.finRange r.count)

private theorem narrow_archive_mem {c : MixedExpandedFlagsCm.Resident}
    {a : ExpandedSignedSplitCm.SignedAtom}
    (mounted : MixedExpandedFlagsCm.Narrow c a)
    {req : CorrectedArchiveFrameCm.Request}
    (hreq : mounted.request = CorrectedArchiveFrameCm.request req) :
    ∃ (bound : ℕ)
      (fit : ∀ e ∈ Wave3GCRTParityRow.entries (CorrectedArchiveFrameCm.request req),
        (Wave3GCRTParityLabels.code e.1).size ≤ bound),
      CorrectedPrivateSurveyCm.Public.archive
        (CorrectedArchiveFrameCm.request req) bound fit ∈ c.archive := by
  have hGen : ∀ (r0 : Wave3GCRTParityRow.Request)
      (fit0 : ∀ e ∈ Wave3GCRTParityRow.entries r0,
        (Wave3GCRTParityLabels.code e.1).size ≤ mounted.bound),
      r0 = CorrectedArchiveFrameCm.request req →
      CorrectedPrivateSurveyCm.Public.archive r0 mounted.bound fit0 ∈ c.archive →
      ∃ (bound : ℕ)
        (fit : ∀ e ∈ Wave3GCRTParityRow.entries (CorrectedArchiveFrameCm.request req),
          (Wave3GCRTParityLabels.code e.1).size ≤ bound),
        CorrectedPrivateSurveyCm.Public.archive
          (CorrectedArchiveFrameCm.request req) bound fit ∈ c.archive := by
    rintro _ fit0 rfl hmem
    exact ⟨mounted.bound, fit0, hmem⟩
  exact hGen mounted.request mounted.fit hreq (List.mem_of_getElem? mounted.archived)

private theorem trace_atoms_fullAtom {N k : ℕ} [NeZero N]
    (F : Family N k) (l : Ledger N) {keep : ℕ → Prop} (j : FieldSlot k)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive)
    (cert : SlotTraceCertified F l keep j)
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {terms : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)}
    {spent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace l.resident.probes as terms spent) :
    ∀ e ∈ as, e.1.field = slotID j →
      ∃ full : MainInternalRequestLoop.Atom,
        full.point = e.1.atom.point ∧
        MainReturnedNormFactors.ValidNorm (F.proposal j).form full ∧
        ∀ q : Fin (F.probeCount j),
          FieldIncidences.norm (F.proposal j).form full.point < (F.probes j q).p := by
  have corrected := CofinalNativeCorrectedArchivesCm.resident l.resident.probes goodRows
  induction tr with
  | done =>
    intro e he
    cases he
  | @main a rest out cost before field mounted tail ih =>
    intro e he hField
    rcases List.mem_cons.mp he with rfl | hmem
    · obtain ⟨hVN, hSep, _⟩ := cert.directVisits e mounted hField
      exact ⟨e.1.atom, rfl, hVN, hSep⟩
    · exact ih e hmem hField
  | @wide a rest out cost after later field mounted tail ih =>
    intro e he hField
    rcases List.mem_cons.mp he with rfl | hmem
    · obtain ⟨hVN, hSep, _⟩ := cert.directVisits e mounted hField
      exact ⟨e.1.atom, rfl, hVN, hSep⟩
    · exact ih e hmem hField
  | @narrow a rest out cost mounted tail ih =>
    intro e he hField
    rcases List.mem_cons.mp he with rfl | hmem
    · obtain ⟨req, hreq⟩ :=
        corrected mounted.slot mounted.request mounted.bound mounted.fit mounted.archived
      have hReqField : req.archive.field = slotID j := by
        have hf := mounted.field
        rw [hreq, CorrectedArchiveFrameCm.archive_exact] at hf
        exact hf.symm.trans hField
      have hSaved := narrow_archive_mem mounted hreq
      obtain ⟨hVN, hSep, _⟩ := cert.narrowArchives req hReqField hSaved
      have hPt : (CofinalNarrowIdealCoverCm.fullAtom req).point = e.1.atom.point := by
        have ha := mounted.atom
        rw [hreq, CorrectedArchiveFrameCm.archive_exact] at ha
        rw [ha]
        rfl
      exact ⟨CofinalNarrowIdealCoverCm.fullAtom req, hPt, hVN, hSep⟩
    · exact ih e hmem hField

private theorem trace_ideal_weight_eq {N k : ℕ} [NeZero N]
    (F : Family N k) (l : Ledger N) {keep : ℕ → Prop} (j : FieldSlot k)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive)
    (cert : SlotTraceCertified F l keep j)
    (p : ℕ) [Fact p.Prime] (s : ZMod p)
    (hLeadP : ((F.proposal j).A : ZMod p) ≠ 0)
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {terms : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)}
    {spent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace l.resident.probes as terms spent) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code
      (CofinalTypedTerminalAtomCm.ideal (slotID j) p s) terms =
    (((as.filter (fun e => e.1.field == slotID j)).map
      (fun e => ((pointIdealMult (F.proposal j) p s e.1.atom.point : ℕ) : ZMod 2) *
        (e.2 : ZMod 2))).sum) := by
  have corrected := CofinalNativeCorrectedArchivesCm.resident l.resident.probes goodRows
  induction tr with
  | done => rfl
  | @main a rest out cost before field mounted tail ih =>
    rw [Wave3GCRTParityLabels.weight_append, CofinalTypedTerminalAtomCm.direct, ih]
    change (if a.1.field = slotID j then (a.2 : ZMod 2) *
        MainWordIdealParity.atom a.1.atom p s else 0) + _ = _
    by_cases hF : a.1.field = slotID j
    · obtain ⟨hVN, _, _⟩ := cert.directVisits a mounted hF
      have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons,
        atom_idealMult_mod2 (F.proposal j) p s hLeadP a.1.atom hVN, mul_comm (a.2 : ZMod 2)]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, zero_add, List.filter_cons, ite_eq_right hBeq]
  | @wide a rest out cost after later field mounted tail ih =>
    rw [Wave3GCRTParityLabels.weight_append, CofinalTypedTerminalAtomCm.direct, ih]
    change (if a.1.field = slotID j then (a.2 : ZMod 2) *
        MainWordIdealParity.atom a.1.atom p s else 0) + _ = _
    by_cases hF : a.1.field = slotID j
    · obtain ⟨hVN, _, _⟩ := cert.directVisits a mounted hF
      have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons,
        atom_idealMult_mod2 (F.proposal j) p s hLeadP a.1.atom hVN, mul_comm (a.2 : ZMod 2)]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, zero_add, List.filter_cons, ite_eq_right hBeq]
  | @narrow a rest out cost mounted tail ih =>
    obtain ⟨req, hreq⟩ :=
      corrected mounted.slot mounted.request mounted.bound mounted.fit mounted.archived
    rw [Wave3GCRTParityLabels.weight_append, CofinalNativeSparseWeightsCm.narrow_flag_weight,
      hreq, CofinalNarrowIdealCoverCm.archive_weight, ih]
    have hFieldEq : req.archive.field = a.1.field := by
      have hf := mounted.field
      rw [hreq, CorrectedArchiveFrameCm.archive_exact] at hf
      exact hf.symm
    have hPt : (CofinalNarrowIdealCoverCm.fullAtom req).point = a.1.atom.point := by
      have ha := mounted.atom
      rw [hreq, CorrectedArchiveFrameCm.archive_exact] at ha
      rw [ha]
      rfl
    rw [hFieldEq]
    by_cases hF : a.1.field = slotID j
    · have hReqField : req.archive.field = slotID j := hFieldEq.trans hF
      have hSaved := narrow_archive_mem mounted hreq
      obtain ⟨hVN, _, _⟩ := cert.narrowArchives req hReqField hSaved
      have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons,
        atom_idealMult_mod2 (F.proposal j) p s hLeadP (CofinalNarrowIdealCoverCm.fullAtom req) hVN,
        hPt, mul_comm (a.2 : ZMod 2)]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, mul_zero, zero_add, List.filter_cons, ite_eq_right hBeq]

private theorem direct_character_weight {N k : ℕ} [NeZero N]
    (F : Family N k) (j : FieldSlot k) (q : Fin (F.probeCount j))
    {cfg : MainExpandedFlagsCm.Resident} {a : ExpandedSignedSplitCm.SignedAtom}
    (mounted : MainExpandedFlagsCm.Mounted cfg a)
    (hMatch : a.1.field = slotID j →
      ∃ hc : mounted.source.count = F.probeCount j,
        ∀ q' : Fin (F.probeCount j),
          ProbeSame (mounted.source.probes mounted.source.field (q'.cast hc.symm)).val
            (F.probes j q')) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code
      (.character (slotID j) q.val) (MainExpandedAtomParityCm.flags mounted.input) =
    if a.1.field = slotID j then
      ((pointProbeBit F j q a.1.atom.point : ℕ) : ZMod 2) * (a.2 : ZMod 2)
    else 0 := by
  rw [MainExpandedAtomParityCm.exact_weight]
  have hShape : MainExpandedAtomParityCm.other mounted.input =
      MainTerminalSurveyFormatCm.fromAtom a.1.field a.1.atom ++
        MainTerminalCharacterCm.characters (MainExpandedAtomParityCm.reader mounted.input) := by
    change (MainTerminalSurveyFormatCm.fromAtom a.1.field a.1.atom ++ []) ++
      MainTerminalCharacterCm.characters (MainExpandedAtomParityCm.reader mounted.input) = _
    rw [List.append_nil]
  rw [hShape, Wave3GCRTParityLabels.weight_append]
  have hIdealZero : SparseParityRuns.weight Wave3GCRTParityLabels.code
      (.character (slotID j) q.val)
      (MainTerminalSurveyFormatCm.fromAtom a.1.field a.1.atom) = 0 := by
    apply weight_absent_of_ne
    intro e he hEq
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp he
    cases hEq
  rw [hIdealZero, zero_add]
  by_cases hF : a.1.field = slotID j
  · obtain ⟨hc, hProbes⟩ := hMatch hF
    rw [ite_eq_left hF]
    have hChars : MainTerminalCharacterCm.characters
        (MainExpandedAtomParityCm.reader mounted.input) =
        List.ofFn (fun q' : Fin mounted.source.count =>
          (Wave3GCRTParityLabels.Column.character (slotID j) q'.val,
            if LiteralPublicFlags.probeBit
              ((a.1.atom.point.1 :
                  ZMod (mounted.source.probes mounted.source.field q').val.p) -
                (a.1.atom.point.2 :
                  ZMod (mounted.source.probes mounted.source.field q').val.p) *
                  (mounted.source.probes mounted.source.field q').val.r)
            then (1 : ZMod 2) else 0)) := by
      unfold MainTerminalCharacterCm.characters
      apply congrArg List.ofFn
      funext q'
      change (Wave3GCRTParityLabels.Column.character a.1.field q'.val, _ + 0) = _
      rw [hF, add_zero]
      rfl
    rw [hChars, weight_ofFn_character_same mounted.source.count (slotID j) q.val _
      (hc.symm ▸ q.isLt)]
    have hBit := probeBit_eq_pointProbeBit_mod2 F j q
      (mounted.source.probes mounted.source.field (q.cast hc.symm)).val (hProbes q) a.1.atom.point
    exact (congrArg ((a.2 : ZMod 2) * ·) hBit).trans (mul_comm _ _)
  · rw [ite_eq_right hF]
    have hCharZero : SparseParityRuns.weight Wave3GCRTParityLabels.code
        (.character (slotID j) q.val)
        (MainTerminalCharacterCm.characters (MainExpandedAtomParityCm.reader mounted.input)) = 0 := by
      apply weight_absent_of_ne
      intro e he hEq
      obtain ⟨q', rfl⟩ := List.mem_ofFn.mp he
      exact hF (Wave3GCRTParityLabels.Column.character.inj hEq).1
    rw [hCharZero, mul_zero]

private theorem narrow_character_weight {N k : ℕ} [NeZero N]
    (F : Family N k) (j : FieldSlot k) (q : Fin (F.probeCount j))
    (req : CorrectedArchiveFrameCm.Request)
    (hMatch : req.archive.field = slotID j →
      ∃ hc : req.count = F.probeCount j,
        ∀ q' : Fin (F.probeCount j),
          ProbeSame (req.probes req.field (q'.cast hc.symm)).val (F.probes j q')) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code
      (.character (slotID j) q.val) (CorrectedArchiveFrameCm.request req).other =
    if req.archive.field = slotID j then
      ((pointProbeBit F j q req.archive.point : ℕ) : ZMod 2)
    else 0 := by
  change SparseParityRuns.weight Wave3GCRTParityLabels.code (.character (slotID j) q.val)
    (Wave3GCRTParityLabels.liftAlgebraic
      (BandArchiveIdealParityCm.ideals req.archive ++
        BandArchiveCharacterParityCm.characters req)) = _
  unfold Wave3GCRTParityLabels.liftAlgebraic
  rw [List.filterMap_append]
  change SparseParityRuns.weight Wave3GCRTParityLabels.code (.character (slotID j) q.val)
    (Wave3GCRTParityLabels.liftAlgebraic (BandArchiveIdealParityCm.ideals req.archive) ++
      Wave3GCRTParityLabels.liftAlgebraic (BandArchiveCharacterParityCm.characters req)) = _
  rw [Wave3GCRTParityLabels.weight_append, liftAlgebraic_characters_eq req]
  have hIdealZero : SparseParityRuns.weight Wave3GCRTParityLabels.code
      (.character (slotID j) q.val)
      (Wave3GCRTParityLabels.liftAlgebraic (BandArchiveIdealParityCm.ideals req.archive)) = 0 := by
    apply weight_absent_of_ne
    intro e he hEq
    obtain ⟨raw, hmem, hlift⟩ := List.mem_filterMap.mp he
    obtain ⟨⟨pr, ex⟩, _, rfl⟩ := List.mem_map.mp hmem
    have hSome : (Wave3GCRTParityLabels.Column.ideal req.archive.field
        (RetainedColumnCodes.label ⟨pr, FifthSourceIncidence.pointSlope pr req.archive.point⟩),
        (ex : ZMod 2)) = e := Option.some.inj hlift
    rw [← hSome] at hEq
    cases hEq
  rw [hIdealZero, zero_add]
  by_cases hF : req.archive.field = slotID j
  · obtain ⟨hc, hProbes⟩ := hMatch hF
    rw [ite_eq_left hF, hF,
      weight_ofFn_character_same req.count (slotID j) q.val _ (hc.symm ▸ q.isLt)]
    have hFinEq : (⟨q.val, hc.symm ▸ q.isLt⟩ : Fin req.count) = q.cast hc.symm :=
      Fin.ext rfl
    rw [hFinEq]
    exact probeBit_eq_pointProbeBit_mod2 F j q
      (req.probes req.field (q.cast hc.symm)).val (hProbes q) req.archive.point
  · rw [ite_eq_right hF]
    apply weight_absent_of_ne
    intro e he hEq
    obtain ⟨q', rfl⟩ := List.mem_ofFn.mp he
    exact hF (Wave3GCRTParityLabels.Column.character.inj hEq).1

private theorem trace_character_weight_eq {N k : ℕ} [NeZero N]
    (F : Family N k) (l : Ledger N) {keep : ℕ → Prop} (j : FieldSlot k)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive)
    (cert : SlotTraceCertified F l keep j)
    (q : Fin (F.probeCount j))
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {terms : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)}
    {spent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace l.resident.probes as terms spent) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code
      (.character (slotID j) q.val) terms =
    (((as.filter (fun e => e.1.field == slotID j)).map
      (fun e => ((pointProbeBit F j q e.1.atom.point : ℕ) : ZMod 2) *
        (e.2 : ZMod 2))).sum) := by
  have corrected := CofinalNativeCorrectedArchivesCm.resident l.resident.probes goodRows
  induction tr with
  | done => rfl
  | @main a rest out cost before field mounted tail ih =>
    rw [Wave3GCRTParityLabels.weight_append,
      direct_character_weight F j q mounted (fun hF => (cert.directVisits a mounted hF).2.2), ih]
    by_cases hF : a.1.field = slotID j
    · have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, zero_add, List.filter_cons, ite_eq_right hBeq]
  | @wide a rest out cost after later field mounted tail ih =>
    rw [Wave3GCRTParityLabels.weight_append,
      direct_character_weight F j q mounted (fun hF => (cert.directVisits a mounted hF).2.2), ih]
    by_cases hF : a.1.field = slotID j
    · have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, zero_add, List.filter_cons, ite_eq_right hBeq]
  | @narrow a rest out cost mounted tail ih =>
    obtain ⟨req, hreq⟩ :=
      corrected mounted.slot mounted.request mounted.bound mounted.fit mounted.archived
    have hSaved := narrow_archive_mem mounted hreq
    rw [Wave3GCRTParityLabels.weight_append, CofinalNativeSparseWeightsCm.narrow_flag_weight,
      hreq, narrow_character_weight F j q req
        (fun hRF => (cert.narrowArchives req hRF hSaved).2.2), ih]
    have hFieldEq : req.archive.field = a.1.field := by
      have hf := mounted.field
      rw [hreq, CorrectedArchiveFrameCm.archive_exact] at hf
      exact hf.symm
    have hPt : req.archive.point = a.1.atom.point := by
      have ha := mounted.atom
      rw [hreq, CorrectedArchiveFrameCm.archive_exact] at ha
      rw [ha]
      rfl
    rw [hFieldEq, hPt]
    by_cases hF : a.1.field = slotID j
    · have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons,
        mul_comm (a.2 : ZMod 2)]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, mul_zero, zero_add, List.filter_cons, ite_eq_right hBeq]

private theorem flatMap_map_sum {α β γ : Type} [AddCommMonoid γ]
    (rs : List α) (f : α → List β) (g : β → γ) :
    ((rs.flatMap f).map g).sum = (rs.map (fun r => ((f r).map g).sum)).sum := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem list_get_fin_sum {α β : Type} [AddCommMonoid β]
    (xs : List α) (g : α → β) :
    ∑ i : Fin xs.length, g (xs.get i) = (xs.map g).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  rfl

private theorem list_get_fin_prod {α β : Type} [CommMonoid β]
    (xs : List α) (g : α → β) :
    ∏ i : Fin xs.length, g (xs.get i) = (xs.map g).prod := by
  rw [← Fin.prod_univ_fun_getElem]
  rfl

private theorem numerator_inOrder_eq {N n : ℕ}
    (P : NativeInitializedField.Proposal N n)
    (xs : List ExpandedSignedSplitCm.SignedAtom) :
    let low := LiteralPhysicalFieldData.low P
    ((ExpandedSignedFieldPacketCm.numerator P.A xs).map (LiteralPublicOrder.inOrder low)).prod =
      (xs.map (fun e =>
        AdjoinRoot.mk (LiteralPublicOrder.modulus low)
          ((Polynomial.C P.A *
            SignedCertificates.atom P.A (e.1.atom.point.1 : ℤ) (e.1.atom.point.2 : ℤ)) ^
              e.2.natAbs))).prod := by
  intro low
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp only [ExpandedSignedFieldPacketCm.numerator, ExpandedSignedFieldPacketCm.occurrences,
      List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    congr 1
    simp only [ExpandedSignedFieldPacketCm.copies, List.map_replicate, List.prod_replicate,
      ExpandedSignedFieldPacketCm.numeratorWord, LiteralPublicOrder.inOrder,
      LiteralPublicOrder.value_scale, LiteralPhysicalFieldData.atom_value, map_pow]

private theorem recoverPrepared_isSome_of_tot {g : Polynomial ℤ} (hg : g.Monic)
    (binary : Irreducible (BinaryFieldTargets.bin g)) (dg : 2 ≤ g.natDegree)
    (low p : LiteralPublicOrder.Word) (U : Polynomial ℤ)
    (clock : LiteralPublicOrder.modulus low = g)
    (pos : 0 < low.length) (width : p.length = low.length)
    (pa : AdjoinRoot.mk g (LiteralPublicOrder.value p) = AdjoinRoot.mk g U)
    (binaryUnit : OrderResidues.reduce g 2 (PublicRootSearch.target hg U) ≠ 0)
    (recovered : (PublicRootSearch.recover hg U).isSome = true) :
    (LiteralPublicSquare.recoverPrepared low p).isSome = true := by
  subst clock
  let mon : (LiteralPublicOrder.modulus low).Monic := (LiteralPublicOrder.modulus_lead low).2
  letI : Fact (Irreducible (BinaryFieldTargets.bin (LiteralPublicOrder.modulus low))) := ⟨binary⟩
  cases hRaw : PublicRootSearch.recover hg U with
  | none =>
    rw [hRaw] at recovered
    cases recovered
  | some a =>
    have hSq : a ^ 2 = PublicRootSearch.target hg U := PublicRootSearch.sound hg U a hRaw
    have hTargetEq : PublicRootSearch.target mon (LiteralPublicOrder.value p) =
        PublicRootSearch.target hg U :=
      LiteralPublicFieldRoot.target_same mon pa
    have hbUnit : OrderResidues.reduce (LiteralPublicOrder.modulus low) 2
        (PublicRootSearch.target mon (LiteralPublicOrder.value p)) ≠ 0 := by
      rw [hTargetEq]
      exact binaryUnit
    exact LiteralPublicSquare.prepared_complete low p pos dg width hbUnit
      ⟨a, hSq.trans hTargetEq.symm⟩

/-- Automatic discharge of `hRecover` (`(recoverPrepared low pkt.product).isSome = true`)
for any certified slot `j : FieldSlot k` on the Stage-4 mixed store `l : Ledger N`,
using `ReachedNarrowCRTDependencyCm.live`, `NativeRetainedField.prepared`,
`SelectedFieldColumns.valid`, `PublicComplete.oneField`, `BinaryFieldTargets.unitTarget`,
and `LiteralPublicSquare.prepared_complete`. -/
theorem recoverPrepared_isSome_of_certified {N k : ℕ} [NeZero N]
    (big : 1 < N)
    (F : Family N k) (l : Ledger N)
    {keep : ℕ → Prop} (j : FieldSlot k)
    (q : ℕ) (positive : 0 < q) (quota : q ≤ l.count)
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive)
    (hQ : IsUnit ((F.proposal j).Q : ZMod N))
    (hA : IsUnit ((F.proposal j).A : ZMod N))
    (hUnits : ∀ o ∈ ExpandedSignedFieldPacketCm.occurrences
      (SelectedExpandedFieldCm.selected l.signed (slotID j)
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)),
      IsUnit (ReachedNarrowCRTFieldProductsCm.residue F o.1))
    (cert : SlotTraceCertified F l keep j) :
    (LiteralPublicSquare.recoverPrepared
      (LiteralPhysicalFieldData.low (F.proposal j))
      ((ResidentFieldRecipeCm.recipe F j).packet l.signed
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)).product).isSome = true := by
  haveI : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (ne_of_gt big)
  obtain ⟨dep, _, _, kernel, exactReply⟩ :=
    ReachedNarrowCRTDependencyCm.live l q positive quota fair cursor accepted
  rw [exactReply] at hUnits ⊢
  let reply : Pick.Answer := some (SparseSequentialProducts.coordinates dep)
  let P := F.proposal j
  let low := LiteralPhysicalFieldData.low P
  let pkt := (ResidentFieldRecipeCm.recipe F j).packet l.signed reply
  let xs := SelectedExpandedFieldCm.selected l.signed (slotID j) reply
  have hChosenSigned : SelectedRationalRootsCm.chosen l.signed reply =
      (SelectedRationalRootsCm.chosen l.retained reply).map PrivateMixedLedgersCm.result := by
    exact chosenMap PrivateMixedLedgersCm.result l.retained reply
  have hXsFull : ∀ i : Fin xs.length,
      ∃ full : MainInternalRequestLoop.Atom,
        full.point = (xs.get i).1.atom.point ∧
        MainReturnedNormFactors.ValidNorm P.form full ∧
        ∀ q' : Fin (F.probeCount j),
          FieldIncidences.norm P.form full.point < (F.probes j q').p := by
    intro i
    have hMem : xs.get i ∈ xs := List.get_mem xs i
    change xs.get i ∈ (SelectedRationalRootsCm.chosen l.signed reply).flatMap
      (fun row => SelectedExpandedFieldCm.fieldAtoms row (slotID j)) at hMem
    rw [hChosenSigned] at hMem
    obtain ⟨row, hRow, hInField⟩ := List.mem_flatMap.mp hMem
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hRow
    obtain ⟨hInAtomPart, hBeq⟩ := List.mem_filter.mp hInField
    exact trace_atoms_fullAtom F l j goodRows cert r.reached (xs.get i) hInAtomPart
      (beq_iff_eq.mp hBeq)
  let fullAtomOf (i : Fin xs.length) : MainInternalRequestLoop.Atom :=
    Classical.choose (hXsFull i)
  have hFullPt (i : Fin xs.length) : (fullAtomOf i).point = (xs.get i).1.atom.point :=
    (Classical.choose_spec (hXsFull i)).1
  have hFullVN (i : Fin xs.length) : MainReturnedNormFactors.ValidNorm P.form (fullAtomOf i) :=
    (Classical.choose_spec (hXsFull i)).2.1
  have hFullSep (i : Fin xs.length) : ∀ q' : Fin (F.probeCount j),
      FieldIncidences.norm P.form (fullAtomOf i).point < (F.probes j q').p :=
    (Classical.choose_spec (hXsFull i)).2.2
  let I : Finset (Fin xs.length) := Finset.univ.filter (fun i => (xs.get i).2 ≠ 0)
  have hAtomUnits : ∀ i ∈ I,
      IsUnit (FifthRationalLedger.evalAtom N P.Q P.r (fullAtomOf i)) := by
    intro i hi
    have hExpNe : (xs.get i).2 ≠ 0 := (Finset.mem_filter.mp hi).2
    have hAbsPos : 0 < (xs.get i).2.natAbs := Int.natAbs_pos.mpr hExpNe
    let occ : ExpandedSignedFieldPacketCm.Occurrence :=
      ((xs.get i).1, decide ((xs.get i).2 < 0))
    have hInCopies : occ ∈ ExpandedSignedFieldPacketCm.copies (xs.get i) := by
      unfold ExpandedSignedFieldPacketCm.copies
      exact List.mem_replicate.mpr ⟨hAbsPos.ne', rfl⟩
    have hInOcc : occ ∈ ExpandedSignedFieldPacketCm.occurrences xs :=
      List.mem_flatMap.mpr ⟨xs.get i, List.get_mem xs i, hInCopies⟩
    have hu := hUnits occ hInOcc
    have hSlot : occ.1.field = slotID j := selectedField l.signed (slotID j) reply occ hInOcc
    unfold ReachedNarrowCRTFieldProductsCm.residue Wave3GCRTFieldPacketLink.atAtom at hu
    rw [hSlot, slot_exact] at hu
    have hEvalEq : FifthRationalLedger.evalAtom N P.Q P.r (fullAtomOf i) =
        ((xs.get i).1.atom.point.1 : ZMod N) - ((xs.get i).1.atom.point.2 : ZMod N) * P.m := by
      rw [← NativeRetainedField.eval_atom P I fullAtomOf keep (F.probes j) i]
      simp only [NativeRetainedField.raw, GuardedPublicDependency.RawField.atom,
        GuardedPublicDependency.RawField.m, hFullPt i, Int.cast_natCast]
    rwa [hEvalEq]
  let baseProb := NativeRetainedField.problem P I fullAtomOf keep (F.probes j)
  have hPrep : SelectedFieldColumns.Prepared baseProb :=
    NativeRetainedField.prepared P I fullAtomOf keep (F.probes j) hQ hA cert.derivUnit
      (fun i _ => hFullVN i) hAtomUnits cert.probeA (fun q' i _ => hFullSep i q')
  let eFn : Unit → Fin xs.length → ℤ := fun _ i => (xs.get i).2
  have hExpAt (i : Fin xs.length) :
      SelectedColumnParity.exponent ({()} : Finset Unit) eFn i = (xs.get i).2 := by
    simp [SelectedColumnParity.exponent, eFn]
  have hIdealsZero : ∀ z ∈ SelectedFieldColumns.labels baseProb,
      ∑ u ∈ ({()} : Finset Unit),
        SelectedColumnParity.row baseProb.I (SelectedFieldColumns.idealWeight baseProb z) (eFn u) = 0 := by
    intro z hz
    obtain ⟨hInBiUnion, hGood, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨i₀, _, hInImg⟩ := Finset.mem_biUnion.mp hInBiUnion
    obtain ⟨p₀, hp₀Mem, hLabelEq⟩ := Finset.mem_image.mp hInImg
    have hPrimeZ : z.1.Prime := by
      have hpPrime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀Mem
      have hpEq : p₀ = z.1 := congrArg Sigma.fst hLabelEq
      exact hpEq ▸ hpPrime
    letI : Fact z.1.Prime := ⟨hPrimeZ⟩
    have hLeadZ : (P.A : ZMod z.1) ≠ 0 := hGood.1
    rw [Finset.sum_singleton]
    unfold SelectedColumnParity.row
    have hFilterEq : (∑ i ∈ I,
        ((SelectedFieldColumns.idealWeight baseProb z i : ℕ) : ZMod 2) * ((xs.get i).2 : ZMod 2)) =
        ∑ i : Fin xs.length,
          ((SelectedFieldColumns.idealWeight baseProb z i : ℕ) : ZMod 2) * ((xs.get i).2 : ZMod 2) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hNot
      have hZero : (xs.get i).2 = 0 := by
        by_contra hne
        exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hZero, Int.cast_zero, mul_zero]
    change (∑ i ∈ I,
      ((SelectedFieldColumns.idealWeight baseProb z i : ℕ) : ZMod 2) * ((xs.get i).2 : ZMod 2)) = 0
    rw [hFilterEq]
    have hWeightEq (i : Fin xs.length) :
        SelectedFieldColumns.idealWeight baseProb z i =
          pointIdealMult P z.1 z.2 (xs.get i).1.atom.point := by
      unfold SelectedFieldColumns.idealWeight SelectedFieldColumns.slope
        SelectedFieldColumns.normN pointIdealMult
      have haEq : baseProb.a i = ((xs.get i).1.atom.point.1 : ℤ) :=
        congrArg (fun n : ℕ => (n : ℤ)) (congrArg Prod.fst (hFullPt i))
      have hbEq : baseProb.b i = ((xs.get i).1.atom.point.2 : ℤ) :=
        congrArg (fun n : ℕ => (n : ℤ)) (congrArg Prod.snd (hFullPt i))
      have hfEq : baseProb.f = P.f := rfl
      rw [haEq, hbEq, hfEq, P.signedNorm (xs.get i).1.atom.point]
      simp only [Int.cast_natCast]
      rfl
    simp_rw [hWeightEq]
    rw [list_get_fin_sum xs (fun e => ((pointIdealMult P z.1 z.2 e.1.atom.point : ℕ) : ZMod 2) *
      (e.2 : ZMod 2))]
    change (((SelectedRationalRootsCm.chosen l.signed reply).flatMap
      (fun row => SelectedExpandedFieldCm.fieldAtoms row (slotID j))).map
        (fun e => ((pointIdealMult P z.1 z.2 e.1.atom.point : ℕ) : ZMod 2) * (e.2 : ZMod 2))).sum = 0
    rw [hChosenSigned, flatMap_map_sum, List.map_map]
    simp only [Function.comp_def]
    have hRowCongr : ((SelectedRationalRootsCm.chosen l.retained reply).map
        (fun r => (((SelectedExpandedFieldCm.fieldAtoms (PrivateMixedLedgersCm.result r) (slotID j)).map
          (fun e => ((pointIdealMult P z.1 z.2 e.1.atom.point : ℕ) : ZMod 2) * (e.2 : ZMod 2))).sum))) =
        (SelectedRationalRootsCm.chosen l.retained reply).map
          (fun r => SparseParityRuns.weight Wave3GCRTParityLabels.code
            (CofinalTypedTerminalAtomCm.ideal (slotID j) z.1 z.2) r.terms) := by
      apply List.map_congr_left
      intro r _
      exact (trace_ideal_weight_eq F l j goodRows cert z.1 z.2 hLeadZ r.reached).symm
    rw [hRowCongr]
    exact expanded_algebraic_kernel_zero l dep kernel
      (CofinalTypedTerminalAtomCm.ideal (slotID j) z.1 z.2) trivial
  have hProbesZero : ∀ q' : Fin (F.probeCount j),
      ∑ u ∈ ({()} : Finset Unit),
        SelectedColumnParity.row baseProb.I (SelectedFieldColumns.probeWeight baseProb q') (eFn u) = 0 := by
    intro q'
    rw [Finset.sum_singleton]
    unfold SelectedColumnParity.row
    have hFilterEq : (∑ i ∈ I,
        ((SelectedFieldColumns.probeWeight baseProb q' i : ℕ) : ZMod 2) * ((xs.get i).2 : ZMod 2)) =
        ∑ i : Fin xs.length,
          ((SelectedFieldColumns.probeWeight baseProb q' i : ℕ) : ZMod 2) * ((xs.get i).2 : ZMod 2) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hNot
      have hZero : (xs.get i).2 = 0 := by
        by_contra hne
        exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hZero, Int.cast_zero, mul_zero]
    change (∑ i ∈ I,
      ((SelectedFieldColumns.probeWeight baseProb q' i : ℕ) : ZMod 2) * ((xs.get i).2 : ZMod 2)) = 0
    rw [hFilterEq]
    have hWeightEq (i : Fin xs.length) :
        SelectedFieldColumns.probeWeight baseProb q' i =
          pointProbeBit F j q' (xs.get i).1.atom.point := by
      unfold SelectedFieldColumns.probeWeight pointProbeBit
      have haEq : baseProb.a i = ((xs.get i).1.atom.point.1 : ℤ) :=
        congrArg (fun n : ℕ => (n : ℤ)) (congrArg Prod.fst (hFullPt i))
      have hbEq : baseProb.b i = ((xs.get i).1.atom.point.2 : ℤ) :=
        congrArg (fun n : ℕ => (n : ℤ)) (congrArg Prod.snd (hFullPt i))
      rw [haEq, hbEq]
      simp only [Int.cast_natCast]
      rfl
    simp_rw [hWeightEq]
    rw [list_get_fin_sum xs (fun e => ((pointProbeBit F j q' e.1.atom.point : ℕ) : ZMod 2) *
      (e.2 : ZMod 2))]
    change (((SelectedRationalRootsCm.chosen l.signed reply).flatMap
      (fun row => SelectedExpandedFieldCm.fieldAtoms row (slotID j))).map
        (fun e => ((pointProbeBit F j q' e.1.atom.point : ℕ) : ZMod 2) * (e.2 : ZMod 2))).sum = 0
    rw [hChosenSigned, flatMap_map_sum, List.map_map]
    simp only [Function.comp_def]
    have hRowCongr : ((SelectedRationalRootsCm.chosen l.retained reply).map
        (fun r => (((SelectedExpandedFieldCm.fieldAtoms (PrivateMixedLedgersCm.result r) (slotID j)).map
          (fun e => ((pointProbeBit F j q' e.1.atom.point : ℕ) : ZMod 2) * (e.2 : ZMod 2))).sum))) =
        (SelectedRationalRootsCm.chosen l.retained reply).map
          (fun r => SparseParityRuns.weight Wave3GCRTParityLabels.code
            (.character (slotID j) q'.val) r.terms) := by
      apply List.map_congr_left
      intro r _
      exact (trace_character_weight_eq F l j goodRows cert q' r.reached).symm
    rw [hRowCongr]
    exact expanded_algebraic_kernel_zero l dep kernel (.character (slotID j) q'.val) trivial
  let packedProb := SelectedFieldColumns.pack baseProb
    (SelectedColumnParity.exponent ({()} : Finset Unit) eFn)
  have hValidProb : PublicComplete.Valid packedProb :=
    SelectedFieldColumns.valid baseProb hPrep cert.usable ({()} : Finset Unit) eFn
      hIdealsZero hProbesZero
  obtain ⟨⟨oldVal, hAnsSome, _⟩, _⟩ := PublicComplete.oneField packedProb hValidProb
  have hRecoverSome : (PublicRootSearch.recover packedProb.hg packedProb.tot).isSome = true := by
    unfold PublicComplete.answer at hAnsSome
    cases hR : PublicRootSearch.recover packedProb.hg packedProb.tot with
    | none =>
      rw [hR] at hAnsSome
      cases hAnsSome
    | some _ => rfl
  have hIr : Irreducible (BinaryFieldTargets.bin packedProb.g) := by
    rw [BinaryFieldTargets.fieldReduction packedProb.base packedProb.G packedProb.c
      packedProb.f packedProb.g packedProb.A hValidProb.perturbed hValidProb.leading
      hValidProb.odd hValidProb.scaled]
    exact hValidProb.binary
  have hBinaryUnit := BinaryFieldTargets.unitTarget packedProb.I packedProb.hg hIr
    hValidProb.degree packedProb.A packedProb.a packedProb.b packedProb.m
    (hValidProb.odd.trans_ne one_ne_zero) hValidProb.primitive
  have hClock : LiteralPublicOrder.modulus low = packedProb.g :=
    (LiteralPhysicalFieldData.modulus_eq P).trans P.minpoly_beta.symm
  have hProdLow : LiteralPublicOrder.inOrder low pkt.product =
      AdjoinRoot.mk (LiteralPublicOrder.modulus low) packedProb.tot := by
    have hRepr : LiteralPublicOrder.inOrder low pkt.product =
        (pkt.factors.map (LiteralPublicOrder.inOrder low)).prod :=
      LiteralPhysicalFieldData.product_repr low pkt.positive pkt.factors
    rw [hRepr]
    change ((ExpandedSignedFieldPacketCm.numerator P.A xs).map
      (LiteralPublicOrder.inOrder low)).prod = _
    rw [numerator_inOrder_eq P xs, ← list_get_fin_prod, ← map_prod]
    apply congrArg (AdjoinRoot.mk (LiteralPublicOrder.modulus low))
    unfold PublicComplete.Problem.tot SignedCertificates.total
    have hFilterProd : (∏ i : Fin xs.length,
        (Polynomial.C P.A * SignedCertificates.atom P.A
          ((xs.get i).1.atom.point.1 : ℤ) ((xs.get i).1.atom.point.2 : ℤ)) ^
          (xs.get i).2.natAbs) =
        ∏ i ∈ I, (Polynomial.C P.A * SignedCertificates.atom P.A
          ((xs.get i).1.atom.point.1 : ℤ) ((xs.get i).1.atom.point.2 : ℤ)) ^
          (xs.get i).2.natAbs := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) ?_
      intro i _ hNot
      have hZero : (xs.get i).2 = 0 := by
        by_contra hne
        exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [hZero]
      rfl
    rw [hFilterProd]
    refine Finset.prod_congr rfl fun i _ => ?_
    have haEq : packedProb.a i = ((xs.get i).1.atom.point.1 : ℤ) :=
      congrArg (fun n : ℕ => (n : ℤ)) (congrArg Prod.fst (hFullPt i))
    have hbEq : packedProb.b i = ((xs.get i).1.atom.point.2 : ℤ) :=
      congrArg (fun n : ℕ => (n : ℤ)) (congrArg Prod.snd (hFullPt i))
    have hmEq : packedProb.m i = (xs.get i).2.natAbs := by
      change (SelectedColumnParity.exponent ({()} : Finset Unit) eFn i).natAbs = _
      rw [hExpAt i]
    rw [haEq, hbEq, hmEq]
    rfl
  have hPa : AdjoinRoot.mk packedProb.g (LiteralPublicOrder.value pkt.product) =
      AdjoinRoot.mk packedProb.g packedProb.tot := by
    apply AdjoinRoot.mk_eq_mk.mpr
    rw [← hClock]
    exact AdjoinRoot.mk_eq_mk.mp hProdLow
  exact recoverPrepared_isSome_of_tot packedProb.hg hIr hValidProb.degree low pkt.product
    packedProb.tot hClock pkt.positive pkt.width hPa hBinaryUnit hRecoverSome

/-- When `IsUnit delta` and `(recoverPrepared low pkt.product).isSome = true` hold
(together with `hQ`, `hA`, and unit selected atom residues), the packet answer
`pkt.answer budget` unconditionally returns `.row z` — eliminating BOTH `.failed`
and packet-level `.factor`! -/
theorem recipe_packet_always_row {N k : ℕ} [NeZero N]
    (F : Family N k) (j : FieldSlot k)
    (rows : List SelectedExpandedFieldCm.SignedRow) (reply : Pick.Answer)
    (budget : ℕ)
    (hQ : IsUnit ((F.proposal j).Q : ZMod N))
    (hA : IsUnit ((F.proposal j).A : ZMod N))
    (hDeriv : IsUnit (Polynomial.aeval (F.proposal j).m
      (Polynomial.derivative (F.proposal j).f)))
    (hUnits : ∀ o ∈ ExpandedSignedFieldPacketCm.occurrences
      (SelectedExpandedFieldCm.selected rows (slotID j) reply),
      IsUnit (ReachedNarrowCRTFieldProductsCm.residue F o.1))
    (hRecover : (LiteralPublicSquare.recoverPrepared
      (LiteralPhysicalFieldData.low (F.proposal j))
      ((ResidentFieldRecipeCm.recipe F j).packet rows reply).product).isSome = true) :
    ∃ z : ZMod N,
      ((ResidentFieldRecipeCm.recipe F j).packet rows reply).answer budget = .row z := by
  let pkt := (ResidentFieldRecipeCm.recipe F j).packet rows reply
  let P := F.proposal j
  let low := LiteralPhysicalFieldData.low P
  let pt : ZMod N := (P.A : ZMod N) * P.m
  have hPos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hAnsEq : pkt.answer budget =
      LiteralPublicFieldRoot.answer low pkt.product pkt.denominator pt := by
    change (BitPublicModularClock.answerRun budget pkt.modulus pkt.product
      pkt.denominator pkt.root).1 = _
    exact BitPublicModularClock.answer_value budget hPos low pkt.product pkt.denominator pt
  have hRootPoly : Polynomial.aeval pt (LiteralPublicOrder.modulus low) = 0 := by
    rw [LiteralPhysicalFieldData.modulus_eq P]
    exact P.modularRoot hQ hA
  have hRootWord : LiteralPublicFieldRoot.evaluate pt (low ++ [1]) = 0 := by
    rw [LiteralPublicFieldRoot.evaluate_eq, LiteralPublicOrder.value_append,
      Polynomial.C_1, mul_one]
    exact hRootPoly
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
    cases o.2
    · simp only [Bool.false_eq_true, ite_false]
      exact isUnit_one
    · simp only [ite_true]
      have hu := hUnits o ho
      unfold ReachedNarrowCRTFieldProductsCm.residue at hu
      rwa [selectedField rows (slotID j) reply o ho, slot_exact] at hu
  have hDeltaUnit : IsUnit (LiteralPublicFieldRoot.evaluate pt
      (LiteralPublicSquare.derivativeWord low)) :=
    delta_isUnit_of_proposal P hA hDeriv
  cases hRec : LiteralPublicSquare.recoverPrepared low pkt.product with
  | none =>
    rw [hRec] at hRecover
    cases hRecover
  | some w =>
    refine ⟨LiteralPublicFieldRoot.evaluate pt w *
      (LiteralPublicFieldRoot.evaluate pt (LiteralPublicSquare.derivativeWord low))⁻¹ *
      (LiteralPublicFieldRoot.evaluate pt pkt.denominator)⁻¹, ?_⟩
    rw [hAnsEq, LiteralPublicFieldRoot.answer, ite_eq_left hRootWord,
      LiteralPublicFieldRoot.unitGuard_unit _ _ hDeltaUnit,
      LiteralPublicFieldRoot.unitGuard_unit _ _ hDenUnit, hRec]

/-- Any packet list whose packets each return `.row z` folds via
`MultiFieldFoldCm.outcome budget ps a` unconditionally to `.row pub`. -/
theorem multifield_fold_always_row {N : ℕ} (budget : ℕ)
    (ps : List (MultiFieldFoldCm.Packet N)) (a : ZMod N)
    (each : ∀ pkt ∈ ps, ∃ z, pkt.answer budget = .row z) :
    ∃ pub : ZMod N, MultiFieldFoldCm.outcome budget ps a = .row pub := by
  induction ps generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons pkt rest ih =>
    obtain ⟨z, hz⟩ := each pkt List.mem_cons_self
    simp only [MultiFieldFoldCm.outcome, hz]
    exact ih (a * z) (fun q hq => each q (List.mem_cons_of_mem _ hq))

/-- Complete `ReachedNarrowCRTSelectedDepositCm.Root` assembly at `budget := N.size`
with `hDeltaNeZero`, `hRecover`, AND `hNoFoldFactor` ALL automatically discharged
from the accepted field / probe / callback certificates `SlotTraceCertified`! -/
theorem depositRoot_at_bitSize_complete {N k : ℕ} [NeZero N]
    (big : 1 < N)
    (F : Family N k) {f : T} (l : Ledger N)
    (p : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (keepFn : FieldSlot k → ℕ → Prop)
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
      ∀ a e, (Sum.inr a, e) ∈ rule.2 → IsUnit (ReachedNarrowCRTFieldProductsCm.residue F a))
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
    (slotCerts : ∀ s ∈ slots, SlotTraceCertified F l (keepFn s.id) s.id) :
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
  obtain ⟨a, hRat⟩ := Wave3GConcreteCRTDepositRootCm.rational_eval_row_of_goodRows_and_units
    F l p q positive quota fair cursor accepted goodRows hRatUnits
  have hOrigUnits : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained reply,
      ∀ atom power, (Sum.inr atom, power) ∈ r.signed.entries →
        IsUnit (ReachedNarrowCRTFieldProductsCm.residue F atom) :=
    fun r hr => CofinalCRTPeeledAtomSupportCm.main_units F none l r hMainField (original r hr)
  have hAllUnits := CofinalCRTPeeledAtomSupportCm.units F l reply hOrigUnits replacementUnits
  let ps := PrivateMixedRecoveryQueueCm.packets
    (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
  have hEach : ∀ pkt ∈ ps, ∃ z : ZMod N, pkt.answer N.size = .row z := by
    intro pkt hpkt
    have hOrder : ps = slots.reverse.map
        (fun s => (ResidentFieldRecipeCm.recipe F s.id).packet l.signed reply) := by
      simp only [ps, PrivateMixedRecoveryQueueCm.packets, ResidentRecipeRecoveryMountCm.ready,
        ← List.map_reverse, List.map_map, Function.comp_def]
    rw [hOrder] at hpkt
    obtain ⟨s, hsRev, rfl⟩ := List.mem_map.mp hpkt
    have hs := List.mem_reverse.mp hsRev
    have hRec := recoverPrepared_isSome_of_certified big F l s.id q positive quota
      fair cursor accepted goodRows (unitQ s.id) (leading s hs)
      (fun o ho => hAllUnits (slotID s.id) o ho) (slotCerts s hs)
    exact recipe_packet_always_row F s.id l.signed reply N.size
      (unitQ s.id) (leading s hs) (slotCerts s hs).derivUnit
      (fun o ho => hAllUnits (slotID s.id) o ho) hRec
  obtain ⟨pub, hFold⟩ := multifield_fold_always_row N.size ps a hEach
  let root := Wave3GConcreteCRTDepositRootCm.depositRoot_of_mixed_store
    F l p slots N.size q positive quota fair cursor accepted hMainField goodRows
    unitQ unique cover leading prime cutoff bounded rough original replacementUnits
    ms narrowWire widePaid sourcePaid bulkPaid hRat hFold
  exact ⟨a, pub, ⟨root⟩, root.output,
    ReachedNarrowCRTSelectedDepositCm.square q positive quota fair cursor accepted root⟩

/-! ## Section 2. Concrete `.sparse` Phase Predicate (`goldenSparseBad`), Room Bound & Unpack -/

/-- Concrete `.sparse` phase fault predicate from a Stage 1–3 prefix reader `pfxSparse`
producing the anchor `Ledger N`. -/
@[expose] def goldenSparseBad {E A : Type} {N rawCount fuel : ℕ}
    (pfxSparse : E × (Fin rawCount → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin rawCount → E) → A → Ledger N)
    (admitSparse : E × (Fin rawCount → E) → A → Prop)
    (x : CofinalIdealWinningFloorCm.Seeded E rawCount fuel) : Prop :=
  Wave3GConcreteSparseStageCm.sparseBadFromPrefix pfxSparse ledgerOf admitSparse x

/-- Pointwise `.sparse` phase probability bound given `Quota` on `admitSparse` prefixes. -/
theorem goldenSparseBad_bound {E A : Type} [Fintype E] [Nonempty E]
    {N rawCount fuel : ℕ}
    (pfxSparse : E × (Fin rawCount → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin rawCount → E) → A → Ledger N)
    (admitSparse : E × (Fin rawCount → E) → A → Prop)
    (admit : CofinalIdealWinningFloorCm.Seeded E rawCount fuel → Prop)
    (beforeFits : ∀ y, (pfxSparse y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((pfxSparse y).bind fun a =>
        (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf y a)).bind fun b =>
          .done (admitSparse y a ∧ (b = true))).depth ≤ fuel)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent (pfxSparse (x.1, x.2.1))
        (admitSparse (x.1, x.2.1)) (List.ofFn x.2.2) → admit x)
    (hasQuota : ∀ y a, admitSparse y a →
      CofinalFormedSparseQuotaCm.Quota (ledgerOf y a).records (ledgerOf y a).count) :
    prob (fun x => admit x ∧ goldenSparseBad pfxSparse ledgerOf admitSparse x) ≤
      Wave3GConstantBatch.phasePrice .sparse * prob admit :=
  Wave3GConcreteAuxAndSparseWiringCm.sparse_phase_bound
    pfxSparse ledgerOf admitSparse admit beforeFits combinedFits admitCover
    (fun _ _ h => h) hasQuota

/-- Room-level eventual `.sparse` phase probability bound: combines
`Wave3GConcreteCRTDepositRootCm.mixed_store_sparse_quota_eventual` (`Binding` +
`AcceptedBook`s + `32 * LatePrivateCutoffs.units (B privateRates) N ≤ l.count`)
with `Wave3GConcreteAuxAndSparseWiringCm.sparse_phase_bound`. -/
theorem goldenSparseBad_room_eventual
    {A : ℕ → Type}
    {target : ℝ} {g : ℕ}
    (room : CofinalGeneratedRoomCm.Room target g)
    (column privateRates : Parameters)
    (colEq : RationalBandSpecsCm.value column.base = room.common)
    (marginBase : (RationalBandSpecsCm.value column.base : ℝ) <
      RationalBandSpecsCm.value privateRates.base)
    (Dom : ℕ → Type) [∀ N, Fintype (Dom N)] [∀ N, Nonempty (Dom N)]
    (rawOf fuelOf : ℕ → ℕ)
    (pfxSparse : ∀ N, Dom N × (Fin (rawOf N) → Dom N) → FairStoppedSuffix.Reader (A N))
    (ledgerOf : ∀ N, Dom N × (Fin (rawOf N) → Dom N) → A N → Ledger N)
    (admitSparse : ∀ N, Dom N × (Fin (rawOf N) → Dom N) → A N → Prop)
    (admit : ∀ N, CofinalIdealWinningFloorCm.Seeded (Dom N) (rawOf N) (fuelOf N) → Prop)
    (fieldsOf : ∀ N, (Σ y : Dom N × (Fin (rawOf N) → Dom N),
        { a : A N // admitSparse N y a }) →
      CofinalActualOddColumnSupportCm.Fields)
    (badCap : Cost (fun N => Σ y : Dom N × (Fin (rawOf N) → Dom N),
      { a : A N // admitSparse N y a }))
    (badRate : Rate 0 badCap)
    (fieldsRate : Rate (room.auxiliaryCount : ℝ)
      (fun N w => (fieldsOf N w).narrowFields.card))
    (books : ∀ᶠ N : ℕ in atTop, ∀ w,
      64 ≤ N.size ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (fieldsOf N w).main) ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (fieldsOf N w).wide) ∧
      (∀ j ∈ (fieldsOf N w).narrowFields,
        Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N ((fieldsOf N w).narrowField j))) ∧
      (fieldsOf N w).main.bad.natAbs.size ≤ badCap N w ∧
      (fieldsOf N w).wide.bad.natAbs.size ≤ badCap N w ∧
      (∀ j ∈ (fieldsOf N w).narrowFields,
        ((fieldsOf N w).narrowField j).bad.natAbs.size ≤ badCap N w))
    (mixedBindings : ∀ᶠ N : ℕ in atTop, ∀ w :
        (Σ y : Dom N × (Fin (rawOf N) → Dom N), { a : A N // admitSparse N y a }),
      let l := ledgerOf N w.1 w.2.1
      CofinalNativeCorrectedArchivesCm.GoodRows l.resident.probes.archive ∧
      ∃ first later : List ReachedNarrowMultiRuleFramesCm.Multi,
        l.resident.probes.archive.map PairedBandOrdinalCm.archiveAt =
          ((first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).map some ∧
        l.resident.probes.wideBase =
          l.resident.probes.base +
            ((first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives).length ∧
        (∀ a ∈ (first ++ later).flatMap ReachedNarrowMultiRuleFramesCm.Multi.archives,
          2 ≤ a.field) ∧
        (∀ m ∈ first ++ later,
          CofinalOddIndexedColumnRunCm.Raw
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N) m) ∧
        l.resident.narrow =
          ReachedNarrowMultiRuleFramesCm.rules l.resident.probes.base (first ++ later) ∧
        (∀ r ∈ l.retained,
          CofinalActualOddColumnSupportCm.RowEvidence (fieldsOf N w)
            (LatePrivateCutoffs.units (B column) N)
            (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N) r))
    (mainDeg : ∀ᶠ N : ℕ in atTop, ∀ w,
      (fieldsOf N w).main.poly.natDegree ≤ ActualFieldDegree.degree (83 / 100) N)
    (wideDeg : ∀ᶠ N : ℕ in atTop, ∀ w,
      (fieldsOf N w).wide.poly.natDegree ≤
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N)
    (retained : ∀ᶠ N : ℕ in atTop, ∀ w :
        (Σ y : Dom N × (Fin (rawOf N) → Dom N), { a : A N // admitSparse N y a }),
      32 * LatePrivateCutoffs.units (B privateRates) N ≤ (ledgerOf N w.1 w.2.1).count)
    (depthAndCover : ∀ᶠ N : ℕ in atTop,
      (∀ y, (pfxSparse N y).depth ≤ fuelOf N) ∧
      (∀ y, (((pfxSparse N y).bind fun a =>
        (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf N y a)).bind fun b =>
          .done (admitSparse N y a ∧ (b = true))).depth ≤ fuelOf N)) ∧
      (∀ x, CofinalIdealWinningFloorCm.readEvent (pfxSparse N (x.1, x.2.1))
        (admitSparse N (x.1, x.2.1)) (List.ofFn x.2.2) → admit N x)) :
    ∀ᶠ N : ℕ in atTop,
      prob (fun x => admit N x ∧
          goldenSparseBad (pfxSparse N) (ledgerOf N) (admitSparse N) x) ≤
        Wave3GConstantBatch.phasePrice .sparse * prob (admit N) := by
  have hQuotaEv := Wave3GConcreteCRTDepositRootCm.mixed_store_sparse_quota_eventual
    room column privateRates colEq marginBase
    (fun N w => ledgerOf N w.1 w.2.1) fieldsOf badCap badRate fieldsRate
    books mixedBindings mainDeg wideDeg retained
  filter_upwards [hQuotaEv, depthAndCover] with N hQ ⟨hBefore, hComb, hCov⟩
  exact goldenSparseBad_bound (pfxSparse N) (ledgerOf N) (admitSparse N) (admit N)
    hBefore hComb hCov (fun y a ha => hQ ⟨y, ⟨a, ha⟩⟩)

private theorem covers_eq_of_same_length :
    ∀ (bs₁ bs₂ : List Bool) (s : Stream) (i : ℕ),
      bs₁.length = bs₂.length →
      Draw.Covers s i bs₁ →
      Draw.Covers s i bs₂ →
      bs₁ = bs₂
  | [], [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, hlen, _, _ => by cases hlen
  | [], _ :: _, _, _, hlen, _, _ => by cases hlen
  | b₁ :: r₁, b₂ :: r₂, s, i, hlen, ⟨h₁, c₁⟩, ⟨h₂, c₂⟩ => by
    rw [h₁.symm.trans h₂]
    exact congrArg (b₂ :: ·)
      (covers_eq_of_same_length r₁ r₂ s (i + 1) (Nat.succ.inj hlen) c₁ c₂)

/-- Deterministic non-fault unpack of `¬ goldenSparseBad`: yields BOTH
`(sparseAnswer l.records hq.positive hq.fits (streamOfBits (mid.take ...)) 0).isSome = true`
AND `(sparseAnswer l.records (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true`
on any `(fair, cursor)` covering `mid.take (sparsePacketLen l.records l.count)`. -/
theorem not_goldenSparseBad_accepted {E A : Type} {N rawCount fuel : ℕ}
    (pfxSparse : E × (Fin rawCount → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin rawCount → E) → A → Ledger N)
    (admitSparse : E × (Fin rawCount → E) → A → Prop)
    (x : CofinalIdealWinningFloorCm.Seeded E rawCount fuel)
    (a : A) (mid : List Bool)
    (hread : (pfxSparse (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid))
    (hadmit : admitSparse (x.1, x.2.1) a)
    (hq : CofinalFormedSparseQuotaCm.Quota
      (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count)
    (hlen : Wave3GSparseFiniteLossCm.sparsePacketLen
      (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count ≤ mid.length)
    (hnot : ¬ goldenSparseBad pfxSparse ledgerOf admitSparse x) :
    let l := ledgerOf (x.1, x.2.1) a
    let bs := mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count)
    (DescendantExpandedSparseCm.sparseAnswer l.records hq.positive hq.fits
      (Wave3GSparseFiniteLossCm.streamOfBits bs) 0).isSome = true ∧
    ∀ (q : ℕ) (positive : 0 < q) (quota : q ≤ l.count) (fair : Stream) (cursor : ℕ),
      Draw.Covers fair cursor bs →
      (DescendantExpandedSparseCm.sparseAnswer l.records
        (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true := by
  intro l bs
  have hSome0 : (DescendantExpandedSparseCm.sparseAnswer l.records hq.positive hq.fits
      (Wave3GSparseFiniteLossCm.streamOfBits bs) 0).isSome = true :=
    Wave3GConcreteAuxAndSparseWiringCm.sparse_not_bad_isSome
      pfxSparse ledgerOf admitSparse x a mid hread hadmit hq hlen hnot
  refine ⟨hSome0, ?_⟩
  intro q positive quota fair cursor hCovFair
  have hBsLen : bs.length = Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count :=
    List.length_take_of_le hlen
  have hCoinsLen : (DescendantExpandedSparseCm.sparseCoins l.records l.count
      (Wave3GSparseFiniteLossCm.streamOfBits bs) 0).length =
      Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count := by
    unfold DescendantExpandedSparseCm.sparseCoins Wave3GSparseFiniteLossCm.sparsePacketLen
    rw [LiteralSparsePacket.write_length]
    simp
  have hCovCoins : Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits bs) 0
      (DescendantExpandedSparseCm.sparseCoins l.records l.count
        (Wave3GSparseFiniteLossCm.streamOfBits bs) 0) :=
    (BitTape.Packet.covers_write (Wave3GSparseFiniteLossCm.streamOfBits bs) 0 _).mpr rfl
  have hCovBs : Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits bs) 0 bs :=
    Wave3GSparseFiniteLossCm.covers_streamOfBits bs
  have hCoinsEq : DescendantExpandedSparseCm.sparseCoins l.records l.count
      (Wave3GSparseFiniteLossCm.streamOfBits bs) 0 = bs :=
    covers_eq_of_same_length _ _ _ 0 (hCoinsLen.trans hBsLen.symm) hCovCoins hCovBs
  have hReplay := ReachedNarrowCRTPublicReturnCm.sparse_replay l.records
    (Nat.lt_of_lt_of_le positive quota) l.countFits
    (Wave3GSparseFiniteLossCm.streamOfBits bs) fair 0 cursor
    (hCoinsEq.symm ▸ hCovFair)
  rw [← hReplay]
  exact hSome0

/-! ## Section 3. End-to-End Post-`scan2` Execution -> `WideNarrowTrace` -> `DirectMemberWitness` -> `Nonempty (FibrePackage checked ...)` -/

/-- Exact total stages work entering `Wave3GConcreteRunsFromLandingCm.landingBill`
in `stage23_non_early_runs_of_stages` when `wMix` and `wRes` execute Stage 4. -/
@[expose] def stage4TotalStagesWork {N : ℕ} (lo hi M : ℕ)
    (rows : List (CappedPrivateDescendantDemandCm.Record N))
    (wFirst wGrouped wPrelude wMain wRec wPrep : ℕ)
    (wWide wScan1 wMir wInst wNar wScan2 wMix wRes : ℕ) : ℕ :=
  let wBody := (wWide + 1 + wScan1) + 1 +
    ((((wMir + 1 + wInst) + 1 + wNar) + 1 +
      (wScan2 + 1 + ((wMix + 1 + wRes) + 2))) + 2)
  wFirst + wGrouped + wPrelude + wMain +
    ((wRec + 1 +
      ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
        (((wPrep + 1 + wBody) + 2) + 1 + ((TreeIO.tape T.nil).length + 2)))) + 2)

/-- Asymptotic `publicBudget` fit for the combined Stage 1–3 (`Rate b`,
`b < CofinalScheduledWinsCm.coefficient k`) and Stage-4 mixed (`Rate 0`) +
resume (`Rate 0`) work bills via `Wave3GConcretePrivMaxRateCm.eventual_landingBill_fits_publicBudget`. -/
theorem golden_stage4_work_fits_publicBudget_eventual
    {X : ℕ → Type} {b : ℝ}
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (lo hi M : Cost X)
    (rows : ∀ N, X N → List (CappedPrivateDescendantDemandCm.Record N))
    (wFirst wGrouped wPrelude wMain wRec wPrep : Cost X)
    (wWide wScan1 wMir wInst wNar wScan2 : Cost X)
    (sourceStore : ∀ N, X N → Store Tape Cell)
    (firstWork mixWork : Cost X)
    (baseStore : ∀ N, X N → Store NarrowWideFactorMountCm.Base Cell)
    (copyCap driverWork : Cost X)
    (hStage123Rate : Rate b (fun N x =>
      wFirst N x + wGrouped N x + wPrelude N x + wMain N x + wRec N x +
        MainReachedFactorReturnCm.scanFee (lo N x) (hi N x) (M N x) (rows N x) +
        wPrep N x + wWide N x + wScan1 N x + wMir N x + wInst N x +
        wNar N x + wScan2 N x))
    (hbStrict : b < CofinalScheduledWinsCm.coefficient k)
    (hFirst0 : Rate 0 firstWork)
    (hWideLen0 : Rate 0 (fun N x =>
      ((sourceStore N x) CofinalPostNarrowRulesCm.wideSource).length))
    (hMix0 : Rate 0 mixWork)
    (hCopyCap0 : Rate 0 copyCap)
    (hDriver0 : Rate 0 driverWork)
    (hCopies : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ((baseStore N x) (.inl NarrowTwoPassCommitCm.firstKeys)).length ≤ copyCap N x ∧
      ((baseStore N x) (.inl NarrowTwoPassCommitCm.laterKeys)).length ≤ copyCap N x ∧
      ((baseStore N x) (.inl NarrowTwoPassCommitCm.firstMiss)).length ≤ copyCap N x ∧
      ((baseStore N x) (.inl NarrowTwoPassCommitCm.laterMiss)).length ≤ copyCap N x ∧
      ((baseStore N x) (.inr (.inl WideReachedMainErasureCm.certPort))).length ≤ copyCap N x)
    (base : (19 / 20 : ℝ) ≤ B privateRates)
    (zp : (0 : ℝ) < ζ privateRates)
    (small : (ζ privateRates : ℝ) ≤ 1 / 4000)
    (hprivClock : 2 * (B privateRates : ℝ) < CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope k N)
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k N)
        (stage4TotalStagesWork (lo N x) (hi N x) (M N x) (rows N x)
          (wFirst N x) (wGrouped N x) (wPrelude N x) (wMain N x) (wRec N x) (wPrep N x)
          (wWide N x) (wScan1 N x) (wMir N x) (wInst N x) (wNar N x) (wScan2 N x)
          (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
            (sourceStore N x) (firstWork N x) (mixWork N x))
          (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
            WideReachedMainErasureCm.certPort (baseStore N x) + 1 + driverWork N x)) ≤
      publicBudget k N := by
  have hMixed0 : Rate 0 (fun N x =>
      Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
        (sourceStore N x) (firstWork N x) (mixWork N x)) :=
    Wave3GConcreteCRTDepositRootCm.wideFirstMixedWorkBound_rate_zero
      sourceStore hFirst0 hWideLen0 hMix0
  have hResume0 : Rate 0 (fun N x =>
      Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
        WideReachedMainErasureCm.certPort (baseStore N x) + 1 + driverWork N x) :=
    Wave3GConcreteCRTDepositRootCm.resume_work_rate_zero
      baseStore hCopyCap0 hDriver0 hCopies
  have hbSign : 0 ≤ b := hStage123Rate.sign
  have hConst : Rate (X := X) b (fun _ _ => (TreeIO.tape T.nil).length + 64) :=
    (Rate.c (X := X) ((TreeIO.tape T.nil).length + 64)).widen hbSign
  have hTotalRate : Rate b (fun N x =>
      stage4TotalStagesWork (lo N x) (hi N x) (M N x) (rows N x)
        (wFirst N x) (wGrouped N x) (wPrelude N x) (wMain N x) (wRec N x) (wPrep N x)
        (wWide N x) (wScan1 N x) (wMir N x) (wInst N x) (wNar N x) (wScan2 N x)
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
          (sourceStore N x) (firstWork N x) (mixWork N x))
        (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
          WideReachedMainErasureCm.certPort (baseStore N x) + 1 + driverWork N x)) :=
    (((hStage123Rate.add (hMixed0.widen hbSign)).add (hResume0.widen hbSign)).add hConst).mono
      (Eventually.of_forall fun _ _ => by unfold stage4TotalStagesWork; dsimp only; omega)
  exact Wave3GConcretePrivMaxRateCm.eventual_landingBill_fits_publicBudget
    column privateRates margin k _ hTotalRate hbStrict base zp small hprivClock

/-- Complete Stage 1–3 prefix + post-`scan2` Stage-4 execution witness data for a
single fibre member `t : Fibre startClass ends`. -/
structure Stage4MemberPostScan2
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (k kFam nDeg : ℕ)
    (pos : 0 < u * v) (large : 1 < u * v)
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (startClass : Classes u v)
    (ends : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (coinsIn : List Bool)
    (t : Fibre startClass ends)
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (F : Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (commonFair : Stream) (commonCursor : ℕ) where
  -- Private screen completion on `t`
  h : History
  after : List Bool
  tail : List Bool
  hcomp : (screens rh cg (classEquiv.symm startClass)
    (fun i => classEquiv.symm (t i).val) empty).read coinsIn = some (.complete h, after)
  -- Stage 1 + Stage 2 executions up to `mPrep`
  outFirst : Store PrivateThenSetupCm.Tape Cell
  outGrouped : Store GroupedAuxAfterMainCm.Tape Cell
  outPrelude : Store CofinalGroupedAndWideCm.Tape Cell
  outMain : Store CofinalMainSignedSchedulerCm.Tape Cell
  mRec : Store Tape Cell
  mPrep : Store Tape Cell
  cFirst : List Bool
  cGrouped : List Bool
  cPrelude : List Bool
  cMain : List Bool
  cPrep : List Bool
  wFirst : ℕ
  wGrouped : ℕ
  wPrelude : ℕ
  wMain : ℕ
  wRec : ℕ
  wPrep : ℕ
  hFirst : firstRest.Exec
    (overlay privateLink (firstStart (source privateRates k pos))
      (privateOut column privateRates margin k pos (classEquiv.symm startClass) h))
    outFirst cFirst wFirst
  hGrouped : groupedRest.Exec
    (overlay front (groupedStart (source privateRates k pos)) outFirst)
    outGrouped cGrouped wGrouped
  hPrelude : preludeRest.Exec
    (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
    outPrelude cPrelude wPrelude
  hMain : mainRest.Exec
    (overlay link (mainStart (source privateRates k pos)) outPrelude)
    outMain cMain wMain
  hCont : canContinue (peek
    (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain)) = true
  hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
    (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain)
    mRec wRec
  lo : ℕ
  hi : ℕ
  M : ℕ
  rows : List (CappedPrivateDescendantDemandCm.Record (u * v))
  fits : MainFactorPickCm.Fits lo hi M rows
  read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
    (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse
  absent : MainFactorPickCm.first rows = Option.none
  hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
    mRec mPrep cPrep wPrep
  -- Stage 3 executions up to `mScan2`
  mWide : Store Tape Cell
  mScan1 : Store Tape Cell
  mMir : Store Tape Cell
  mInst : Store Tape Cell
  mNar : Store Tape Cell
  mScan2 : Store Tape Cell
  cWide : List Bool
  wWide : ℕ
  wScan1 : ℕ
  wMir : ℕ
  wInst : ℕ
  wScan2 : ℕ
  hWide : wideRun.Exec mPrep mWide cWide wWide
  hScan1 : scan.Exec mWide mScan1 wScan1
  hScan1NotFound : found (peek mScan1) = false
  hMir : mirrorMain.Exec mScan1 mMir wMir
  hInst : install.Exec mMir mInst wInst
  narrow : CofinalOddNarrowReachedClockCm.Reach
  hNarrowInput : narrow.input = mInst
  hNarrowDone : CofinalOddNarrowRunCm.returned mInst
    (CofinalOddNarrowReachedClockCm.done narrow) = mNar
  hScan2 : scan.Exec mNar mScan2 wScan2
  hScan2NotFound : found (peek mScan2) = false
  -- Post-`scan2` `multi_rules_and_recipes_exec` + `wide_first_mixed_exec_bounded` inputs
  loN : ℕ
  hiN : ℕ
  base : ℕ
  room : ℕ
  key : T
  firstM : List ReachedNarrowMultiRuleFramesCm.Multi
  laterM : List ReachedNarrowMultiRuleFramesCm.Multi
  outs : List (MainInternalChildLoop.Outcome (u * v) (RoughInitializedSetupPacket.Accepted nDeg))
  rowsN : List T
  cursorRead : mScan2 mainCursor =
    TreeIO.tape (CappedPrivateDescendantWalkCm.context (u * v) loN hiN key base)
  firstRead : CofinalPostNarrowRulesCm.bandView mScan2
    PrivateSeededPairedBandsCm.firstKeyPort =
      (ReachedNarrowMultiRuleFramesCm.certificates firstM).reverse
  laterRead : CofinalPostNarrowRulesCm.bandView mScan2
    PrivateSeededPairedBandsCm.laterKeyPort =
      (ReachedNarrowMultiRuleFramesCm.certificates laterM).reverse
  fitRules : ReachedNarrowMultiRuleFramesCm.Fits room base (firstM ++ laterM)
  rulesFree : mScan2 narrowAt = []
  acceptedN : List.Forall₂ (BitYSetup.Field.OutcomeR (u * v) (BitYSetup.Field.Strong nDeg))
    outs rowsN
  archiveRead : Wave3GConcreteMultiMixedExecCm.formatted mScan2 base firstM laterM
    CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (rowsN.map NarrowAcceptedOrdinalCm.raw)
  recipeFree : Wave3GConcreteMultiMixedExecCm.formatted mScan2 base firstM laterM recipeSource = []
  widths : ∀ r ∈ rowsN, TreeIO.width (NarrowAcceptedOrdinalCm.raw r) ≤ room
  fitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted outs).length →
    CofinalRecipeSlotFramesCm.numeric room j
  wideFree : (Wave3GConcreteMultiMixedExecCm.numbered mScan2 base firstM laterM
    (AcceptedFieldArchiveCm.accepted outs).length) CofinalPostNarrowRulesCm.wideAt = []
  limit : ℕ
  snap : Snapshot (u * v)
    (Wave3GConcreteMultiMixedExecCm.mirrored
      (Wave3GConcreteMultiMixedExecCm.numbered mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length))
  sized : SurveyFit snap limit
  ma : CofinalWinningMixedCm.FieldTrace (u * v)
    (Wave3GConcreteMultiMixedExecCm.mirrored
      (Wave3GConcreteMultiMixedExecCm.numbered mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .main
  wi : CofinalWinningMixedCm.FieldTrace (u * v)
    (Wave3GConcreteMultiMixedExecCm.mirrored
      (Wave3GConcreteMultiMixedExecCm.numbered mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .wide
  na : CofinalWinningMixedCm.FieldTrace (u * v)
    (Wave3GConcreteMultiMixedExecCm.mirrored
      (Wave3GConcreteMultiMixedExecCm.numbered mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .narrow
  -- Stage-4 `Wire` + resume wiring on the resulting mixed store `mMix`
  ledger : Ledger (u * v)
  wire : Wire F body large ledger caps slots
  fair : Stream
  cursor : ℕ
  suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair
  same : Common reference ledger
  aligned : Aligned startClass t address ledger
  bStore : Store NarrowWideFactorMountCm.Base Cell
  scanScratch : Store Walk.Port Cell
  viewEq : ∀ (aT bT cT : T) (cp : na.AcceptedRows cT),
    ma.AcceptedRows aT → wi.AcceptedRows bT →
    let src := Wave3GConcreteMultiMixedExecCm.numbered mScan2 base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    let uIn := snapshotInput snap ma wi na aT bT cT cp
    let flds := CofinalWinningMixedCm.store
      (Wave3GConcreteMultiMixedExecCm.mirrored src)
      (readyFields ma wi na aT bT cT) (fun _ => [])
    let mMix : Store Tape Cell := fun p => (installed flds uIn) (.inl p)
    CofinalNativeResumeCm.view mMix = NarrowWideFactorMountCm.bank bStore scanScratch
  firstLog : bStore NarrowErasureInputsCm.firstLog = []
  laterLog : bStore NarrowErasureInputsCm.laterLog = []
  firstMiss : bStore NarrowErasureInputsCm.firstLatch = []
  laterMiss : bStore NarrowErasureInputsCm.laterLatch = []
  wideLog : bStore NarrowErasureInputsCm.wideLog = []
  hInput : CofinalNativeResumeCm.tailView
    (NarrowErasureInputsCm.installed bStore WideReachedMainErasureCm.certPort) =
      wire.input ((canonPair startClass).a : A u v) q
  hCut : after =
    (cFirst ++ cGrouped ++ cPrelude ++ cMain ++
      (cPrep ++ (cWide ++ (narrow.front ++ narrow.tail) ++
        drawBits ledger q fair cursor))) ++ tail
  /-- Envelope work bill bound on realized post-`scan2` executions (supplied
  asymptotically by `golden_stage4_work_fits_publicBudget_eventual`). -/
  billFits : ∀ firstWork mixWork driverWork : ℕ,
    let src := Wave3GConcreteMultiMixedExecCm.numbered mScan2 base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec mScan2 src firstWork →
    (∃ (aT bT cT : T) (cp : na.AcceptedRows cT),
      ma.AcceptedRows aT ∧ wi.AcceptedRows bT ∧
      let uIn := snapshotInput snap ma wi na aT bT cT cp
      let flds := CofinalWinningMixedCm.store
        (Wave3GConcreteMultiMixedExecCm.mirrored src)
        (readyFields ma wi na aT bT cT) (fun _ => [])
      CofinalWideFirstMixedCm.mixed.Exec mScan2 (fun p => (installed flds uIn) (.inl p))
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixWork)) →
    (∃ out, ReachedNarrowDriverCm.fixedBlock.Exec
      (wire.input ((canonPair startClass).a : A u v) q) out
      (drawBits ledger q fair cursor) driverWork) →
    Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v))
      (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v))
      (stage4TotalStagesWork lo hi M rows
        wFirst wGrouped wPrelude wMain wRec wPrep
        wWide wScan1 wMir wInst (CofinalOddNarrowReachedClockCm.work narrow) wScan2
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixWork)
        (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
          WideReachedMainErasureCm.certPort bStore + 1 + driverWork)) ≤
      publicBudget k (u * v)

/-- Execute `multi_rules_and_recipes_exec` + `wide_first_mixed_exec_bounded` +
`wire_member_and_resume_exec` on a `Stage4MemberPostScan2`, assemble its
`WideNarrowTrace`, bound `landingBill` against `publicBudget k (u * v)`, and
produce `DirectMemberWitness` at `budget := (u * v).size` (together with the
raw `WideNarrowTrace` and public output store for anchor factor exclusion). -/
theorem stage4_post_scan2_member_exec
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (k kFam nDeg : ℕ)
    (pos : 0 < u * v) (large : 1 < u * v)
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (startClass : Classes u v)
    (ends : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (coinsIn : List Bool)
    (t : Fibre startClass ends)
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (F : Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (commonFair : Stream) (commonCursor : ℕ)
    (d : Stage4MemberPostScan2 column privateRates margin k kFam nDeg pos large
      rh cg startClass ends coinsIn t address reference F body caps q positive
      slots commonFair commonCursor) :
    let outcome := chosen d.ledger caps (u * v).size q positive
      ((canonPair startClass).a : A u v) slots d.fair d.cursor
    ∃ (mEnd : Store Tape Cell)
      (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace d.mPrep mEnd),
      Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr =
        d.cWide ++ (d.narrow.front ++ d.narrow.tail) ++
          drawBits d.ledger q d.fair d.cursor ∧
      (∀ i, mEnd (.inl i) = Compact.output (u * v) outcome.answer i) ∧
      (∀ fac, outcome.answer = some fac → BitXHeap.Safe (u * v) fac) ∧
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm startClass) d.h))
        (d.wFirst + d.wGrouped + d.wPrelude + d.wMain +
          ((d.wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee d.lo d.hi d.M d.rows + 1 + 3)) + 1 +
              (((d.wPrep + 1 + Wave3GConcreteG2PostMainCm.wideNarrowWork wnTr) + 2) + 1 +
                ((TreeIO.tape T.nil).length + 2)))) + 2)) ≤
        publicBudget k (u * v) ∧
      Nonempty (Wave3GConcreteAnchorDirectPackageCm.DirectMemberWitness
        column privateRates margin k kFam pos rh cg startClass ends coinsIn t
        address reference F body caps (u * v).size q positive slots commonFair commonCursor) := by
  intro outcome
  obtain ⟨firstWork, hPreExec⟩ :=
    Wave3GConcreteMultiMixedExecCm.multi_rules_and_recipes_exec d.mScan2
      d.loN d.hiN d.base d.room d.key d.firstM d.laterM
      d.cursorRead d.firstRead d.laterRead d.fitRules d.rulesFree
      d.acceptedN d.archiveRead d.recipeFree d.widths d.fitSlots
  let src := Wave3GConcreteMultiMixedExecCm.numbered d.mScan2 d.base d.firstM d.laterM
    (AcceptedFieldArchiveCm.accepted d.outs).length
  obtain ⟨aT, bT, cT, cp, mixWork, haT, hbT, hMixedExec, _⟩ :=
    Wave3GConcreteMultiMixedExecCm.wide_first_mixed_exec_bounded
      hPreExec d.wideFree large d.limit d.snap d.sized d.ma d.wi d.na
  let uIn := snapshotInput d.snap d.ma d.wi d.na aT bT cT cp
  let flds := CofinalWinningMixedCm.store
    (Wave3GConcreteMultiMixedExecCm.mirrored src)
    (readyFields d.ma d.wi d.na aT bT cT) (fun _ => [])
  let mMix : Store Tape Cell := fun p => (installed flds uIn) (.inl p)
  have hView : CofinalNativeResumeCm.view mMix =
      NarrowWideFactorMountCm.bank d.bStore d.scanScratch :=
    d.viewEq aT bT cT cp haT hbT
  obtain ⟨outDriver, driverWork, hDriverExec, _, hResumeExec, hDonePub, hSafe⟩ :=
    Wave3GConcreteCRTDepositRootCm.wire_member_and_resume_exec
      t address reference d.ledger d.wire (u * v).size q positive
      commonFair d.fair commonCursor d.cursor d.suffix d.same d.aligned
      mMix d.bStore d.scanScratch hView
      d.firstLog d.laterLog d.firstMiss d.laterMiss d.wideLog d.hInput
  let mEnd := CofinalNativeResumeCm.installed mMix
    (CofinalNativeResumeCm.tailOut
      (NarrowErasureInputsCm.installed d.bStore WideReachedMainErasureCm.certPort)
      d.scanScratch outDriver)
  let wnTr := Wave3GConcreteWideNarrowChainCm.traceOf
    d.hWide d.hScan1 d.hScan1NotFound d.hMir d.hInst d.narrow
    d.hNarrowInput d.hNarrowDone d.hScan2 d.hScan2NotFound
    hMixedExec hResumeExec
  have h4 : 4 ≤ u * v := by
    have hu : 2 < u := Fact.out
    have hv : 2 < v := Fact.out
    have hu3 : 3 ≤ u := hu
    have hv3 : 3 ≤ v := hv
    have h9 : 9 ≤ u * v := Nat.mul_le_mul hu3 hv3
    omega
  have hStartLe : Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos) ≤
      Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v) :=
    Wave3GConcretePrivMaxRateCm.source_startMaxLen_le privateRates k pos
  have hStreamLe := Wave3GConcretePrivMaxRateCm.screens_empty_stream_len
    rh cg h4 (classEquiv.symm startClass) (fun i => classEquiv.symm (t i).val)
    d.h coinsIn d.after d.hcomp
  have hPrivLe : Wave3GConcreteRunsFromLandingCm.privMaxLen
      (privateOut column privateRates margin k pos (classEquiv.symm startClass) d.h) ≤
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v) :=
    Wave3GConcretePrivMaxRateCm.privMaxLen_le
      column privateRates margin k pos (classEquiv.symm startClass) d.h hStreamLe
  have hEnvFits := d.billFits firstWork mixWork driverWork
    hPreExec ⟨aT, bT, cT, cp, haT, hbT, hMixedExec⟩ ⟨outDriver, hDriverExec⟩
  have hBillFits : Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
      (Wave3GConcreteRunsFromLandingCm.privMaxLen
        (privateOut column privateRates margin k pos (classEquiv.symm startClass) d.h))
      (d.wFirst + d.wGrouped + d.wPrelude + d.wMain +
        ((d.wRec + 1 +
          ((1 + 1 + (MainReachedFactorReturnCm.scanFee d.lo d.hi d.M d.rows + 1 + 3)) + 1 +
            (((d.wPrep + 1 + Wave3GConcreteG2PostMainCm.wideNarrowWork wnTr) + 2) + 1 +
              ((TreeIO.tape T.nil).length + 2)))) + 2)) ≤
      publicBudget k (u * v) := by
    refine le_trans ?_ hEnvFits
    have hWNWork : Wave3GConcreteG2PostMainCm.wideNarrowWork wnTr =
        (d.wWide + 1 + d.wScan1) + 1 +
          ((((d.wMir + 1 + d.wInst) + 1 + CofinalOddNarrowReachedClockCm.work d.narrow) + 1 +
            (d.wScan2 + 1 +
              ((Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixWork + 1 +
                (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
                  WideReachedMainErasureCm.certPort d.bStore + 1 + driverWork)) + 2))) + 2) := rfl
    rw [hWNWork]
    unfold Wave3GConcreteRunsFromLandingCm.landingBill stage4TotalStagesWork
    dsimp only [src]
    omega
  obtain ⟨state, sw, hsw, hst, hran⟩ :=
    Wave3GConcreteStages23ExecCm.stage23_non_early_runs_of_stages
      (source privateRates k pos)
      (privateOut column privateRates margin k pos (classEquiv.symm startClass) d.h)
      (Wave3GConcretePrivateSourceCm.source_x_eq privateRates k pos)
      hSafe d.hFirst d.hGrouped d.hPrelude d.hMain d.hCont d.hRec
      d.lo d.hi d.M d.rows d.fits d.read d.absent d.hPrep wnTr hDonePub
  have hCoinsEq : Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr =
      d.cWide ++ (d.narrow.front ++ d.narrow.tail) ++
        drawBits d.ledger q d.fair d.cursor := rfl
  have hCutMember : d.after =
      (d.cFirst ++ d.cGrouped ++ d.cPrelude ++ d.cMain ++
        (d.cPrep ++ Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr)) ++ d.tail := by
    rw [hCoinsEq]
    exact d.hCut
  have hPublicCoins : Draw.Covers d.fair d.cursor
      (DescendantExpandedSparseCm.sparseCoins reference.records reference.count
        commonFair commonCursor) :=
    ReachedNarrowCRTMemberMountCm.same_packet reference d.fair commonFair d.cursor
      commonCursor d.suffix
  have hMem := Wave3GConcreteRunsFromLandingCm.member_of_landing_runs
    column privateRates margin k pos rh cg startClass t coinsIn d.h
    d.after _ d.tail state sw address reference d.ledger F body caps
    (u * v).size q positive slots commonFair d.fair commonCursor d.cursor
    d.hcomp hCutMember (hsw.trans hBillFits) d.aligned d.same hPublicCoins
    hran hst
  exact ⟨mEnd, wnTr, hCoinsEq, hDonePub, hSafe, hBillFits, ⟨⟨d.h, d.after, hMem⟩⟩⟩

/-- Rule out `outcome.answer = some fac` on the anchor (`selfFibre x.1 x.2.1`) via
`Wave3GConcreteCRTDepositRootCm.driver_factor_contradicts_nativeFault`. -/
theorem golden_stage4_anchor_no_factor
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k kFam nDeg : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (large : 1 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (F : Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (commonFair : Stream) (commonCursor : ℕ)
    (dAnchor : Stage4MemberPostScan2 column privateRates margin k kFam nDeg pos large
      rh (Link1AcceptedClosure.production_character_grh grh)
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)
      (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)
      address reference F body caps q positive slots commonFair commonCursor) :
    (chosen dAnchor.ledger caps (u * v).size q positive
      ((canonPair x.1).a : A u v) slots dAnchor.fair dAnchor.cursor).answer = none := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨mEnd, wnTr, hCoinsEq, hPub, hSafe, hBillFits, _⟩ :=
    stage4_post_scan2_member_exec column privateRates margin k kFam nDeg pos large
      rh cg x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)
      (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)
      address reference F body caps q positive slots commonFair commonCursor dAnchor
  cases hAns : (chosen dAnchor.ledger caps (u * v).size q positive
      ((canonPair x.1).a : A u v) slots dAnchor.fair dAnchor.cursor).answer with
  | none => rfl
  | some fac =>
    have hCut : dAnchor.after =
        (dAnchor.cFirst ++ dAnchor.cGrouped ++ dAnchor.cPrelude ++ dAnchor.cMain ++
          (dAnchor.cPrep ++ Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr)) ++ dAnchor.tail := by
      rw [hCoinsEq]
      exact dAnchor.hCut
    exact False.elim (Wave3GConcreteCRTDepositRootCm.driver_factor_contradicts_nativeFault
      odd pos s x hfault dAnchor.h dAnchor.after dAnchor.tail dAnchor.hcomp
      hAns (hSafe fac hAns) dAnchor.hFirst dAnchor.hGrouped dAnchor.hPrelude dAnchor.hMain
      dAnchor.hCont dAnchor.hRec dAnchor.lo dAnchor.hi dAnchor.M dAnchor.rows
      dAnchor.fits dAnchor.read dAnchor.absent dAnchor.hPrep wnTr hPub hCut hBillFits)

/-- Master Stage-4 closure theorem: given the post-`scan2` execution bundles across
`t : Fibre x.1 (endpointClasses x.1 x.2.1)` and the certified anchor mixed ledger
`reference`, executes `multi_rules_and_recipes_exec` + `wide_first_mixed_exec_bounded` +
`wire_member_and_resume_exec` across every `t`, rules out `outcome.answer = some d` on
the anchor via `golden_stage4_anchor_no_factor`, builds `ReachedNarrowCRTSelectedDepositCm.Root`
at `budget := (u * v).size` via `depositRoot_at_bitSize_complete`, builds
`DirectMemberWitness` across all `t`, and returns
`Nonempty (Wave3GRealizedCRTViewCm.FibrePackage checked ...)` via
`Wave3GConcreteCRTDepositRootCm.fibrePackage_of_general_root_and_direct_members`! -/
theorem golden_stage4_fibrePackage
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k kFam nDeg : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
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
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (presents : ∀ r ∈ reference.origins,
      ∃ i ∈ (Finset.univ : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates)))),
        i.val = address r.index)
    (F : Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (keepFn : FieldSlot kFam → ℕ → Prop)
    (q : ℕ) (positive : 0 < q) (quota : q ≤ reference.count)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (commonFair : Stream) (commonCursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor).isSome = true)
    (hMainField : reference.windows.field = 0)
    (goodRows : CofinalNativeCorrectedArchivesCm.GoodRows reference.resident.probes.archive)
    (unitQ : ∀ j : FieldSlot kFam, IsUnit ((F.proposal j).Q : ZMod (u * v)))
    (unique : (slots.map ResidentRecipeQueueCm.Source.id).Nodup)
    (cover : ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor),
      ∀ e ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field ∈ slots.map (fun s => slotID s.id))
    (leading : ∀ sl ∈ slots, IsUnit ((F.proposal sl.id).A : ZMod (u * v)))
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
      MainReceipt F none r.source)
    (replacementUnits : ∀ rule ∈ ReachedNarrowCRTLiveSquareCm.rules reference,
      ∀ a e, (Sum.inr a, e) ∈ rule.2 → IsUnit (ReachedNarrowCRTFieldProductsCm.residue F a))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (narrowWire : reference.resident.narrow =
      ReachedNarrowMultiRuleFramesCm.rules reference.resident.probes.base ms)
    (widePaid : ∀ t ∈ WideCompletionGateCm.eligible reference.report reference.resident.wide, Paid F t)
    (sourcePaid : ∀ m ∈ ms, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms m.source.field i 1
          (Wave3GCRTArchiveCorrection.atom m.source)) =
      F.keyValue (.prime m.source.parent))
    (bulkPaid : ∀ m ∈ ms, ∀ a ∈ m.bulk, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms a.field i 1
          (Wave3GCRTArchiveCorrection.atom a)) = 1)
    (slotCerts : ∀ sl ∈ slots, SlotTraceCertified F reference (keepFn sl.id) sl.id)
    (large : 1 < u * v := by
      have hu : 2 < u := Fact.out
      have hv : 2 < v := Fact.out
      have hu3 : 3 ≤ u := hu
      have hv3 : 3 ≤ v := hv
      have h9 : 9 ≤ u * v := Nat.mul_le_mul hu3 hv3
      omega)
    (postScan2Of : ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
      Stage4MemberPostScan2 column privateRates margin k kFam nDeg pos large
        rh (Link1AcceptedClosure.production_character_grh grh)
        x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
        address reference F body caps q positive slots commonFair commonCursor)
    (anchorLedgerEq : (postScan2Of (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)).ledger = reference) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    Nonempty (FibrePackage checked privateRates (publicBudget k (u * v)) (u * v).size
      (actualStore column privateRates margin k pos rh cg)
      (admitOn rh cg (B privateRates) (ζ privateRates) s.toAdmitted.fresh s.toAdmitted.mask)
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)) := by
  intro cg
  let dAnchor := postScan2Of (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)
  have _hNoAnchorFactor : (chosen dAnchor.ledger caps (u * v).size q positive
      ((canonPair x.1).a : A u v) slots dAnchor.fair dAnchor.cursor).answer = none :=
    golden_stage4_anchor_no_factor odd pos large s x hfault
      address reference F body caps q positive slots commonFair commonCursor dAnchor
  obtain ⟨ratRoot, pub, ⟨depositRoot⟩, _, _⟩ :=
    depositRoot_at_bitSize_complete large F reference caps slots keepFn
      q positive quota commonFair commonCursor accepted hMainField goodRows
      unitQ unique cover leading prime cutoff bounded rough originalMain
      replacementUnits ms narrowWire widePaid sourcePaid bulkPaid slotCerts
  have hOriginal : Aligned x.1 (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1) address reference :=
    anchorLedgerEq ▸ dAnchor.aligned
  have hMemberOf : ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
      Wave3GConcreteAnchorDirectPackageCm.DirectMemberWitness
        column privateRates margin k kFam pos rh cg x.1
        (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
        address reference F body caps (u * v).size q positive slots commonFair commonCursor := by
    intro t
    have hExec := stage4_post_scan2_member_exec
      column privateRates margin k kFam nDeg pos large rh cg
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
      address reference F body caps q positive slots commonFair commonCursor (postScan2Of t)
    exact Classical.choice hExec.choose_spec.choose_spec.2.2.2.2
  exact ⟨Wave3GConcreteCRTDepositRootCm.fibrePackage_of_general_root_and_direct_members
    column privateRates margin k kFam pos rh cg s.toAdmitted.before s.toAdmitted.fresh
    (u * v).size s.toAdmitted.mask x dAnchor.h dAnchor.after hadmit dAnchor.hcomp
    hunit hnoEarlySlot address reference hOriginal presents F body caps q positive quota
    slots commonFair commonCursor accepted ratRoot pub depositRoot hMemberOf⟩

end Wave3GConcreteGoldenStage4Cm

#print axioms Wave3GConcreteGoldenStage4Cm.ProbeSame
#print axioms Wave3GConcreteGoldenStage4Cm.SlotTraceCertified
#print axioms Wave3GConcreteGoldenStage4Cm.validField_proposal_guards
#print axioms Wave3GConcreteGoldenStage4Cm.run_row_proposal_guards
#print axioms Wave3GConcreteGoldenStage4Cm.probeA_of_probeBook
#print axioms Wave3GConcreteGoldenStage4Cm.delta_isUnit_of_proposal
#print axioms Wave3GConcreteGoldenStage4Cm.delta_ne_zero_of_proposal
#print axioms Wave3GConcreteGoldenStage4Cm.expanded_algebraic_kernel_zero
#print axioms Wave3GConcreteGoldenStage4Cm.recoverPrepared_isSome_of_certified
#print axioms Wave3GConcreteGoldenStage4Cm.recipe_packet_always_row
#print axioms Wave3GConcreteGoldenStage4Cm.multifield_fold_always_row
#print axioms Wave3GConcreteGoldenStage4Cm.depositRoot_at_bitSize_complete
#print axioms Wave3GConcreteGoldenStage4Cm.goldenSparseBad
#print axioms Wave3GConcreteGoldenStage4Cm.goldenSparseBad_bound
#print axioms Wave3GConcreteGoldenStage4Cm.goldenSparseBad_room_eventual
#print axioms Wave3GConcreteGoldenStage4Cm.not_goldenSparseBad_accepted
#print axioms Wave3GConcreteGoldenStage4Cm.stage4TotalStagesWork
#print axioms Wave3GConcreteGoldenStage4Cm.golden_stage4_work_fits_publicBudget_eventual
#print axioms Wave3GConcreteGoldenStage4Cm.Stage4MemberPostScan2
#print axioms Wave3GConcreteGoldenStage4Cm.stage4_post_scan2_member_exec
#print axioms Wave3GConcreteGoldenStage4Cm.golden_stage4_anchor_no_factor
#print axioms Wave3GConcreteGoldenStage4Cm.golden_stage4_fibrePackage
