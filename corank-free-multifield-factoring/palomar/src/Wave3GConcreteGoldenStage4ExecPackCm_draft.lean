/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStages23Cm
public import Wave3GConcreteGoldenStage2InstCm
public import Wave3GConcreteGoldenStage3InstCm
public import Wave3GConcreteGoldenStage4Cm
public import Wave3GConcreteGoldenStage4InstCm
public import WideActualFreshSetupGeometryCm
public import CofinalCRTActualMultiReceiptsCm
public import ReachedNarrowCRTWideRulesCm
public import ReachedNarrowCRTCappedAlignmentCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteGoldenStage4Cm
public import ReachedSignedEndpointCm
import all ReachedSignedEndpointCm
public import AcceptedFieldArchiveCm
import all AcceptedFieldArchiveCm
public import CompactSourcePlanCm
import all CompactSourcePlanCm
public import CofinalNativeFieldFamilyCm
import all CofinalNativeFieldFamilyCm
public import CofinalLiveFieldFamilyCm
import all CofinalLiveFieldFamilyCm
public import CofinalWinningMixedCm
import all CofinalWinningMixedCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all WideActualFreshSetupGeometryCm
import all FreshSeedMountCm
import all WideLiteralFreshSeedCm

public section

/-! Concrete Stage-4 Execution Package (`Wave3GConcreteGoldenStage4ExecPackCm`):
1. Deterministic `BitTape.Block.Exec` output uniqueness (`block_exec_unique`) and slot-wise
   `CompactProbeSlotGuardCm.slot` generalization (`merged_slot_add_two`,
   `shiftedBook_slot_eq_concreteMergedBook`, `narrow_request_probes_eq_of_slot_eq`,
   `concreteSlotTraceCertified_of_slot_eq`) compatible with `NarrowOddHistoryCallbackCm.shiftedBook`.
2. Deterministic field-archive projection (`projectedPayload`, `project_call_exact`,
   `wide_first_mixed_exec_exact`), concrete `body`, `columns`,
   `ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns` (`concreteFamily_ready`),
   and unconditional `concreteCaps` / `concreteSolveFit` / `concreteRecoverFit`.
3. Stage-4 sparse reader alignment (`streamOfBits` stream coverage, `drawBits` = `take`,
   `ledger_records_len_le_of_trim` for `hRecLenCap`) and concrete CRT ledger rule/receipt helpers.
4. General `Rate bMax` room-level readiness (`concrete_stage4_room_ready_eventual_at_bMax`),
   per-fibre `ExactMemberStage4Inputs` (eliminating universal quantification over non-unique
   `AcceptedRows` syntax trees and monotonic `Exec` work upper bounds),
   `concrete_stage4_fibrePackage_exact`, and `ConcreteStage4WitnessPack` closing the Stage-4 half
   of `ConcretePostSetupFibreWitness` and `GoldenExecutionPackage`. -/
noncomputable section
namespace Wave3GConcreteGoldenStage4ExecPackCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay)
open NativeMixedLedger (Family FieldSlot slotID)
open NativeInitializedField (Proposal)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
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
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GRealizedCRTViewCm (FibrePackage)
open Wave3GActualStoreCm (actualStore)
open Wave3GFloorReductionCm (admitOn)
open PrivateChronological (canonPair)
open PrivateVirtualUniform (prob)
open RamifiedTranslation
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open BitYSetup (PricedRow)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nWide MWide nGrp auxCount auxGroups setupCoinsCap
   SetupOpened pfxOfTail)
open Wave3GConcreteGoldenStages23Cm (cleanExcl admitOnTail Stage23Executed)
open Wave3GConcreteGoldenStage3InstCm (afterNarrowRules afterNarrowRecipes)
open Wave3GConcreteGoldenStage4Cm
  (ProbeSame SlotTraceCertified stage4TotalStagesWork golden_stage4_fibrePackage
   expanded_algebraic_kernel_zero recipe_packet_always_row multifield_fold_always_row)
open ReachedNarrowCRTFieldProductsCm (slot_exact selectedField)
open ReachedNarrowCRTSelectedDepositCm (Root)
open ReachedNarrowCRTPublicCm (publicResult)
open private chosenMap from ReachedSignedEndpointCm
open private pointIdealMult pointProbeBit atom_idealMult_mod2 direct_character_weight
  narrow_character_weight flatMap_map_sum list_get_fin_sum list_get_fin_prod
  numerator_inOrder_eq recoverPrepared_isSome_of_tot from Wave3GConcreteGoldenStage4Cm
open Wave3GConcreteGoldenStage4InstCm
  (sparseTailBudget concreteSparseBad concreteSparseBad_room_eventual
   sparsePacketLen_fits_sparseTailBudget_eventual not_concreteSparseBad_unpack
   concreteFamilyOfOpened concreteKeepFn concreteMergedBook SetupProposalsMatched
   concreteFamily_slot_guards concreteRecipeSlots concreteRecipeSlots_unique
   concreteRecipeSlots_cover_of_lt cache_item_probeSame mounted_direct_probes_eq
   narrow_items_goodRows concrete_rough_below_rationalCutoff_eventual)
open private add body from AcceptedFieldArchiveCm
open private readArchive archive_run addPart add_run arm pairLink from CompactSourcePlanCm
open private family family_call_sigma from CofinalNativeFieldFamilyCm
open CofinalLiveFieldFamilyCm (copyHeader copyArchive)
open private mount apart from CofinalLiveFieldFamilyCm
open private lift_family from CofinalWinningMixedCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open scoped Classical BigOperators Polynomial

set_option autoImplicit false
set_option maxRecDepth 40500
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 180000

local instance : DecidableEq Tape := Classical.decEq _

private theorem units_pos (c : ℚ) (N : ℕ) : 0 < LatePrivateCutoffs.units c N := by
  unfold LatePrivateCutoffs.units
  exact Nat.pow_pos (by decide)

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ## Section 1. Deterministic `Block.Exec` Uniqueness & Slot-Wise Probe-Book Generalization -/

private def iterStep {I Γ Q : Type} (P : BitTape.Rule I Γ Q) : ℕ → Q × Store I Γ → Q × Store I Γ
  | 0, x => x
  | n + 1, x => iterStep P n (BitTape.step P x.1 x.2)

private theorem iterStep_add {I Γ Q : Type} (P : BitTape.Rule I Γ Q) :
    ∀ (a b : ℕ) (x : Q × Store I Γ),
      iterStep P (a + b) x = iterStep P b (iterStep P a x)
  | 0, _, _ => by simp [iterStep]
  | a + 1, b, x => by
    rw [Nat.succ_add]
    exact iterStep_add P a b (BitTape.step P x.1 x.2)

private theorem step_stopped {I Γ Q : Type} {P : BitTape.Rule I Γ Q} {done : Q}
    (hStop : BitTape.Stopped P done) (s : Store I Γ) :
    BitTape.step P done s = (done, s) := by
  unfold BitTape.step
  rw [hStop (BitTape.peek s)]
  rfl

private theorem iterStep_stopped {I Γ Q : Type} {P : BitTape.Rule I Γ Q} {done : Q}
    (hStop : BitTape.Stopped P done) :
    ∀ (n : ℕ) (s : Store I Γ), iterStep P n (done, s) = (done, s)
  | 0, _ => rfl
  | n + 1, s => by
    dsimp only [iterStep]
    rw [step_stopped hStop s]
    exact iterStep_stopped hStop n s

private theorem runs_to_iterStep {I Γ Q : Type} {P : BitTape.Rule I Γ Q}
    {q t : Q} {m u : Store I Γ} {n : ℕ}
    (h : BitTape.Runs P q m t u n) :
    ∃ k ≤ n, iterStep P k (q, m) = (t, u) := by
  induction h with
  | refl q m => exact ⟨0, le_rfl, rfl⟩
  | single eq => exact ⟨1, le_rfl, eq⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁, he₁⟩ := ih₁
    obtain ⟨k₂, hk₂, he₂⟩ := ih₂
    refine ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂, ?_⟩
    rw [iterStep_add, he₁]
    exact he₂
  | mono _ hle ih =>
    obtain ⟨k, hk, he⟩ := ih
    exact ⟨k, hk.trans hle, he⟩

/-- Deterministic output uniqueness for any `BitTape.Block`: since `P.stopped` holds at `P.done`,
any two terminating `P.Exec` runs from the same input store `m` reach the exact same output store. -/
theorem block_exec_unique {I : Type} (P : BitTape.Block I)
    {m s₁ s₂ : Store I Cell} {n₁ n₂ : ℕ}
    (h₁ : P.Exec m s₁ n₁) (h₂ : P.Exec m s₂ n₂) : s₁ = s₂ := by
  obtain ⟨k₁, _, he₁⟩ := runs_to_iterStep h₁
  obtain ⟨k₂, _, he₂⟩ := runs_to_iterStep h₂
  have hFillEq : BitTape.Block.fill P.Aux s₁ = BitTape.Block.fill P.Aux s₂ := by
    by_cases hle : k₁ ≤ k₂
    · have hSplit : k₂ = k₁ + (k₂ - k₁) := (Nat.add_sub_of_le hle).symm
      rw [hSplit, iterStep_add, he₁, iterStep_stopped P.stopped] at he₂
      exact (Prod.mk.inj he₂).2
    · have hle' : k₂ ≤ k₁ := Nat.le_of_not_le hle
      have hSplit : k₁ = k₂ + (k₁ - k₂) := (Nat.add_sub_of_le hle').symm
      rw [hSplit, iterStep_add, he₂, iterStep_stopped P.stopped] at he₁
      exact (Prod.mk.inj he₁).2.symm
  funext i
  exact congrFun hFillEq (.inl i)

/-! ### Slot-Wise `CompactProbeSlotGuardCm.slot` Generalization for 2-Slot-Shifted Narrow Books -/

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

/-- For ANY `main` and `wide` compact book packets and any well-formed auxiliary bank
`MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank f)`, slot `i + 2` of
`MixedProbeBooksCm.merged main wide (packet (bank f))` equals slot `i` of `packet (bank f)`. -/
theorem merged_slot_add_two {m : ℕ} (main wide : T)
    (f : FieldSlot m → T) (i : ℕ) :
    CompactProbeSlotGuardCm.slot (i + 2)
      (MixedProbeBooksCm.merged main wide
        (MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank f))) =
    CompactProbeSlotGuardCm.slot i
      (MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank f)) := by
  cases i <;> rfl

/-- Any 2-slot-shifted GroupedAux probe book `MixedProbeBooksCm.merged dummyMain dummyWide grpBook`
(in particular `NarrowOddHistoryCallbackCm.shiftedBook grpBook` where `dummyMain = dummyWide =
dummyBook0`) agrees with `concreteMergedBook setupOut` on EVERY Narrow slot `idx ≥ 2`! -/
theorem shiftedBook_slot_eq_concreteMergedBook
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (dummyMain dummyWide : T) {idx : ℕ} (h2 : 2 ≤ idx) :
    CompactProbeSlotGuardCm.slot idx
      (MixedProbeBooksCm.merged dummyMain dummyWide
        (MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp)) =
    CompactProbeSlotGuardCm.slot idx (concreteMergedBook setupOut) := by
  have hSplit : idx = (idx - 2) + 2 := by omega
  rw [hSplit]
  have hGrpEq : MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp
      setupOut.groupedProbe.bookGrp =
      MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank
        (fun i => MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp i)) := rfl
  unfold concreteMergedBook
  rw [hGrpEq, merged_slot_add_two, merged_slot_add_two]

/-- Exact `CompactProbeSlotGuardCm.slot` lookup on `concreteMergedBook setupOut` at any slot `j`. -/
theorem slot_concreteMergedBook
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)) :
    CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut) =
      some (MixedProbeBooksCm.order
        (MixedResidentFamilyCm.slotTape setupOut.main.PMain setupOut.main.bookMain none)
        (MixedResidentFamilyCm.slotTape setupOut.wide.PWide setupOut.wide.bookWide none)
        (MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp none)
        (fun i => MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp
          setupOut.groupedProbe.bookGrp (some i)) j) := by
  have hWrap : concreteMergedBook setupOut =
      .pair (.pair (concreteMergedBook setupOut).left.left .nil) .nil := rfl
  have hInner : (concreteMergedBook setupOut).left.left =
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
  rw [hWrap, hInner]
  exact CompactProbeSlotGuardCm.slot_bank
    (MixedProbeBooksCm.order
      (MixedResidentFamilyCm.slotTape setupOut.main.PMain setupOut.main.bookMain none)
      (MixedResidentFamilyCm.slotTape setupOut.wide.PWide setupOut.wide.bookWide none)
      (MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp
        setupOut.groupedProbe.bookGrp none)
      (fun i => MixedResidentFamilyCm.slotTape setupOut.groupedProbe.PGrp
        setupOut.groupedProbe.bookGrp (some i))) j

/-- Slot-wise generalization of `Wave3GConcreteGoldenStage4InstCm.narrow_request_probes_eq`:
only requires `CompactProbeSlotGuardCm.slot (slotID j)` of `CorrectedArchiveBookMountCm.savedBook req`
to match `CompactProbeSlotGuardCm.slot (slotID j)` of `concreteMergedBook setupOut` (on the outer
wrapped compact book packets), so 2-slot-shifted Narrow books work seamlessly without needing
Main/Wide probes in slots `0` and `1`! -/
theorem narrow_request_probes_eq_of_slot_eq
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    (req : CorrectedArchiveFrameCm.Request)
    (hField : req.archive.field = slotID j)
    (hSlotEq : CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook req) =
      CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut)) :
    ∃ hc : NativeProbeIdealField.count (req.fields req.field) = (concreteFamilyOfOpened setupOut).probeCount j,
      ∀ q : Fin ((concreteFamilyOfOpened setupOut).probeCount j),
        ProbeSame (req.probes req.field (q.cast hc.symm)).val
          ((concreteFamilyOfOpened setupOut).probes j q) := by
  have hReqSlot : CompactProbeSlotGuardCm.slot (slotID j)
      (CorrectedArchiveBookMountCm.savedBook req) =
      some (BitTape.Probe.Cache.vec (fun q => BitTape.Probe.Cache.item (req.probes req.field q))) := by
    rw [← hField, req.sameField]
    exact CompactProbeSlotGuardCm.slot_bank
      (fun i => BitTape.Probe.Cache.vec (fun q => BitTape.Probe.Cache.item (req.probes i q)))
      req.field
  rw [hReqSlot, slot_concreteMergedBook setupOut j] at hSlotEq
  have hVecEq := Option.some.inj hSlotEq
  have decodeSlot : ∀ {nP : ℕ} {P0 : Proposal (u * v) nP}
      (tup : NativeProbeIdealField.Tuple P0 (LateUniformProbeFamily.width (u * v))),
      BitTape.Probe.Cache.vec (fun q => BitTape.Probe.Cache.item (req.probes req.field q)) =
        BitTape.Probe.Cache.vec (fun q => BitTape.Probe.Cache.item (tup q)) →
      ∃ hc : req.count = NativeProbeIdealField.count P0,
        ∀ q : Fin (NativeProbeIdealField.count P0),
          ProbeSame (req.probes req.field (q.cast hc.symm)).val (tup q).val := by
    intro nP P0 tup hV
    obtain ⟨hc, hEach⟩ := cache_vec_inj hV
    exact ⟨hc, fun q => cache_item_probeSame (hEach q)⟩
  cases j with
  | none =>
    exact decodeSlot (setupOut.main.bookMain none) hVecEq
  | some idx =>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun r => ?_) j1) idx hVecEq
    · exact fun hV => decodeSlot (setupOut.wide.bookWide none) hV
    · exact fun hV => decodeSlot (setupOut.groupedProbe.bookGrp none) hV
    · exact fun hV => decodeSlot (setupOut.groupedProbe.bookGrp (some r)) hV

/-- Slot-wise generalization of `Wave3GConcreteGoldenStage4InstCm.concreteSlotTraceCertified_of_opened`:
certified slot trace using only `CompactProbeSlotGuardCm.slot (slotID j)` equality on Narrow requests. -/
theorem concreteSlotTraceCertified_of_slot_eq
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
      CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook req) =
        CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut)) :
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
    obtain ⟨hVN, hBox, hSlot⟩ := hNarrowNormBox req hRF hIn
    exact ⟨hVN, hNormBelow req.archive.point hBox,
      narrow_request_probes_eq_of_slot_eq setupOut j req hRF hSlot⟩

/-! ## Section 2. Deterministic `projectedPayload`, Concrete `body`, `BitYFlag.Ready`, & `Caps` -/

/-- Exact syntax tree emitted by `AcceptedFieldArchiveCm.code` on `(outs, rows)`. -/
@[expose] def projectedPayload {N n : ℕ} :
    List (Outcome N (Accepted n)) → List T → T
  | [], _ => .nil
  | _ :: _, [] => .nil
  | .failed :: xs, _ :: ys => projectedPayload xs ys
  | .factor _ _ :: xs, _ :: ys => projectedPayload xs ys
  | .row _ :: xs, y :: ys => .pair y.right.left (projectedPayload xs ys)

/-- Strengthened deterministic version of `AcceptedFieldArchiveCm.project_call`: evaluates to
`projectedPayload outs rows` AND simultaneously preserves BOTH `RL (Strong n)` (feeding
`ResidentAcceptedFamilyCm.core`) and `RL (PricedRow n ...)` (feeding `FieldTrace.AcceptedRows`). -/
theorem project_call_exact {N n cap : ℕ}
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (bound : rows.length ≤ cap) :
    Call AcceptedFieldArchiveCm.code (AcceptedFieldArchiveCm.cells rows)
      (.pair (num (AcceptedFieldArchiveCm.accepted outs).length) (projectedPayload outs rows))
      (rows.length * AcceptedFieldArchiveCm.lapFee cap + 5) ∧
    RL (Strong n) (AcceptedFieldArchiveCm.accepted outs) (projectedPayload outs rows) ∧
    RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) (projectedPayload outs rows) := by
  induction valid with
  | nil =>
    exact ⟨Call.body ((Within.arg.no Within.literal).mono (by simp)), rfl, rfl⟩
  | @cons x y xs ys related later ih =>
    obtain ⟨rest, strongData, pricedData⟩ := ih (by simpa using Nat.le_of_succ_le bound)
    obtain ⟨p, closure, equal, run⟩ := rest
    cases equal
    let ρ := TreeIO.frame body (AcceptedFieldArchiveCm.cells (y :: ys)) .nil
    have arg : Within .arg ρ (AcceptedFieldArchiveCm.cells (y :: ys)) 2 := Within.arg
    have tag : Within T.arg.fst.fst.fst ρ y.left 5 := arg.left.left.fst
    have self : Within .self ρ AcceptedFieldArchiveCm.code 2 := Within.self
    have recursed := Within.app self arg.right run
    cases x with
    | failed =>
      have label : y.left = .nil := related.1
      rw [label] at tag
      refine ⟨Call.body ((arg.yes (tag.no recursed)).mono ?_), strongData, pricedData⟩
      unfold AcceptedFieldArchiveCm.lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | factor d proper =>
      have label : y.left = .tag 2 := related.1
      rw [label] at tag
      refine ⟨Call.body ((arg.yes (tag.yes (tag.right.yes recursed))).mono ?_),
        strongData, pricedData⟩
      unfold AcceptedFieldArchiveCm.lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | row a =>
      have label : y.left = .tag 1 := related.1
      rw [label] at tag
      let ctx := TreeIO.frame add
        (.pair (num (AcceptedFieldArchiveCm.accepted xs).length) (projectedPayload xs ys)) ρ
      have old : Within .outer ctx ρ 3 := Within.outer
      have row : Within T.outer.fst.fst.fst.snd.fst ctx y.right.left 8 :=
        old.left.left.left.snd.fst
      have count : Within T.arg.fst ctx (num (AcceptedFieldArchiveCm.accepted xs).length) 3 :=
        Within.arg.left
      have output := (BitYPre.succ_apply count).mk (row.mk Within.arg.right)
      have whole : Within body ρ
          (.pair (num (AcceptedFieldArchiveCm.accepted (.row a :: xs)).length)
            (.pair y.right.left (projectedPayload xs ys))) _ :=
        arg.yes (tag.yes (tag.right.no (Within.app Within.lam recursed output)))
      refine ⟨Call.body (whole.mono ?_),
        ⟨y.right.left, projectedPayload xs ys, rfl, related.2.1, strongData⟩,
        ⟨y.right.left, projectedPayload xs ys, rfl, related.2.1.2, pricedData⟩⟩
      have aSize : (AcceptedFieldArchiveCm.accepted xs).length ≤ cap :=
        (List.length_filterMap_le _ _).trans
          (later.length_eq.trans_le (by simpa using Nat.le_of_succ_le bound))
      have widthLe := Nat.size_le_size aSize
      unfold AcceptedFieldArchiveCm.lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega

private theorem native_field_family_reached_exact {N n : ℕ}
    (s : Store FreshSetupEntryCm.Tape Cell) (σ Q r cap : ℕ) (seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (typed : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    (archive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (header : s CompactSourcePlanCm.headerPort =
      tape (RetimedMainNoiseResidentCm.header σ N n Q r seed)) :
    let payload := projectedPayload outs rows
    RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) payload ∧
    ∃ work, CofinalNativeFieldFamilyCm.block.Exec (CompactSourcePlanCm.bank s [] [] [] [])
      (CompactSourcePlanCm.bank s
        (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]) work := by
  intro payload
  obtain ⟨kept, _, repr⟩ := project_call_exact typed length
  let rowsTree := AcceptedFieldArchiveCm.cells rows
  let rawBytes := tape rowsTree
  let packed := Cell.bit false :: (s CompactSourcePlanCm.headerPort ++ rawBytes)
  let armed := CompactSourcePlanCm.bank s packed [] [] [.bit true]
  have decoded := CompactSourcePlanCm.decode_valid (rows.map fun y => T.pair y .nil)
  rw [← archive] at decoded
  have a := archive_run s [] rawBytes decoded
  have b := add_run s CompactSourcePlanCm.headerPort rawBytes []
  have c : arm.Exec (CompactSourcePlanCm.bank s packed [] [] []) armed 1 := by
    apply Order.Control.exec
    rintro (_ | p)
    · rfl
    · cases p <;> rfl
  have same : packed = tape (CofinalNativeFieldFamilyCm.inputWith σ N n Q r seed rows) := by
    simp [packed, header, rawBytes, rowsTree, CofinalNativeFieldFamilyCm.inputWith,
      tape, TreeIO.word, bits]
  have call := family_call_sigma σ N n Q r (AcceptedFieldArchiveCm.accepted outs).length
    seed payload rows cap kept
  have d := pairLink.subrun (TreeIO.one call) (m := armed)
    (s := CompactSourcePlanCm.bank s
      (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true])
    (by intro i; cases i <;> first | rfl | exact same.symm) (fun _ => rfl)
    (by rintro (_ | _) off; rfl; cases off)
  exact ⟨repr, _, ((a.seq b).seq c).seq d⟩

private theorem live_field_family_reached_exact {N n : ℕ}
    (m : Store Tape Cell) (k : CofinalLiveFieldFamilyCm.Kind) (Q r cap : ℕ) (seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (typed : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    (archive : m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (header : ∃ σ : ℕ, m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σ N n Q r seed)) :
    let payload := projectedPayload outs rows
    RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) payload ∧
    ∃ work, (CofinalLiveFieldFamilyCm.block k).Exec
      (Block.fill CofinalLiveFieldFamilyCm.Family m)
      (CofinalLiveFieldFamilyCm.bank m
        (CompactSourcePlanCm.bank (CofinalLiveFieldFamilyCm.setup m k)
          (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]))
      work := by
  intro payload
  obtain ⟨σ, header⟩ := header
  have archiveRead : CofinalLiveFieldFamilyCm.setup m k CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil) :=
    ((ite_eq_right apart.symm).trans (ite_eq_left rfl)).trans archive
  have headerRead : CofinalLiveFieldFamilyCm.setup m k CompactSourcePlanCm.headerPort =
      tape (RetimedMainNoiseResidentCm.header σ N n Q r seed) :=
    (ite_eq_left rfl).trans header
  obtain ⟨valid, _, ran⟩ := native_field_family_reached_exact
    (CofinalLiveFieldFamilyCm.setup m k) σ Q r cap seed typed length archiveRead headerRead
  let done := CompactSourcePlanCm.bank (CofinalLiveFieldFamilyCm.setup m k)
    (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]
  have compiled := mount.subrun ran
    (m := CofinalLiveFieldFamilyCm.bank m (CofinalLiveFieldFamilyCm.entry m k))
    (s := CofinalLiveFieldFamilyCm.bank m done)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | i) off
      · rfl
      · cases (off.symm.trans (mount.forward i (.inr i) rfl)))
  exact ⟨valid, _, (CofinalLiveFieldFamilyCm.copied m k).seq compiled⟩

/-- Deterministic version of `Wave3GConcreteMultiMixedExecCm.wide_first_mixed_exec_bounded`:
executes `CofinalWideFirstMixedCm.mixed` into the EXACT store built from
`aExact := projectedPayload ma.outs ma.rows`, `bExact := projectedPayload wi.outs wi.rows`,
and `cExact := projectedPayload na.outs na.rows`! -/
theorem wide_first_mixed_exec_exact {N : ℕ} {m source : Store Tape Cell}
    {firstWork : ℕ}
    (first : Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec m source firstWork)
    (wideFree : source CofinalPostNarrowRulesCm.wideAt = [])
    (big : 1 < N) (limit : ℕ)
    (snap : Snapshot N (Wave3GConcreteMultiMixedExecCm.mirrored source))
    (sized : SurveyFit snap limit)
    (ma : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .main)
    (wi : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .wide)
    (na : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .narrow) :
    let aExact := projectedPayload ma.outs ma.rows
    let bExact := projectedPayload wi.outs wi.rows
    let cExact := projectedPayload na.outs na.rows
    ∃ (cpExact : na.AcceptedRows cExact) (mixWork : ℕ),
      ma.AcceptedRows aExact ∧ wi.AcceptedRows bExact ∧
      let u := snapshotInput snap ma wi na aExact bExact cExact cpExact
      let fields := CofinalWinningMixedCm.store
        (Wave3GConcreteMultiMixedExecCm.mirrored source)
        (readyFields ma wi na aExact bExact cExact) (fun _ => [])
      let out := installed fields u
      CofinalWideFirstMixedCm.mixed.Exec m (fun p => out (.inl p))
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound source firstWork mixWork) := by
  intro aExact bExact cExact
  let mMir := Wave3GConcreteMultiMixedExecCm.mirrored source
  obtain ⟨ha, wA, aRun⟩ := live_field_family_reached_exact mMir .main ma.Q ma.r ma.cap ma.seed
    ma.typed ma.fit ma.archive ma.header
  obtain ⟨hb, wB, bRun⟩ := live_field_family_reached_exact mMir .wide wi.Q wi.r wi.cap wi.seed
    wi.typed wi.fit wi.archive wi.header
  obtain ⟨hc, wC, cRun⟩ := live_field_family_reached_exact mMir .narrow na.Q na.r na.cap na.seed
    na.typed na.fit na.archive na.header
  let rest : Store CofinalWinningMixedCm.Remainder Cell := fun _ => []
  let f1 : CofinalLiveFieldFamilyCm.Kind → Store CofinalLiveFieldFamilyCm.Family Cell :=
    fun | .main => ma.ready aExact | _ => CofinalWinningMixedCm.empty
  let f2 : CofinalLiveFieldFamilyCm.Kind → Store CofinalLiveFieldFamilyCm.Family Cell :=
    fun | .main => ma.ready aExact | .wide => wi.ready bExact | _ => CofinalWinningMixedCm.empty
  let f3 := readyFields ma wi na aExact bExact cExact
  have r1 := lift_family mMir (fun _ => CofinalWinningMixedCm.empty) f1 rest .main aRun
    (fun _ => rfl) (by intro j apart'; cases j <;> first | rfl | exact (apart' rfl).elim)
  have r2 := lift_family mMir f1 f2 rest .wide bRun
    (fun _ => rfl) (by intro j apart'; cases j <;> first | rfl | exact (apart' rfl).elim)
  have r3 := lift_family mMir f2 f3 rest .narrow cRun
    (fun _ => rfl) (by intro j apart'; cases j <;> first | rfl | exact (apart' rfl).elim)
  have famComplete := (r1.seq r2).seq r3
  let u := snapshotInput snap ma wi na aExact bExact cExact hc
  let s := CofinalWinningMixedCm.store mMir f3 rest
  have hStartEq : Block.fill CofinalWinningMixedCm.Scratch mMir =
      CofinalWinningMixedCm.store mMir (fun _ => CofinalWinningMixedCm.empty) rest := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  have normalized : CofinalWinningMixedCm.fieldFamilies.Exec
      (Block.fill CofinalWinningMixedCm.Scratch mMir) s ((wA + 1 + wB) + 1 + wC) := by
    rw [hStartEq]
    exact famComplete
  have live : CofinalMixedSourcesLiveCm.Live mMir f3 u :=
    ⟨snap.pastRead, snap.frontRead, snap.mainRead, snap.wideRead, snap.narrowRead,
      rfl, rfl, rfl, snap.recipeFree, snap.rationalFree⟩
  have stock : CofinalMixedSourcesLiveCm.Stock mMir u limit :=
    ⟨snap.stockHeader, snap.stockRows, sized.context, sized.count, sized.fits,
      snap.original, snap.bootFree, snap.seedFit, snap.seedPath, snap.seedRead⟩
  have ends : CofinalMixedEndLiveCm.EndLive mMir u :=
    ⟨snap.cursor, snap.stamp, snap.parityFree⟩
  obtain ⟨mixWork, ran⟩ := CofinalMixedInstallExecCm.install_exec mMir s u big limit normalized
    (CofinalMixedSourcesLiveCm.sources mMir f3 u live)
    (CofinalMixedSourcesLiveCm.radix mMir s u limit (fun _ => rfl) stock)
    (CofinalMixedEndLiveCm.end_layout mMir f3 u ends)
  have visRun : CofinalWinningMixedCm.block.Exec mMir
      (fun p => (installed s u) (.inl p)) (2 * mixWork + 2) :=
    (CofinalWinningMixedCm.reached (room := mixWork) ran (fun _ => rfl) (fun p => by
      have h := ran.length (.inr p)
      change _ ≤ 0 + mixWork at h
      simpa only [Nat.zero_add] using h)).mono (by omega)
  have copy := CofinalPostNarrowRulesCm.wide_mirrored source wideFree
  exact ⟨hc, mixWork, ha, hb, (first.seq copy).seq visRun⟩

/-! ### Concrete `body`, `columns`, and `BitYFlag.Ready` from `SetupOpened` -/

private theorem foldr_max_ge {α : Type} (f : α → ℕ) :
    ∀ (ls : List α) {a : α}, a ∈ ls → f a ≤ ls.foldr (fun x acc => max (f x) acc) 0
  | [], _, h => by cases h
  | x :: ls, a, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact (foldr_max_ge f ls hmem).trans (le_max_right _ _)

private theorem guard_read_size_le_foldr (xs : List (Option ℤ)) (j : ℕ) :
    (BitYSetup.Field.Guard.read xs j).natAbs.size ≤
      xs.foldr (fun opt acc => max ((opt.getD 0).natAbs.size) acc) 0 := by
  unfold BitYSetup.Field.Guard.read
  cases hGet : xs[j]? with
  | none => exact Nat.zero_le _
  | some opt =>
    have hMem : opt ∈ xs := List.mem_of_getElem? hGet
    cases opt with
    | none => exact Nat.zero_le _
    | some z =>
      have hLe := foldr_max_ge (fun o : Option ℤ => (o.getD 0).natAbs.size) xs hMem
      change z.natAbs.size ≤ _ at hLe
      exact hLe

/-- Universal `ResidentAcceptedFamilyCm.Bounds` cap for any `P : Proposal N n` and callback fee. -/
@[expose] def proposalBoundCap {N n : ℕ} (P : Proposal N n) (cbFee : ℕ) : ℕ :=
  max cbFee
    (max P.Q.size
      (max P.r.size
        (max P.tape.length
          (max ((Finset.univ : Finset (Fin (n + 2 + 1))).sup fun j => (P.base j).natAbs.size)
               (P.tape.foldr (fun opt acc => max ((opt.getD 0).natAbs.size) acc) 0)))))

theorem proposalBounds_of_cap {N n : ℕ} (P : Proposal N n) (cbFee K : ℕ)
    (hK : proposalBoundCap P cbFee ≤ K) :
    ResidentAcceptedFamilyCm.Bounds P K ∧ cbFee ≤ K := by
  let tBase := (Finset.univ : Finset (Fin (n + 2 + 1))).sup fun j => (P.base j).natAbs.size
  let tTape := P.tape.foldr (fun opt acc => max ((opt.getD 0).natAbs.size) acc) 0
  let r4 := max tBase tTape
  let r3 := max P.tape.length r4
  let r2 := max P.r.size r3
  let r1 := max P.Q.size r2
  have hCapEq : proposalBoundCap P cbFee = max cbFee r1 := rfl
  have h0 : cbFee ≤ proposalBoundCap P cbFee := by rw [hCapEq]; exact le_max_left cbFee r1
  have hR1 : r1 ≤ proposalBoundCap P cbFee := by rw [hCapEq]; exact le_max_right cbFee r1
  have hQ : P.Q.size ≤ proposalBoundCap P cbFee := (le_max_left P.Q.size r2).trans hR1
  have hR2 : r2 ≤ proposalBoundCap P cbFee := (le_max_right P.Q.size r2).trans hR1
  have hr : P.r.size ≤ proposalBoundCap P cbFee := (le_max_left P.r.size r3).trans hR2
  have hR3 : r3 ≤ proposalBoundCap P cbFee := (le_max_right P.r.size r3).trans hR2
  have hLen : P.tape.length ≤ proposalBoundCap P cbFee := (le_max_left P.tape.length r4).trans hR3
  have hR4 : r4 ≤ proposalBoundCap P cbFee := (le_max_right P.tape.length r4).trans hR3
  have hBaseCap : tBase ≤ proposalBoundCap P cbFee := (le_max_left tBase tTape).trans hR4
  have hTapeCap : tTape ≤ proposalBoundCap P cbFee := (le_max_right tBase tTape).trans hR4
  refine ⟨{
    Q := hQ.trans hK
    r := hr.trans hK
    length := hLen.trans hK
    base := fun j =>
      ((Finset.le_sup (f := fun j : Fin (n + 2 + 1) => (P.base j).natAbs.size)
        (Finset.mem_univ j)).trans hBaseCap).trans hK
    tape := fun j => ((guard_read_size_le_foldr P.tape j).trans hTapeCap).trans hK
  }, h0.trans hK⟩

theorem coreReady_mono {N k C₁ C₂ : ℕ} {F : Family N k} {f : T}
    (h : MixedFamilyReadyCm.CoreReady F f C₁) (hle : C₁ ≤ C₂) :
    MixedFamilyReadyCm.CoreReady F f C₂ := by
  intro i
  obtain ⟨s⟩ := h i
  exact ⟨⟨s.u, s.level.mono hle, s.proposal.mono hle, s.represented, s.bad.mono hle,
    s.count.mono hle, fun j => (s.request j).mono hle, s.Q.trans hle, s.r.trans hle,
    s.len.trans hle, fun j => (s.base j).trans hle, fun j => (s.tape j).trans hle⟩⟩

/-- Concrete mixed-family tree `body : T` installed by `CofinalWinningMixedCm` from `setupOut`
and the Stage-1 Main, Wide, and GroupedAux archive row lists. -/
@[expose] def concreteBodyOfOpened
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (MMainSeed MWideSeed MGrpSeed : ℕ)
    (outsMain : List (Outcome (u * v) (Accepted (nMain (u * v))))) (rowsMain : List T)
    (outsWide : List (Outcome (u * v) (Accepted (nWide (B column) (u * v))))) (rowsWide : List T)
    (outsGrp : List (Outcome (u * v) (Accepted (nGrp (u * v))))) (rowsGrp : List T) : T :=
  let a := ResidentAcceptedFamilyCm.output (u * v) (nMain (u * v))
    (projectedPayload outsMain rowsMain)
    (WideActualFreshSetupGeometryCm.closure (u * v) (nMain (u * v)) MMainSeed)
  let b := ResidentAcceptedFamilyCm.output (u * v) (nWide (B column) (u * v))
    (projectedPayload outsWide rowsWide)
    (WideActualFreshSetupGeometryCm.closure (u * v) (nWide (B column) (u * v)) MWideSeed)
  let c := ResidentAcceptedFamilyCm.output (u * v) (nGrp (u * v))
    (projectedPayload outsGrp rowsGrp)
    (WideActualFreshSetupGeometryCm.closure (u * v) (nGrp (u * v)) MGrpSeed)
  MixedFamilyRouteCm.output a b c (concreteMergedBook setupOut)

/-- Build `columns` and `BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns` directly
from `SetupOpened` + `SetupProposalsMatched` + Stage-1 archive `OutcomeR` witnesses! -/
theorem concreteFamily_ready
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (MMainSeed MWideSeed MGrpSeed : ℕ)
    {outsMain : List (Outcome (u * v) (Accepted (nMain (u * v))))} {rowsMain : List T}
    {outsWide : List (Outcome (u * v) (Accepted (nWide (B column) (u * v))))} {rowsWide : List T}
    {outsGrp : List (Outcome (u * v) (Accepted (nGrp (u * v))))} {rowsGrp : List T}
    (hTypedMain : List.Forall₂ (OutcomeR (u * v) (Strong (nMain (u * v)))) outsMain rowsMain)
    (hAccMain : AcceptedFieldArchiveCm.accepted outsMain = [setupOut.main.leafMain])
    (hTypedWide : List.Forall₂ (OutcomeR (u * v) (Strong (nWide (B column) (u * v)))) outsWide rowsWide)
    (hAccWide : AcceptedFieldArchiveCm.accepted outsWide = [setupOut.wide.leafWide])
    (hTypedGrp : List.Forall₂ (OutcomeR (u * v) (Strong (nGrp (u * v)))) outsGrp rowsGrp)
    (hAccGrp : AcceptedFieldArchiveCm.accepted outsGrp =
      setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp) :
    ∃ columns : ℕ,
      BitYFlag.Ready (concreteFamilyOfOpened setupOut)
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
        columns := by
  let N := u * v
  let m := setupOut.groupedPool.aTailGrp.length
  -- 1. Main `CoreReady`
  have hRLMain : RL (Strong (nMain N)) [setupOut.main.leafMain]
      (projectedPayload outsMain rowsMain) := by
    rw [← hAccMain]
    exact (project_call_exact hTypedMain le_rfl).2.1
  have hRPMain : RP (Strong (nMain N)) (RL (Strong (nMain N)))
      (setupOut.main.leafMain, ([] : List (Accepted (nMain N))))
      (projectedPayload outsMain rowsMain) := hRLMain
  let VMain := BitYBaseCalls.initCost N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r
  let KMain := proposalBoundCap (setupOut.main.PMain none)
    (BitYBaseCalls.fee N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r + 60)
  have hCoreMain0 := ResidentAcceptedFamilyCm.core
    (U := 1) (V := VMain) (K := KMain) (B := N.size)
    setupOut.main.PMain setupOut.main.bookMain (records := (setupOut.main.leafMain, []))
    (rows := projectedPayload outsMain rowsMain)
    (init := WideActualFreshSetupGeometryCm.closure N (nMain N) MMainSeed)
    rfl hRPMain
    (fun i => by
      cases i with
      | none => exact (setupOut.main.hPMainForm none).symm
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none => exact hMatch.main
      | some idx => exact Fin.elim0 idx)
    (fun i j => by
      cases i with
      | none =>
        change (setupOut.main.leafMain.field j).natAbs.size ≤ N.size
        rw [← setupOut.main.hPMainForm none]
        exact Nat.size_le_size (setupOut.main.hPMainCoeff none j)
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none =>
        obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
          (WideLiteralFreshSeedCm.build N (nMain N) MMainSeed).1
          setupOut.main.leafMain.Q setupOut.main.leafMain.r
        have hBaseEq : (setupOut.main.PMain none).base =
            BitYSetup.Field.baseForm N (nMain N) setupOut.main.leafMain.Q setupOut.main.leafMain.r := by
          rw [setupOut.main.hPMainBase none, setupOut.main.hleafMainQ, setupOut.main.hleafMainR]
        have hFeeLe := (proposalBounds_of_cap (setupOut.main.PMain none) _ KMain le_rfl).2
        refine ⟨first, final, hC1, hC2, fun j => ?_⟩
        rw [hBaseEq]
        exact (hC3 j).mono hFeeLe
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none => exact (proposalBounds_of_cap (setupOut.main.PMain none) _ KMain le_rfl).1
      | some idx => exact Fin.elim0 idx)
  -- 2. Wide `CoreReady`
  have hRLWide : RL (Strong (nWide (B column) N)) [setupOut.wide.leafWide]
      (projectedPayload outsWide rowsWide) := by
    rw [← hAccWide]
    exact (project_call_exact hTypedWide le_rfl).2.1
  have hRPWide : RP (Strong (nWide (B column) N)) (RL (Strong (nWide (B column) N)))
      (setupOut.wide.leafWide, ([] : List (Accepted (nWide (B column) N))))
      (projectedPayload outsWide rowsWide) := hRLWide
  let VWide := BitYBaseCalls.initCost N (nWide (B column) N)
    setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
  let KWide := proposalBoundCap (setupOut.wide.PWide none)
    (BitYBaseCalls.fee N (nWide (B column) N) setupOut.wide.leafWide.Q setupOut.wide.leafWide.r + 60)
  have hCoreWide0 := ResidentAcceptedFamilyCm.core
    (U := 1) (V := VWide) (K := KWide) (B := N.size)
    setupOut.wide.PWide setupOut.wide.bookWide (records := (setupOut.wide.leafWide, []))
    (rows := projectedPayload outsWide rowsWide)
    (init := WideActualFreshSetupGeometryCm.closure N (nWide (B column) N) MWideSeed)
    rfl hRPWide
    (fun i => by
      cases i with
      | none => exact (setupOut.wide.hPWideForm none).symm
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none => exact hMatch.wide
      | some idx => exact Fin.elim0 idx)
    (fun i j => by
      cases i with
      | none =>
        change (setupOut.wide.leafWide.field j).natAbs.size ≤ N.size
        rw [← setupOut.wide.hPWideForm none]
        exact Nat.size_le_size (setupOut.wide.hPWideCoeff none j)
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none =>
        obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
          (WideLiteralFreshSeedCm.build N (nWide (B column) N) MWideSeed).1
          setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
        have hBaseEq : (setupOut.wide.PWide none).base =
            BitYSetup.Field.baseForm N (nWide (B column) N)
              setupOut.wide.leafWide.Q setupOut.wide.leafWide.r := by
          rw [setupOut.wide.hPWideBase none, setupOut.wide.hleafWideQ, setupOut.wide.hleafWideR]
        have hFeeLe := (proposalBounds_of_cap (setupOut.wide.PWide none) _ KWide le_rfl).2
        refine ⟨first, final, hC1, hC2, fun j => ?_⟩
        rw [hBaseEq]
        exact (hC3 j).mono hFeeLe
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none => exact (proposalBounds_of_cap (setupOut.wide.PWide none) _ KWide le_rfl).1
      | some idx => exact Fin.elim0 idx)
  -- 3. GroupedAux `CoreReady`
  have hRLGrp : RL (Strong (nGrp N))
      (setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp)
      (projectedPayload outsGrp rowsGrp) := by
    rw [← hAccGrp]
    exact (project_call_exact hTypedGrp le_rfl).2.1
  have hRPGrp : RP (Strong (nGrp N)) (RL (Strong (nGrp N)))
      (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp)
      (projectedPayload outsGrp rowsGrp) := hRLGrp
  let recGrp := fun i : FieldSlot m =>
    SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i
  let VGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    BitYBaseCalls.initCost N (nGrp N) (recGrp i).Q (recGrp i).r
  let KGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    proposalBoundCap (setupOut.groupedProbe.PGrp i)
      (BitYBaseCalls.fee N (nGrp N) (recGrp i).Q (recGrp i).r + 60)
  have hCoreGrp0 := ResidentAcceptedFamilyCm.core
    (U := 1) (V := VGrp) (K := KGrp) (B := N.size)
    setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp
    (records := (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp))
    (rows := projectedPayload outsGrp rowsGrp)
    (init := WideActualFreshSetupGeometryCm.closure N (nGrp N) MGrpSeed)
    rfl hRPGrp
    (fun i => setupOut.groupedProbe.hPGrpForm i)
    (fun i => (hMatch.grp i).1)
    (fun i j => by
      have hForm : (recGrp i).field = (setupOut.groupedProbe.PGrp i).form :=
        setupOut.groupedProbe.hPGrpForm i
      change ((recGrp i).field j).natAbs.size ≤ N.size
      rw [hForm]
      exact Nat.size_le_size (setupOut.groupedProbe.hPGrpCoeff i j))
    (fun i => by
      obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
        (WideLiteralFreshSeedCm.build N (nGrp N) MGrpSeed).1
        (recGrp i).Q (recGrp i).r
      have hVLe : BitYBaseCalls.initCost N (nGrp N) (recGrp i).Q (recGrp i).r ≤ VGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          BitYBaseCalls.initCost N (nGrp N) (recGrp s).Q (recGrp s).r) (Finset.mem_univ i)
      have hKLe : proposalBoundCap (setupOut.groupedProbe.PGrp i)
          (BitYBaseCalls.fee N (nGrp N) (recGrp i).Q (recGrp i).r + 60) ≤ KGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          proposalBoundCap (setupOut.groupedProbe.PGrp s)
            (BitYBaseCalls.fee N (nGrp N) (recGrp s).Q (recGrp s).r + 60)) (Finset.mem_univ i)
      have hFeeLe := (proposalBounds_of_cap (setupOut.groupedProbe.PGrp i) _ KGrp hKLe).2
      refine ⟨first, final, hC1, hC2.mono hVLe, fun j => ?_⟩
      rw [(hMatch.grp i).2]
      exact (hC3 j).mono hFeeLe)
    (fun i => by
      have hKLe : proposalBoundCap (setupOut.groupedProbe.PGrp i)
          (BitYBaseCalls.fee N (nGrp N) (recGrp i).Q (recGrp i).r + 60) ≤ KGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          proposalBoundCap (setupOut.groupedProbe.PGrp s)
            (BitYBaseCalls.fee N (nGrp N) (recGrp s).Q (recGrp s).r + 60)) (Finset.mem_univ i)
      exact (proposalBounds_of_cap (setupOut.groupedProbe.PGrp i) _ KGrp hKLe).1)
  -- 4. Combine via `MixedResidentFamilyCm.ready`
  let CMain := SharedProbeTablesCm.visit N (nMain N) 0 N.size
    (BitYProbeCount.access (nMain N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee 0 1 VMain + KMain
  let CWide := SharedProbeTablesCm.visit N (nWide (B column) N) 0 N.size
    (BitYProbeCount.access (nWide (B column) N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee 0 1 VWide + KWide
  let CGrp := SharedProbeTablesCm.visit N (nGrp N) m N.size
    (BitYProbeCount.access (nGrp N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee m 1 VGrp + KGrp
  let CAll := max CMain (max CWide CGrp)
  let BAll := max (NativeProbeIdealField.count (setupOut.main.PMain none))
    (max (NativeProbeIdealField.count (setupOut.wide.PWide none))
      ((Finset.univ : Finset (FieldSlot m)).sup fun i =>
        NativeProbeIdealField.count (setupOut.groupedProbe.PGrp i)))
  refine ⟨Wave3GConcreteCRTDepositRootCm.wireColumns m CAll BAll, ?_⟩
  exact MixedResidentFamilyCm.ready
    setupOut.main.PMain setupOut.wide.PWide setupOut.groupedProbe.PGrp
    setupOut.main.bookMain setupOut.wide.bookWide setupOut.groupedProbe.bookGrp
    _ _ _ (concreteMergedBook setupOut)
    (coreReady_mono hCoreMain0 (le_max_left _ _))
    (coreReady_mono hCoreWide0 ((le_max_left _ _).trans (le_max_right _ _)))
    (coreReady_mono hCoreGrp0 ((le_max_right _ _).trans (le_max_right _ _)))
    rfl
    (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    (fun i => (Finset.le_sup
      (f := fun s : FieldSlot m => NativeProbeIdealField.count (setupOut.groupedProbe.PGrp s))
      (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-! ### Unconditional `concreteCaps`, `concreteSolveFit`, `concreteRecipeFit`, & `concreteRecoverFit` -/

/-- All sublists of a finite list (used to bound `keyWidths`, `exponentMass`, and rational fold
`ticks` uniformly over every possible sparse dependency `reply : Pick.Answer`). -/
@[expose] def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => allSublists xs ++ (allSublists xs).map (fun s => x :: s)

private theorem nil_mem_allSublists {α : Type} : ∀ (xs : List α), [] ∈ allSublists xs
  | [] => List.mem_singleton_self _
  | _ :: xs => List.mem_append_left _ (nil_mem_allSublists xs)

private theorem chosen_mem_allSublists {α : Type} :
    ∀ (xs : List α) (rs : List (ℕ × ZMod 2)), Pick.chosen xs rs ∈ allSublists xs
  | [], _ => List.mem_singleton_self _
  | x :: xs, [] => nil_mem_allSublists (x :: xs)
  | x :: xs, r :: rs => by
    unfold Pick.chosen
    simp only [List.zip_cons_cons, List.filterMap_cons]
    by_cases hr : r.2 = 1
    · rw [ite_eq_left hr]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨Pick.chosen xs rs,
        chosen_mem_allSublists xs rs, rfl⟩)
    · rw [ite_eq_right hr]
      exact List.mem_append_left _ (chosen_mem_allSublists xs rs)

private theorem mem_left_of_mem_zip {α β : Type} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.1 ∈ xs
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, _ :: ys, p, h => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_left_of_mem_zip hrest)

private theorem mem_of_mem_chosen {α : Type} {xs : List α} {rs : List (ℕ × ZMod 2)} {a : α}
    (ha : a ∈ Pick.chosen xs rs) : a ∈ xs := by
  unfold Pick.chosen at ha
  obtain ⟨p, hpZip, hIf⟩ := List.mem_filterMap.mp ha
  by_cases h1 : p.2.2 = 1
  · rw [ite_eq_left h1] at hIf
    have hEq : p.1 = a := Option.some.inj hIf
    rw [← hEq]
    exact mem_left_of_mem_zip hpZip
  · rw [ite_eq_right h1] at hIf
    cases hIf

/-- Canonical `PrivateMixedRationalTailCm.Caps` with `budget := N.size` (matching the physical
`ReachedSignedEvaluatorCm.header N.size N k body` installed by `CofinalCRTResidentContextsCm`),
satisfying `PrivateMixedRationalTailCm.Fit` for EVERY `reply` and EVERY `ledger` sharing
`Common reference ledger`! -/
@[expose] def concreteCaps {N k : ℕ} (F : Family N k) (reference : Ledger N) :
    PrivateMixedRationalTailCm.Caps :=
  let srcRows := ReachedSignedRationalArchiveCm.rows reference.signed
  let subs := allSublists srcRows
  { budget := N.size
    width := max
      (subs.foldr (fun sub acc =>
        max (BitPublicBackendClock.keyWidths (ReachedSignedEvaluatorCm.signed sub)) acc) 0)
      (subs.foldr (fun sub acc =>
        max ((BitPublicRationalReserve.exponentMass (ReachedSignedEvaluatorCm.signed sub)).size) acc) 0)
    atomWidth := 1
    rowWork := 20
    rowLength := srcRows.foldr (fun r acc => max (ReachedSignedEvaluatorCm.entries r).length acc) 0
    ticks := subs.foldr (fun sub acc =>
      max ((ReachedSignedEvaluatorCm.outcome N.size F sub).2.size) acc) 0 }

theorem concreteCaps_fit {N k : ℕ} (F : Family N k) (reference ledger : Ledger N)
    (hCommon : Common reference ledger) (reply : Pick.Answer) :
    PrivateMixedRationalTailCm.Fit (concreteCaps F reference) F ledger.signed reply := by
  have hSigned : ledger.signed = reference.signed :=
    (ReachedNarrowCRTPublicCm.inventory hCommon).1.symm
  rw [hSigned]
  let srcRows := ReachedSignedRationalArchiveCm.rows reference.signed
  have hSubMem : PrivateMixedRationalTailCm.picked reference.signed reply ∈ allSublists srcRows :=
    chosen_mem_allSublists srcRows (reply.getD [])
  refine {
    positive := le_rfl
    rows := ?_
    keys := (foldr_max_ge
      (fun sub => BitPublicBackendClock.keyWidths (ReachedSignedEvaluatorCm.signed sub))
      (allSublists srcRows) hSubMem).trans (le_max_left _ _)
    mass := (foldr_max_ge
      (fun sub => (BitPublicRationalReserve.exponentMass (ReachedSignedEvaluatorCm.signed sub)).size)
      (allSublists srcRows) hSubMem).trans (le_max_right _ _)
    ticks := foldr_max_ge
      (fun sub => (ReachedSignedEvaluatorCm.outcome N.size F sub).2.size)
      (allSublists srcRows) hSubMem
  }
  intro r hr
  have hrInSrc : r ∈ srcRows := mem_of_mem_chosen hr
  obtain ⟨s, _, hSource⟩ := List.mem_map.mp hrInSrc
  refine ⟨?_, foldr_max_ge (fun row => (ReachedSignedEvaluatorCm.entries row).length) srcRows hrInSrc, ?_⟩
  · rw [← hSource]
    trivial
  · rw [← hSource]
    exact le_rfl

/-- Canonical `solverLimit` for any `l : Ledger N`. -/
@[expose] def concreteSolverLimit {N : ℕ} (l : Ledger N) : ℕ :=
  max 1 (max l.records.length.size
    (l.records.foldr (fun r acc =>
      max (width (ExpandedLedgerSurveyCm.frame r))
        (max (Survey.wr (ExpandedLedgerSurveyCm.row r))
          (max (ExpandedLedgerSurveyCm.cost r) acc))) 0))

theorem concreteSolveFit {N : ℕ} (l : Ledger N) : SolveFit l (concreteSolverLimit l) := by
  have hFoldMono : ∀ (ls : List ExpandedLedgerSurveyCm.Record),
      ls.foldr (fun r acc =>
        max (max (width (ExpandedLedgerSurveyCm.frame r))
          (max (Survey.wr (ExpandedLedgerSurveyCm.row r)) (ExpandedLedgerSurveyCm.cost r))) acc) 0 ≤
      ls.foldr (fun r acc =>
        max (width (ExpandedLedgerSurveyCm.frame r))
          (max (Survey.wr (ExpandedLedgerSurveyCm.row r))
            (max (ExpandedLedgerSurveyCm.cost r) acc))) 0 := by
    intro ls
    induction ls with
    | nil => exact le_rfl
    | cons hd tl ih =>
      dsimp only [List.foldr]
      exact max_le
        (max_le (le_max_left _ _)
          (max_le ((le_max_left _ _).trans (le_max_right _ _))
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
        (ih.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine {
    positive := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    count := (le_max_left _ _).trans (le_max_right _ _)
    records := ?_
  }
  intro r hr
  have hFoldLe : (l.records.foldr (fun r acc =>
      max (width (ExpandedLedgerSurveyCm.frame r))
        (max (Survey.wr (ExpandedLedgerSurveyCm.row r))
          (max (ExpandedLedgerSurveyCm.cost r) acc))) 0) ≤ concreteSolverLimit l :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCap := ((foldr_max_ge
    (fun r => max (width (ExpandedLedgerSurveyCm.frame r))
      (max (Survey.wr (ExpandedLedgerSurveyCm.row r)) (ExpandedLedgerSurveyCm.cost r)))
    l.records hr).trans (hFoldMono l.records)).trans hFoldLe
  exact ⟨(le_max_left _ _).trans hCap,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hCap,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hCap⟩

/-- Canonical `recoveryLimit` for any recipe slot list `slots`. -/
@[expose] def concreteRecoveryLimit {N k : ℕ} {F : Family N k} (f : T)
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) : ℕ :=
  max (width (ResidentRecipeQueueCm.context N f))
    (slots.foldr (fun s acc =>
      max (ResidentRecipeQueueCm.weight s)
        (max (width (ResidentRecipeQueueCm.message s))
          (max (ResidentRecipeQueueCm.wire s).length acc))) 0)

theorem concreteRecipeFit {N k : ℕ} {F : Family N k} (f : T)
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) :
    PrivateMixedRecoveryTailCm.RecipeFit slots (concreteRecoveryLimit f slots) := by
  have hFoldMono : ∀ (ls : List (ResidentRecipeQueueCm.Source N k F f)),
      ls.foldr (fun s acc =>
        max ( max (ResidentRecipeQueueCm.weight s)
          (max (width (ResidentRecipeQueueCm.message s)) (ResidentRecipeQueueCm.wire s).length) ) acc) 0 ≤
      ls.foldr (fun s acc =>
        max (ResidentRecipeQueueCm.weight s)
          (max (width (ResidentRecipeQueueCm.message s))
            (max (ResidentRecipeQueueCm.wire s).length acc))) 0 := by
    intro ls
    induction ls with
    | nil => exact le_rfl
    | cons hd tl ih =>
      dsimp only [List.foldr]
      exact max_le
        (max_le (le_max_left _ _)
          (max_le ((le_max_left _ _).trans (le_max_right _ _))
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
        (ih.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine {
    numeric := fun s hs =>
      (le_max_left _ _).trans (((foldr_max_ge _ slots hs).trans (hFoldMono slots)).trans (le_max_right _ _))
    width := fun s hs =>
      let hS := ((foldr_max_ge _ slots hs).trans (hFoldMono slots)).trans (le_max_right _ _)
      ⟨((le_max_left _ _).trans (le_max_right _ _)).trans hS,
       ((le_max_right _ _).trans (le_max_right _ _)).trans hS⟩
    context := le_max_left _ _
  }

private theorem zip_length_le_left {α β : Type} :
    ∀ (xs : List α) (ys : List β), (xs.zip ys).length ≤ xs.length
  | [], _ => le_rfl
  | _ :: _, [] => Nat.zero_le _
  | _ :: xs, _ :: ys => Nat.succ_le_succ (zip_length_le_left xs ys)

theorem selected_mem {α : Type} {rows : List α} {mask : List Bool} {x : α}
    (hx : x ∈ DescendantExpandedSparseCm.selected rows mask) : x ∈ rows := by
  unfold DescendantExpandedSparseCm.selected at hx
  obtain ⟨p, hpFilt, rfl⟩ := List.mem_map.mp hx
  exact mem_left_of_mem_zip (List.mem_filter.mp hpFilt).1

theorem selected_length_le {α : Type} (rows : List α) (mask : List Bool) :
    (DescendantExpandedSparseCm.selected rows mask).length ≤ rows.length := by
  unfold DescendantExpandedSparseCm.selected
  calc (((rows.zip mask).filter Prod.snd).map Prod.fst).length
      = ((rows.zip mask).filter Prod.snd).length := List.length_map Prod.fst
    _ ≤ (rows.zip mask).length := List.length_filter_le _ _
    _ ≤ rows.length := zip_length_le_left rows mask

/-- Complete `RecoverFit` constructor for `concreteCaps F reference` and `concreteRecoveryLimit`,
requiring only the scalar window capacity on `ledger.original`. -/
theorem concreteRecoverFit {N k : ℕ} {F : Family N k} (f : T)
    (reference ledger : Ledger N)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (big : 1 < N)
    (hCommon : Common reference ledger)
    (hScalarRoom : N.size + 2 ≤ ledger.windows.limit)
    (hScalarCtx : width (num N.size) ≤ ledger.windows.limit)
    (hScalarOrig : ∀ r ∈ ledger.original,
      width (r.output ledger.windows.field ledger.windows.low ledger.windows.high) ≤
        ledger.windows.limit ∧
      (RetainedScalarViewCm.emitted
        ⟨N, Nat.zero_lt_of_lt big, ledger.windows.field, ledger.windows.low,
          ledger.windows.high, r⟩).length ≤ ledger.windows.limit) :
    RecoverFit ledger (concreteCaps F reference) slots big (concreteRecoveryLimit f slots) :=
  { rational := fun reply _ => concreteCaps_fit F reference ledger hCommon reply
    scalarRoom := hScalarRoom
    scalarContext := hScalarCtx
    scalar := fun r hr => by
      have hrSel : r ∈ DescendantExpandedSparseCm.selected ledger.original ledger.mask := by
        unfold Ledger.origins at hr
        rwa [ledger.selected] at hr
      exact hScalarOrig r (selected_mem hrSel)
    recipes := concreteRecipeFit f slots }

/-! ## Section 3. Stage-4 Sparse Reader Alignment, `hRecLenCap`, & CRT Ledger Invariants -/

/-- Discharge `hRecLenCap : l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) N`
directly from the Stage-2 trim bound `l.original.length ≤ 2 * minRows` and
`2 * minRows ≤ 64 * LatePrivateCutoffs.units (B privateRates) N`. -/
theorem ledger_records_len_le_of_trim {N : ℕ} (privateRates : Parameters)
    (l : Ledger N) (minRows : ℕ)
    (hTrim : l.original.length ≤ 2 * minRows)
    (hMinLe : 2 * minRows ≤ 64 * LatePrivateCutoffs.units (B privateRates) N) :
    l.records.length ≤ 64 * LatePrivateCutoffs.units (B privateRates) N := by
  have hRecEq : l.records.length =
      (DescendantExpandedSparseCm.selected l.original l.mask).length := by
    unfold Ledger.records
    rw [List.length_map, ← List.length_map (f := ReachedMixedLedgerCm.Ready.source), l.selected]
  exact ((hRecEq.trans_le (selected_length_le l.original l.mask)).trans hTrim).trans hMinLe

private theorem covers_eq_of_length_eq {w : Stream} {p : ℕ} :
    ∀ {xs ys : List Bool},
      Draw.Covers w p xs → Draw.Covers w p ys → xs.length = ys.length → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen
  | x :: xs, y :: ys, ⟨hx, hxs⟩, ⟨hy, hys⟩, hlen => by
    rw [← hx, ← hy, covers_eq_of_length_eq hxs hys (Nat.succ.inj hlen)]

/-- `streamOfBits midS` covers `midS.take len` at cursor `0` for every `len : ℕ` (yielding
`hCovSparse` directly at `commonFair := streamOfBits midS`, `commonCursor := 0`). -/
theorem covers_take_streamOfBits (midS : List Bool) (len : ℕ) :
    Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 (midS.take len) := by
  have hAll : Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
      (midS.take len ++ midS.drop len) := by
    rw [List.take_append_drop]
    exact Wave3GSparseFiniteLossCm.covers_streamOfBits midS
  exact (Draw.covers_append.mp hAll).1

/-- Exact identity between `DescendantExpandedSparseCm.sparseCoins` on `streamOfBits midS` at
cursor `0` and `midS.take (sparsePacketLen rs retained)` whenever `sparsePacketLen ≤ midS.length`. -/
theorem sparseCoins_eq_take_streamOfBits
    (rs : List ExpandedLedgerSurveyCm.Record) (retained : ℕ) (midS : List Bool)
    (hLen : Wave3GSparseFiniteLossCm.sparsePacketLen rs retained ≤ midS.length) :
    DescendantExpandedSparseCm.sparseCoins rs retained
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 =
    midS.take (Wave3GSparseFiniteLossCm.sparsePacketLen rs retained) := by
  let stream := Wave3GSparseFiniteLossCm.streamOfBits midS
  let pkt := DescendantExpandedSparseCm.sparsePacket rs retained stream 0
  have hCovPkt : Draw.Covers stream 0 (LiteralSparsePacket.write pkt) :=
    (BitTape.Packet.covers_write stream 0 pkt).mpr rfl
  have hCovTake : Draw.Covers stream 0
      (midS.take (Wave3GSparseFiniteLossCm.sparsePacketLen rs retained)) :=
    covers_take_streamOfBits midS _
  have hWriteLen : (LiteralSparsePacket.write pkt).length =
      Wave3GSparseFiniteLossCm.sparsePacketLen rs retained := by
    rw [LiteralSparsePacket.write_length]
    simp [Wave3GSparseFiniteLossCm.sparsePacketLen, Fintype.card_fin]
  have hTakeLen : (midS.take (Wave3GSparseFiniteLossCm.sparsePacketLen rs retained)).length =
      Wave3GSparseFiniteLossCm.sparsePacketLen rs retained :=
    List.length_take_of_le hLen
  exact covers_eq_of_length_eq hCovPkt hCovTake (hWriteLen.trans hTakeLen.symm)

/-- When `Common reference ledger`, `q ≤ reference.count`, and
`sparsePacketLen reference.records reference.count ≤ midS.length`, every fibre member's
`drawBits ledger q (streamOfBits midS) 0` equals `midS.take (sparsePacketLen ...)` and splits
`midS = drawBits ledger q (streamOfBits midS) 0 ++ midS.drop (sparsePacketLen ...)`! -/
theorem drawBits_eq_take_streamOfBits {N : ℕ}
    (reference ledger : Ledger N) (q : ℕ) (midS : List Bool)
    (hCommon : Common reference ledger)
    (hQuota : q ≤ reference.count)
    (hLen : Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count ≤
      midS.length) :
    drawBits ledger q (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 =
      midS.take (Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count) ∧
    midS = drawBits ledger q (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 ++
      midS.drop (Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count) := by
  have hInv := ReachedNarrowCRTPublicCm.inventory hCommon
  have hRowsEq : ExpandedLedgerSurveyCm.rows ledger.records =
      ExpandedLedgerSurveyCm.rows reference.records := hInv.2.1.symm
  have hCntEq : ledger.count = reference.count := hInv.2.2.2.symm
  have hQuotaL : q ≤ ledger.count := hCntEq ▸ hQuota
  have hCoinsEq : DescendantExpandedSparseCm.sparseCoins ledger.records ledger.count
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 =
    DescendantExpandedSparseCm.sparseCoins reference.records reference.count
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 := by
    unfold DescendantExpandedSparseCm.sparseCoins DescendantExpandedSparseCm.sparsePacket
    rw [hRowsEq, hCntEq]
  have hDraw : drawBits ledger q (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 =
      midS.take (Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count) := by
    unfold drawBits
    rw [ite_eq_left hQuotaL, hCoinsEq]
    exact sparseCoins_eq_take_streamOfBits reference.records reference.count midS hLen
  refine ⟨hDraw, ?_⟩
  rw [hDraw, List.take_append_drop]

/-- Concrete `presents` helper for `ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags`. -/
theorem sharedAddress_presents
    {u v rawLen cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {startClass : Classes u v} {ends : Fin rawLen → Classes u v}
    {anchor : Fibre startClass ends} {reference : Ledger (u * v)}
    (src : ReachedNarrowCRTCappedAlignmentCm.Source anchor 0 cap reference)
    (flags : List Bool) (hFlags : src.flags = flags) :
    ∀ r ∈ reference.origins,
      ∃ i ∈ (Finset.univ : Finset (Fin rawLen)),
        i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags r.index :=
  ReachedNarrowCRTCappedAlignmentCm.present src flags hFlags

/-- Concrete `sourcePaid` and `bulkPaid` wrapper on `concreteFamilyOfOpened setupOut` using
`CofinalCRTMultiRulesCm.source_word` and `CofinalCRTMultiRulesCm.bulk_word` (discharging `unitQ`
automatically via `concreteFamily_slot_guards`). -/
theorem narrow_multi_source_and_bulk_paid
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (mRule : ReachedNarrowMultiRuleFramesCm.Multi)
    (jSrc : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    (hSrcField : mRule.source.field = slotID jSrc)
    (hSrcMode : mRule.source.bulk = false)
    (hPrime : mRule.source.parent.Prime)
    (hRoughParent : ¬ mRule.source.parent ∣ u * v)
    (hDivides : mRule.source.parent ∣
      ReachedNarrowCRTArchiveRulesCm.magnitude
        ((concreteFamilyOfOpened setupOut).proposal jSrc).Q
        ((concreteFamilyOfOpened setupOut).proposal jSrc).r mRule.source)
    (cutoffSrc : ℕ)
    (hCheckedSrc : FifthPrintedGateWiring.accepts cutoffSrc
      (ReachedNarrowCRTArchiveRulesCm.magnitude
        ((concreteFamilyOfOpened setupOut).proposal jSrc).Q
        ((concreteFamilyOfOpened setupOut).proposal jSrc).r mRule.source / mRule.source.parent)
      mRule.source.rational.factors)
    (hRoughSrc : ∀ p : ℕ, p.Prime → p ≤ cutoffSrc → ¬ p ∣ u * v)
    (hBulk : ∀ a ∈ mRule.bulk,
      ∃ (jBlk : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)) (cutoffBlk : ℕ),
        a.field = slotID jBlk ∧
        a.bulk = true ∧
        FifthPrintedGateWiring.accepts cutoffBlk
          (ReachedNarrowCRTArchiveRulesCm.magnitude
            ((concreteFamilyOfOpened setupOut).proposal jBlk).Q
            ((concreteFamilyOfOpened setupOut).proposal jBlk).r a)
          a.rational.factors ∧
        (∀ p : ℕ, p.Prime → p ≤ cutoffBlk → ¬ p ∣ u * v)) :
    let F := concreteFamilyOfOpened setupOut
    (∀ i, SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
      (InitialMainSignedRowCm.terms mRule.source.field i 1
        (Wave3GCRTArchiveCorrection.atom mRule.source)) =
      F.keyValue (.prime mRule.source.parent)) ∧
    (∀ a ∈ mRule.bulk, ∀ i,
      SignedPeelingSubstitutionCm.value (ReachedNarrowCRTLiveSquareCm.read F)
        (InitialMainSignedRowCm.terms a.field i 1
          (Wave3GCRTArchiveCorrection.atom a)) = 1) := by
  intro F
  refine ⟨fun i => ?_, fun a ha i => ?_⟩
  · have hUnitSrc := (concreteFamily_slot_guards setupOut hMatch jSrc).2.1
    exact CofinalCRTMultiRulesCm.source_word F jSrc i mRule.source hSrcField hSrcMode
      hUnitSrc hPrime hRoughParent hDivides cutoffSrc hCheckedSrc hRoughSrc
  · obtain ⟨jBlk, cutoffBlk, hBlkField, hBlkMode, hCheckedBlk, hRoughBlk⟩ := hBulk a ha
    have hUnitBlk := (concreteFamily_slot_guards setupOut hMatch jBlk).2.1
    exact CofinalCRTMultiRulesCm.bulk_word F jBlk i a hBlkField hBlkMode
      hUnitBlk cutoffBlk hCheckedBlk hRoughBlk

/-! ## Section 4. General `Rate bMax` Room Readiness, `ExactMemberStage4Inputs`, & Stage-4 Closure -/

/-- Upgraded asymptotic `publicBudget` fit allowing Stage-4 `firstWork`, `wideSource.length`,
`mixWork`, `copyCap`, and `driverWork` to have ANY `Rate b` with
`b < CofinalScheduledWinsCm.coefficient k` (in particular `b = max (2 * B column + margin / 2)
(2 * B privateRates)`, covering Wiedemann sparse linear algebra's `Rate (2 * B privateRates)`
as well as `Rate (B privateRates)` and `Rate 0`). -/
theorem golden_stage4_work_fits_publicBudget_at_rate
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
    (hFirstB : Rate b firstWork)
    (hWideLenB : Rate b (fun N x =>
      ((sourceStore N x) CofinalPostNarrowRulesCm.wideSource).length))
    (hMixB : Rate b mixWork)
    (hCopyCapB : Rate b copyCap)
    (hDriverB : Rate b driverWork)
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
  have hMixedB : Rate b (fun N x =>
      Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
        (sourceStore N x) (firstWork N x) (mixWork N x)) :=
    Wave3GConcreteCRTDepositRootCm.wideFirstMixedWorkBound_rate_of
      sourceStore hFirstB hWideLenB hMixB
  have hResumeB : Rate b (fun N x =>
      Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
        WideReachedMainErasureCm.certPort (baseStore N x) + 1 + driverWork N x) :=
    Wave3GConcreteCRTDepositRootCm.resume_work_rate
      baseStore hCopyCapB hDriverB hCopies
  have hbSign : 0 ≤ b := hStage123Rate.sign
  have hConst : Rate (X := X) b (fun _ _ => (tape T.nil).length + 64) :=
    (Rate.c (X := X) ((tape T.nil).length + 64)).widen hbSign
  have hTotalRate : Rate b (fun N x =>
      stage4TotalStagesWork (lo N x) (hi N x) (M N x) (rows N x)
        (wFirst N x) (wGrouped N x) (wPrelude N x) (wMain N x) (wRec N x) (wPrep N x)
        (wWide N x) (wScan1 N x) (wMir N x) (wInst N x) (wNar N x) (wScan2 N x)
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
          (sourceStore N x) (firstWork N x) (mixWork N x))
        (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
          WideReachedMainErasureCm.certPort (baseStore N x) + 1 + driverWork N x)) :=
    (((hStage123Rate.add hMixedB).add hResumeB).add hConst).mono
      (Eventually.of_forall fun _ _ => by unfold stage4TotalStagesWork; dsimp only; omega)
  exact Wave3GConcretePrivMaxRateCm.eventual_landingBill_fits_publicBudget
    column privateRates margin k _ hTotalRate hbStrict base zp small hprivClock

/-- Room-level Stage-4 readiness at full rate `bMax = max (2 * B column + margin / 2)
(2 * B privateRates)` under the hypotheses of `Wave3GFloorDataCm.IdealFloorData`. -/
theorem concrete_stage4_room_ready_eventual_at_bMax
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
    (hFirstRate : Rate (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ)))
      firstWork)
    (hWideLenRate : Rate (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ)))
      (fun N w => ((sourceStore N w) CofinalPostNarrowRulesCm.wideSource).length))
    (hMixRate : Rate (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ)))
      mixWork)
    (hCopyCapRate : Rate (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ)))
      copyCap)
    (hDriverRate : Rate (max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ)))
      driverWork)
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
                let isAdmitted := CofinalPrivateOversampleAdmissionCm.admitted rh cg
                  (B privateRates) (ζ privateRates)
                  s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
                prob (fun x => isAdmitted x ∧
                    concreteSparseBad rh grh column privateRates
                      s.toAdmitted.before s.toAdmitted.fresh excl
                      dfltCS rawTailS rawLedgerOf x) ≤
                  Wave3GConstantBatch.phasePrice .sparse * prob isAdmitted)) := by
  obtain ⟨hlow, _, _, _, _⟩ :=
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
    golden_stage4_work_fits_publicBudget_at_rate column privateRates margin k
      lo hi M rows wFirst wGrouped wPrelude wMain wRec wPrep
      wWide wScan1 wMir wInst wNar wScan2 sourceStore firstWork mixWork
      baseStore copyCap driverWork hStage123Rate hbStrict hFirstRate hWideLenRate hMixRate
      hCopyCapRate hDriverRate hCopies hBase1920 hZetaPos hZetaSmall hPrivClock,
    sparsePacketLen_fits_sparseTailBudget_eventual rh grh room column privateRates z margin k
      zp colEq auxEq privateSlack marginBase hclock,
    concreteSparseBad_room_eventual rh grh room column privateRates z margin k
      zp colEq auxEq privateSlack marginBase hclock]
    with N hRoughEv hBillEv hPktEv hSparseEv
  refine ⟨hRoughEv, hBillEv, ?_⟩
  intro valid oddN roughN u v hu hv hN odd pos s
  exact ⟨hPktEv u v hN odd pos s, hSparseEv valid oddN roughN u v hN odd pos s⟩

/-- Deterministic per-fibre Stage 1–4 execution bundle:
1. Evaluates `viewEq` ONLY at the deterministic `(projectedPayload ma.outs ma.rows,
   projectedPayload wi.outs wi.rows, projectedPayload na.outs na.rows)` (avoiding universal
   quantification over non-unique `AcceptedRows` trees!).
2. Stores the realized `(firstWork, mixWork, outDriver, driverWork)` executions with a SINGLE
   `hBillFits` inequality (avoiding universal quantification over monotonic `Exec` upper bounds!). -/
theorem project_call_acceptedRows {N : ℕ} {m : Store Tape Cell} {k : CofinalLiveFieldFamilyCm.Kind}
    (ft : FieldTrace N m k) :
    ft.AcceptedRows (projectedPayload ft.outs ft.rows) := by
  exact (project_call_exact ft.typed ft.fit).2.2

structure ExactMemberStage4Inputs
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
    (overlay privateLink (firstStart (source privateRates k pos))
      (privateOut column privateRates margin k pos (classEquiv.symm startClass) h))
    outFirst cFirst wFirst
  hGrouped : groupedRest.Exec
    (overlay front (groupedStart (source privateRates k pos)) outFirst)
    outGrouped cGrouped wGrouped
  hPrelude : preludeRest.Exec
    (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
    outPrelude cPrelude wPrelude
  -- Stage 2 + Stage 3 executed chain up to `mScan2`
  s23 : Stage23Executed (N := u * v) (source privateRates k pos) outPrelude
  -- Post-`scan2` `multiRulesAndRecipes` + `wide_first_mixed_exec_exact` inputs on `s23.mScan2`
  base : ℕ
  firstM : List ReachedNarrowMultiRuleFramesCm.Multi
  laterM : List ReachedNarrowMultiRuleFramesCm.Multi
  outs : List (Outcome (u * v) (Accepted (nGrp (u * v))))
  firstWork : ℕ
  hPreExec : Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec s23.mScan2
    (afterNarrowRecipes s23.mScan2 base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length)
    firstWork
  wideFree : afterNarrowRecipes s23.mScan2 base firstM laterM
    (AcceptedFieldArchiveCm.accepted outs).length CofinalPostNarrowRulesCm.wideAt = []
  limit : ℕ
  snap : Snapshot (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes s23.mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length))
  sized : SurveyFit snap limit
  ma : FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes s23.mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .main
  wi : FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes s23.mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .wide
  na : FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes s23.mScan2 base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .narrow
  -- `wireOfMixedStore` + `preResumeBase` inputs on the resulting deterministic mixed store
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
  solveFits : SolveFit ledger (concreteSolverLimit ledger)
  recoverFits : RecoverFit ledger caps slots large (concreteRecoveryLimit body slots)
  blankFirst : oldBand (.inl PrivateSeededPairedBandsCm.firstKeyPort) = []
  blankLater : oldBand (.inl PrivateSeededPairedBandsCm.laterKeyPort) = []
  blankFail : oldBand bandFailure = []
  scanScratch : Store Walk.Port Cell
  /-- Physical layout equality evaluated ONLY at the deterministic `projectedPayload` trees! -/
  viewEqExact :
    let src := afterNarrowRecipes s23.mScan2 base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    let aExact := projectedPayload ma.outs ma.rows
    let bExact := projectedPayload wi.outs wi.rows
    let cExact := projectedPayload na.outs na.rows
    let cpExact : na.AcceptedRows cExact := project_call_acceptedRows na
    let uIn := snapshotInput snap ma wi na aExact bExact cExact cpExact
    let flds := CofinalWinningMixedCm.store
      (CofinalNativeMixedReachedCm.mirrored src)
      (readyFields ma wi na aExact bExact cExact) (fun _ => [])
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
  /-- Realized Stage-4 mixed and driver work bounds (produced by `wide_first_mixed_exec_exact`
  and `wire_member_and_resume_exec`) together with their single `publicBudget` fit inequality! -/
  mixWork : ℕ
  hMixedExec :
    let src := afterNarrowRecipes s23.mScan2 base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    let aExact := projectedPayload ma.outs ma.rows
    let bExact := projectedPayload wi.outs wi.rows
    let cExact := projectedPayload na.outs na.rows
    let cpExact : na.AcceptedRows cExact := project_call_acceptedRows na
    let uIn := snapshotInput snap ma wi na aExact bExact cExact cpExact
    let flds := CofinalWinningMixedCm.store
      (CofinalNativeMixedReachedCm.mirrored src)
      (readyFields ma wi na aExact bExact cExact) (fun _ => [])
    CofinalWideFirstMixedCm.mixed.Exec s23.mScan2 (fun p => (installed flds uIn) (.inl p))
      (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixWork)
  outDriver : Store ReachedBandPrivateDriverCm.Tape Cell
  driverWork : ℕ
  hDriverExec : ReachedNarrowDriverCm.fixedBlock.Exec
    ((Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body large ledger caps slots
      scratch nStore oldBand maskStore requestsStore wideStore firstCerts laterCerts
      eraseCost columns (concreteSolverLimit ledger) (concreteRecoveryLimit body slots)
      clearMiss readFirstCerts readLaterCerts sameBand keptBand erased ready solveFits
      recoverFits).input ((canonPair startClass).a : A u v) q)
    outDriver (drawBits ledger q fair cursor) driverWork
  hDriverCov : Draw.Covers fair cursor (drawBits ledger q fair cursor)
  hDriverCompact : ∀ i, outDriver (compactAt i) =
    Compact.output (u * v)
      (chosen ledger caps (u * v).size q positive ((canonPair startClass).a : A u v)
        slots fair cursor).answer i
  hDriverSafe : ∀ fac,
    (chosen ledger caps (u * v).size q positive ((canonPair startClass).a : A u v)
      slots fair cursor).answer = some fac →
    BitXHeap.Safe (u * v) fac
  hBillFits :
    let src := afterNarrowRecipes s23.mScan2 base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    let bStore := Wave3GConcreteCRTDepositRootCm.preResumeBase ledger caps slots scratch nStore
      wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) q
    Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v))
      (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v))
      (stage4TotalStagesWork s23.lo s23.hi s23.M s23.rows
        wFirst wGrouped wPrelude s23.wMain s23.wRec s23.wPrep
        s23.wWide s23.wScan1 s23.wMir s23.wInst
        (CofinalOddNarrowReachedClockCm.work s23.narrow) s23.wScan2
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixWork)
        (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
          WideReachedMainErasureCm.certPort bStore + 1 + driverWork)) ≤
      publicBudget k (u * v)

/-- Execute `ExactMemberStage4Inputs` end-to-end through `native_resume_returned_exact`,
`WideNarrowTrace`, `stage23_non_early_runs_of_stages`, and `member_of_landing_runs` to produce
`DirectMemberWitness` at `budget := (u * v).size` (plus the raw `WideNarrowTrace` for anchor
factor exclusion)! -/
theorem stage4_post_scan2_member_exec_exact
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
    (inp : ExactMemberStage4Inputs column privateRates margin k mGrp pos large
      rh cg startClass ends coinsIn t address reference F body caps q positive
      slots commonFair commonCursor) :
    let outcome := chosen inp.ledger caps (u * v).size q positive
      ((canonPair startClass).a : A u v) slots inp.fair inp.cursor
    ∃ (mEnd : Store Tape Cell)
      (wnTr : Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace inp.s23.mPrep mEnd),
      Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr =
        inp.s23.cWide ++ (inp.s23.narrow.front ++ inp.s23.narrow.tail) ++
          drawBits inp.ledger q inp.fair inp.cursor ∧
      (∀ i, mEnd (.inl i) = Compact.output (u * v) outcome.answer i) ∧
      (∀ fac, outcome.answer = some fac → BitXHeap.Safe (u * v) fac) ∧
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm startClass) inp.h))
        (inp.wFirst + inp.wGrouped + inp.wPrelude + inp.s23.wMain +
          ((inp.s23.wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee inp.s23.lo inp.s23.hi inp.s23.M inp.s23.rows + 1 + 3)) + 1 +
              (((inp.s23.wPrep + 1 + Wave3GConcreteG2PostMainCm.wideNarrowWork wnTr) + 2) + 1 +
                ((tape T.nil).length + 2)))) + 2)) ≤
        publicBudget k (u * v) ∧
      Nonempty (Wave3GConcreteAnchorDirectPackageCm.DirectMemberWitness
        column privateRates margin k (mGrp + 2) pos rh cg startClass ends coinsIn t
        address reference F body caps (u * v).size q positive slots commonFair commonCursor) := by
  intro outcome
  let src := afterNarrowRecipes inp.s23.mScan2 inp.base inp.firstM inp.laterM
    (AcceptedFieldArchiveCm.accepted inp.outs).length
  let aExact := projectedPayload inp.ma.outs inp.ma.rows
  let bExact := projectedPayload inp.wi.outs inp.wi.rows
  let cExact := projectedPayload inp.na.outs inp.na.rows
  let cpExact : inp.na.AcceptedRows cExact := (project_call_exact inp.na.typed inp.na.fit).2.2
  let uIn := snapshotInput inp.snap inp.ma inp.wi inp.na aExact bExact cExact cpExact
  let flds := CofinalWinningMixedCm.store
    (CofinalNativeMixedReachedCm.mirrored src)
    (readyFields inp.ma inp.wi inp.na aExact bExact cExact) (fun _ => [])
  let mMix : Store Tape Cell := fun p => (installed flds uIn) (.inl p)
  let bStore := Wave3GConcreteCRTDepositRootCm.preResumeBase inp.ledger caps slots inp.scratch
    inp.nStore inp.wideStore inp.oldBand inp.maskStore inp.requestsStore
    ((canonPair startClass).a : A u v) q
  have hTail := Wave3GConcreteCRTDepositRootCm.tailView_installed_eq_wire_input
    (F := F) (f := body) (big := large) (l := inp.ledger) (p := caps) (slots := slots)
    inp.scratch inp.nStore inp.oldBand inp.maskStore inp.requestsStore inp.wideStore
    inp.firstCerts inp.laterCerts inp.eraseCost inp.columns
    (concreteSolverLimit inp.ledger) (concreteRecoveryLimit body slots)
    inp.clearMiss inp.readFirstCerts inp.readLaterCerts inp.sameBand inp.keptBand inp.erased
    inp.ready inp.solveFits inp.recoverFits inp.blankFirst inp.blankLater inp.blankFail
    ((canonPair startClass).a : A u v) q
  have ranTail : ReachedNarrowDriverCm.fixedBlock.Exec
      (CofinalNativeResumeCm.tailView
        (NarrowErasureInputsCm.installed bStore WideReachedMainErasureCm.certPort))
      inp.outDriver (drawBits inp.ledger q inp.fair inp.cursor) inp.driverWork := by
    rw [hTail.2.2.2.2.2]
    exact inp.hDriverExec
  obtain ⟨hResumeExec, hDonePub⟩ :=
    Wave3GConcreteMixedWorkBoundsCm.native_resume_returned_exact
      inp.viewEqExact hTail.1 hTail.2.1 hTail.2.2.1 hTail.2.2.2.1 hTail.2.2.2.2.1
      ranTail inp.hDriverCompact
  let mEnd := CofinalNativeResumeCm.installed mMix
    (CofinalNativeResumeCm.tailOut
      (NarrowErasureInputsCm.installed bStore WideReachedMainErasureCm.certPort)
      inp.scanScratch inp.outDriver)
  let wnTr := Wave3GConcreteWideNarrowChainCm.traceOf
    inp.s23.hWide inp.s23.hScan1 inp.s23.scan1NotFound inp.s23.hMir inp.s23.hInst
    inp.s23.narrow inp.s23.narrowInput inp.s23.narrowDone inp.s23.hScan2 inp.s23.scan2NotFound
    inp.hMixedExec hResumeExec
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
    inp.h coinsIn inp.after inp.hcomp
  have hPrivLe : Wave3GConcreteRunsFromLandingCm.privMaxLen
      (privateOut column privateRates margin k pos (classEquiv.symm startClass) inp.h) ≤
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v) :=
    Wave3GConcretePrivMaxRateCm.privMaxLen_le
      column privateRates margin k pos (classEquiv.symm startClass) inp.h hStreamLe
  have hBillFits : Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
      (Wave3GConcreteRunsFromLandingCm.privMaxLen
        (privateOut column privateRates margin k pos (classEquiv.symm startClass) inp.h))
      (inp.wFirst + inp.wGrouped + inp.wPrelude + inp.s23.wMain +
        ((inp.s23.wRec + 1 +
          ((1 + 1 + (MainReachedFactorReturnCm.scanFee inp.s23.lo inp.s23.hi inp.s23.M inp.s23.rows + 1 + 3)) + 1 +
            (((inp.s23.wPrep + 1 + Wave3GConcreteG2PostMainCm.wideNarrowWork wnTr) + 2) + 1 +
              ((tape T.nil).length + 2)))) + 2)) ≤
      publicBudget k (u * v) := by
    refine le_trans ?_ inp.hBillFits
    have hWNWork : Wave3GConcreteG2PostMainCm.wideNarrowWork wnTr =
        (inp.s23.wWide + 1 + inp.s23.wScan1) + 1 +
          ((((inp.s23.wMir + 1 + inp.s23.wInst) + 1 +
              CofinalOddNarrowReachedClockCm.work inp.s23.narrow) + 1 +
            (inp.s23.wScan2 + 1 +
              ((Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src inp.firstWork inp.mixWork + 1 +
                (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
                  WideReachedMainErasureCm.certPort bStore + 1 + inp.driverWork)) + 2))) + 2) := rfl
    rw [hWNWork]
    unfold Wave3GConcreteRunsFromLandingCm.landingBill stage4TotalStagesWork
    dsimp only [src, bStore]
    omega
  obtain ⟨state, sw, hsw, hst, hran⟩ :=
    Wave3GConcreteStages23ExecCm.stage23_non_early_runs_of_stages
      (source privateRates k pos)
      (privateOut column privateRates margin k pos (classEquiv.symm startClass) inp.h)
      (Wave3GConcretePrivateSourceCm.source_x_eq privateRates k pos)
      inp.hDriverSafe inp.hFirst inp.hGrouped inp.hPrelude inp.s23.hMain
      inp.s23.hCont inp.s23.hRec inp.s23.lo inp.s23.hi inp.s23.M inp.s23.rows
      inp.s23.fits inp.s23.read inp.s23.noMainFactor inp.s23.hPrep wnTr hDonePub
  have hCoinsEq : Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr =
      inp.s23.cWide ++ (inp.s23.narrow.front ++ inp.s23.narrow.tail) ++
        drawBits inp.ledger q inp.fair inp.cursor := rfl
  have hCutMember : inp.after =
      (inp.cFirst ++ inp.cGrouped ++ inp.cPrelude ++ inp.s23.cMain ++
        ([] ++ Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr)) ++ inp.tail := by
    rw [hCoinsEq]
    exact inp.hCut
  have hPublicCoins : Draw.Covers inp.fair inp.cursor
      (DescendantExpandedSparseCm.sparseCoins reference.records reference.count
        commonFair commonCursor) :=
    ReachedNarrowCRTMemberMountCm.same_packet reference inp.fair commonFair inp.cursor
      commonCursor inp.suffix
  have hMem := Wave3GConcreteRunsFromLandingCm.member_of_landing_runs
    column privateRates margin k pos rh cg startClass t coinsIn inp.h
    inp.after _ inp.tail state sw address reference inp.ledger F body caps
    (u * v).size q positive slots commonFair inp.fair commonCursor inp.cursor
    inp.hcomp hCutMember (hsw.trans hBillFits) inp.aligned inp.same hPublicCoins
    hran hst
  exact ⟨mEnd, wnTr, hCoinsEq, hDonePub, inp.hDriverSafe, hBillFits, ⟨⟨inp.h, inp.after, hMem⟩⟩⟩

/-- Anchor factor exclusion (`outcome.answer = none`) on `ExactMemberStage4Inputs`. -/
theorem golden_stage4_anchor_no_factor_exact
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k mGrp : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v) (large : 1 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (address : ℕ → ℕ)
    (reference : Ledger (u * v))
    (F : Family (u * v) (mGrp + 2))
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) (mGrp + 2) F body))
    (commonFair : Stream) (commonCursor : ℕ)
    (inpAnchor : ExactMemberStage4Inputs column privateRates margin k mGrp pos large
      rh (Link1AcceptedClosure.production_character_grh grh)
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)
      (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)
      address reference F body caps q positive slots commonFair commonCursor) :
    (chosen inpAnchor.ledger caps (u * v).size q positive
      ((canonPair x.1).a : A u v) slots inpAnchor.fair inpAnchor.cursor).answer = none := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨mEnd, wnTr, hCoinsEq, hPub, hSafe, hBillFits, _⟩ :=
    stage4_post_scan2_member_exec_exact column privateRates margin k mGrp pos large
      rh cg x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)
      (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)
      address reference F body caps q positive slots commonFair commonCursor inpAnchor
  cases hAns : (chosen inpAnchor.ledger caps (u * v).size q positive
      ((canonPair x.1).a : A u v) slots inpAnchor.fair inpAnchor.cursor).answer with
  | none => rfl
  | some fac =>
    have hCut : inpAnchor.after =
        (inpAnchor.cFirst ++ inpAnchor.cGrouped ++ inpAnchor.cPrelude ++ inpAnchor.s23.cMain ++
          ([] ++ Wave3GConcreteG2PostMainCm.wideNarrowCoins wnTr)) ++ inpAnchor.tail := by
      rw [hCoinsEq]
      exact inpAnchor.hCut
    exact False.elim (Wave3GConcreteCRTDepositRootCm.driver_factor_contradicts_nativeFault
      odd pos s x hfault inpAnchor.h inpAnchor.after inpAnchor.tail inpAnchor.hcomp
      hAns (hSafe fac hAns) inpAnchor.hFirst inpAnchor.hGrouped inpAnchor.hPrelude
      inpAnchor.s23.hMain inpAnchor.s23.hCont inpAnchor.s23.hRec
      inpAnchor.s23.lo inpAnchor.s23.hi inpAnchor.s23.M inpAnchor.s23.rows
      inpAnchor.s23.fits inpAnchor.s23.read inpAnchor.s23.noMainFactor
      inpAnchor.s23.hPrep wnTr hPub hCut hBillFits)

private theorem narrow_item_of_archived
    {pastItems frontItems : List NarrowOddCertificateSurveyCm.Item}
    {archive : List CorrectedPrivateSurveyCm.Public}
    (hArchiveRows : archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems)
    {slot : ℕ} {req0 : Wave3GCRTParityRow.Request} {bound : ℕ}
    {fit : ∀ e ∈ Wave3GCRTParityRow.entries req0,
      (Wave3GCRTParityLabels.code e.1).size ≤ bound}
    (hAt : archive[slot]? = some (.archive req0 bound fit)) :
    ∃ it ∈ pastItems ++ frontItems, req0 = CorrectedArchiveFrameCm.request it.job := by
  have hMap : archive = (pastItems ++ frontItems).map NarrowOddCertificateSurveyCm.Item.row := by
    rw [hArchiveRows]
    unfold NarrowOddCertificateSurveyCm.rows
    exact (List.map_append).symm
  rw [hMap, List.getElem?_map] at hAt
  cases hGet : (pastItems ++ frontItems)[slot]? with
  | none =>
    rw [hGet] at hAt
    cases hAt
  | some it =>
    rw [hGet] at hAt
    have hMem : it ∈ pastItems ++ frontItems := List.mem_of_getElem? hGet
    have hRowEq : NarrowOddCertificateSurveyCm.Item.row it = .archive req0 bound fit :=
      Option.some.inj hAt
    unfold NarrowOddCertificateSurveyCm.Item.row at hRowEq
    cases hRowEq
    exact ⟨it, hMem, rfl⟩

private theorem trace_atoms_fullAtom_in_ledger
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (l : Ledger (u * v))
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hArchiveRows : l.resident.probes.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    {allAtoms : List ExpandedSignedSplitCm.SignedAtom}
    (hDirect : ∀ a ∈ allAtoms, a.1.field < 2 → a.1.field = slotID j →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form a.1.atom ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.1.atom.point)
    (hNarrow : ∀ it ∈ pastItems ++ frontItems, it.job.archive.field = slotID j →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
        (CofinalNarrowIdealCoverCm.fullAtom it.job) ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) it.job.archive.point)
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {terms : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)}
    {spent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace l.resident.probes as terms spent)
    (hSub : ∀ e ∈ as, e ∈ allAtoms) :
    ∀ e ∈ as, e.1.field = slotID j →
      ∃ full : MainInternalRequestLoop.Atom,
        full.point = e.1.atom.point ∧
        MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form full ∧
        ∀ q : Fin ((concreteFamilyOfOpened setupOut).probeCount j),
          FieldIncidences.norm ((concreteFamilyOfOpened setupOut).proposal j).form full.point <
            ((concreteFamilyOfOpened setupOut).probes j q).p := by
  have hNormBelow := (concreteFamily_slot_guards setupOut hMatch j).2.2.2.2.2.2.2
  induction tr with
  | done =>
    intro e he
    cases he
  | @main a rest out cost before field _ tail ih =>
    intro e he hField
    rcases List.mem_cons.mp he with rfl | hmem
    · obtain ⟨hVN, hBox⟩ := hDirect e (hSub e List.mem_cons_self) (by omega) hField
      exact ⟨e.1.atom, rfl, hVN, hNormBelow e.1.atom.point hBox⟩
    · exact ih (fun z hz => hSub z (List.mem_cons_of_mem _ hz)) e hmem hField
  | @wide a rest out cost after later field _ tail ih =>
    intro e he hField
    rcases List.mem_cons.mp he with rfl | hmem
    · obtain ⟨hVN, hBox⟩ := hDirect e (hSub e List.mem_cons_self) (by omega) hField
      exact ⟨e.1.atom, rfl, hVN, hNormBelow e.1.atom.point hBox⟩
    · exact ih (fun z hz => hSub z (List.mem_cons_of_mem _ hz)) e hmem hField
  | @narrow a rest out cost mounted tail ih =>
    intro e he hField
    rcases List.mem_cons.mp he with rfl | hmem
    · obtain ⟨it, hItMem, hreq⟩ := narrow_item_of_archived hArchiveRows mounted.archived
      have hReqField : it.job.archive.field = slotID j := by
        have hf := mounted.field
        rw [hreq, CorrectedArchiveFrameCm.archive_exact] at hf
        exact hf.symm.trans hField
      obtain ⟨hVN, hBox⟩ := hNarrow it hItMem hReqField
      have hPt : (CofinalNarrowIdealCoverCm.fullAtom it.job).point = e.1.atom.point := by
        have ha := mounted.atom
        rw [hreq, CorrectedArchiveFrameCm.archive_exact] at ha
        rw [ha]
        rfl
      exact ⟨CofinalNarrowIdealCoverCm.fullAtom it.job, hPt, hVN,
        hNormBelow it.job.archive.point hBox⟩
    · exact ih (fun z hz => hSub z (List.mem_cons_of_mem _ hz)) e hmem hField

private theorem trace_ideal_weight_in_ledger
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (l : Ledger (u * v))
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hArchiveRows : l.resident.probes.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    {allAtoms : List ExpandedSignedSplitCm.SignedAtom}
    (hDirect : ∀ a ∈ allAtoms, a.1.field < 2 → a.1.field = slotID j →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form a.1.atom)
    (hNarrow : ∀ it ∈ pastItems ++ frontItems, it.job.archive.field = slotID j →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
        (CofinalNarrowIdealCoverCm.fullAtom it.job))
    (p : ℕ) [Fact p.Prime] (s : ZMod p)
    (hLeadP : (((concreteFamilyOfOpened setupOut).proposal j).A : ZMod p) ≠ 0)
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {terms : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)}
    {spent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace l.resident.probes as terms spent)
    (hSub : ∀ e ∈ as, e ∈ allAtoms) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code
      (CofinalTypedTerminalAtomCm.ideal (slotID j) p s) terms =
    (((as.filter (fun e => e.1.field == slotID j)).map
      (fun e => ((pointIdealMult ((concreteFamilyOfOpened setupOut).proposal j)
        p s e.1.atom.point : ℕ) : ZMod 2) * (e.2 : ZMod 2))).sum) := by
  let P := (concreteFamilyOfOpened setupOut).proposal j
  induction tr with
  | done => rfl
  | @main a rest out cost before field _ tail ih =>
    rw [Wave3GCRTParityLabels.weight_append, CofinalTypedTerminalAtomCm.direct,
      ih (fun z hz => hSub z (List.mem_cons_of_mem _ hz))]
    change (if a.1.field = slotID j then (a.2 : ZMod 2) *
        MainWordIdealParity.atom a.1.atom p s else 0) + _ = _
    by_cases hF : a.1.field = slotID j
    · have hVN := hDirect a (hSub a List.mem_cons_self) (by omega) hF
      have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons,
        atom_idealMult_mod2 P p s hLeadP a.1.atom hVN, mul_comm (a.2 : ZMod 2)]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, zero_add, List.filter_cons, ite_eq_right hBeq]
  | @wide a rest out cost after later field _ tail ih =>
    rw [Wave3GCRTParityLabels.weight_append, CofinalTypedTerminalAtomCm.direct,
      ih (fun z hz => hSub z (List.mem_cons_of_mem _ hz))]
    change (if a.1.field = slotID j then (a.2 : ZMod 2) *
        MainWordIdealParity.atom a.1.atom p s else 0) + _ = _
    by_cases hF : a.1.field = slotID j
    · have hVN := hDirect a (hSub a List.mem_cons_self) (by omega) hF
      have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons,
        atom_idealMult_mod2 P p s hLeadP a.1.atom hVN, mul_comm (a.2 : ZMod 2)]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, zero_add, List.filter_cons, ite_eq_right hBeq]
  | @narrow a rest out cost mounted tail ih =>
    obtain ⟨it, hItMem, hreq⟩ := narrow_item_of_archived hArchiveRows mounted.archived
    rw [Wave3GCRTParityLabels.weight_append, CofinalNativeSparseWeightsCm.narrow_flag_weight,
      hreq, CofinalNarrowIdealCoverCm.archive_weight,
      ih (fun z hz => hSub z (List.mem_cons_of_mem _ hz))]
    have hFieldEq : it.job.archive.field = a.1.field := by
      have hf := mounted.field
      rw [hreq, CorrectedArchiveFrameCm.archive_exact] at hf
      exact hf.symm
    have hPt : (CofinalNarrowIdealCoverCm.fullAtom it.job).point = a.1.atom.point := by
      have ha := mounted.atom
      rw [hreq, CorrectedArchiveFrameCm.archive_exact] at ha
      rw [ha]
      rfl
    rw [hFieldEq]
    by_cases hF : a.1.field = slotID j
    · have hVN := hNarrow it hItMem (hFieldEq.trans hF)
      have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons,
        atom_idealMult_mod2 P p s hLeadP (CofinalNarrowIdealCoverCm.fullAtom it.job) hVN,
        hPt, mul_comm (a.2 : ZMod 2)]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, mul_zero, zero_add, List.filter_cons, ite_eq_right hBeq]

private theorem trace_character_weight_in_ledger
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (l : Ledger (u * v))
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hArchiveRows : l.resident.probes.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems)
    (hMixedBook : l.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    (hNarrowSlot : ∀ it ∈ pastItems ++ frontItems, it.job.archive.field = slotID j →
      CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook it.job) =
        CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut))
    (q : Fin ((concreteFamilyOfOpened setupOut).probeCount j))
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {terms : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)}
    {spent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace l.resident.probes as terms spent) :
    SparseParityRuns.weight Wave3GCRTParityLabels.code
      (.character (slotID j) q.val) terms =
    (((as.filter (fun e => e.1.field == slotID j)).map
      (fun e => ((pointProbeBit (concreteFamilyOfOpened setupOut)
        j q e.1.atom.point : ℕ) : ZMod 2) * (e.2 : ZMod 2))).sum) := by
  let F := concreteFamilyOfOpened setupOut
  induction tr with
  | done => rfl
  | @main a rest out cost before field mounted tail ih =>
    rw [Wave3GCRTParityLabels.weight_append,
      direct_character_weight F j q mounted
        (fun hF => mounted_direct_probes_eq setupOut l hMixedBook j a mounted hF), ih]
    by_cases hF : a.1.field = slotID j
    · have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, zero_add, List.filter_cons, ite_eq_right hBeq]
  | @wide a rest out cost after later field mounted tail ih =>
    rw [Wave3GCRTParityLabels.weight_append,
      direct_character_weight F j q mounted
        (fun hF => mounted_direct_probes_eq setupOut l hMixedBook j a mounted hF), ih]
    by_cases hF : a.1.field = slotID j
    · have hBeq : (a.1.field == slotID j) = true := beq_iff_eq.mpr hF
      rw [ite_eq_left hF, List.filter_cons, ite_eq_left hBeq, List.map_cons, List.sum_cons]
    · have hBeq : ¬ (a.1.field == slotID j) = true := fun h => hF (beq_iff_eq.mp h)
      rw [ite_eq_right hF, zero_add, List.filter_cons, ite_eq_right hBeq]
  | @narrow a rest out cost mounted tail ih =>
    obtain ⟨it, hItMem, hreq⟩ := narrow_item_of_archived hArchiveRows mounted.archived
    rw [Wave3GCRTParityLabels.weight_append, CofinalNativeSparseWeightsCm.narrow_flag_weight,
      hreq, narrow_character_weight F j q it.job
        (fun hRF => narrow_request_probes_eq_of_slot_eq setupOut j it.job hRF
          (hNarrowSlot it hItMem hRF)), ih]
    have hFieldEq : it.job.archive.field = a.1.field := by
      have hf := mounted.field
      rw [hreq, CorrectedArchiveFrameCm.archive_exact] at hf
      exact hf.symm
    have hPt : it.job.archive.point = a.1.atom.point := by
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

private theorem recoverPrepared_isSome_in_ledger
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (big : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    (l : Ledger (u * v))
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hArchiveRows : l.resident.probes.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems)
    (hMixedBook : l.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left)
    (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
    (q : ℕ) (positive : 0 < q) (quota : q ≤ l.count)
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true)
    (hUnits : ∀ o ∈ ExpandedSignedFieldPacketCm.occurrences
      (SelectedExpandedFieldCm.selected l.signed (slotID j)
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)),
      IsUnit (ReachedNarrowCRTFieldProductsCm.residue (concreteFamilyOfOpened setupOut) o.1))
    (hDirectNormBox : ∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen l.retained ans,
      ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        a.1.field < 2 → a.1.field = slotID j →
          MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form a.1.atom ∧
          NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.1.atom.point)
    (hNarrowNormBox : ∀ it ∈ pastItems ++ frontItems,
      it.job.archive.field = slotID j →
      MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
        (CofinalNarrowIdealCoverCm.fullAtom it.job) ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) it.job.archive.point ∧
      CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook it.job) =
        CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut)) :
    (LiteralPublicSquare.recoverPrepared
      (LiteralPhysicalFieldData.low ((concreteFamilyOfOpened setupOut).proposal j))
      ((ResidentFieldRecipeCm.recipe (concreteFamilyOfOpened setupOut) j).packet l.signed
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor)).product).isSome = true := by
  let F := concreteFamilyOfOpened setupOut
  obtain ⟨_, hQ, hA_lead, hDeriv, _, hUsable, hProbeA, _⟩ :=
    concreteFamily_slot_guards setupOut hMatch j
  have : Nontrivial (ZMod (u * v)) := ZMod.nontrivial_iff.mpr (ne_of_gt big)
  obtain ⟨dep, _, _, kernel, exactReply⟩ :=
    ReachedNarrowCRTDependencyCm.live l q positive quota fair cursor accepted
  rw [exactReply] at hUnits ⊢
  let reply : Pick.Answer := some (SparseSequentialProducts.coordinates dep)
  let P := F.proposal j
  let low := LiteralPhysicalFieldData.low P
  let pkt := (ResidentFieldRecipeCm.recipe F j).packet l.signed reply
  let xs := SelectedExpandedFieldCm.selected l.signed (slotID j) reply
  have hChosenSigned : SelectedRationalRootsCm.chosen l.signed reply =
      (SelectedRationalRootsCm.chosen l.retained reply).map PrivateMixedLedgersCm.result :=
    chosenMap PrivateMixedLedgersCm.result l.retained reply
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
    obtain ⟨r, hrChosen, rfl⟩ := List.mem_map.mp hRow
    obtain ⟨hInAtomPart, hBeq⟩ := List.mem_filter.mp hInField
    exact trace_atoms_fullAtom_in_ledger setupOut hMatch l pastItems frontItems hArchiveRows j
      (fun a ha hLt hF => hDirectNormBox r hrChosen a ha hLt hF)
      (fun it hit hRF => ⟨(hNarrowNormBox it hit hRF).1, (hNarrowNormBox it hit hRF).2.1⟩)
      r.reached (fun _ he => he) (xs.get i) hInAtomPart (beq_iff_eq.mp hBeq)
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
      IsUnit (FifthRationalLedger.evalAtom (u * v) P.Q P.r (fullAtomOf i)) := by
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
    have hEvalEq : FifthRationalLedger.evalAtom (u * v) P.Q P.r (fullAtomOf i) =
        ((xs.get i).1.atom.point.1 : ZMod (u * v)) -
          ((xs.get i).1.atom.point.2 : ZMod (u * v)) * P.m := by
      rw [← NativeRetainedField.eval_atom P I fullAtomOf (concreteKeepFn setupOut j) (F.probes j) i]
      simp only [NativeRetainedField.raw, GuardedPublicDependency.RawField.atom,
        GuardedPublicDependency.RawField.m, hFullPt i, Int.cast_natCast]
    rwa [hEvalEq]
  let baseProb := NativeRetainedField.problem P I fullAtomOf (concreteKeepFn setupOut j) (F.probes j)
  have hPrep : SelectedFieldColumns.Prepared baseProb :=
    NativeRetainedField.prepared P I fullAtomOf (concreteKeepFn setupOut j) (F.probes j)
      hQ hA_lead hDeriv (fun i _ => hFullVN i) hAtomUnits hProbeA (fun q' i _ => hFullSep i q')
  let eFn : Unit → Fin xs.length → ℤ := fun _ i => (xs.get i).2
  have hExpAt (i : Fin xs.length) :
      SelectedColumnParity.exponent ({()} : Finset Unit) eFn i = (xs.get i).2 := by
    simp [SelectedColumnParity.exponent, eFn]
  have hIdealsZero : ∀ z ∈ SelectedFieldColumns.labels baseProb,
      ∑ u0 ∈ ({()} : Finset Unit),
        SelectedColumnParity.row baseProb.I (SelectedFieldColumns.idealWeight baseProb z) (eFn u0) = 0 := by
    intro z hz
    obtain ⟨hInBiUnion, hGood, _⟩ := Finset.mem_filter.mp hz
    obtain ⟨_, _, hInImg⟩ := Finset.mem_biUnion.mp hInBiUnion
    obtain ⟨p₀, hp₀Mem, hLabelEq⟩ := Finset.mem_image.mp hInImg
    have hPrimeZ : z.1.Prime := by
      have hpPrime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀Mem
      have hpEq : p₀ = z.1 := congrArg Sigma.fst hLabelEq
      exact hpEq ▸ hpPrime
    have : Fact z.1.Prime := ⟨hPrimeZ⟩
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
      intro r hrChosen
      exact (trace_ideal_weight_in_ledger setupOut l pastItems frontItems hArchiveRows j
        (fun a ha hLt hF => (hDirectNormBox r hrChosen a ha hLt hF).1)
        (fun it hit hRF => (hNarrowNormBox it hit hRF).1)
        z.1 z.2 hLeadZ r.reached (fun _ he => he)).symm
    rw [hRowCongr]
    exact expanded_algebraic_kernel_zero l dep kernel
      (CofinalTypedTerminalAtomCm.ideal (slotID j) z.1 z.2) trivial
  have hProbesZero : ∀ q' : Fin (F.probeCount j),
      ∑ u0 ∈ ({()} : Finset Unit),
        SelectedColumnParity.row baseProb.I (SelectedFieldColumns.probeWeight baseProb q') (eFn u0) = 0 := by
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
      exact (trace_character_weight_in_ledger setupOut l pastItems frontItems hArchiveRows
        hMixedBook j (fun it hit hRF => (hNarrowNormBox it hit hRF).2.2) q' r.reached).symm
    rw [hRowCongr]
    exact expanded_algebraic_kernel_zero l dep kernel (.character (slotID j) q'.val) trivial
  let packedProb := SelectedFieldColumns.pack baseProb
    (SelectedColumnParity.exponent ({()} : Finset Unit) eFn)
  have hValidProb : PublicComplete.Valid packedProb :=
    SelectedFieldColumns.valid baseProb hPrep hUsable ({()} : Finset Unit) eFn
      hIdealsZero hProbesZero
  obtain ⟨⟨_, hAnsSome, _⟩, _⟩ := PublicComplete.oneField packedProb hValidProb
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

/-- Complete `ReachedNarrowCRTSelectedDepositCm.Root` assembly at `budget := (u * v).size`
using in-ledger peeled-atom `hDirectNormBox` (guarded by `a.1.field < 2`) and item-indexed
`hNarrowNormBox` on `it ∈ pastItems ++ frontItems`. -/
theorem depositRoot_at_bitSize_in_ledger
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (big : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
    {f : T} (l : Ledger (u * v))
    (p : PrivateMixedRationalTailCm.Caps)
    (slots : List (ResidentRecipeQueueCm.Source (u * v)
      (setupOut.groupedPool.aTailGrp.length + 2) (concreteFamilyOfOpened setupOut) f))
    (q : ℕ) (positive : 0 < q) (quota : q ≤ l.count)
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome = true)
    (hMainField : l.windows.field = 0)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hArchiveRows : l.resident.probes.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems)
    (hMixedBook : l.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left)
    (unique : (slots.map ResidentRecipeQueueCm.Source.id).Nodup)
    (cover : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ e ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field ∈ slots.map (fun s => slotID s.id))
    (prime : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr.Prime)
    (cutoff : ℕ)
    (bounded : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr ≤ cutoff)
    (rough : ∀ pr : ℕ, pr.Prime → pr ≤ cutoff → ¬ pr ∣ u * v)
    (original : ∀ r ∈ SelectedRationalRootsCm.chosen l.retained
        (DescendantExpandedSparseCm.sparseAnswer l.records
          (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor),
      MainReceipt (concreteFamilyOfOpened setupOut) none r.source)
    (replacementUnits : ∀ rule ∈ ReachedNarrowCRTLiveSquareCm.rules l,
      ∀ a e, (Sum.inr a, e) ∈ rule.2 →
        IsUnit (ReachedNarrowCRTFieldProductsCm.residue (concreteFamilyOfOpened setupOut) a))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (narrowWire : l.resident.narrow =
      ReachedNarrowMultiRuleFramesCm.rules l.resident.probes.base ms)
    (widePaid : ∀ t ∈ WideCompletionGateCm.eligible l.report l.resident.wide,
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
    (hDirectNormBox : ∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen l.retained ans,
      ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
          a.1.field < 2 → a.1.field = slotID j →
          MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form a.1.atom ∧
          NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.1.atom.point)
    (hNarrowNormBox : ∀ it ∈ pastItems ++ frontItems,
      ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
        it.job.archive.field = slotID j →
        MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
          (CofinalNarrowIdealCoverCm.fullAtom it.job) ∧
        NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) it.job.archive.point ∧
        CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook it.job) =
          CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut)) :
    let F := concreteFamilyOfOpened setupOut
    let reply := DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor
    ∃ a pub : ZMod (u * v),
      Nonempty (Root F l p slots (u * v).size reply a pub) ∧
      publicResult l p F (u * v).size (ResidentRecipeRecoveryMountCm.ready slots) reply = .row pub ∧
      pub ^ 2 = ((SelectedRationalRootsCm.chosen l.retained reply).map
        (fun r => (r.source.row.original.endpoint.a : ZMod (u * v)))).prod := by
  intro F reply
  have goodRows := narrow_items_goodRows pastItems frontItems hArchiveRows
  have unitQ : ∀ j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2),
      IsUnit ((F.proposal j).Q : ZMod (u * v)) :=
    fun j => (concreteFamily_slot_guards setupOut hMatch j).2.1
  have leading : ∀ s ∈ slots, IsUnit ((F.proposal s.id).A : ZMod (u * v)) :=
    fun s _ => (concreteFamily_slot_guards setupOut hMatch s.id).2.2.1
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
  have hEach : ∀ pkt ∈ ps, ∃ z : ZMod (u * v), pkt.answer (u * v).size = .row z := by
    intro pkt hpkt
    have hOrder : ps = slots.reverse.map
        (fun s => (ResidentFieldRecipeCm.recipe F s.id).packet l.signed reply) := by
      simp only [ps, PrivateMixedRecoveryQueueCm.packets, ResidentRecipeRecoveryMountCm.ready,
        ← List.map_reverse, List.map_map, Function.comp_def]
      rfl
    rw [hOrder] at hpkt
    obtain ⟨s, hsRev, rfl⟩ := List.mem_map.mp hpkt
    have hs := List.mem_reverse.mp hsRev
    have hDeriv := (concreteFamily_slot_guards setupOut hMatch s.id).2.2.2.1
    have hRec := recoverPrepared_isSome_in_ledger big setupOut hMatch l pastItems frontItems
      hArchiveRows hMixedBook s.id q positive quota fair cursor accepted
      (fun o ho => hAllUnits (slotID s.id) o ho)
      (fun r hr a0 ha0 hLt hF => hDirectNormBox r hr a0 ha0 s.id hLt hF)
      (fun it hit hRF => hNarrowNormBox it hit s.id hRF)
    exact recipe_packet_always_row F s.id l.signed reply (u * v).size
      (unitQ s.id) (leading s hs) hDeriv
      (fun o ho => hAllUnits (slotID s.id) o ho) hRec
  obtain ⟨pub, hFold⟩ := multifield_fold_always_row (u * v).size ps a hEach
  let root := Wave3GConcreteCRTDepositRootCm.depositRoot_of_mixed_store
    F l p slots (u * v).size q positive quota fair cursor accepted hMainField goodRows
    unitQ unique cover leading prime cutoff bounded rough original replacementUnits
    ms narrowWire widePaid sourcePaid bulkPaid hRat hFold
  exact ⟨a, pub, ⟨root⟩, root.output,
    ReachedNarrowCRTSelectedDepositCm.square q positive quota fair cursor accepted root⟩

/-- End-to-end concrete Stage-4 closure theorem upgraded with:
1. In-ledger peeled-atom `hDirectNormBox` (`a.1.field < 2`) and item-indexed `hNarrowNormBox` on
   `pastItems ++ frontItems` (compatible with `NarrowOddHistoryCallbackCm.shiftedBook`!), and
2. `ExactMemberStage4Inputs` across all `t : Fibre x.1 (endpointClasses x.1 x.2.1)`. -/
theorem concrete_stage4_fibrePackage_exact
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
      ∃ p, failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hunit : IsUnit ((canonical x.1).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 → IsUnit ((canonical T).norm : A u v))
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (hMatch : SetupProposalsMatched setupOut)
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
    (accepted : (DescendantExpandedSparseCm.sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor).isSome = true)
    (hMainField : reference.windows.field = 0)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hArchiveRows : reference.resident.probes.archive =
      NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems)
    (hMixedBook : reference.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left)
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
    (hDirectNormBox : ∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained ans,
      ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
          a.1.field < 2 → a.1.field = slotID j →
          MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form a.1.atom ∧
          NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.1.atom.point)
    (hNarrowNormBox : ∀ it ∈ pastItems ++ frontItems,
      ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
        it.job.archive.field = slotID j →
        MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
          (CofinalNarrowIdealCoverCm.fullAtom it.job) ∧
        NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) it.job.archive.point ∧
        CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook it.job) =
          CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut))
    (large : 1 < u * v := by
      have hu : 2 < u := Fact.out
      have hv : 2 < v := Fact.out
      have hu3 : 3 ≤ u := hu
      have hv3 : 3 ≤ v := hv
      have h9 : 9 ≤ u * v := Nat.mul_le_mul hu3 hv3
      omega)
    (memberOf : ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
      ExactMemberStage4Inputs column privateRates margin k setupOut.groupedPool.aTailGrp.length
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
  intro cg
  let F := concreteFamilyOfOpened setupOut
  let slots := concreteRecipeSlots F body columns ready
  let inpAnchor := memberOf (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)
  have _hNoAnchorFactor : (chosen inpAnchor.ledger caps (u * v).size q positive
      ((canonPair x.1).a : A u v) slots inpAnchor.fair inpAnchor.cursor).answer = none :=
    golden_stage4_anchor_no_factor_exact odd pos large s x hfault
      address reference F body caps q positive slots commonFair commonCursor inpAnchor
  have hUnique : (slots.map ResidentRecipeQueueCm.Source.id).Nodup :=
    concreteRecipeSlots_unique F body columns ready
  have hCover : ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits commonFair commonCursor),
      ∀ e ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field ∈ slots.map (fun sl => slotID sl.id) :=
    fun r hr e he => concreteRecipeSlots_cover_of_lt F body columns ready (hFieldLt r hr e he)
  obtain ⟨ratRoot, pub, ⟨depositRoot⟩, _, _⟩ :=
    depositRoot_at_bitSize_in_ledger large setupOut hMatch reference caps slots
      q positive quota commonFair commonCursor accepted hMainField pastItems frontItems
      hArchiveRows hMixedBook hUnique hCover prime cutoff bounded rough originalMain
      replacementUnits ms narrowWire widePaid sourcePaid bulkPaid hDirectNormBox hNarrowNormBox
  have hOriginal : Aligned x.1 (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1) address reference :=
    anchorLedgerEq ▸ inpAnchor.aligned
  have hMemberOf : ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
      Wave3GConcreteAnchorDirectPackageCm.DirectMemberWitness
        column privateRates margin k (setupOut.groupedPool.aTailGrp.length + 2) pos rh cg x.1
        (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
        address reference F body caps (u * v).size q positive slots commonFair commonCursor := by
    intro t
    have hExec := stage4_post_scan2_member_exec_exact
      column privateRates margin k setupOut.groupedPool.aTailGrp.length pos large rh cg
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
      address reference F body caps q positive slots commonFair commonCursor (memberOf t)
    exact Classical.choice hExec.choose_spec.choose_spec.2.2.2.2
  exact ⟨Wave3GConcreteCRTDepositRootCm.fibrePackage_of_general_root_and_direct_members
    column privateRates margin k (setupOut.groupedPool.aTailGrp.length + 2) pos rh cg
    s.toAdmitted.before s.toAdmitted.fresh (u * v).size s.toAdmitted.mask x
    inpAnchor.h inpAnchor.after hadmit inpAnchor.hcomp hunit hnoEarlySlot
    address reference hOriginal presents F body caps q positive quota
    slots commonFair commonCursor accepted ratRoot pub depositRoot hMemberOf⟩

/-! ### Complete Stage-4 Half of `ConcretePostSetupFibreWitness` (`ConcreteStage4WitnessPack`) -/

/-- Complete Stage-4 witness package plugging directly into Stage 3's post-Narrow outputs to
discharge the entire Stage-4 half of `ConcretePostSetupFibreWitness`:
- constructs `body`, `columns`, `ready : BitYFlag.Ready`, and `caps := concreteCaps F reference`
  automatically from `(outsMain, rowsMain, outsWide, rowsWide, outsGrp, rowsGrp)` via
  `concreteFamily_ready` and `concreteCaps`,
- discharges `hRecLenCap` via `ledger_records_len_le_of_trim`,
- sets `commonFair := streamOfBits midS` and `commonCursor := 0`, automatically discharging
  `hCovSparse` via `covers_take_streamOfBits`,
- unpacks `¬ concreteSparseBad` via `not_concreteSparseBad_unpack`, and
- closes `Nonempty (FibrePackage checked ...)` via `concrete_stage4_fibrePackage_exact` with
  slot-wise `CompactProbeSlotGuardCm.slot` Narrow probe-book alignment! -/
structure ConcreteStage4WitnessPack
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    {CS : Type} (dfltCS : CS)
    (rawTailS : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader CS)
    (rawLedgerOf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      ((CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS) →
      Ledger (u * v))
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (hMatch : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupProposalsMatched setupOut) where
  -- Stage-1 archive `OutcomeR` witnesses building `body`, `columns`, and `BitYFlag.Ready`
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
  -- Post-Stage-3 anchor `reference : Ledger (u * v)`, quota, and trim length bound
  reference : Ledger (u * v)
  hQuotaRef : CofinalFormedSparseQuotaCm.Quota reference.records reference.count
  minRows : ℕ
  hTrimLen : reference.original.length ≤ 2 * minRows
  hMinLe : 2 * minRows ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v)
  -- Stage-4 sparse coin-reader alignment (`commonFair := streamOfBits midS`, `commonCursor := 0`)
  aS : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS
  midS : List Bool
  hTailSDepth : ∀ p, (rawTailS p).depth ≤ sparseTailBudget column s.toAdmitted.fresh (u * v)
  hReadS : (pfxOfTail rh grh (B column) rawTailS (x.1, x.2.1)).read (List.ofFn x.2.2) =
    some (aS, midS)
  hAdmitS : letI : NeZero (u * v) := ⟨pos.ne'⟩
    admitOnTail (B privateRates) (ζ privateRates)
      (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood) (x.1, x.2.1) aS
  hRefEq : rawLedgerOf (x.1, x.2.1) aS = reference
  hMidSLen : Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count ≤
    midS.length
  -- Concrete CRT ledger & multi-field invariants on `reference`
  cap : ℕ
  flags : List Bool
  presents : ∀ r ∈ reference.origins,
    ∃ i ∈ (Finset.univ : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates)))),
      i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags r.index
  hMainField : reference.windows.field = 0
  pastItems : List NarrowOddCertificateSurveyCm.Item
  frontItems : List NarrowOddCertificateSurveyCm.Item
  hArchiveRows : reference.resident.probes.archive =
    NarrowOddCertificateSurveyCm.rows pastItems ++ NarrowOddCertificateSurveyCm.rows frontItems
  hMixedBook : letI : NeZero (u * v) := ⟨pos.ne'⟩
    reference.resident.probes.mixed.book = (concreteMergedBook setupOut).left.left
  hFieldLt : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained ans,
      ∀ e ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        e.1.field < setupOut.groupedPool.aTailGrp.length + 3
  prime : ∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained ans,
    ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries → pr.Prime
  bounded : ∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained ans,
    ∀ pr e, (Sum.inl (.prime pr), e) ∈ (PrivateMixedLedgersCm.result r).entries →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v)
  originalMain : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained ans,
      MainReceipt (concreteFamilyOfOpened setupOut) none r.source
  replacementUnits : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ rule ∈ ReachedNarrowCRTLiveSquareCm.rules reference,
      ∀ a e, (Sum.inr a, e) ∈ rule.2 →
        IsUnit (ReachedNarrowCRTFieldProductsCm.residue (concreteFamilyOfOpened setupOut) a)
  ms : List ReachedNarrowMultiRuleFramesCm.Multi
  narrowWire : reference.resident.narrow =
    ReachedNarrowMultiRuleFramesCm.rules reference.resident.probes.base ms
  widePaid : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ t ∈ WideCompletionGateCm.eligible reference.report reference.resident.wide,
      Paid (concreteFamilyOfOpened setupOut) t
  sourcePaid : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ m ∈ ms, ∀ i,
      SignedPeelingSubstitutionCm.value
        (ReachedNarrowCRTLiveSquareCm.read (concreteFamilyOfOpened setupOut))
        (InitialMainSignedRowCm.terms m.source.field i 1
          (Wave3GCRTArchiveCorrection.atom m.source)) =
      (concreteFamilyOfOpened setupOut).keyValue (.prime m.source.parent)
  bulkPaid : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ m ∈ ms, ∀ a ∈ m.bulk, ∀ i,
      SignedPeelingSubstitutionCm.value
        (ReachedNarrowCRTLiveSquareCm.read (concreteFamilyOfOpened setupOut))
        (InitialMainSignedRowCm.terms a.field i 1
          (Wave3GCRTArchiveCorrection.atom a)) = 1
  hDirectNormBox : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ {ans}, ∀ r ∈ SelectedRationalRootsCm.chosen reference.retained ans,
      ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
        ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
          a.1.field < 2 → a.1.field = slotID j →
          MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form a.1.atom ∧
          NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) a.1.atom.point
  hNarrowNormBox : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ it ∈ pastItems ++ frontItems,
      ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
        it.job.archive.field = slotID j →
        MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
          (CofinalNarrowIdealCoverCm.fullAtom it.job) ∧
        NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) it.job.archive.point ∧
        CompactProbeSlotGuardCm.slot (slotID j) (CorrectedArchiveBookMountCm.savedBook it.job) =
          CompactProbeSlotGuardCm.slot (slotID j) (concreteMergedBook setupOut)
  -- Per-fibre Stage 1–4 execution witnesses across all `t : Fibre x.1 (endpointClasses x.1 x.2.1)`
  memberOf : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ (large : 1 < u * v) (columns : ℕ)
      (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp) columns)
      (q : ℕ) (positive : 0 < q),
      q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v) →
      ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
        ExactMemberStage4Inputs column privateRates margin k
          setupOut.groupedPool.aTailGrp.length pos large
          rh (Link1AcceptedClosure.production_character_grh grh)
          x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
          (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) reference
          (concreteFamilyOfOpened setupOut)
          (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
            outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
          (concreteCaps (concreteFamilyOfOpened setupOut) reference) q positive
          (concreteRecipeSlots (concreteFamilyOfOpened setupOut)
            (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
              outsMain rowsMain outsWide rowsWide outsGrp rowsGrp) columns ready)
          (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
  anchorLedgerEq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    ∀ (large : 1 < u * v) (columns : ℕ)
      (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut)
        (concreteBodyOfOpened setupOut MMainSeed MWideSeed MGrpSeed
          outsMain rowsMain outsWide rowsWide outsGrp rowsGrp) columns)
      (q : ℕ) (positive : 0 < q)
      (hq : q = 32 * LatePrivateCutoffs.units (B privateRates) (u * v)),
      (memberOf large columns ready q positive hq
        (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1)).ledger = reference

/-- Master Stage-4 witness-pack closure: turns `ConcreteStage4WitnessPack` +
`32 * units (B privateRates) (u * v) ≤ reference.count` (from `¬ concreteAuxBad`) +
`¬ concreteSparseBad` directly into `Nonempty (FibrePackage checked ...)`! -/
theorem stage4_witness_pack_fibrePackage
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
    {CS : Type} (dfltCS : CS)
    (rawTailS : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader CS)
    (rawLedgerOf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      ((CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS) →
      Ledger (u * v))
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
      ¬ concreteSparseBad rh grh column privateRates
          s.toAdmitted.before s.toAdmitted.fresh
          (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
          dfltCS rawTailS rawLedgerOf x)
    (hA : History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    (hMatch : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupProposalsMatched setupOut)
    (pack : ConcreteStage4WitnessPack rh grh column privateRates margin k odd pos s
      dfltCS rawTailS rawLedgerOf x hA afterA setupOut hMatch)
    (hCount32 : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ pack.reference.count) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    Nonempty (FibrePackage checked privateRates (publicBudget k (u * v)) (u * v).size
      (actualStore column privateRates margin k pos rh cg)
      (admitOn rh cg (B privateRates) (ζ privateRates) s.toAdmitted.fresh s.toAdmitted.mask)
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)) := by
  intro cg
  have : NeZero (u * v) := ⟨pos.ne'⟩
  obtain ⟨columns, ready⟩ := concreteFamily_ready setupOut hMatch
    pack.MMainSeed pack.MWideSeed pack.MGrpSeed
    pack.hTypedMain pack.hAccMain pack.hTypedWide pack.hAccWide pack.hTypedGrp pack.hAccGrp
  have hRecLenCap : pack.reference.records.length ≤
      64 * LatePrivateCutoffs.units (B privateRates) (u * v) :=
    ledger_records_len_le_of_trim privateRates pack.reference pack.minRows
      pack.hTrimLen pack.hMinLe
  have hPktCap : Wave3GSparseFiniteLossCm.sparsePacketLen
      pack.reference.records pack.reference.count ≤
      sparseTailBudget column s.toAdmitted.fresh (u * v) :=
    hPktFit pack.reference pack.hQuotaRef hRecLenCap
  let q : ℕ := 32 * LatePrivateCutoffs.units (B privateRates) (u * v)
  have hqPos : 0 < q := by
    dsimp only [q]
    have huPos := units_pos (B privateRates) (u * v)
    omega
  let commonFair := Wave3GSparseFiniteLossCm.streamOfBits pack.midS
  have hCovSparse : Draw.Covers commonFair 0
      (pack.midS.take (Wave3GSparseFiniteLossCm.sparsePacketLen
        pack.reference.records pack.reference.count)) :=
    covers_take_streamOfBits pack.midS _
  have hSparseAcc : (DescendantExpandedSparseCm.sparseAnswer pack.reference.records
      (Nat.lt_of_lt_of_le hqPos hCount32) pack.reference.countFits
      commonFair 0).isSome = true :=
    not_concreteSparseBad_unpack rh grh column privateRates
      s.toAdmitted.before s.toAdmitted.fresh
      (cleanExcl rh grh k odd s.hfit4 (B column) s.hgood)
      dfltCS rawTailS rawLedgerOf x pack.aS pack.midS
      pack.hTailSDepth pack.hReadS pack.hAdmitS hnotSparse
      pack.reference pack.hRefEq hCount32 hRecLenCap pack.hQuotaRef hPktCap pack.hMidSLen
      q hqPos hCount32 commonFair 0 hCovSparse
  have hLarge : 1 < u * v := by
    have hu : 2 < u := Fact.out
    have hv : 2 < v := Fact.out
    have hu3 : 3 ≤ u := hu
    have hv3 : 3 ≤ v := hv
    have h9 : 9 ≤ u * v := Nat.mul_le_mul hu3 hv3
    omega
  exact concrete_stage4_fibrePackage_exact odd pos s x hadmit hfault hunit hnoEarlySlot
    setupOut hMatch
    (concreteBodyOfOpened setupOut pack.MMainSeed pack.MWideSeed pack.MGrpSeed
      pack.outsMain pack.rowsMain pack.outsWide pack.rowsWide pack.outsGrp pack.rowsGrp)
    columns ready (concreteCaps (concreteFamilyOfOpened setupOut) pack.reference)
    (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 pack.cap pack.flags)
    pack.reference pack.presents q hqPos hCount32 commonFair 0 hSparseAcc
    pack.hMainField pack.pastItems pack.frontItems pack.hArchiveRows pack.hMixedBook
    pack.hFieldLt pack.prime (FifthOwnRationalPopulation.rationalCutoff (u * v))
    pack.bounded hRoughCut pack.originalMain pack.replacementUnits pack.ms pack.narrowWire
    pack.widePaid pack.sourcePaid pack.bulkPaid pack.hDirectNormBox pack.hNarrowNormBox hLarge
    (pack.memberOf hLarge columns ready q hqPos rfl)
    (pack.anchorLedgerEq hLarge columns ready q hqPos rfl)

end Wave3GConcreteGoldenStage4ExecPackCm

#print axioms Wave3GConcreteGoldenStage4ExecPackCm.block_exec_unique
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.merged_slot_add_two
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.shiftedBook_slot_eq_concreteMergedBook
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.slot_concreteMergedBook
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.narrow_request_probes_eq_of_slot_eq
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteSlotTraceCertified_of_slot_eq
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.project_call_exact
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.wide_first_mixed_exec_exact
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.proposalBoundCap
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.proposalBounds_of_cap
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.coreReady_mono
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteBodyOfOpened
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteFamily_ready
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.allSublists
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteCaps
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteCaps_fit
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteSolverLimit
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteSolveFit
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteRecoveryLimit
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteRecipeFit
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.selected_mem
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.selected_length_le
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concreteRecoverFit
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.ledger_records_len_le_of_trim
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.covers_take_streamOfBits
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.sparseCoins_eq_take_streamOfBits
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.drawBits_eq_take_streamOfBits
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.sharedAddress_presents
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.narrow_multi_source_and_bulk_paid
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.golden_stage4_work_fits_publicBudget_at_rate
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concrete_stage4_room_ready_eventual_at_bMax
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.ExactMemberStage4Inputs
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.stage4_post_scan2_member_exec_exact
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.golden_stage4_anchor_no_factor_exact
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.depositRoot_at_bitSize_in_ledger
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.concrete_stage4_fibrePackage_exact
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.ConcreteStage4WitnessPack
#print axioms Wave3GConcreteGoldenStage4ExecPackCm.stage4_witness_pack_fibrePackage
