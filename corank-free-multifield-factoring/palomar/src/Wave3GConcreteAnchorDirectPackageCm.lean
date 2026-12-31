/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteFibreEndpointMatchCm
public import Wave3GConcreteFibreCompleteBridgeCm
public import Wave3GConcreteG4FibreSpillCm
public import Wave3GConcreteCRTDepositCm
public import Wave3GRealizedCRTViewCm
public import Wave3GActualStoreCm
public import Wave3GFloorReductionCm
public import CofinalRealizedNativeCRTReceiptCm
import all Wave3GRealizedCRTViewCm

public section

/-! Assemble a `Wave3GRealizedCRTViewCm.FibrePackage` for the anchor `x`
directly from a narrow CRT selected deposit root and per-member
`CofinalRealizedNativeCRTReceiptCm.Member` witnesses from `landing`,
completely eliminating `MemberWitness` and `privateRun`. -/
noncomputable section
namespace Wave3GConcreteAnchorDirectPackageCm

open BitTape BitXCode KalaiCompositeHalving
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open CofinalRealizedNativeCRTReceiptCm (Member)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open ReachedNarrowCRTSelectionCm (Aligned)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GRealizedCRTViewCm (FibrePackage)
open Wave3GActualStoreCm (actualStore)
open Wave3GFloorReductionCm (admitOn)
open RamifiedTranslation
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]

/-- Per-member completed screen history + `Member` witness from `landing`
against `actualStore`, with no `privateRun` required. -/
structure DirectMemberWitness
    (column privateRates : Parameters) (margin : ℚ) (k kFam : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (start : Classes u v)
    (ends : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (a : List Bool) (t : Fibre start ends)
    (address : ℕ → ℕ)
    (reference : PrivateMixedDriverTailCm.Ledger (u * v))
    (F : NativeMixedLedger.Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (budget q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (commonFair : Stream) (commonCursor : ℕ) where
  h : History
  after : List Bool
  toMember : Nonempty (Member checked
    (CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (source privateRates k pos)
      (privateOut column privateRates margin k pos (classEquiv.symm start) h))
    (publicBudget k (u * v)) after start t address reference F body caps
    budget q positive slots commonFair commonCursor
    (actualStore column privateRates margin k pos rh cg start (fun i => (t i).val) a))

/-- Assemble a `FibrePackage` directly from `ReachedNarrowCRTSelectedDepositCm.Root`
and `DirectMemberWitness`es across the fibre. -/
def fibrePackage_of_root_and_direct_members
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
    (reference : PrivateMixedDriverTailCm.Ledger (u * v))
    (original : Aligned x.1 (Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1) address reference)
    (presents : ∀ r ∈ reference.origins,
      ∃ i ∈ (Finset.univ : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates)))),
        i.val = address r.index)
    (F : NativeMixedLedger.Family (u * v) kFam)
    (body : T) (caps : PrivateMixedRationalTailCm.Caps)
    (q : ℕ) (positive : 0 < q) (quota : q ≤ reference.count)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (fair : Stream) (cursor : ℕ)
    (accepted : (DescendantExpandedSparseCm.sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor).isSome = true)
    (pub : A u v)
    (depositRoot : ReachedNarrowCRTSelectedDepositCm.Root F reference caps slots budget
      (DescendantExpandedSparseCm.sparseAnswer reference.records
        (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)
      (0 : ZMod (u * v)) pub)
    (memberOf : ∀ t : Fibre x.1 (endpointClasses x.1 x.2.1),
      DirectMemberWitness column privateRates margin k kFam pos rh cg x.1
        (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) t
        address reference F body caps budget q positive slots fair cursor) :
    FibrePackage checked privateRates (publicBudget k (u * v)) budget
      (actualStore column privateRates margin k pos rh cg)
      (admitOn rh cg (B privateRates) (ζ privateRates) fresh mask) x.1
      (endpointClasses x.1 x.2.1) (List.ofFn x.2.2) := by
  let anchor : Fibre x.1 (endpointClasses x.1 x.2.1) :=
    Wave3GRealizedCRTViewCm.selfFibre x.1 x.2.1
  obtain ⟨root, square⟩ :=
    Wave3GConcreteCRTDepositCm.deposit_root_and_square
      column privateRates margin k kFam pos rh cg budget x.1
      (endpointClasses x.1 x.2.1) (List.ofFn x.2.2)
      address reference anchor original hunit Finset.univ presents
      F body caps q positive quota slots fair cursor accepted pub depositRoot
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

end Wave3GConcreteAnchorDirectPackageCm

#print axioms Wave3GConcreteAnchorDirectPackageCm.fibrePackage_of_root_and_direct_members
