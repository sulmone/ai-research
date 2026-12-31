/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeCRTOutputCm
public import CofinalRealizedNativeCRTReceiptCm
public import CofinalOversampleProductionObservedCm
public import Wave3GAuxOneSlotAndProbeCm
public import Wave3GSharedUnitSpillCm
public import Wave3GGoldenPathExecCm

public section

/-! Realized CRT `View` on the oversampled Wide-first core using `exactBits`
as the public observer, discharging `inside`, `ready`, and `replay`
from a per-fibre `FibrePackage` against an explicit `actual` output store. -/
noncomputable section
namespace Wave3GRealizedCRTViewCm

open BitTape BitXCode KalaiCompositeHalving
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalGuardedIdealCRTCm (View Sample)
open CofinalNativeCRTOutputCm (view)
open CofinalRealizedNativeCRTReceiptCm (Member receipt)
open CofinalOversampleProductionObservedCm (checked source privateOut earlyPrivateWinner returnedWinner)
open CofinalIdealWinningFloorCm (Seeded leaf readEvent)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open ReachedCRTAdaptiveReblockCm (Draws)
open ReachedNarrowCRTFibreCm (wins)
open ReachedNarrowCRTPhysicalCm (Receipt)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GAuxOneSlotAndProbeCm (exactBits exactBits_depth exactBits_read)
open PrivateChronological (canonPair)
open PrivateVirtualUniform (prob)
open RamifiedTranslation
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1200000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]

omit [NeZero (u * v)] in
/-- Reading `exactBits fuel` on a `fuel`-bit fair word simply exposes `List.ofFn x.2.2`. -/
theorem leaf_exactBits_iff {n fuel : ℕ}
    (P : Classes u v → Draws u v n → List Bool → Prop)
    (x : Sample u v n fuel) :
    leaf (fun (_ : Classes u v) (_ : Draws u v n) => exactBits fuel) P x ↔
      P x.1 x.2.1 (List.ofFn x.2.2) := by
  unfold leaf readEvent
  rw [exactBits_read fuel (List.ofFn x.2.2) (le_of_eq List.length_ofFn.symm),
    List.take_of_length_le (le_of_eq List.length_ofFn)]
  constructor
  · rintro ⟨a, rest, h, hp⟩
    have ha : a = List.ofFn x.2.2 := (Prod.mk.inj (Option.some.inj h)).1.symm
    rwa [← ha]
  · intro hp
    exact ⟨List.ofFn x.2.2, (List.ofFn x.2.2).drop fuel, rfl, hp⟩

omit [NeZero (u * v)] in
private lemma canonical_classOf (c : Classes u v) : (canonical c).classOf = c :=
  KalaiCompositeRow.classEquiv.apply_symm_apply c

/-- Canonical fibre element corresponding to an arbitrary draw vector `draws`. -/
def selfFibre {n : ℕ} (start : Classes u v) (draws : Draws u v n) :
    Fibre start (endpointClasses start draws) :=
  fun i => ⟨draws i, by
    change (canonical start).classOf * draws i ^ 2 = (canonical (endpointClasses start draws i)).classOf
    rw [canonical_classOf, canonical_classOf]
    rfl⟩

/-- Complete per-fibre realization data for a checked core `C` against an
explicit output map `actual : Classes u v → Draws u v n → List Bool → Store Compact.Stack Cell`. -/
structure FibrePackage
    (C : CofinalPublicWinningTailCm.Checked)
    (privateRates : Parameters) (clock budget : ℕ)
    (actual : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Store Compact.Stack Cell)
    (admitOn : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Prop)
    (start : Classes u v)
    (ends : Draws u v (raw (u * v) (B privateRates) (ζ privateRates)))
    (a : List Bool) where
  kFam : ℕ
  address : ℕ → ℕ
  reference : PrivateMixedDriverTailCm.Ledger (u * v)
  anchor : Fibre start ends
  original : ReachedNarrowCRTSelectionCm.Aligned start anchor address reference
  unit : IsUnit ((canonical start).norm : A u v)
  visited : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates)))
  presents : ∀ r ∈ reference.origins, ∃ i ∈ visited, i.val = address r.index
  F : NativeMixedLedger.Family (u * v) kFam
  body : T
  caps : PrivateMixedRationalTailCm.Caps
  q : ℕ
  positive : 0 < q
  quota : q ≤ reference.count
  slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body)
  fair : Stream
  cursor : ℕ
  accepted :
    (DescendantExpandedSparseCm.sparseAnswer reference.records
      (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor).isSome = true
  pub : A u v
  root :
    ReachedNarrowCRTPublicCm.publicResult reference caps F budget
      (ResidentRecipeRecoveryMountCm.ready slots)
      (DescendantExpandedSparseCm.sparseAnswer reference.records
        (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor) = .row pub
  square :
    pub ^ 2 =
      ((SelectedRationalRootsCm.chosen reference.retained
        (DescendantExpandedSparseCm.sparseAnswer reference.records
          (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)).map
        (fun r => (r.source.row.original.endpoint.a : A u v))).prod
  land : Fibre start ends → CofinalPublicWinningTailCm.Landing C
  word : Fibre start ends → List Bool
  early : Fibre start ends → Prop
  earlyReturn : ∀ t, early t → wins (CofinalNativeCRTOutputCm.mount (actual start (fun i => (t i).val) a))
  visitedEndpoint : ∀ t, ¬ early t → ∀ i ∈ visited,
    ∃ r : ReachedCRTCompactCm.Captured start t, r.slot = i
  ran : ∀ t, ¬ early t → Nonempty (Member C (land t) clock (word t)
    start t address reference F body caps budget q positive slots fair cursor
    (actual start (fun i => (t i).val) a))
  admitAll : ∀ t : Fibre start ends, admitOn start (fun i => (t i).val) a

/-- Every `FibrePackage` directly produces a `ReachedNarrowCRTPhysicalCm.Receipt`
on the exact `actual` output store. -/
theorem FibrePackage.toReceipt
    {C : CofinalPublicWinningTailCm.Checked}
    {privateRates : Parameters} {clock budget : ℕ}
    {actual : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Store Compact.Stack Cell}
    {admitOn : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Prop}
    {start : Classes u v}
    {ends : Draws u v (raw (u * v) (B privateRates) (ζ privateRates))}
    {a : List Bool}
    (pkg : FibrePackage C privateRates clock budget actual admitOn start ends a) :
    Nonempty (Receipt start ends budget
      (fun t => CofinalNativeCRTOutputCm.mount (actual start (fun i => (t i).val) a))) :=
  receipt C clock start pkg.address pkg.reference pkg.anchor
    pkg.original pkg.unit pkg.visited pkg.presents pkg.F pkg.body pkg.caps budget pkg.q
    pkg.positive pkg.quota pkg.slots pkg.fair pkg.cursor pkg.accepted pkg.pub pkg.root pkg.square
    pkg.land pkg.word pkg.early (fun t => actual start (fun i => (t i).val) a)
    pkg.earlyReturn pkg.visitedEndpoint pkg.ran

/-- Construct the realized CRT `View` from `FibrePackage` and an explicit `actual` output store. -/
@[expose] def realizedView
    (C : CofinalPublicWinningTailCm.Checked)
    (privateRates : Parameters) (clock before fresh budget : ℕ)
    (actual : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Store Compact.Stack Cell)
    (admitOn : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Prop) :
    View u v (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) budget :=
  view
    (fun _ _ => exactBits (before + fresh))
    (fun start ends a =>
      a.length = before + fresh ∧
      Nonempty (FibrePackage C privateRates clock budget actual admitOn start ends a))
    actual
    (fun _ _ => le_of_eq (exactBits_depth (before + fresh)))
    (fun _ _ _ _ ha => (Classical.choice ha.2).toReceipt)

theorem crt_inside
    (C : CofinalPublicWinningTailCm.Checked)
    (privateRates : Parameters) (clock before fresh budget : ℕ)
    (actual : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Store Compact.Stack Cell)
    (admit : Sample u v (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) → Prop)
    (admitOn : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Prop)
    (admit_iff : ∀ x, admitOn x.1 x.2.1 (List.ofFn x.2.2) → admit x)
    (x : Sample u v (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hx : (realizedView C privateRates clock before fresh budget actual admitOn).admitted x) :
    admit x := by
  change leaf (fun _ _ => exactBits (before + fresh))
    (fun start t a => a.length = before + fresh ∧
      Nonempty (FibrePackage C privateRates clock budget actual admitOn start (endpointClasses start t) a)) x at hx
  rw [leaf_exactBits_iff] at hx
  exact admit_iff x ((Classical.choice hx.2).admitAll (selfFibre x.1 x.2.1))

theorem crt_ready
    (C : CofinalPublicWinningTailCm.Checked)
    (privateRates : Parameters) (clock before fresh budget : ℕ)
    (actual : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Store Compact.Stack Cell)
    (admitOn : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Prop)
    (x : Sample u v (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hpkg : Nonempty (FibrePackage C privateRates clock budget actual admitOn
      x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2))) :
    (realizedView C privateRates clock before fresh budget actual admitOn).admitted x := by
  change leaf (fun _ _ => exactBits (before + fresh))
    (fun start t a => a.length = before + fresh ∧
      Nonempty (FibrePackage C privateRates clock budget actual admitOn start (endpointClasses start t) a)) x
  rw [leaf_exactBits_iff]
  exact ⟨List.length_ofFn, hpkg⟩

theorem crt_replay
    (C : CofinalPublicWinningTailCm.Checked)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (clock before fresh budget : ℕ)
    (actual : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Store Compact.Stack Cell)
    (admitOn : Classes u v → Draws u v (raw (u * v) (B privateRates) (ζ privateRates)) → List Bool → Prop)
    (flagWins : ∀ x : Sample u v (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh),
      actual x.1 x.2.1 (List.ofFn x.2.2) Compact.Stack.flag = [Cell.bit true] →
      earlyPrivateWinner privateRates rh grh x ∨
        returnedWinner column privateRates margin k pos rh grh x)
    (x : Sample u v (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hret : (realizedView C privateRates clock before fresh budget actual admitOn).returned x) :
    earlyPrivateWinner privateRates rh grh x ∨
      returnedWinner column privateRates margin k pos rh grh x := by
  change leaf (fun _ _ => exactBits (before + fresh))
    (fun start t a => wins (CofinalNativeCRTOutputCm.mount (actual start t a))) x at hret
  rw [leaf_exactBits_iff, CofinalNativeCRTOutputCm.winner] at hret
  exact flagWins x hret

end Wave3GRealizedCRTViewCm

#print axioms Wave3GRealizedCRTViewCm.leaf_exactBits_iff
#print axioms Wave3GRealizedCRTViewCm.FibrePackage.toReceipt
#print axioms Wave3GRealizedCRTViewCm.realizedView
#print axioms Wave3GRealizedCRTViewCm.crt_inside
#print axioms Wave3GRealizedCRTViewCm.crt_ready
#print axioms Wave3GRealizedCRTViewCm.crt_replay
