/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalActualOddRankSurplusCm
public import CofinalOddFieldExtrasRateCm
public import CofinalFormedSparseQuotaCm
public import Wave3GSparseFiniteLossCm
public import Wave3GSetupLossCm

@[expose] public section

noncomputable section
namespace Wave3GSparseQuotaInstCm

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8800000

open BitTape Filter
open BitYBackend (Rate Cost)
open CofinalActualOddColumnSupportCm (Fields)
open CofinalActualOddRankSurplusCm (Limits terminalExtras)
open CofinalOddFieldExtrasRateCm (AcceptedBook)
open scoped Classical

/-! ## 1. Quota from accepted books -/

def fallbackLimits (F : Fields) : Limits F where
  degree := F.narrowFields.sup (fun i => (F.narrowField i).poly.natDegree)
  badBits := F.narrowFields.sup (fun i => (F.narrowField i).bad.natAbs.size)
  probeCount := F.narrowFields.sup (fun i => (F.narrowField i).probes)
  degree_le := fun _ hi => Finset.le_sup (f := fun i => (F.narrowField i).poly.natDegree) hi
  bad_le := fun _ hi => Finset.le_sup (f := fun i => (F.narrowField i).bad.natAbs.size) hi
  probe_le := fun _ hi => Finset.le_sup (f := fun i => (F.narrowField i).probes) hi

def totalLimits {X : ℕ → Type} (F : ∀ N, X N → Fields) (badCap : Cost X)
    (N : ℕ) (x : X N) : Limits (F N x) :=
  if h : 64 ≤ N.size ∧
      Nonempty (AcceptedBook N (F N x).main) ∧
      Nonempty (AcceptedBook N (F N x).wide) ∧
      (∀ j ∈ (F N x).narrowFields, Nonempty (AcceptedBook N ((F N x).narrowField j))) ∧
      (F N x).main.bad.natAbs.size ≤ badCap N x ∧
      (F N x).wide.bad.natAbs.size ≤ badCap N x ∧
      (∀ j ∈ (F N x).narrowFields, ((F N x).narrowField j).bad.natAbs.size ≤ badCap N x) then
    CofinalOddFieldExtrasRateCm.limits N (F N x) (badCap N x) h.1
      (fun j hj => Classical.choice (h.2.2.2.1 j hj))
      (fun j hj => h.2.2.2.2.2.2 j hj)
  else
    fallbackLimits (F N x)

theorem quota_of_accepted_books {X : ℕ → Type} {column privateBase a : ℚ} {η : ℝ}
    (columnPos : 0 < (column : ℝ)) (gap : (column : ℝ) < (privateBase : ℝ))
    (aPos : 0 < (a : ℝ))
    (reserve : η + (a : ℝ) < (privateBase : ℝ))
    (l : ∀ N, X N → PrivateMixedDriverTailCm.Ledger N)
    (F : ∀ N, X N → CofinalActualOddColumnSupportCm.Fields)
    (badCap : BitYBackend.Cost X) (badRate : BitYBackend.Rate 0 badCap)
    (fieldsRate : BitYBackend.Rate η (fun N x => (F N x).narrowFields.card))
    (books : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      64 ≤ N.size ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (F N x).main) ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (F N x).wide) ∧
      (∀ j ∈ (F N x).narrowFields,
        Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N ((F N x).narrowField j))) ∧
      (F N x).main.bad.natAbs.size ≤ badCap N x ∧
      (F N x).wide.bad.natAbs.size ≤ badCap N x ∧
      (∀ j ∈ (F N x).narrowFields,
        ((F N x).narrowField j).bad.natAbs.size ≤ badCap N x))
    (physical : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      Nonempty (CofinalActualOddRankSurplusCm.Binding (l N x) (F N x)
        (LatePrivateCutoffs.units column N)
        (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u a N)))
    (mainDeg : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      (F N x).main.poly.natDegree ≤ ActualFieldDegree.degree (83 / 100) N)
    (wideDeg : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      (F N x).wide.poly.natDegree ≤
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate column) N)
    (retained : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      32 * LatePrivateCutoffs.units privateBase N ≤ (l N x).count) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      CofinalFormedSparseQuotaCm.Quota (l N x).records (l N x).count := by
  let L : ∀ N x, Limits (F N x) := totalLimits F badCap
  have degRate : Rate 0 (fun N x => (L N x).degree) := by
    apply (Rate.bits (X := X)).mono
    filter_upwards [books] with N hbooks x
    dsimp only [L, totalLimits]
    rw [dif_pos (hbooks x)]
    exact le_rfl
  have badBitsRate : Rate 0 (fun N x => (L N x).badBits) := by
    apply badRate.mono
    filter_upwards [books] with N hbooks x
    dsimp only [L, totalLimits]
    rw [dif_pos (hbooks x)]
    exact le_rfl
  have probeRate : Rate 0 (fun N x => (L N x).probeCount) := by
    apply ((Rate.bits (X := X)).pow 8).mono
    filter_upwards [books] with N hbooks x
    dsimp only [L, totalLimits]
    rw [dif_pos (hbooks x)]
    exact le_rfl
  have termBook : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      64 ≤ N.size ∧
      Nonempty (AcceptedBook N (F N x).main) ∧
      Nonempty (AcceptedBook N (F N x).wide) ∧
      (F N x).main.bad.natAbs.size ≤ badCap N x ∧
      (F N x).wide.bad.natAbs.size ≤ badCap N x := by
    filter_upwards [books] with N hbooks x
    obtain ⟨h1, h2, h3, _, h5, h6, _⟩ := hbooks x
    exact ⟨h1, h2, h3, h5, h6⟩
  have termRate : Rate 0 (fun N x => terminalExtras (F N x)) :=
    CofinalOddFieldExtrasRateCm.terminal_rate F badRate badRate termBook
  have degMainPos : (0 : ℝ) < 83 / 100 := by norm_num
  have degWidePos : 0 < RetimedWideGeometryCm.degreeRate column := by
    unfold RetimedWideGeometryCm.degreeRate
    linarith
  exact CofinalActualOddRankSurplusCm.native_eventual l F L
    columnPos gap degMainPos degWidePos Coppersmith.kappa_u_pos aPos
    fieldsRate degRate badBitsRate probeRate termRate reserve
    physical mainDeg wideDeg retained

/-! ## 2. Seeded `.sparse` phase relative probability bound -/

def sparseStepReader {N : ℕ} (l : PrivateMixedDriverTailCm.Ledger N) :
    FairStoppedSuffix.Reader Bool :=
  if hq : CofinalFormedSparseQuotaCm.Quota l.records l.count then
    (Wave3GAuxOneSlotAndProbeCm.exactBits
      (Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count)).bind fun bs =>
      .done (decide (DescendantExpandedSparseCm.sparseAnswer l.records hq.positive hq.fits
        (Wave3GSparseFiniteLossCm.streamOfBits bs) 0 = none))
  else
    .done false

theorem sparseStepReader_loss {N : ℕ} (l : PrivateMixedDriverTailCm.Ledger N)
    (hq : CofinalFormedSparseQuotaCm.Quota l.records l.count) :
    (sparseStepReader l).mean (fun b => PrivateVirtualUniform.indicator (b = true)) ≤
      Wave3GConstantBatch.phasePrice .sparse := by
  unfold sparseStepReader
  rw [dif_pos hq]
  have h1 := Wave3GSparseFiniteLossCm.sparse_exactBits_loss l.records hq
  have hEq :
      ((Wave3GAuxOneSlotAndProbeCm.exactBits
          (Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count)).bind fun bs =>
        FairStoppedSuffix.Reader.done
          (decide (DescendantExpandedSparseCm.sparseAnswer l.records hq.positive hq.fits
            (Wave3GSparseFiniteLossCm.streamOfBits bs) 0 = none))).mean
        (fun b => PrivateVirtualUniform.indicator (b = true)) =
      ((Wave3GAuxOneSlotAndProbeCm.exactBits
          (Wave3GSparseFiniteLossCm.sparsePacketLen l.records l.count)).bind fun bs =>
        FairStoppedSuffix.Reader.done
          (DescendantExpandedSparseCm.sparseAnswer l.records hq.positive hq.fits
            (Wave3GSparseFiniteLossCm.streamOfBits bs) 0 = none)).mean
        PrivateVirtualUniform.indicator := by
    simp only [FairStoppedSuffix.Reader.mean_bind, FairStoppedSuffix.Reader.mean]
    congr 1
    funext bs
    by_cases hp : DescendantExpandedSparseCm.sparseAnswer l.records hq.positive hq.fits
        (Wave3GSparseFiniteLossCm.streamOfBits bs) 0 = none <;>
      simp [hp, PrivateVirtualUniform.indicator]
  have hprice : Wave3GConstantBatch.phasePrice .sparse = (1 / 10 : ℝ) := by
    norm_num [Wave3GConstantBatch.phasePrice]
  rw [hEq, hprice]
  exact h1

theorem sparse_relative_seeded {E A : Type} [Fintype E] [Nonempty E] {N n fuel : ℕ}
    (before : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin n → E) → A → PrivateMixedDriverTailCm.Ledger N)
    (admitA : E × (Fin n → E) → A → Prop)
    (admit sparseFault : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (beforeFits : ∀ y, (before y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((before y).bind fun a => (sparseStepReader (ledgerOf y a)).bind fun b =>
        .done (admitA y a ∧ (b = true))).depth ≤ fuel)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent (before (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCover : ∀ x, admit x → sparseFault x →
      CofinalIdealWinningFloorCm.readEvent
        ((before (x.1, x.2.1)).bind fun a => (sparseStepReader (ledgerOf (x.1, x.2.1) a)).bind fun b =>
          .done (admitA (x.1, x.2.1) a ∧ (b = true)))
        (fun p => p) (List.ofFn x.2.2))
    (hasQuota : ∀ y a, admitA y a →
      CofinalFormedSparseQuotaCm.Quota (ledgerOf y a).records (ledgerOf y a).count) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ sparseFault x) ≤
      Wave3GConstantBatch.phasePrice .sparse * PrivateVirtualUniform.prob admit :=
  Wave3GSetupLossCm.conditional_stage_seeded
    before
    (fun y a => sparseStepReader (ledgerOf y a))
    admitA
    (fun _ _ b => b = true)
    admit sparseFault
    (Wave3GConstantBatch.phasePrice .sparse)
    (by norm_num [Wave3GConstantBatch.phasePrice])
    beforeFits combinedFits admitCover faultCover
    (fun y a ha => sparseStepReader_loss (ledgerOf y a) (hasQuota y a ha))

end Wave3GSparseQuotaInstCm

#print axioms Wave3GSparseQuotaInstCm.quota_of_accepted_books
#print axioms Wave3GSparseQuotaInstCm.sparseStepReader_loss
#print axioms Wave3GSparseQuotaInstCm.sparse_relative_seeded
