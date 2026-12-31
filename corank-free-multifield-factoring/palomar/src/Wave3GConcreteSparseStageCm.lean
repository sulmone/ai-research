/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSparseQuotaInstCm
public import Wave3GConcretePhaseChronologyCm
public import Wave3GSparseFiniteLossCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteSparseStageCm

set_option autoImplicit false

open FairStoppedSuffix FairStoppedSuffix.Reader
open CofinalIdealWinningFloorCm (readEvent)

/-! ### 1. The concrete `.sparse` phase predicate -/

def sparseBadFromPrefix {E A : Type} {N n fuel : ℕ}
    (pfx : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin n → E) → A → PrivateMixedDriverTailCm.Ledger N)
    (admitA : E × (Fin n → E) → A → Prop)
    (x : CofinalIdealWinningFloorCm.Seeded E n fuel) : Prop :=
  CofinalIdealWinningFloorCm.readEvent
    ((pfx (x.1, x.2.1)).bind fun a =>
      (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf (x.1, x.2.1) a)).bind fun b =>
        .done (admitA (x.1, x.2.1) a ∧ (b = true)))
    (fun p => p) (List.ofFn x.2.2)

/-! ### 2. The probability bound -/

theorem sparseBadFromPrefix_bound {E A : Type} [Fintype E] [Nonempty E]
    {N n fuel : ℕ}
    (pfx : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin n → E) → A → PrivateMixedDriverTailCm.Ledger N)
    (admitA : E × (Fin n → E) → A → Prop)
    (admit : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (beforeFits : ∀ y, (pfx y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((pfx y).bind fun a =>
        (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf y a)).bind fun b =>
          .done (admitA y a ∧ (b = true))).depth ≤ fuel)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent (pfx (x.1, x.2.1))
        (admitA (x.1, x.2.1)) (List.ofFn x.2.2) → admit x)
    (faultCover : ∀ x, admit x → sparseBadFromPrefix pfx ledgerOf admitA x →
      CofinalIdealWinningFloorCm.readEvent
        ((pfx (x.1, x.2.1)).bind fun a =>
          (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf (x.1, x.2.1) a)).bind fun b =>
            .done (admitA (x.1, x.2.1) a ∧ (b = true)))
        (fun p => p) (List.ofFn x.2.2))
    (hasQuota : ∀ y a, admitA y a →
      CofinalFormedSparseQuotaCm.Quota (ledgerOf y a).records (ledgerOf y a).count) :
    PrivateVirtualUniform.prob
        (fun x => admit x ∧ sparseBadFromPrefix pfx ledgerOf admitA x) ≤
      Wave3GConstantBatch.phasePrice .sparse * PrivateVirtualUniform.prob admit :=
  Wave3GSparseQuotaInstCm.sparse_relative_seeded
    pfx ledgerOf admitA admit (sparseBadFromPrefix pfx ledgerOf admitA)
    beforeFits combinedFits admitCover faultCover hasQuota

/-! ### 3. Failure of the bad predicate yields a successful sparse answer -/

theorem not_sparseBad_isSome {E A : Type} {N n fuel : ℕ}
    (pfx : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin n → E) → A → PrivateMixedDriverTailCm.Ledger N)
    (admitA : E × (Fin n → E) → A → Prop)
    (x : CofinalIdealWinningFloorCm.Seeded E n fuel)
    (a : A) (mid : List Bool)
    (hread : (pfx (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid))
    (hadmit : admitA (x.1, x.2.1) a)
    (hq : CofinalFormedSparseQuotaCm.Quota
      (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count)
    (hlen : Wave3GSparseFiniteLossCm.sparsePacketLen
        (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count ≤ mid.length)
    (hnot : ¬ sparseBadFromPrefix pfx ledgerOf admitA x) :
    (DescendantExpandedSparseCm.sparseAnswer
      (ledgerOf (x.1, x.2.1) a).records hq.positive hq.fits
      (Wave3GSparseFiniteLossCm.streamOfBits
        (mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen
          (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count))) 0).isSome = true := by
  -- The step reader, under the quota, reads exactly the packet length and then
  -- reports whether the sparse answer is `none`.
  have hstep : (Wave3GSparseQuotaInstCm.sparseStepReader
      (ledgerOf (x.1, x.2.1) a)).read mid =
      some (decide (DescendantExpandedSparseCm.sparseAnswer
        (ledgerOf (x.1, x.2.1) a).records hq.positive hq.fits
        (Wave3GSparseFiniteLossCm.streamOfBits
          (mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen
            (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count))) 0 = none),
        mid.drop (Wave3GSparseFiniteLossCm.sparsePacketLen
          (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count)) := by
    unfold Wave3GSparseQuotaInstCm.sparseStepReader
    rw [dif_pos hq, FairStoppedSuffix.Reader.execute_bind,
      Wave3GAuxOneSlotAndProbeCm.exactBits_read _ mid hlen]
    rfl
  -- If the bad predicate fails, the step reader cannot have reported `true`.
  have hfalse : decide (DescendantExpandedSparseCm.sparseAnswer
      (ledgerOf (x.1, x.2.1) a).records hq.positive hq.fits
      (Wave3GSparseFiniteLossCm.streamOfBits
        (mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen
          (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count))) 0 = none) = false := by
    by_contra hne
    have htrue : decide (DescendantExpandedSparseCm.sparseAnswer
        (ledgerOf (x.1, x.2.1) a).records hq.positive hq.fits
        (Wave3GSparseFiniteLossCm.streamOfBits
          (mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen
            (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count))) 0 = none) = true := by
      cases h : decide (DescendantExpandedSparseCm.sparseAnswer
          (ledgerOf (x.1, x.2.1) a).records hq.positive hq.fits
          (Wave3GSparseFiniteLossCm.streamOfBits
            (mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen
              (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count))) 0 = none) with
      | false => exact absurd h hne
      | true => rfl
    apply hnot
    unfold sparseBadFromPrefix
    rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done]
    refine ⟨a, mid, true, mid.drop (Wave3GSparseFiniteLossCm.sparsePacketLen
        (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count),
      hread, ?_, hadmit, rfl⟩
    rw [hstep]
    simp [htrue]
  -- Hence the sparse answer is not `none`, i.e. it is `some`.
  have hsome : DescendantExpandedSparseCm.sparseAnswer
      (ledgerOf (x.1, x.2.1) a).records hq.positive hq.fits
      (Wave3GSparseFiniteLossCm.streamOfBits
        (mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen
          (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count))) 0 ≠ none := by
    simpa using hfalse
  cases h : DescendantExpandedSparseCm.sparseAnswer
      (ledgerOf (x.1, x.2.1) a).records hq.positive hq.fits
      (Wave3GSparseFiniteLossCm.streamOfBits
        (mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen
          (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count))) 0 with
  | none => exact absurd h hsome
  | some _ => rfl

end Wave3GConcreteSparseStageCm
