/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteWideCommutedStageCm
public import Wave3GConcreteNarrowAndSparseClosedCm
public import Wave3GConcretePhase3AuxCm
public import Wave3GConcreteSparseStageCm
public import CofinalWideFirstErasureRelativeCm
public import Wave3GNarrowBandDebitCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteAuxAndSparseWiringCm

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 4500000

open FairStoppedSuffix FairStoppedSuffix.Reader
open PrivateVirtualUniform (indicator prob)
open CofinalIdealWinningFloorCm (Seeded readEvent)
open RelaxedDispatchCm (Mount)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open CappedPrivateDescendantDemandCm (Record)
open CofinalWideFirstErasureCm (Leaf)

/-! ### 1. The `.auxiliary` fault predicate -/

def auxFaultOf {E : Type} {raw fuel : ℕ}
    (wideShort narrowMiss : Seeded E raw fuel → Prop)
    (x : Seeded E raw fuel) : Prop :=
  wideShort x ∨ narrowMiss x

/-! ### 2. `.auxiliary` phase bound -/

theorem auxiliary_phase_bound {E : Type} [Fintype E] [Nonempty E]
    {raw fuel : ℕ}
    (wideShort narrowMiss : Seeded E raw fuel → Prop)
    (admit : Seeded E raw fuel → Prop)
    (hWide : prob (fun x => admit x ∧ wideShort x) ≤ (1 / 20 : ℝ) * prob admit)
    (hNarrow : prob (fun x => admit x ∧ narrowMiss x) ≤ (1 / 20 : ℝ) * prob admit) :
    prob (fun x => admit x ∧ auxFaultOf wideShort narrowMiss x) ≤
      Wave3GConstantBatch.phasePrice .auxiliary * prob admit := by
  have hcov : ∀ x, (admit x ∧ auxFaultOf wideShort narrowMiss x) →
      (admit x ∧ wideShort x) ∨ (admit x ∧ narrowMiss x) := by
    rintro x ⟨ha, h | h⟩
    · exact Or.inl ⟨ha, h⟩
    · exact Or.inr ⟨ha, h⟩
  have h1 := (PrivateVirtualUniform.prob_mono hcov).trans
    (PrivateVirtualUniform.prob_or (fun x => admit x ∧ wideShort x)
      (fun x => admit x ∧ narrowMiss x))
  have h2 : Wave3GConstantBatch.phasePrice .auxiliary = (1 / 10 : ℝ) := by
    norm_num [Wave3GConstantBatch.phasePrice]
  rw [h2]
  linarith

/-! ### 3. Deterministic unpacking of a non-auxiliary-fault run -/

theorem not_auxFaultOf_unpack {E : Type} {raw fuel : ℕ} {N : ℕ} {μ : Type}
    (pfx : E × (Fin raw → E) → FairStoppedSuffix.Reader μ)
    (widePool : FairStoppedSuffix.Reader (Option (Mount N)))
    (midStep : E × (Fin raw → E) → μ → FairStoppedSuffix.Reader μ)
    (good : E × (Fin raw → E) → μ → μ → Prop)
    (mainOf : E × (Fin raw → E) → μ → μ → List (Record N))
    (occurrence ordinal lower top columns : ℕ)
    (nextLeaf : E × (Fin raw → E) → μ → μ → Mount N →
      List (Outcome N Word) → FairStoppedSuffix.Reader Leaf)
    (admitA : E × (Fin raw → E) → μ → Prop)
    (narrowMiss : Seeded E raw fuel → Prop)
    (m : ℕ)
    (rsN : E × (Fin raw → E) → μ → Fin m → FairStoppedSuffix.Reader Bool)
    (x : Seeded E raw fuel)
    (hnot : ¬ auxFaultOf
      (Wave3GConcreteWideCommutedStageCm.commutedWideBad pfx widePool midStep good mainOf
        occurrence ordinal lower top columns nextLeaf admitA)
      narrowMiss x)
    (a : μ) (mid1 : List Bool)
    (hpfx : (pfx (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid1))
    (hadmitA : admitA (x.1, x.2.1) a)
    (c : Mount N) (mid2 : List Bool)
    (hwide : widePool.read mid1 = some (some c, mid2))
    (mm : μ) (mid3 : List Bool)
    (hmid : (midStep (x.1, x.2.1) a).read mid2 = some (mm, mid3))
    (hgood : good (x.1, x.2.1) a mm)
    (outs : List (Outcome N Word)) (mid4 : List Bool)
    (hqueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
        (mainOf (x.1, x.2.1) a mm))).read mid3 = some (outs, mid4))
    (leaf : Leaf) (rem : List Bool)
    (hnext : (nextLeaf (x.1, x.2.1) a mm c outs).read mid4 = some (leaf, rem))
    (bits : List Bool) (remN : List Bool)
    (hmiss : (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN (x.1, x.2.1) a)).read bits =
      some (false, remN)) :
    (¬ CofinalWideFirstErasureCm.admittedFailure (mainOf (x.1, x.2.1) a mm)
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
        (mainOf (x.1, x.2.1) a mm))
      occurrence ordinal lower top (FifthOwnRationalPopulation.rationalCutoff N)
      (32 * columns) outs leaf) ∧
    (∃ mid : Fin m → List Bool,
      (∀ i : Fin m, ∃ rem_i, (rsN (x.1, x.2.1) a i).read (mid i) = some (false, rem_i)) ∧
      (m = 0 → remN = bits)) := by
  have hwideNot : ¬ Wave3GConcreteWideCommutedStageCm.commutedWideBad pfx widePool midStep
      good mainOf occurrence ordinal lower top columns nextLeaf admitA x :=
    fun h => hnot (@Or.inl _ (narrowMiss x) h)
  refine ⟨?_, ?_⟩
  · exact Wave3GConcreteWideCommutedStageCm.not_commutedWideBad_unpack
      pfx widePool midStep good mainOf occurrence ordinal lower top columns nextLeaf admitA x
      hwideNot a mid1 hpfx hadmitA c mid2 hwide mm mid3 hmid hgood outs mid4 hqueue leaf rem hnext
  · exact Wave3GConcreteNarrowAndSparseClosedCm.anyBandMiss_false_unpack m
      (rsN (x.1, x.2.1) a) bits remN hmiss

/-! ### 4. `.sparse` phase: probability bound and deterministic success -/

theorem sparse_phase_bound {E A : Type} [Fintype E] [Nonempty E]
    {N n fuel : ℕ}
    (pfx : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin n → E) → A → PrivateMixedDriverTailCm.Ledger N)
    (admitA : E × (Fin n → E) → A → Prop)
    (admit : Seeded E n fuel → Prop)
    (beforeFits : ∀ y, (pfx y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((pfx y).bind fun a =>
        (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf y a)).bind fun b =>
          .done (admitA y a ∧ (b = true))).depth ≤ fuel)
    (admitCover : ∀ x,
      readEvent (pfx (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) → admit x)
    (faultCover : ∀ x, admit x →
      Wave3GConcreteSparseStageCm.sparseBadFromPrefix pfx ledgerOf admitA x →
      readEvent
        ((pfx (x.1, x.2.1)).bind fun a =>
          (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf (x.1, x.2.1) a)).bind fun b =>
            .done (admitA (x.1, x.2.1) a ∧ (b = true)))
        (fun p => p) (List.ofFn x.2.2))
    (hasQuota : ∀ y a, admitA y a →
      CofinalFormedSparseQuotaCm.Quota (ledgerOf y a).records (ledgerOf y a).count) :
    prob (fun x => admit x ∧
        Wave3GConcreteSparseStageCm.sparseBadFromPrefix pfx ledgerOf admitA x) ≤
      Wave3GConstantBatch.phasePrice .sparse * prob admit :=
  Wave3GConcreteSparseStageCm.sparseBadFromPrefix_bound
    pfx ledgerOf admitA admit beforeFits combinedFits admitCover faultCover hasQuota

theorem sparse_not_bad_isSome {E A : Type} {N n fuel : ℕ}
    (pfx : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (ledgerOf : E × (Fin n → E) → A → PrivateMixedDriverTailCm.Ledger N)
    (admitA : E × (Fin n → E) → A → Prop)
    (x : Seeded E n fuel)
    (a : A) (mid : List Bool)
    (hread : (pfx (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid))
    (hadmit : admitA (x.1, x.2.1) a)
    (hq : CofinalFormedSparseQuotaCm.Quota
      (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count)
    (hlen : Wave3GSparseFiniteLossCm.sparsePacketLen
        (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count ≤ mid.length)
    (hnot : ¬ Wave3GConcreteSparseStageCm.sparseBadFromPrefix pfx ledgerOf admitA x) :
    (DescendantExpandedSparseCm.sparseAnswer
      (ledgerOf (x.1, x.2.1) a).records hq.positive hq.fits
      (Wave3GSparseFiniteLossCm.streamOfBits
        (mid.take (Wave3GSparseFiniteLossCm.sparsePacketLen
          (ledgerOf (x.1, x.2.1) a).records (ledgerOf (x.1, x.2.1) a).count))) 0).isSome = true :=
  Wave3GConcreteSparseStageCm.not_sparseBad_isSome
    pfx ledgerOf admitA x a mid hread hadmit hq hlen hnot

end Wave3GConcreteAuxAndSparseWiringCm

#print axioms Wave3GConcreteAuxAndSparseWiringCm.auxFaultOf
#print axioms Wave3GConcreteAuxAndSparseWiringCm.auxiliary_phase_bound
#print axioms Wave3GConcreteAuxAndSparseWiringCm.not_auxFaultOf_unpack
#print axioms Wave3GConcreteAuxAndSparseWiringCm.sparse_phase_bound
#print axioms Wave3GConcreteAuxAndSparseWiringCm.sparse_not_bad_isSome
