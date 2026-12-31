/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPhaseFaultsCm
public import Wave3GNarrowBandDebitCm
public import Wave3GSparseQuotaInstCm
public import Wave3GSetupLossCm
public import Wave3GWideScheduleTailCm
public import Wave3GConstantBatch

@[expose] public section

noncomputable section
namespace Wave3GConcreteAuxSparseFaultCm

set_option autoImplicit false

open CofinalIdealWinningFloorCm (Seeded)
open KalaiCompositeRow (Classes)
open PrivateVirtualUniform (prob)

/-! ### `.auxiliary` phase: Wide short-erasure + Narrow multi-band -/

theorem auxiliary_phase_bound {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    [Fintype (Classes u v)] [Nonempty (Classes u v)]
    {B ζ : ℚ} {before fresh : ℕ}
    (admit auxFault wideShort narrowMiss :
      Seeded (Classes u v)
        (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) (before + fresh) → Prop)
    (hCover : ∀ x, admit x → auxFault x → wideShort x ∨ narrowMiss x)
    (hWide :
      prob (fun x => admit x ∧ wideShort x) ≤ (1 / 20 : ℝ) * prob admit)
    (hNarrow :
      prob (fun x => admit x ∧ narrowMiss x) ≤ (1 / 20 : ℝ) * prob admit) :
    prob (fun x => admit x ∧ auxFault x) ≤
      Wave3GConstantBatch.phasePrice .auxiliary * prob admit :=
  Wave3GPhaseFaultsCm.auxiliary_bound admit auxFault wideShort narrowMiss
    hCover hWide hNarrow

/-! ### `.sparse` phase: quota from accepted books -/

theorem sparse_phase_bound {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    [Fintype (Classes u v)] [Nonempty (Classes u v)]
    {B ζ : ℚ} {before fresh : ℕ} {A : Type}
    (pfx :
      Classes u v ×
        (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → Classes u v) →
        FairStoppedSuffix.Reader A)
    (ledgerOf :
      Classes u v ×
        (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → Classes u v) →
        A → PrivateMixedDriverTailCm.Ledger (u * v))
    (admitA :
      Classes u v ×
        (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → Classes u v) →
        A → Prop)
    (admit sparseFault :
      Seeded (Classes u v)
        (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) (before + fresh) → Prop)
    (beforeFits : ∀ y, (pfx y).depth ≤ before + fresh)
    (combinedFits : ∀ y,
      ((pfx y).bind fun a =>
        (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf y a)).bind fun b =>
          FairStoppedSuffix.Reader.done (admitA y a ∧ (b = true))).depth ≤ before + fresh)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent
        (pfx (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCover : ∀ x, admit x → sparseFault x →
      CofinalIdealWinningFloorCm.readEvent
        ((pfx (x.1, x.2.1)).bind fun a =>
          (Wave3GSparseQuotaInstCm.sparseStepReader (ledgerOf (x.1, x.2.1) a)).bind fun b =>
            FairStoppedSuffix.Reader.done (admitA (x.1, x.2.1) a ∧ (b = true)))
        (fun p => p) (List.ofFn x.2.2))
    (hasQuota : ∀ y a, admitA y a →
      CofinalFormedSparseQuotaCm.Quota (ledgerOf y a).records (ledgerOf y a).count) :
    prob (fun x => admit x ∧ sparseFault x) ≤
      Wave3GConstantBatch.phasePrice .sparse * prob admit :=
  Wave3GPhaseFaultsCm.sparse_bound pfx ledgerOf admitA admit sparseFault
    beforeFits combinedFits admitCover faultCover hasQuota

end Wave3GConcreteAuxSparseFaultCm

#print axioms Wave3GConcreteAuxSparseFaultCm.auxiliary_phase_bound
#print axioms Wave3GConcreteAuxSparseFaultCm.sparse_phase_bound
