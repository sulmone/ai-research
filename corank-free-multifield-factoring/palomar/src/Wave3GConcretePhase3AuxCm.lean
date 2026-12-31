/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteAuxSparseFaultCm
public import Wave3GNarrowBandDebitCm
public import Wave3GSetupLossCm

@[expose] public section

noncomputable section
namespace Wave3GConcretePhase3AuxCm

set_option autoImplicit false

open CofinalIdealWinningFloorCm (Seeded)
open KalaiCompositeRow (Classes)
open PrivateVirtualUniform (prob)

/-! ### `.auxiliary` phase: two-stage packaging

The Wide short-erasure stage and the Narrow multi-band stage are each bounded by
`1 / 20` of the admitted mass, and together they cover the auxiliary fault. -/

theorem auxiliary_two_stage_bound {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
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
  Wave3GConcreteAuxSparseFaultCm.auxiliary_phase_bound
    admit auxFault wideShort narrowMiss hCover hWide hNarrow

/-! ### Seeded form: Wide via `conditional_stage_seeded`, Narrow via
`multi_band_narrow_20_seeded` -/

theorem auxiliary_two_stage_bound_seeded {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    [Fintype (Classes u v)] [Nonempty (Classes u v)]
    {B ζ : ℚ} {before fresh : ℕ}
    {A : Type}
    (admit auxFault wideShort narrowMiss :
      Seeded (Classes u v)
        (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) (before + fresh) → Prop)
    (hCover : ∀ x, admit x → auxFault x → wideShort x ∨ narrowMiss x)
    (beforeW : Classes u v ×
        (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → Classes u v) →
        FairStoppedSuffix.Reader A)
    (stepW : Classes u v ×
        (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → Classes u v) →
        A → FairStoppedSuffix.Reader Bool)
    (admitA : Classes u v ×
        (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → Classes u v) →
        A → Prop)
    (beforeFitsW : ∀ y, (beforeW y).depth ≤ before + fresh)
    (combinedFitsW : ∀ y,
      ((beforeW y).bind fun a => (stepW y a).bind fun b =>
        FairStoppedSuffix.Reader.done (admitA y a ∧ (b = true))).depth ≤ before + fresh)
    (admitCoverW : ∀ x,
      CofinalIdealWinningFloorCm.readEvent
        (beforeW (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCoverW : ∀ x, admit x → wideShort x →
      CofinalIdealWinningFloorCm.readEvent
        ((beforeW (x.1, x.2.1)).bind fun a => (stepW (x.1, x.2.1) a).bind fun b =>
          FairStoppedSuffix.Reader.done (admitA (x.1, x.2.1) a ∧ (b = true)))
        (fun p => p) (List.ofFn x.2.2))
    (hWideMean : ∀ y a, admitA y a →
      (stepW y a).mean (fun b => PrivateVirtualUniform.indicator (b = true)) ≤ (1 / 20 : ℝ))
    {m : ℕ} (hm : m ≤ 24)
    (beforeN : Classes u v ×
        (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → Classes u v) →
        FairStoppedSuffix.Reader A)
    (rsN : Classes u v ×
        (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → Classes u v) →
        A → Fin m → FairStoppedSuffix.Reader Bool)
    (beforeFitsN : ∀ y, (beforeN y).depth ≤ before + fresh)
    (combinedFitsN : ∀ y,
      ((beforeN y).bind fun a =>
        (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN y a)).bind fun b =>
          FairStoppedSuffix.Reader.done (admitA y a ∧ (b = true))).depth ≤ before + fresh)
    (admitCoverN : ∀ x,
      CofinalIdealWinningFloorCm.readEvent
        (beforeN (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCoverN : ∀ x, admit x → narrowMiss x →
      CofinalIdealWinningFloorCm.readEvent
        ((beforeN (x.1, x.2.1)).bind fun a =>
          (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN (x.1, x.2.1) a)).bind fun b =>
            FairStoppedSuffix.Reader.done (admitA (x.1, x.2.1) a ∧ (b = true)))
        (fun p => p) (List.ofFn x.2.2))
    (hNarrowMean : ∀ y a, admitA y a → ∀ i,
      (rsN y a i).mean (fun b => PrivateVirtualUniform.indicator (b = true)) ≤ (1 / 480 : ℝ)) :
    prob (fun x => admit x ∧ auxFault x) ≤
      Wave3GConstantBatch.phasePrice .auxiliary * prob admit := by
  have hWide :
      prob (fun x => admit x ∧ wideShort x) ≤ (1 / 20 : ℝ) * prob admit :=
    Wave3GSetupLossCm.conditional_stage_seeded
      beforeW stepW admitA (fun _ _ b => b = true)
      admit wideShort (1 / 20 : ℝ) (by norm_num)
      beforeFitsW combinedFitsW admitCoverW faultCoverW hWideMean
  have hNarrow :
      prob (fun x => admit x ∧ narrowMiss x) ≤ (1 / 20 : ℝ) * prob admit :=
    Wave3GNarrowBandDebitCm.multi_band_narrow_20_seeded
      hm beforeN rsN admitA admit narrowMiss
      beforeFitsN combinedFitsN admitCoverN faultCoverN hNarrowMean
  exact auxiliary_two_stage_bound admit auxFault wideShort narrowMiss
    hCover hWide hNarrow

end Wave3GConcretePhase3AuxCm

#print axioms Wave3GConcretePhase3AuxCm.auxiliary_two_stage_bound
#print axioms Wave3GConcretePhase3AuxCm.auxiliary_two_stage_bound_seeded
