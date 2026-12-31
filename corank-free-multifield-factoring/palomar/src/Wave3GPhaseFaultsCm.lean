/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSetupLossCm
public import Wave3GCascadeAndSparseLossCm
public import Wave3GAuxiliaryLossCm
public import Wave3GSparseQuotaInstCm
public import Wave3GConstantBatch

@[expose] public section

noncomputable section
namespace Wave3GPhaseFaultsCm

set_option autoImplicit false

open CofinalIdealWinningFloorCm (Seeded)
open KalaiCompositeRow (Classes)
open BatchStageTraceCm (Phase)
open PrivateVirtualUniform (prob)

/-! ### Phase predicates and fault dispatch -/

structure PhasePredicates {u v raw fuel : ℕ} [Fact (2 < u)] [Fact (2 < v)] where
  setupBad : Seeded (Classes u v) raw fuel → Prop
  cascadeBad : Seeded (Classes u v) raw fuel → Prop
  auxBad : Seeded (Classes u v) raw fuel → Prop
  sparseBad : Seeded (Classes u v) raw fuel → Prop

def toFault {u v raw fuel : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (P : PhasePredicates (u := u) (v := v) (raw := raw) (fuel := fuel))
    (nativeFault : Phase → Seeded (Classes u v) raw fuel → Prop) :
    Phase → Seeded (Classes u v) raw fuel → Prop
  | .setup => P.setupBad
  | .cascade => P.cascadeBad
  | .auxiliary => P.auxBad
  | .sparse => P.sparseBad
  | .reconstruction => fun x =>
      (∃ p, nativeFault p x) ∧
        ¬ P.setupBad x ∧ ¬ P.cascadeBad x ∧ ¬ P.auxBad x ∧ ¬ P.sparseBad x

theorem priority_cover {u v raw fuel : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (P : PhasePredicates (u := u) (v := v) (raw := raw) (fuel := fuel))
    (nativeFault : Phase → Seeded (Classes u v) raw fuel → Prop)
    (x : Seeded (Classes u v) raw fuel) :
    (∃ p, nativeFault p x) → ∃ p, toFault P nativeFault p x := by
  classical
  intro h
  by_cases hs : P.setupBad x
  · exact ⟨.setup, hs⟩
  · by_cases hc : P.cascadeBad x
    · exact ⟨.cascade, hc⟩
    · by_cases ha : P.auxBad x
      · exact ⟨.auxiliary, ha⟩
      · by_cases hsp : P.sparseBad x
        · exact ⟨.sparse, hsp⟩
        · exact ⟨.reconstruction, h, hs, hc, ha, hsp⟩

theorem recon_sub {u v raw fuel : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (P : PhasePredicates (u := u) (v := v) (raw := raw) (fuel := fuel))
    (nativeFault : Phase → Seeded (Classes u v) raw fuel → Prop)
    (x : Seeded (Classes u v) raw fuel) :
    toFault P nativeFault .reconstruction x → ∃ p, nativeFault p x := by
  intro h
  exact h.1

theorem all_earlier_phases {u v raw fuel : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (P : PhasePredicates (u := u) (v := v) (raw := raw) (fuel := fuel))
    (nativeFault : Phase → Seeded (Classes u v) raw fuel → Prop)
    (admit : Seeded (Classes u v) raw fuel → Prop)
    (hSetup :
      prob (fun x => admit x ∧ P.setupBad x) ≤
        Wave3GConstantBatch.phasePrice .setup * prob admit)
    (hCascade :
      prob (fun x => admit x ∧ P.cascadeBad x) ≤
        Wave3GConstantBatch.phasePrice .cascade * prob admit)
    (hAux :
      prob (fun x => admit x ∧ P.auxBad x) ≤
        Wave3GConstantBatch.phasePrice .auxiliary * prob admit)
    (hSparse :
      prob (fun x => admit x ∧ P.sparseBad x) ≤
        Wave3GConstantBatch.phasePrice .sparse * prob admit) :
    ∀ p, p ≠ .reconstruction →
      prob (fun x => admit x ∧ toFault P nativeFault p x) ≤
        Wave3GConstantBatch.phasePrice p * prob admit := by
  intro p hp
  cases p with
  | setup => simpa [toFault] using hSetup
  | cascade => simpa [toFault] using hCascade
  | auxiliary => simpa [toFault] using hAux
  | sparse => simpa [toFault] using hSparse
  | reconstruction => exact False.elim (hp rfl)

/-! ### Wrappers for the four pre-reconstruction phase bounds -/

theorem setup_bound {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    [Fintype (Classes u v)] [Nonempty (Classes u v)]
    {B ζ : ℚ} {before fresh : ℕ}
    (admit setupFault eMainPool eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe :
      Seeded (Classes u v) (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) (before + fresh) → Prop)
    (hCover : ∀ x, admit x → setupFault x →
      eMainPool x ∨ eMainProbe x ∨ eGroupedPool x ∨ eGroupedProbe x ∨ eWidePool x ∨ eWideProbe x)
    (h1 : prob (fun x => admit x ∧ eMainPool x) ≤ (1 / 50 : ℝ) * prob admit)
    (h2 : prob (fun x => admit x ∧ eMainProbe x) ≤ (1 / 64 : ℝ) * prob admit)
    (h3 : prob (fun x => admit x ∧ eGroupedPool x) ≤ (1 / 100 : ℝ) * prob admit)
    (h4 : prob (fun x => admit x ∧ eGroupedProbe x) ≤ (1 / 64 : ℝ) * prob admit)
    (h5 : prob (fun x => admit x ∧ eWidePool x) ≤ (1 / 100 : ℝ) * prob admit)
    (h6 : prob (fun x => admit x ∧ eWideProbe x) ≤ (1 / 64 : ℝ) * prob admit) :
    prob (fun x => admit x ∧ setupFault x) ≤
      Wave3GConstantBatch.phasePrice .setup * prob admit :=
  Wave3GSetupLossCm.setup_relative
    admit setupFault eMainPool eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe
    hCover h1 h2 h3 h4 h5 h6

theorem cascade_bound
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {B ζ : ℚ} (bp : (0 : ℝ) < B) (zp : (0 : ℝ) < ζ)
    (zSmall : (ζ : ℝ) ≤ 1 / 4000)
    (rawSmall : (Wave3GPrivateTenCenteredVisit.rawRate B ζ : ℝ) < 3) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N →
      ∀ {k before fresh : ℕ} {A : Type*}
        (prefixReader :
          KalaiCompositeRow.Classes u v ×
            (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → KalaiCompositeRow.Classes u v) →
            FairStoppedSuffix.Reader A)
        (next :
          KalaiCompositeRow.Classes u v ×
            (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) → KalaiCompositeRow.Classes u v) →
            A → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
        (admit cascadeFault :
          Seeded (KalaiCompositeRow.Classes u v)
            (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) (before + fresh) → Prop),
        (∀ (I : KalaiClassLaw.Reduced (u * v))
          (draws : Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) →
            KalaiClassLaw.Reduced (u * v)),
          (CofinalPrivateScreenDebitCm.missing rh cg I draws).depth ≤ before) →
        (∀ y, (prefixReader y).depth ≤ before) →
        (∀ y a j, next y a = some j → Wave3GScreenAndPoolLossCm.EligiblePaid j fresh) →
        (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * IntegerInputScales.H (u * v)) ≤
          prob admit →
        (∀ x, admit x → cascadeFault x →
          CofinalIdealWinningFloorCm.readEvent
            (CofinalPrivateScreenDebitCm.missing rh cg
              (KalaiCompositeRow.classEquiv.symm x.1)
              (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
            (fun flag => flag = true) (List.ofFn x.2.2) ∨
          Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh
            ((x.1, x.2.1), x.2.2)) →
        prob (fun x => admit x ∧ cascadeFault x) ≤
          Wave3GConstantBatch.phasePrice .cascade * prob admit :=
  Wave3GCascadeAndSparseLossCm.cascade_relative rh cg bp zp zSmall rawSmall

theorem auxiliary_bound {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    [Fintype (Classes u v)] [Nonempty (Classes u v)]
    {B ζ : ℚ} {before fresh : ℕ}
    (admit auxFault wideShort narrowMiss :
      Seeded (Classes u v) (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) (before + fresh) → Prop)
    (hCover : ∀ x, admit x → auxFault x → wideShort x ∨ narrowMiss x)
    (hWide :
      prob (fun x => admit x ∧ wideShort x) ≤ (1 / 20 : ℝ) * prob admit)
    (hNarrow :
      prob (fun x => admit x ∧ narrowMiss x) ≤ (1 / 20 : ℝ) * prob admit) :
    prob (fun x => admit x ∧ auxFault x) ≤
      Wave3GConstantBatch.phasePrice .auxiliary * prob admit :=
  Wave3GAuxiliaryLossCm.auxiliary_relative
    admit auxFault wideShort narrowMiss hCover hWide hNarrow

theorem sparse_bound {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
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
      Seeded (Classes u v) (Wave3GPrivateTenCenteredVisit.raw (u * v) B ζ) (before + fresh) → Prop)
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
  Wave3GSparseQuotaInstCm.sparse_relative_seeded
    pfx ledgerOf admitA admit sparseFault
    beforeFits combinedFits admitCover faultCover hasQuota

end Wave3GPhaseFaultsCm

#print axioms Wave3GPhaseFaultsCm.priority_cover
#print axioms Wave3GPhaseFaultsCm.recon_sub
#print axioms Wave3GPhaseFaultsCm.all_earlier_phases
#print axioms Wave3GPhaseFaultsCm.setup_bound
#print axioms Wave3GPhaseFaultsCm.cascade_bound
#print axioms Wave3GPhaseFaultsCm.auxiliary_bound
#print axioms Wave3GPhaseFaultsCm.sparse_bound
