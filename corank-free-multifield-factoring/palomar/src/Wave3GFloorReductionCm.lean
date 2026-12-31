/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcretePhaseDefsCm
public import Wave3GPhaseFaultsCm
public import Wave3GRealizedCRTViewCm
public import Wave3GActualStoreCm

@[expose] public section

/-! Reduces `Wave3GFloorDataCm.FloorData` (with zero `sorry`) to an `AdmittedSetup`
together with the four pre-reconstruction phase bounds and the golden-path
`FibrePackage` bridge on admitted, unit-norm, non-fault samples. -/
noncomputable section
namespace Wave3GFloorReductionCm

open BitTape Filter Real IntegerInputScales
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalOversampleProductionObservedCm (checked failed earlyPrivateWinner returnedWinner)
open CofinalIdealWinningFloorCm (Seeded)
open KalaiCompositeRow (Classes canonical)
open KalaiCompositeAmbient (endpointClasses)
open ReachedCRTAdaptiveReblockCm (Draws)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open PrivateVirtualUniform (prob)
open BatchStageTraceCm (Phase)
open Wave3GConcretePhaseDefsCm (AdmittedSetup)
open Wave3GPhaseFaultsCm (PhasePredicates toFault priority_cover recon_sub all_earlier_phases)
open Wave3GRealizedCRTViewCm (FibrePackage realizedView crt_inside crt_ready crt_replay)
open Wave3GActualStoreCm (actualStore actualStore_flagWins)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 600000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

/-- Word-level form of `CofinalPrivateOversampleAdmissionCm.admitted`. -/
def admitOn (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (Bpriv ζ : ℚ) (fresh : ℕ) (mask : List Bool → Mask (u * v))
    (start : Classes u v) (draws : Draws u v (raw (u * v) Bpriv ζ)) (a : List Bool) : Prop :=
  ∃ (res : CofinalIdealPrivatePrefixCm.Result) (tail : List Bool),
    (CofinalChronologicalCleanAdmissionCm.screen_prefix rh cg (Fin.cons start draws)).read a =
      some (res, tail) ∧
    CofinalPrivateOversampleAdmissionCm.hit Bpriv ζ (mask (tail.take fresh)) (Fin.cons start draws)

/-- Complete reduction of `Wave3GFloorDataCm.FloorData` to `AdmittedSetup`,
the 4 earlier phase bounds, and the golden-path `FibrePackage` bridge. -/
theorem floor_data_of_bridge
    (C : CofinalPublicWinningTailCm.Checked)
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (setup : AdmittedSetup rh grh column privateRates margin k pos)
    (budget : ℕ)
    (P : PhasePredicates (u := u) (v := v)
      (raw := raw (u * v) (B privateRates) (ζ privateRates)) (fuel := setup.before + setup.fresh))
    (hSetup :
      let cg := Link1AcceptedClosure.production_character_grh grh
      let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) setup.before setup.fresh setup.mask
      prob (fun x => admit x ∧ P.setupBad x) ≤ Wave3GConstantBatch.phasePrice .setup * prob admit)
    (hCascade :
      let cg := Link1AcceptedClosure.production_character_grh grh
      let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) setup.before setup.fresh setup.mask
      prob (fun x => admit x ∧ P.cascadeBad x) ≤ Wave3GConstantBatch.phasePrice .cascade * prob admit)
    (hAux :
      let cg := Link1AcceptedClosure.production_character_grh grh
      let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) setup.before setup.fresh setup.mask
      prob (fun x => admit x ∧ P.auxBad x) ≤ Wave3GConstantBatch.phasePrice .auxiliary * prob admit)
    (hSparse :
      let cg := Link1AcceptedClosure.production_character_grh grh
      let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) setup.before setup.fresh setup.mask
      prob (fun x => admit x ∧ P.sparseBad x) ≤ Wave3GConstantBatch.phasePrice .sparse * prob admit)
    (golden :
      let cg := Link1AcceptedClosure.production_character_grh grh
      letI : NeZero (u * v) := ⟨pos.ne'⟩
      let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) setup.before setup.fresh setup.mask
      let nativeFault := failed column privateRates margin k pos rh cg
        (fuel := setup.before + setup.fresh)
      ∀ x, admit x → (∃ p, nativeFault p x) →
        ¬ P.setupBad x → ¬ P.cascadeBad x → ¬ P.auxBad x → ¬ P.sparseBad x →
        IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v) →
        Nonempty (FibrePackage C privateRates (publicBudget k (u * v)) budget
          (actualStore column privateRates margin k pos rh cg)
          (admitOn rh cg (B privateRates) (ζ privateRates) setup.fresh setup.mask)
          x.1 (endpointClasses x.1 x.2.1) (List.ofFn x.2.2))) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    letI : Nonempty (KalaiClassLaw.Reduced (u * v)) := KalaiClassLaw.nonempty_reduced pos
    ∃ (before fresh budget : ℕ) (mask : List Bool → Mask (u * v))
      (crt : CofinalGuardedIdealCRTCm.View u v (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) budget)
      (spill : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) → Prop)
      (fault : Phase → Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) → Prop),
      let finish := CofinalOversampleClosedReplayCm.finish
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        column privateRates margin (u * v) k pos
      let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) before fresh mask
      let nativeFault := failed column privateRates margin k pos rh cg (fuel := before + fresh)
      (∀ seed (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → KalaiClassLaw.Reduced (u * v)),
        (ReachedPrivatePlanAgreement.fixed
          (CofinalGuardedIdealFloorCm.priced (u := u) (v := v) (B privateRates) (ζ privateRates) rh cg finish seed)
          draws).depth ≤ before + fresh) ∧
      (1 / 4 : ℝ) * exp (-((ζ privateRates : ℝ) / 32) * H (u * v)) ≤ prob admit ∧
      (∀ x, (∃ p, nativeFault p x) → ∃ p, fault p x) ∧
      (∀ x, fault .reconstruction x → ∃ p, nativeFault p x) ∧
      (∀ p, p ≠ .reconstruction → prob (fun x => admit x ∧ fault p x) ≤ Wave3GConstantBatch.phasePrice p * prob admit) ∧
      (∀ x, crt.admitted x → admit x) ∧
      prob spill ≤ (3 / 50 : ℝ) * prob admit ∧
      (∀ x, admit x ∧ fault .reconstruction x → crt.admitted x ∨ spill x) ∧
      (∀ x, crt.returned x → earlyPrivateWinner privateRates rh cg x ∨
        returnedWinner column privateRates margin k pos rh cg x) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
    (B privateRates) (ζ privateRates) setup.before setup.fresh setup.mask
  let nativeFault := failed column privateRates margin k pos rh cg
    (fuel := setup.before + setup.fresh)
  let fault := toFault P nativeFault
  let spill : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (setup.before + setup.fresh) → Prop :=
    fun x => admit x ∧ ¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v)
  let crt := realizedView C privateRates (publicBudget k (u * v))
    setup.before setup.fresh budget
    (actualStore column privateRates margin k pos rh cg)
    (admitOn rh cg (B privateRates) (ζ privateRates) setup.fresh setup.mask)
  refine ⟨setup.before, setup.fresh, budget, setup.mask, crt, spill, fault,
    setup.depthFits, setup.admitFloor,
    priority_cover P nativeFault,
    recon_sub P nativeFault,
    all_earlier_phases P nativeFault admit hSetup hCascade hAux hSparse,
    crt_inside C privateRates (publicBudget k (u * v)) setup.before setup.fresh budget
      (actualStore column privateRates margin k pos rh cg)
      admit (admitOn rh cg (B privateRates) (ζ privateRates) setup.fresh setup.mask)
      (fun _ hx => hx),
    setup.spillBound,
    ?_,
    crt_replay C column privateRates margin k pos rh cg
      (publicBudget k (u * v)) setup.before setup.fresh budget
      (actualStore column privateRates margin k pos rh cg)
      (admitOn rh cg (B privateRates) (ζ privateRates) setup.fresh setup.mask)
      (actualStore_flagWins column privateRates margin k pos rh cg)⟩
  intro x ⟨hadmit, hrecon⟩
  by_cases hunit : IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v)
  · exact Or.inl (crt_ready C privateRates (publicBudget k (u * v))
      setup.before setup.fresh budget
      (actualStore column privateRates margin k pos rh cg)
      (admitOn rh cg (B privateRates) (ζ privateRates) setup.fresh setup.mask)
      x (golden x hadmit hrecon.1 hrecon.2.1 hrecon.2.2.1 hrecon.2.2.2.1 hrecon.2.2.2.2 hunit))
  · exact Or.inr ⟨hadmit, hunit⟩

end Wave3GFloorReductionCm

#print axioms Wave3GFloorReductionCm.floor_data_of_bridge
