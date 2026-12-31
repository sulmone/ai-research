/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcretePhaseDefsCm
public import Wave3GConcreteRoomBoundsCm
public import Wave3GConcretePrivCapCm
public import Wave3GConcreteSpillReductionCm

@[expose] public section

/-! Concrete admission setup preserving the exact definitional equalities of
`before`, `fresh`, and `mask`, together with the geometric/scale witnesses and
the combined `(3 / 50)` non-unit + early-fibre spill bound. -/
noncomputable section
namespace Wave3GConcreteAdmittedUnpackCm

open Filter Real IntegerInputScales
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open KalaiCompositeRow (Classes canonical)
open PrivateVirtualUniform (prob)
open Wave3GConcretePhaseDefsCm (AdmittedSetup)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 2500000

/-- Concrete admission setup with the exact definitional equalities of
`before`, `fresh`, `mask` retained, plus the geometric/scale witnesses and the
combined non-unit + early-fibre spill bound. -/
structure ConcreteSetup (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v) where
  h64 : 64 ≤ (u * v).size
  hdn : (Wave3GPrivateTenMainInputs.degree (u * v) - 2) + 2 =
    Wave3GPrivateTenMainInputs.degree (u * v)
  hdim : (Wave3GPrivateTenMainInputs.degree (u * v) - 2) + 2 ≤ (u * v).size
  hfit4 : 4 ≤ Wave3GPrivateTenMainInputs.fieldHeight (u * v)
  henv : 0 < FifthIncoming.envSize (Wave3GPrivateTenMainInputs.fieldHeight (u * v))
  hgood : BitYBaseCalls.Coefficients (u * v)
    (Wave3GPrivateTenMainInputs.degree (u * v) - 2)
    (WideLiteralFreshSeedCm.actual (u * v)
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2)
      (Wave3GPrivateTenMainInputs.fieldHeight (u * v)))
  toAdmitted : AdmittedSetup rh grh column privateRates margin k pos
  before_eq : toAdmitted.before =
    CofinalProductionWordDepthCm.privateWordDepth rh
      (Link1AcceptedClosure.production_character_grh grh) (u * v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v)
        (CofinalPrivateSizeRatesCm.B privateRates)
        (CofinalPrivateSizeRatesCm.ζ privateRates))
  fresh_eq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    toAdmitted.fresh = max (CofinalScheduleBudgetSplitCm.publicBudget k (u * v))
      (CofinalMainPoolAdmissionCm.field (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1
        (CofinalPrivateSizeRatesCm.B column)).depth
  mask_eq : letI : NeZero (u * v) := ⟨pos.ne'⟩
    toAdmitted.mask = Wave3GOversampleCleanAdmissionCm.cleanMask rh grh (u * v)
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) k 1 odd hfit4
      (CofinalPrivateSizeRatesCm.B column) hgood .nil .nil
  combinedSpill :
    let cg := Link1AcceptedClosure.production_character_grh grh
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates) toAdmitted.before toAdmitted.fresh toAdmitted.mask
    prob (fun x => admit x ∧
      (¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v) ∨
        ∃ i, ∃ T, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧
          ¬ IsUnit ((canonical T).norm : RamifiedTranslation.A u v))) ≤
      (3 / 50 : ℝ) * prob admit

/-- Eventually for every admissible, odd, rough `N = u * v`, a `ConcreteSetup`
exists with all witnesses and definitional equalities verified. -/
theorem concrete_setup_eventual (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g) (column privateRates : Parameters)
    (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          Nonempty (ConcreteSetup rh grh column privateRates margin k odd pos) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨hlow, hfloorLo, hhigh, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hBcol : B column = value column.base := rfl
  have hZpriv : ζ privateRates = value privateRates.slack := rfl
  have hzSmall' : (ζ privateRates : ℝ) ≤ 1 / 4000 := by
    rw [hZpriv, privateSlack]; exact zSmall
  have hprivCap : (B privateRates : ℝ) < 1 :=
    Wave3GConcretePrivCapCm.privCap_lt_one privateRates z k zp hclock
  filter_upwards [
    Wave3GOversampleCleanAdmissionCm.floor rh grh hlow hfloorLo hhigh hbp hzp,
    Wave3GMainMaskGeometryCm.scales rh grh,
    Wave3GMainMaskGeometryCm.bands_and_units rh hlow hhigh,
    Wave3GSharedUnitSpillCm.shared_nonunit_spill rh cg hzp hzSmall',
    Wave3GConcreteRoomBoundsCm.room_spill_eventual rh grh room column privateRates z zp zSmall
      colEq privateSlack marginBase hprivCap]
    with N hFloor hScales hBands hSpill hRoomSpill
  intro valid odd rough u v hu hv hN oddN pos
  subst hN
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  obtain ⟨h64, hdn, hdim, hfit4, henv, hpad⟩ := hScales
  obtain ⟨hbaseFit, habove, hposRef, hunits⟩ := hBands rough
  let n := Wave3GPrivateTenMainInputs.degree (u * v) - 2
  let M := Wave3GPrivateTenMainInputs.fieldHeight (u * v)
  let fields := 1
  let built := WideLiteralFreshSeedCm.actual (u * v) n M
  have hgood : BitYBaseCalls.Coefficients (u * v) n built :=
    (WideActualFreshSetupGeometryCm.build (u * v) n M fields).1
  let before := CofinalProductionWordDepthCm.privateWordDepth rh cg (u * v)
    (Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates))
  let fresh := max (CofinalScheduleBudgetSplitCm.publicBudget k (u * v))
    (CofinalMainPoolAdmissionCm.field (u * v) n fields (B column)).depth
  let mask := Wave3GOversampleCleanAdmissionCm.cleanMask rh grh (u * v) n k fields
    oddN hfit4 (B column) hgood .nil .nil
  have hpaid := CofinalOversampleWordDepthCm.paidReaderFits
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    column privateRates margin k n fields pos rh cg
  let seedObj := CofinalMainChildSampleAgreementCm.nativeSeed (u * v) n oddN hfit4
  have hunits' : ∀ (i : Wave3GPrivateTenBoxes.Bin (u * v)) p,
      p ∈ Wave3GPrivateTenReachedErasure.band i →
      ∀ Q ∈ FifthIncoming.fieldPrimes M,
      ∀ r ∈ FifthIncoming.offsets M,
      ∀ a ∈ FifthOwnRationalPopulation.points (FifthOwnRationalPopulation.rationalCutoff (u * v)) M
        (Wave3GPrivateTenMainInputs.width (u * v) (B column)
          (MainRoutedSchedule.levelBits (u * v) (Wave3GMainRoute10.route10 i.1))) p Q r,
      IsCoprime
        (FieldIncidences.evaluation (seedObj.base.form Q r) a)
        (FifthSourceUnit.step Q r a) :=
    fun i p hp Q hQ r hr a ha =>
      hunits i p hp seedObj.base seedObj.irreducible seedObj.monic seedObj.degree
        Q hQ r hr a ha
  have hadmit : (1 / 4 : ℝ) * exp (-((ζ privateRates : ℝ) / 32) * H (u * v)) ≤
      prob (CofinalPrivateOversampleAdmissionCm.admitted rh cg
        (B privateRates) (ζ privateRates) before fresh mask) := by
    have hf := hFloor valid u v rfl n k fields fresh h64 hdn hdim hfit4 henv
      hgood .nil .nil hbaseFit habove hposRef hunits' hpaid.1 (u * v).size hpad
    have hexp : -((ζ privateRates : ℝ) / 32 * H (u * v)) =
        -((ζ privateRates : ℝ) / 32) * H (u * v) := by ring
    rwa [hexp] at hf
  have hsp := hSpill odd rough u v rfl
    (CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates) before fresh mask)
    hadmit
  have hcomb := hRoomSpill odd rough u v rfl
    (CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates) before fresh mask)
    hadmit
  exact ⟨{
    h64 := h64
    hdn := hdn
    hdim := hdim
    hfit4 := hfit4
    henv := henv
    hgood := hgood
    toAdmitted := {
      before := before
      fresh := fresh
      mask := mask
      depthFits := fun seed draws => (hpaid.2 seed draws).2.2
      admitFloor := hadmit
      spillBound := hsp
    }
    before_eq := rfl
    fresh_eq := rfl
    mask_eq := rfl
    combinedSpill := hcomb
  }⟩

/-- Master eventual floor reduction from `ConcreteSetup`, where the witness
receives the full `ConcreteSetup` (with `before_eq`, `fresh_eq`, `mask_eq`
available). -/
theorem idealFloorData_of_concrete_setup
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g) (column privateRates : Parameters)
    (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    (C : CofinalPublicWinningTailCm.Checked)
    (witness : ∀ᶠ N : ℕ in atTop,
      BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
      u.Coprime (3 * v) → ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
      ∀ s : ConcreteSetup rh grh column privateRates margin k odd pos,
        ∃ (budget : ℕ)
          (P : Wave3GPhaseFaultsCm.PhasePredicates (u := u) (v := v)
            (raw := Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates))
            (fuel := s.toAdmitted.before + s.toAdmitted.fresh)),
          let cg := Link1AcceptedClosure.production_character_grh grh
          let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
            (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
          prob (fun x => admit x ∧ P.setupBad x) ≤
              Wave3GConstantBatch.phasePrice .setup * prob admit ∧
          prob (fun x => admit x ∧ P.cascadeBad x) ≤
              Wave3GConstantBatch.phasePrice .cascade * prob admit ∧
          prob (fun x => admit x ∧ P.auxBad x) ≤
              Wave3GConstantBatch.phasePrice .auxiliary * prob admit ∧
          prob (fun x => admit x ∧ P.sparseBad x) ≤
              Wave3GConstantBatch.phasePrice .sparse * prob admit ∧
          (letI : NeZero (u * v) := ⟨pos.ne'⟩
           let nativeFault := CofinalOversampleProductionObservedCm.failed
             column privateRates margin k pos rh cg
             (fuel := s.toAdmitted.before + s.toAdmitted.fresh)
           ∀ x, admit x → (∃ p, nativeFault p x) →
             ¬ P.setupBad x → ¬ P.cascadeBad x → ¬ P.auxBad x → ¬ P.sparseBad x →
             IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v) →
             (∀ i, ∀ T : Classes u v, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 →
               IsUnit ((canonical T).norm : RamifiedTranslation.A u v)) →
             Nonempty (Wave3GRealizedCRTViewCm.FibrePackage C privateRates
               (CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) budget
               (Wave3GActualStoreCm.actualStore column privateRates margin k pos rh cg)
               (Wave3GFloorReductionCm.admitOn rh cg (B privateRates) (ζ privateRates)
                 s.toAdmitted.fresh s.toAdmitted.mask)
               x.1 (KalaiCompositeAmbient.endpointClasses x.1 x.2.1) (List.ofFn x.2.2)))) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        u.Coprime (3 * v) → ∀ pos : 0 < u * v,
          let cg := Link1AcceptedClosure.production_character_grh grh
          letI : NeZero (u * v) := ⟨pos.ne'⟩
          letI : Nonempty (KalaiClassLaw.Reduced (u * v)) :=
            KalaiClassLaw.nonempty_reduced pos
          ∃ (before fresh budget : ℕ) (mask : List Bool → Wave3GPrivateTenMask.Mask (u * v))
            (crt : CofinalGuardedIdealCRTCm.View u v
              (Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates))
              (before + fresh) budget)
            (spill : CofinalIdealWinningFloorCm.Seeded (Classes u v)
              (Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates))
              (before + fresh) → Prop)
            (fault : BatchStageTraceCm.Phase →
              CofinalIdealWinningFloorCm.Seeded (Classes u v)
                (Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates))
                (before + fresh) → Prop),
            let finish := CofinalOversampleClosedReplayCm.finish
              CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
              column privateRates margin (u * v) k pos
            let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
              (B privateRates) (ζ privateRates) before fresh mask
            let nativeFault := CofinalOversampleProductionObservedCm.failed
              column privateRates margin k pos rh cg (fuel := before + fresh)
            (∀ seed (draws : Fin (Wave3GPrivateTenCenteredVisit.raw (u * v)
                (B privateRates) (ζ privateRates)) → KalaiClassLaw.Reduced (u * v)),
              (ReachedPrivatePlanAgreement.fixed
                (CofinalGuardedIdealFloorCm.priced (u := u) (v := v)
                  (B privateRates) (ζ privateRates) rh cg finish seed)
                draws).depth ≤ before + fresh) ∧
            (1 / 4 : ℝ) * exp (-((ζ privateRates : ℝ) / 32) * H (u * v)) ≤ prob admit ∧
            (∀ x, (∃ p, nativeFault p x) → ∃ p, fault p x) ∧
            (∀ x, fault .reconstruction x → ∃ p, nativeFault p x) ∧
            (∀ p, p ≠ .reconstruction →
              prob (fun x => admit x ∧ fault p x) ≤
                Wave3GConstantBatch.phasePrice p * prob admit) ∧
            (∀ x, crt.admitted x → admit x) ∧
            prob spill ≤ (3 / 50 : ℝ) * prob admit ∧
            (∀ x, admit x ∧ fault .reconstruction x → crt.admitted x ∨ spill x) ∧
            (∀ x, crt.returned x →
              CofinalOversampleProductionObservedCm.earlyPrivateWinner privateRates rh cg x ∨
              CofinalOversampleProductionObservedCm.returnedWinner
                column privateRates margin k pos rh cg x) := by
  have hconc := concrete_setup_eventual rh grh room column privateRates z margin k
    zp zSmall colEq privateSlack marginBase hclock
  filter_upwards [hconc, witness] with N hconcN hwitN
  intro valid odd rough u v hu hv hN cop pos
  have hodd : Odd (u * v) := hN ▸ odd
  obtain ⟨s⟩ := hconcN valid odd rough u v hN hodd pos
  obtain ⟨budget, P, hSetup, hCascade, hAux, hSparse, golden⟩ :=
    hwitN valid odd rough u v hN cop hodd pos s
  exact Wave3GConcreteSpillReductionCm.floor_data_of_non_early_bridge
    C rh grh column privateRates margin k pos s.toAdmitted budget P
    hSetup hCascade hAux hSparse s.combinedSpill golden

end Wave3GConcreteAdmittedUnpackCm

#print axioms Wave3GConcreteAdmittedUnpackCm.concrete_setup_eventual
#print axioms Wave3GConcreteAdmittedUnpackCm.idealFloorData_of_concrete_setup
