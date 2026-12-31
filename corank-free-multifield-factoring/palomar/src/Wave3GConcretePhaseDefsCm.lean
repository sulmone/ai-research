/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GOversampleCleanAdmissionCm
public import Wave3GMainMaskGeometryCm
public import Wave3GSharedUnitSpillCm
public import CofinalOversampleWordDepthCm
public import CofinalOddNarrowRunCm
public import CofinalOversampleMainTrimCm
public import WideActualFreshSetupGeometryCm
public import KalaiClassLaw
import all KalaiClassLaw

@[expose] public section

/-! Concrete oversampled admission setup (`before`, `fresh`, `mask`, `admit`, `spill`)
for `Wave3GFloorDataCm.IdealFloorData`, discharging the depth bound, admission mass
floor, and shared non-unit spill bound in one package. -/
noncomputable section
namespace Wave3GConcretePhaseDefsCm

open BitTape Filter Real IntegerInputScales
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (coefficient)
open RationalBandSpecsCm (value)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalProductionWordDepthCm (privateWordDepth)
open CofinalOversampleClosedReplayCm (finish)
open CofinalGuardedIdealFloorCm (priced)
open CofinalIdealWinningFloorCm (Seeded)
open KalaiClassLaw (Reduced cap)
open KalaiCompositeRow (Classes canonical)
open ReachedPrivatePlanAgreement (fixed)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenMainInputs (fieldHeight degree)
open PrivateVirtualUniform (prob)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 2500000

/-- Concrete admission + depth + spill bundle for a fixed `N = u * v`. -/
structure AdmittedSetup (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (pos : 0 < u * v) where
  before : ℕ
  fresh : ℕ
  mask : List Bool → Mask (u * v)
  depthFits :
    let cg := Link1AcceptedClosure.production_character_grh grh
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let fin := finish CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      column privateRates margin (u * v) k pos
    ∀ seed (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Reduced (u * v)),
      (fixed (priced (u := u) (v := v) (B privateRates) (ζ privateRates) rh cg fin seed) draws).depth ≤
        before + fresh
  admitFloor :
    let cg := Link1AcceptedClosure.production_character_grh grh
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates) before fresh mask
    (1 / 4 : ℝ) * exp (-((ζ privateRates : ℝ) / 32) * H (u * v)) ≤ prob admit
  spillBound :
    let cg := Link1AcceptedClosure.production_character_grh grh
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates) before fresh mask
    let spill : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) → Prop :=
      fun x => admit x ∧ ¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v)
    prob spill ≤ (3 / 50 : ℝ) * prob admit

/-- Eventually for every admissible, odd, rough `N = u * v`, the concrete
`AdmittedSetup` exists with `before`, `fresh`, `mask`, `depthFits`, `admitFloor`,
and `spillBound` all verified. -/
theorem admitted_setup_eventual (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g) (column privateRates : Parameters)
    (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ pos : 0 < u * v,
          Nonempty (AdmittedSetup rh grh column privateRates margin k pos) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨hlow, hfloorLo, hhigh, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hBcol : B column = value column.base := rfl
  have hZpriv : ζ privateRates = value privateRates.slack := rfl
  have hzSmall' : (ζ privateRates : ℝ) ≤ 1 / 4000 := by
    rw [hZpriv, privateSlack]; exact zSmall
  filter_upwards [
    Wave3GOversampleCleanAdmissionCm.floor rh grh hlow hfloorLo hhigh hbp hzp,
    Wave3GMainMaskGeometryCm.scales rh grh,
    Wave3GMainMaskGeometryCm.bands_and_units rh hlow hhigh,
    Wave3GSharedUnitSpillCm.shared_nonunit_spill rh cg hzp hzSmall']
    with N hFloor hScales hBands hSpill
  intro valid odd rough u v hu hv hN pos
  subst hN
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  obtain ⟨h64, hdn, hdim, hfit4, henv, hpad⟩ := hScales
  obtain ⟨hbaseFit, habove, hposRef, hunits⟩ := hBands rough
  let n := degree (u * v) - 2
  let M := fieldHeight (u * v)
  let fields := 1
  let built := WideLiteralFreshSeedCm.actual (u * v) n M
  have hgood : BitYBaseCalls.Coefficients (u * v) n built :=
    (WideActualFreshSetupGeometryCm.build (u * v) n M fields).1
  let before := privateWordDepth rh cg (u * v) (raw (u * v) (B privateRates) (ζ privateRates))
  let fresh := max (publicBudget k (u * v))
    (CofinalMainPoolAdmissionCm.field (u * v) n fields (B column)).depth
  let mask := Wave3GOversampleCleanAdmissionCm.cleanMask rh grh (u * v) n k fields
    odd hfit4 (B column) hgood .nil .nil
  have hpaid := CofinalOversampleWordDepthCm.paidReaderFits
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    column privateRates margin k n fields pos rh cg
  let seedObj := CofinalMainChildSampleAgreementCm.nativeSeed (u * v) n odd hfit4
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
    have hexp : -((ζ privateRates : ℝ) / 32 * H (u * v)) = -((ζ privateRates : ℝ) / 32) * H (u * v) := by
      ring
    rwa [hexp] at hf
  have hsp := hSpill odd rough u v rfl
    (CofinalPrivateOversampleAdmissionCm.admitted rh cg
      (B privateRates) (ζ privateRates) before fresh mask)
    hadmit
  exact ⟨{
    before := before
    fresh := fresh
    mask := mask
    depthFits := fun seed draws => (hpaid.2 seed draws).2.2
    admitFloor := hadmit
    spillBound := hsp
  }⟩

end Wave3GConcretePhaseDefsCm

#print axioms Wave3GConcretePhaseDefsCm.admitted_setup_eventual
