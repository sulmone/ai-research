/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GClosedAnalyticWitnessesCm
public import CofinalMainActualSelectedMaskCm
public import CofinalPrivateOversampleAdmissionCm
public import CofinalProductionWordDepthCm
public import CofinalGeneratedRoomCm
public import CofinalPrivateSizeRatesCm

@[expose] public section

noncomputable section
namespace Wave3GOversampleCleanAdmissionCm

open Filter Real
open BitTape BitXCode
open BitYBaseCalls (Coefficients)
open FifthIncoming (fieldPrimes offsets envSize)
open FifthOwnRationalPopulation (points rationalCutoff)
open KalaiClassLaw (Reduced cap)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMainInputs (fieldHeight degree width)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenBoxes (Bin)
open Wave3GPrivateTenReachedErasure (band)
open CofinalMainChildSampleAgreementCm (nativeSeed)
open CofinalMainTotalSampleSettingCm (recover)
open CofinalMainSourceCountMasksCm (address countTail)
open CofinalMainUnionMaskPriceCm (together)
open CofinalMainActualSelectedMaskCm (referenceAt erase)
open CofinalMainPoolAdmissionCm (field onWord)
open CofinalPrivateOversampleAdmissionCm (admitted)
open CofinalProductionWordDepthCm (privateWordDepth prefixes)
open PrivateVirtualUniform (prob)
open TenScreenSchedule (A_10)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8400000

def threshold : ℝ := 7 / (64 * AuxiliaryOuterBand.factor 1)

theorem threshold_pos : 0 < threshold := by
  unfold threshold
  have h : (0 : ℝ) < AuxiliaryOuterBand.factor 1 :=
    (exp_pos _).trans_le (le_max_left _ _)
  exact div_pos (by norm_num) (mul_pos (by norm_num) h)

def cleanMask (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (N n k fields : ℕ) [NeZero N] (odd : Odd N) (fieldFit : 4 ≤ fieldHeight N)
    (Bmain : ℚ) {built : BitXCode.T} (good : Coefficients N n built) (numeric probes : BitXCode.T) :
    List Bool → Wave3GPrivateTenMask.Mask N :=
  let cg := Link1AcceptedClosure.production_character_grh grh
  let seed := nativeSeed N n odd fieldFit
  let decode := recover (k := k) rh cg good numeric probes
  onWord (N := N) (n := n) (fields := fields) Bmain
    (together (address Bmain)
      (together (countTail Bmain seed.base)
        (erase Bmain n threshold decode)))

theorem room_bounds {target : ℝ} {g : ℕ} (room : CofinalGeneratedRoomCm.Room target g)
    (column privateRates : FixedCofinalParametersCm.Parameters) (z : ℚ)
    (zp : 0 < (z : ℝ))
    (colEq : RationalBandSpecsCm.value column.base = room.common)
    (privateSlack : RationalBandSpecsCm.value privateRates.slack = z)
    (marginBase : (RationalBandSpecsCm.value column.base : ℝ) < RationalBandSpecsCm.value privateRates.base) :
    (9508 / 10000 : ℝ) ≤ (CofinalPrivateSizeRatesCm.B column : ℝ) ∧
    TenScreenSchedule.A_10 ≤ (CofinalPrivateSizeRatesCm.B column : ℝ) ∧
    CofinalPrivateSizeRatesCm.B column ≤ 24 / 25 ∧
    (0 : ℝ) < CofinalPrivateSizeRatesCm.B privateRates ∧
    (0 : ℝ) < CofinalPrivateSizeRatesCm.ζ privateRates := by
  have hBcol : CofinalPrivateSizeRatesCm.B column = RationalBandSpecsCm.value column.base := rfl
  have hBpriv : CofinalPrivateSizeRatesCm.B privateRates = RationalBandSpecsCm.value privateRates.base := rfl
  have hZpriv : CofinalPrivateSizeRatesCm.ζ privateRates = RationalBandSpecsCm.value privateRates.slack := rfl
  have hBcolEq : (CofinalPrivateSizeRatesCm.B column : ℝ) = (room.common : ℝ) := by
    rw [hBcol, colEq]
  have bLow := Coppersmith.b_copp_bounds.1
  have hA10 := TenScreenSchedule.A_10_lt_b_copp
  have hN : Coppersmith.b_copp < (room.narrow : ℝ) := room.narrowLower
  have hW : (room.narrow : ℝ) < (room.common : ℝ) := room.wider
  have first : (9508 / 10000 : ℝ) ≤ (CofinalPrivateSizeRatesCm.B column : ℝ) := by
    rw [hBcolEq]
    linarith
  have second : TenScreenSchedule.A_10 ≤ (CofinalPrivateSizeRatesCm.B column : ℝ) := by
    rw [hBcolEq]
    linarith
  have third : CofinalPrivateSizeRatesCm.B column ≤ 24 / 25 := by
    have h : (CofinalPrivateSizeRatesCm.B column : ℝ) ≤ ((24 / 25 : ℚ) : ℝ) := by
      rw [hBcolEq]
      norm_num
      exact room.commonCap
    exact Rat.cast_le.mp h
  have fourth : (0 : ℝ) < CofinalPrivateSizeRatesCm.B privateRates := by
    have hcolPos : (0 : ℝ) < (CofinalPrivateSizeRatesCm.B column : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9508 / 10000) first
    have hlt : (CofinalPrivateSizeRatesCm.B column : ℝ) <
        (CofinalPrivateSizeRatesCm.B privateRates : ℝ) := by
      rw [hBcol, hBpriv]
      exact marginBase
    exact lt_trans hcolPos hlt
  have fifth : (0 : ℝ) < CofinalPrivateSizeRatesCm.ζ privateRates := by
    rw [hZpriv, privateSlack]
    exact zp
  exact ⟨first, second, third, fourth, fifth⟩

theorem floor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {Bmain Bpriv ζ : ℚ} (low : (9508 / 10000 : ℝ) ≤ Bmain)
    (floorLo : TenScreenSchedule.A_10 ≤ (Bmain : ℝ)) (high : Bmain ≤ 24 / 25)
    (bp : (0 : ℝ) < Bpriv) (zp : (0 : ℝ) < ζ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (valid : BitInput.admissible N) (u v : ℕ)
      [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)] (same : u * v = N),
      ∀ (n k fields fresh : ℕ) (large : 64 ≤ (u * v).size)
        (dn : n + 2 = degree (u * v)) (dim : n + 2 ≤ (u * v).size)
        (fieldFit : 4 ≤ fieldHeight (u * v))
        (env : 0 < envSize (fieldHeight (u * v)))
        {built : BitXCode.T} (good : Coefficients (u * v) n built) (numeric probes : BitXCode.T),
      (∀ i : Bin (u * v),
        base (u * v) Bmain ≤ levelBits (u * v) (route10 i.1)) →
      (∀ (i : Bin (u * v)) p, p ∈ band i → LatePrivateCutoffs.units Bmain (u * v) < p) →
      (∀ (i : Bin (u * v)) p, p ∈ band i → 0 < referenceAt Bmain n i p) →
      (∀ (i : Bin (u * v)) p, p ∈ band i →
        ∀ Q ∈ fieldPrimes (fieldHeight (u * v)),
        ∀ r ∈ offsets (fieldHeight (u * v)),
        ∀ a ∈ points (rationalCutoff (u * v)) (fieldHeight (u * v))
          (width (u * v) Bmain (levelBits (u * v) (route10 i.1))) p Q r,
          IsCoprime
            (FieldIncidences.evaluation
              ((nativeSeed (u * v) n (same.symm ▸ valid.2.1) fieldFit).base.form Q r) a)
            (FifthSourceUnit.step Q r a)) →
      (field (u * v) n fields Bmain).depth ≤ fresh →
      ∀ pad : ℕ, cap (u * v) ≤ 2 ^ pad →
        (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32 * IntegerInputScales.H (u * v))) ≤
          prob (admitted rh (Link1AcceptedClosure.production_character_grh grh) Bpriv ζ
            (privateWordDepth rh (Link1AcceptedClosure.production_character_grh grh)
              (u * v) (raw (u * v) Bpriv ζ))
            fresh
            (cleanMask rh grh (u * v) n k fields (same.symm ▸ valid.2.1) fieldFit
              Bmain good numeric probes)) := by
  filter_upwards [CofinalMainActualSelectedMaskCm.clean_field rh grh
      (Wave3GClosedAnalyticWitnessesCm.lpp rh grh)
      Wave3GClosedAnalyticWitnessesCm.triplePrice_pos
      (Wave3GClosedAnalyticWitnessesCm.models grh)
      low floorLo high threshold threshold_pos,
    CofinalPrivateOversampleAdmissionCm.floor rh grh bp zp] with N fieldClean admittedFloor
  intro valid u v hu hv nz same n k fields fresh large dn dim fieldFit env built good numeric probes
    baseFit above positiveRef units fits pad capFit
  subst same
  let cg := Link1AcceptedClosure.production_character_grh grh
  let before := privateWordDepth rh cg (u * v) (raw (u * v) Bpriv ζ)
  let mask := cleanMask rh grh (u * v) n k fields valid.2.1 fieldFit Bmain good numeric probes
  have ready : ∀ t : Fin (raw (u * v) Bpriv ζ + 1) → Classes u v,
      (CofinalChronologicalCleanAdmissionCm.screen_prefix rh cg t).depth ≤ before := by
    intro t
    exact (prefixes rh cg (classEquiv.symm (t 0)) (fun i => classEquiv.symm (t i.succ))).1
  have half := fieldClean valid n k fields fresh large dn dim fieldFit env good numeric probes
    fits baseFit above positiveRef units
  exact admittedFloor valid.2.1 valid.2.2.1 u v rfl capFit before fresh mask ready half

end Wave3GOversampleCleanAdmissionCm

#print axioms Wave3GOversampleCleanAdmissionCm.threshold_pos
#print axioms Wave3GOversampleCleanAdmissionCm.room_bounds
#print axioms Wave3GOversampleCleanAdmissionCm.floor
