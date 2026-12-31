/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainActualSelectedMaskCm
public import CofinalMainIterationLiveInputCm
public import CofinalRetimedFieldMissCm
public import MainTenSourcePoolGeometryCm
public import MainUnmarkedCoefficientPairCm
public import MainTenSourceRationalLawCm
public import Wave3GMainRoute10
public import Wave3GMainRoute10Scales
public import Wave3GMainRoutedPoint
public import Wave3GPrivateTenBoxes
public import Wave3GPrivateTenReachedErasure
public import FifthOwnSource
public import FifthSourcePairCase
public import ActualFieldDegree
public import BitAdmissible
import all FifthOwnSource
import all FifthSourcePairCase
import all ActualFieldDegree
import all BitAdmissible

@[expose] public section

noncomputable section
namespace Wave3GMainMaskGeometryCm

open Filter Finset Real IntegerInputScales
open FifthIncoming (fieldPrimes fieldPrimeData offsets envSize sourcePrimeData)
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (points rationalCutoff reference workTop)
open FifthWindowCase (topBits)
open FifthOwnSeparated (roughCutoff)
open MainRoutedSchedule (levelBits)
open MainRoutedRational (lowEdge)
open Wave3GMainRoute10 (route10)
open MainRetimedCutRecurrenceCm (base)
open Wave3GPrivateTenBoxes (Bin)
open Wave3GPrivateTenReachedErasure (band)
open Wave3GPrivateTenMainInputs (degree fieldHeight width)
open MainUnmarkedCoefficientPairCm (anchorRef)
open CofinalMainActualSelectedMaskCm (referenceAt)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4500000

private theorem route10_le_five (j : Fin 10) : route10 j ≤ 5 := by
  fin_cases j <;> decide

private theorem degree_fits {N : ℕ} (Npos : 0 < N) (large64 : 64 ≤ N.size) :
    degree N - 2 + 2 = degree N ∧ degree N - 2 + 2 ≤ N.size := by
  have dp : (0 : ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  have deg3 : 3 ≤ degree N :=
    (ActualFieldDegree.rounding (ActualFieldDegree.target Wave3GPrivateTenMainInputs.δ N)).2.1
  have dn : degree N - 2 + 2 = degree N := by omega
  refine ⟨dn, ?_⟩
  rw [dn]
  have hss : 1 ≤ N.size.size := Nat.size_pos.mpr ((by decide : 0 < 64).trans_le large64)
  have hssR : (1 : ℝ) ≤ (N.size.size : ℝ) := Nat.one_le_cast.mpr hss
  have hszR : (64 : ℝ) ≤ (N.size : ℝ) := Nat.cast_le.mpr large64
  have hsub : ((N.size - 5 : ℕ) : ℝ) = (N.size : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega : 5 ≤ N.size)]
    norm_num
  have hdelta : Wave3GPrivateTenMainInputs.δ ^ 3 ≤ (8 : ℝ) := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  have hcube : Wave3GPrivateTenMainInputs.δ ^ 3 * (N.size : ℝ) ≤
      ((N.size - 5 : ℕ) : ℝ) ^ 3 * (N.size.size : ℝ) := by
    have h1 : Wave3GPrivateTenMainInputs.δ ^ 3 * (N.size : ℝ) ≤ 8 * (N.size : ℝ) :=
      mul_le_mul_of_nonneg_right hdelta (Nat.cast_nonneg _)
    have h2 : 8 * (N.size : ℝ) ≤ ((N.size - 5 : ℕ) : ℝ) ^ 3 := by
      rw [hsub]
      have h59 : (59 : ℝ) ≤ (N.size : ℝ) - 5 := by linarith
      have hsq : (59 : ℝ) * ((N.size : ℝ) - 5) ≤ ((N.size : ℝ) - 5) ^ 2 := by nlinarith
      nlinarith
    have h3 : ((N.size - 5 : ℕ) : ℝ) ^ 3 ≤ ((N.size - 5 : ℕ) : ℝ) ^ 3 * (N.size.size : ℝ) :=
      le_mul_of_one_le_right (by positivity) hssR
    exact h1.trans (h2.trans h3)
  have htarget : ActualFieldDegree.target Wave3GPrivateTenMainInputs.δ N ≤ (N.size - 5 : ℕ) :=
    (ActualFieldDegree.cubic dp.le Npos (N.size - 5)).mpr hcube
  have hround := (ActualFieldDegree.rounding
    (ActualFieldDegree.target Wave3GPrivateTenMainInputs.δ N)).2.2.2
  have hmax : max (3 : ℝ) (ActualFieldDegree.target Wave3GPrivateTenMainInputs.δ N) + 2 ≤
      (N.size : ℝ) := by
    have hm : max (3 : ℝ) (ActualFieldDegree.target Wave3GPrivateTenMainInputs.δ N) ≤
        (N.size : ℝ) - 5 := max_le (by linarith) (by linarith)
    linarith
  exact Nat.cast_le.mp (hround.trans hmax)

private theorem rough_below_field {N Q : ℕ} (Mpos : 0 < fieldHeight N)
    (work20 : (20 : ℝ) ≤ FifthOwnRationalPopulation.workScale N)
    (topBound : (topBits N : ℝ) * log 2 ≤ (4 / 5 : ℝ) * FifthOwnRationalPopulation.workScale N)
    (hMLog : FifthOwnRationalPopulation.workScale N ≤ log (fieldHeight N : ℝ))
    (hQ : Q ∈ fieldPrimes (fieldHeight N)) :
    2 ^ topBits N < Q := by
  have Qlo : 3 * fieldHeight N < 4 * Q := by
    have lo := (fieldPrimeData hQ).2.1
    omega
  have Qpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (fieldPrimeData hQ).1.pos
  have Rpos : (0 : ℝ) < ((2 ^ topBits N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have htopLog : log ((2 ^ topBits N : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * FifthOwnRationalPopulation.workScale N := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    linarith
  have h34 : (3 : ℝ) * (fieldHeight N : ℝ) / 4 < (Q : ℝ) := by
    have hQlo : (3 : ℝ) * (fieldHeight N : ℝ) < 4 * (Q : ℝ) := by exact_mod_cast Qlo
    linarith
  have hlog43 : log (4 / 3 : ℝ) ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    linarith
  have hQLog : FifthOwnRationalPopulation.workScale N - 1 < log (Q : ℝ) := by
    have hMpos : (0 : ℝ) < (fieldHeight N : ℝ) := Nat.cast_pos.mpr Mpos
    have h1 : log ((3 : ℝ) * (fieldHeight N : ℝ) / 4) < log (Q : ℝ) :=
      log_lt_log (by positivity) h34
    have h2 : log ((3 : ℝ) * (fieldHeight N : ℝ) / 4) =
        log (fieldHeight N : ℝ) - log (4 / 3 : ℝ) := by
      rw [show (3 : ℝ) * (fieldHeight N : ℝ) / 4 = (fieldHeight N : ℝ) / (4 / 3 : ℝ) by ring,
        log_div hMpos.ne' (by norm_num)]
    linarith
  exact Nat.cast_lt.mp ((log_lt_log_iff Rpos Qpos).mp (by linarith))

theorem scales (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in Filter.atTop,
      64 ≤ N.size ∧
      (degree N - 2) + 2 = degree N ∧
      (degree N - 2) + 2 ≤ N.size ∧
      4 ≤ fieldHeight N ∧
      0 < envSize (fieldHeight N) ∧
      KalaiClassLaw.cap N ≤ 2 ^ N.size := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  have dp : (0 : ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  filter_upwards [CofinalRetimedFieldMissCm.finite_main rh cg 1,
    (AuxiliaryFieldGeometry.heightTop Wave3GPrivateTenMainInputs.δ dp).eventually_ge_atTop 32,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    eventually_ge_atTop (4 : ℕ)]
    with N fieldMiss height32 large64 large4
  obtain ⟨envPos, _⟩ := fieldMiss
  obtain ⟨dn, dim⟩ := degree_fits ((by decide : 0 < 4).trans_le large4) large64
  have capBound : KalaiClassLaw.cap N ≤ 2 ^ N.size := by
    unfold KalaiClassLaw.cap
    have h4N : 4 * N ≤ N * N := Nat.mul_le_mul_right N large4
    exact (Nat.sqrt_le_sqrt h4N).trans ((Nat.sqrt_eq N).le.trans (Nat.lt_size_self N).le)
  exact ⟨large64, dn, dim, (by decide : 4 ≤ 32).trans height32, envPos, capBound⟩

theorem bands_and_units (rh : RiemannHypothesis)
    {B : ℚ} (low : (9508 / 10000 : ℝ) ≤ B) (high : B ≤ 24 / 25) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (rough : MainPrivateGenusLimit.Rough N),
      (∀ i : Bin N, base N B ≤ levelBits N (route10 i.1)) ∧
      (∀ (i : Bin N) p, p ∈ band i → LatePrivateCutoffs.units B N < p) ∧
      (∀ (i : Bin N) p, p ∈ band i → 0 < referenceAt B (degree N - 2) i p) ∧
      (∀ (i : Bin N) p, p ∈ band i →
        ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N (degree N - 2) (fieldHeight N) b),
        Irreducible b → b.Monic → b.natDegree = (degree N - 2) + 2 →
        ∀ Q ∈ fieldPrimes (fieldHeight N), ∀ r ∈ offsets (fieldHeight N),
        ∀ v ∈ points (rationalCutoff N) (fieldHeight N)
          (width N B (levelBits N (route10 i.1))) p Q r,
          IsCoprime
            (FieldIncidences.evaluation (family.form Q r) v)
            (FifthSourceUnit.step Q r v)) := by
  have bp : (0 : ℝ) < B := (by norm_num : (0 : ℝ) < 9508 / 10000).trans_le low
  have b0 : 0 ≤ B := (Rat.cast_nonneg (K := ℝ)).mp bp.le
  have dp : (0 : ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  filter_upwards [CofinalMainIterationLiveInputCm.levels b0 high,
    MainTenSourcePoolGeometryCm.ranges high,
    MainUnmarkedCoefficientPairCm.anchor_floor rh low high,
    MainTenSourceRationalLawCm.reached rh low high,
    MainMarkedEarlyLevelCm.geometry high,
    (AuxiliaryFieldGeometry.heightTop Wave3GPrivateTenMainInputs.δ dp).eventually_ge_atTop 32,
    Wave3GMainRoute10.actualBands10,
    Wave3GMainRoutedPoint.level_top,
    Wave3GMainRoute10Scales.retimed_height_bounds,
    FifthOwnRationalPopulation.mainRanges,
    FifthOwnSource.prices,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    workTop.eventually_ge_atTop 20,
    eventually_gt_atTop (0 : ℕ)]
    with N levels ranges anchorFloor rationalLaw early height32 stock topLevel heightBounds mainR prices large64 work20 Npos
  intro rough
  have Mpos : 0 < fieldHeight N := (by decide : 0 < 32).trans_le height32
  have dn : (degree N - 2) + 2 = degree N := (degree_fits Npos large64).1
  have binGeom : ∀ i : Bin N,
      base N B ≤ levelBits N (route10 i.1) ∧
      (∀ p ∈ band i, LatePrivateCutoffs.units B N < p ∧ p ≤ 2 ^ levelBits N (route10 i.1)) := by
    intro i
    have r5 : route10 i.1 ≤ 5 := route10_le_five i.1
    have hchild : MainRetimedMarkedReserveCm.level N B (route10 i.1 + 1) =
        levelBits N (route10 i.1 + 1) :=
      (early (route10 i.1) (by omega)).2.1
    have hbaseChild : base N B ≤ levelBits N (route10 i.1 + 1) := by
      have h1 := (levels (route10 i.1)).1
      rwa [hchild] at h1
    have st := stock i.1 i.2.val i.2.property
    have hlow : 2 ^ levelBits N (route10 i.1 + 1) < 2 ^ (i.2.val - 1) := st.routeLow
    have hup : 2 ^ i.2.val ≤ 2 ^ levelBits N (route10 i.1) := st.routeUpper
    have hs : 2 ^ (i.2.val - 1) ≤ 2 ^ i.2.val :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hltBits : levelBits N (route10 i.1 + 1) < levelBits N (route10 i.1) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ((hlow.trans_le hs).trans_le hup)
    have floorEq : 2 ^ base N B = LatePrivateCutoffs.units B N := by
      rw [MainRetimedCutRecurrenceCm.floor_eq, Wave3GMainRetimedStop.cutoff]
    refine ⟨hbaseChild.trans hltBits.le, ?_⟩
    intro p hp
    have lowP : 2 ^ (i.2.val - 1) < p := (sourcePrimeData hp).2.1
    have unitsLe : LatePrivateCutoffs.units B N ≤ 2 ^ levelBits N (route10 i.1 + 1) := by
      rw [← floorEq]
      exact Nat.pow_le_pow_right (by decide) hbaseChild
    exact ⟨(unitsLe.trans_lt hlow).trans lowP,
      ((ranges i.1 i.2.val i.2.property).2.1 p hp).1⟩
  refine ⟨fun i => (binGeom i).1, fun i p hp => ((binGeom i).2 p hp).1, ?_, ?_⟩
  · intro i p hp
    have r5 : route10 i.1 ≤ 5 := route10_le_five i.1
    have r6 : route10 i.1 < 6 := by omega
    have pd := sourcePrimeData hp
    obtain ⟨hbase, hpBounds⟩ := binGeom i
    obtain ⟨unitsLt, pbound⟩ := hpBounds p hp
    have rat := rationalLaw i.1 p pd.1 unitsLt pbound
    have hpos1 : 0 < reference (rationalCutoff N) (fieldHeight N)
        (width N B (levelBits N (route10 i.1))) p :=
      (exp_pos _).trans_le rat.referenceLarge
    have eqL : MainRetimedMarkedReserveCm.level N B (route10 i.1) = levelBits N (route10 i.1) :=
      (early (route10 i.1) r6).1
    have eqL1 : MainRetimedMarkedReserveCm.level N B (route10 i.1 + 1) =
        levelBits N (route10 i.1 + 1) :=
      (early (route10 i.1) r6).2.1
    have posAnchor := anchorFloor (route10 i.1) r6 dn (eqL.symm ▸ hbase) unitsLt (eqL.symm ▸ pbound) Mpos
    rw [eqL, eqL1] at posAnchor
    have hpos2 : 0 < anchorRef B N (degree N - 2) (levelBits N (route10 i.1))
        (levelBits N (route10 i.1 + 1)) :=
      (exp_pos _).trans_le posAnchor
    unfold referenceAt
    exact mul_pos hpos1 hpos2
  · intro i p hp b family irr mon bd Q hQ r hr v hv
    have r5 : route10 i.1 ≤ 5 := route10_le_five i.1
    have pp := (sourcePrimeData hp).1
    have pbound : p ≤ 2 ^ levelBits N (route10 i.1) := ((binGeom i).2 p hp).2
    have pS : p ≤ 2 ^ topBits N :=
      pbound.trans (Nat.pow_le_pow_right (by decide) (topLevel (route10 i.1) r5))
    have yS : rationalCutoff N ≤ 2 ^ topBits N := prices.2.1
    have sq : 2 ^ topBits N < Q :=
      rough_below_field Mpos work20 mainR.2.1 heightBounds.1 hQ
    have own : v ∈ FifthSourcePairCase.ownPoints (rationalCutoff N) (fieldHeight N)
        (width N B (levelBits N (route10 i.1))) p Q r := by
      rw [← FifthOwnSource.samePoints pp.pos]
      exact hv
    obtain ⟨_, _, _, ev, bin⟩ := family.valid Q hQ r hr
    have rough' : ∀ l : ℕ, l.Prime → l ≤ 2 ^ topBits N → ¬l ∣ N := rough
    have ev' : FieldIncidences.evaluation (family.form Q r) (r, Q) = (N : ℤ) := ev
    have bin' : FifthWindowCase.baseForm 2 (family.form Q r) = b := bin
    have irr' : Irreducible (FifthWindowCase.baseForm 2 (family.form Q r)) := bin'.symm ▸ irr
    have mon' : (FifthWindowCase.baseForm 2 (family.form Q r)).Monic := bin'.symm ▸ mon
    have bd' : (FifthWindowCase.baseForm 2 (family.form Q r)).natDegree = (degree N - 2) + 2 := bin'.symm ▸ bd
    with_reducible
      exact @FifthSourcePairCase.ownBaseUnit (degree N - 2) (rationalCutoff N) (fieldHeight N)
        (width N B (levelBits N (route10 i.1))) (lowEdge i.2.val) p Q r N (2 ^ topBits N)
        (family.form Q r) hp hQ hr pS yS sq rough' ev' irr' mon' bd' v own

end Wave3GMainMaskGeometryCm

#print axioms Wave3GMainMaskGeometryCm.scales
#print axioms Wave3GMainMaskGeometryCm.bands_and_units
