/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainChildIterationActualCm
public import CofinalMainTotalSampleSettingCm
public import MainMarkedRegularNumeralsCm
public import BitAdmissible
public import Batteries.Tactic.OpenPrivate
import all BitAdmissible
import all MainRetimedPlanRateCm
import all MainHybridLevelGapCm
import all MainMarkedLevelGeometryCm
import all MainRetimedCutRecurrenceCm

@[expose] public section

/-! The admissible core branch and the reached basis supply the
exact arithmetic ranges and total setting input of the native
Main iteration. -/
noncomputable section
namespace CofinalMainIterationLiveInputCm

open Filter Finset Real IntegerInputScales BitTape BitXCode
open BitYBaseCalls (Coefficients)
open FifthIncoming (envSize)
open FifthOwnRationalPopulation (rationalCutoff mainRanges scaleTop timeTop workScale)
open FifthWindowCase (topBits timeBits)
open MainRoutedSchedule (levelBits)
open TenScreenSchedule (delta_10 A_10)
open AuxiliaryPrintedScales (alphabet alphabetScale)
open Wave3GPrivateTenMainInputs (fieldHeight degree law)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base stop floor_eq)
open MainMarkedLateTotalErasureCm (children Key)
open Wave3GMainRoute10 (route10)
open CofinalMainChildDeletionMomentCm (sampleMiss)
open CofinalMainChildSampleAgreementCm (nativeSeed)
open CofinalMainTotalSampleSettingCm (total recover)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open private high_big stock_geometry from MainRetimedPlanRateCm
open private time_large from MainHybridLevelGapCm
open private tail_bounds from MainMarkedLevelGeometryCm
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8500000

theorem levels {B : ℚ} (b0 : 0 ≤ B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, base N B ≤ level N B (j+1) ∧ level N B (j+1) ≤ topBits N := by
  filter_upwards [time_large,high_big,stock_geometry,MainMarkedEarlyLevelCm.geometry hi]
    with N large high stock early
  intro j
  have time : 100 ≤ timeBits N := (by decide : 100≤10000).trans large
  have first : levelBits N 1 ≤ topBits N := by
    obtain ⟨_,eq,down,up,_,_,_,_,_,_,_⟩ := early 0 (by decide)
    rw [eq] at down
    exact down.trans up
  by_cases pre : j+1≤6
  · rw [level,ite_eq_left pre]
    have h := stock.2.2 (j+1) pre
    exact ⟨(floor_lt_stop b0 hi time).le.trans (stock.2.1.trans h.1),(h.2 (by omega)).trans first⟩
  · have h := tail_bounds b0 hi time high stock.2.1 (j+1) (by omega)
    exact ⟨h.1,(h.2.trans ((stock.2.2 6 (by decide)).2 (by decide))).trans first⟩

theorem floor_alphabet :
    ∀ᶠ N : ℕ in atTop, alphabet delta_10 1000 N≤2^topBits N := by
  have positive (N : ℕ) : 0<alphabet delta_10 1000 N := Nat.pow_pos (by decide)
  have scale := alphabetScale delta_10 1000 (by norm_num [delta_10]) (by norm_num)
  filter_upwards [BitYCutoff.upper positive scale (by norm_num : (1000:ℝ)<2000),
    mainRanges,scaleTop.eventually_ge_atTop 4000,timeTop.eventually_ge_atTop 0]
    with N bound ranges scale H0
  have wide : 4000*H N ≤ workScale N := mul_le_mul_of_nonneg_right scale H0
  have logs : 2000*H N ≤ log ((2^topBits N:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    linarith only [wide,ranges.1,H0]
  exact Nat.cast_le.mp (bound.trans
    ((exp_le_exp.mpr logs).trans_eq (exp_log (by positivity))))

theorem arithmetic {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N →
      (∀ p : ℕ,p.Prime → p ≤ rationalCutoff N → ¬p∣N) ∧
      (∀ p : ℕ,p.Prime → p ≤ alphabet delta_10 1000 N → ¬p∣N) ∧
      (∀ j q,q∈children B N (level N B (j+1)) → 4 ≤ q ∧ ¬q∣N) ∧
      (∀ j l,l∈Ico (level N B (j+2)) (level N B (j+1)) →
        ∀ p∈CompleteBandMoment.band (2^l),2<p ∧ LatePrivateCutoffs.units B N<p) := by
  have bp : (0:ℝ)<B := (by norm_num : (0:ℝ)<9508/10000).trans_le low
  have b0 : 0 ≤ B := (Rat.cast_nonneg (K:=ℝ)).mp bp.le
  filter_upwards [levels b0 hi,CofinalMainRootRequestGeometryCm.base_small bp,
    FifthOwnSource.prices,floor_alphabet] with N range eight rational floor
  intro admitted
  have rough : MainPrivateGenusLimit.Rough N := admitted.2.2.1
  have floorEq : 2^base N B=LatePrivateCutoffs.units B N := by
    rw [floor_eq,Wave3GMainRetimedStop.cutoff]
  have small : 8 ≤ LatePrivateCutoffs.units B N := by rwa [←floorEq,floor_eq]
  refine ⟨fun p hp cap => rough p hp (cap.trans rational.2.1),
    fun p hp cap => rough p hp (cap.trans floor),?_,?_⟩
  · intro j q mem
    obtain ⟨inRange,prime⟩ := mem_filter.mp mem
    obtain ⟨above,cap⟩ := mem_Ioc.mp inRange
    exact ⟨by omega,rough q prime (cap.trans (Nat.pow_le_pow_right (by decide) (range j).2))⟩
  · intro j l mem p inBand
    have inOctave : p∈Ioc (2^l) (2*2^l) := (mem_filter.mp inBand).1
    have grows : LatePrivateCutoffs.units B N≤2^l := by
      rw [←floorEq]
      exact Nat.pow_le_pow_right (by decide) ((range (j+1)).1.trans (mem_Ico.mp mem).1)
    have above := grows.trans_lt (mem_Ioc.mp inOctave).1
    exact ⟨by omega,above⟩

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (lpp : LPPPointCountFibres) {ε : ℝ} (ep : 0<ε) (models : TargetTriples ε)
    {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (floorLo : A_10≤(B:ℝ)) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (admitted : BitInput.admissible N)
      (fit : 4 ≤ fieldHeight N) (n k : ℕ), n+2=degree N → ∀ {built : T} (good : Coefficients N n built),
      ∀ (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N))
        (numeric probes : T) (i : Fin 10),
      let L := law N B large env
      let m := nativeSeed N n admitted.2.1 fit
      let decoder := recover (k:=k) rh (Link1AcceptedClosure.production_character_grh grh)
        good numeric probes
      (∑ q : Key B N (levelBits N (route10 i+1)),
        PhysicalRootedLaw.count L (PhysicalRootedLaw.mark m.base.form)
          (fun z=>if sampleMiss B i decoder q.val z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val)≤
        (D N)^(-(5/2:ℝ)*IntegerInputScales.B N) := by
  filter_upwards [arithmetic low high,CofinalMainChildIterationActualCm.reached rh grh lpp ep models low floorLo high]
    with N bounds iteration
  intro nz admitted fit n k deg built good large env numeric probes i L m decoder
  obtain ⟨rough,floorRough,child,parent⟩ := bounds admitted
  have odd := admitted.2.1
  let cgrh := Link1AcceptedClosure.production_character_grh grh
  let a := total (k:=k) rh cgrh good numeric probes
  exact iteration deg rough floorRough m.irreducible m.monic m.degree m.base large env a decoder child parent
    (fun z _=>CofinalMainTotalSampleSettingCm.total_matches rh cgrh good odd fit numeric probes z)
    (fun z _ s got=>(CofinalMainTotalSampleSettingCm.emitted rh cgrh good numeric probes z got).1) i

end CofinalMainIterationLiveInputCm

#print axioms CofinalMainIterationLiveInputCm.arithmetic
#print axioms CofinalMainIterationLiveInputCm.reached
