/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainIterationLiveInputCm
public import MainTenSourcePoolGeometryCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm
import all MainHybridLevelGapCm
import all MainRetimedCutRecurrenceCm

@[expose] public section

/-! Specialize the finite Main deletion moment to the actual basis,
core branch, numerical octave, signed binary seed and live field
guard. -/
noncomputable section
namespace CofinalMainLiveDeletionDebitCm

open Filter Finset Real IntegerInputScales BitTape BitXCode
open BitYBaseCalls (Coefficients)
open FifthIncoming (sourcePrimes sourcePrimeData envSize)
open FifthOwnRationalPopulation (rationalCutoff reference)
open FifthWindowCase (topBits timeBits)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base stop)
open TenScreenSchedule (A_10)
open Wave3GPrivateTenMainInputs (fieldHeight degree width law)
open Wave3GPrivateTenCentered (bands)
open Wave3GMainRoute10 (route10)
open MainUnmarkedCoefficientPairCm (anchorRef)
open CofinalMainChildDeletionMomentCm (physicalLoad)
open CofinalMainChildSampleAgreementCm (nativeSeed)
open CofinalMainTotalSampleSettingCm (recover)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open private stock_geometry from MainRetimedPlanRateCm
open private time_large from MainHybridLevelGapCm
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8500000

private theorem root_above_base {B : ℚ} (b0 : 0 ≤ B) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 10, base N B ≤ levelBits N (route10 i) := by
  filter_upwards [stock_geometry,time_large] with N stock time
  intro i
  have j : route10 i≤6 := by fin_cases i <;> decide
  have small : 100 ≤ timeBits N := (by decide : 100≤10000).trans time
  exact (floor_lt_stop b0 high small).le.trans (stock.2.1.trans (stock.2.2 (route10 i) j).1)

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (lpp : LPPPointCountFibres) {ε : ℝ} (ep : 0<ε) (models : TargetTriples ε)
    {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (floorLo : A_10≤(B:ℝ)) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (admitted : BitInput.admissible N)
      (fit : 4 ≤ fieldHeight N) (n k : ℕ), n+2=degree N → ∀ {built : T} (good : Coefficients N n built),
      ∀ (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N))
        (numeric probes : T) (i : Fin 10) (s : ℕ), s∈bands N i →
      let e := levelBits N (route10 i)
      let e' := levelBits N (route10 i+1)
      let P := 2^(s-1)
      let M := fieldHeight N
      let τ := fun p => reference (rationalCutoff N) M (width N B e) p * anchorRef B N n e e'
      let L := law N B large env
      let decoder := recover (k:=k) rh (Link1AcceptedClosure.production_character_grh grh) good numeric probes
      L.mean (physicalLoad B i P τ decoder)≤(D N)^(-IntegerInputScales.B N) := by
  have bp : (0:ℝ)<B := (by norm_num : (0:ℝ)<9508/10000).trans_le low
  have b0 : 0 ≤ B := (Rat.cast_nonneg (K:=ℝ)).mp bp.le
  filter_upwards [CofinalMainIterationLiveInputCm.reached rh grh lpp ep models low floorLo high,
    CofinalMainIterationLiveInputCm.arithmetic low high,
    CofinalMainChildDeletionMomentCm.reached rh grh low high,MainTenSourcePoolGeometryCm.ranges high,
    MainMarkedEarlyLevelCm.geometry high,root_above_base b0 high] with N iter arithmetic moment
      ranges early aboveBase
  intro nz admitted fit n k deg built good large env numeric probes i s bin e e' P M τ L decoder
  let m := nativeSeed N n admitted.2.1 fit
  let cgrh := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨rough,_,child,_⟩ := arithmetic admitted
  obtain ⟨yP,parent,_⟩ := ranges i s bin
  have pre : route10 i<6 := by fin_cases i <;> decide
  obtain ⟨eq,eqNext,_,top,_,_,_,_,_,_,_⟩ := early (route10 i) pre
  rw [eq] at top
  have pUnit (p : ℕ) (hp : p∈sourcePrimes P) : N.Coprime p := by
    have prime := (sourcePrimeData hp).1
    have cap := (parent p hp).1.trans (Nat.pow_le_pow_right (by decide : 0<2) top)
    exact (prime.coprime_iff_not_dvd.mpr (admitted.2.2.1 p prime cap)).symm
  have childGood (q : MainMarkedLateTotalErasureCm.Key B N e') : 2<q.val ∧ ¬q.val∣N := by
    have inLevel : q.val∈MainMarkedLateTotalErasureCm.children B N (level N B (route10 i+1)) :=
      eqNext.symm ▸ q.property
    obtain ⟨small,prime⟩ := child (route10 i) q.val inLevel
    exact ⟨by omega,prime⟩
  have nonnegative (p : ℕ) (_ : p∈sourcePrimes P) : 0≤τ p := by
    have a : 0 ≤ anchorRef B N n e e' := PhysicalPointTest.refNonneg .ordinary _ _
    exact mul_nonneg (by unfold reference; positivity) a
  have agree (z : PhysicalRootedLaw.Tape) (mem : z∈L.support) (a : BitTape.Private.Entry.Setting k N)
      (row : decoder z.1.1 z.1.2 z.2=some a) :
      CofinalMainChildDeletionMomentCm.SampleAgreement a m.base.form z :=
    CofinalMainTotalSampleSettingCm.supported rh cgrh good admitted.2.1 fit numeric probes B deg large env z mem row
  exact moment i s n bin deg (aboveBase i) yP large env m.base m.irreducible m.monic m.degree
    pUnit rough childGood nonnegative (fun Q hQ r hr=>(m.base.valid Q hQ r hr).2.2.2.1)
    k decoder agree (iter admitted fit n k deg good large env numeric probes i)

end CofinalMainLiveDeletionDebitCm

#print axioms CofinalMainLiveDeletionDebitCm.reached
