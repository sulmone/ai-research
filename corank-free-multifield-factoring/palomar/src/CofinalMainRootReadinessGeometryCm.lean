/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainReachedCountsCm
public import CofinalMainRootRequestGeometryCm
public import MainTenSourceRationalLawCm
public import MainMarkedLevelGeometryCm

@[expose] public section

/-! Read the lattice and norm counts on the actual root request installed
from the measured Main field and its selected prime. -/
noncomputable section
namespace CofinalMainRootReadinessGeometryCm

open BitTape Filter Real IntegerInputScales
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open FieldIncidences (Point)
open Wave3GPrivateTenMask (Mask represented)
open Wave3GPrivateTenBoxes (Bin)
open KalaiClassLaw (Reduced)
open FifthIncoming (fieldPrimes offsets sourcePrimes sourcePrimeData fieldPrimeData)
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (rationalCutoff reference mesh points)
open MainHybridReaderCm (withChild branch)
open RetimedMainCallbackCm (routes)
open Wave3GMainRoute10 (route10)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (degree fieldHeight width base)
open LatePrivateCutoffs (units units_limit)
open MainTenSourceGateCm (rational ordinary)
open CofinalMainReachedCountsCm (lost)
open CofinalActualMainRootDebitCm (Shape Counts)
open CofinalMainRootRequestGeometryCm (request tag rootWidth rootCutoff rootSlope rational_eq ordinary_eq
  base_small shape rationalDensity algebraicDensity centre)
open OriginalMainScalarObservation (scalarConstant)
open scoped Classical Polynomial Topology

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7200000

/-- The actual measured carrier and mean satisfy the numerical source
interfaces on a typical reached address. -/
theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℚ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ {k P S : ℕ} (a : Setting k N) (p : ℕ),
      let i := tag N B p
      let e := levelBits N (route10 i)
      let y := rationalCutoff N
      let r := request B a p
      a.s.n+2=degree N → units B N < p → p ≤ 2^e → p ∈ sourcePrimes P →
      MainHybridParityCm.Geometry a → ¬FifthOwnRationalPopulation.bad (FifthOwnRationalPopulation.mesh N)
        y (fieldHeight N) (rootWidth N B p) p a.s.Q a.s.r →
      y ≤ P → p ≤ S → y ≤ S → S < a.s.Q → (∀ l : ℕ, l.Prime → l ≤ S → ¬l ∣ N) →
      ∀ {g : (ZMod 2)[X]} (family : BaseFamily N a.s.n (fieldHeight N) g),
      Irreducible g → g.Monic → g.natDegree=a.s.n+2 → family.form a.s.Q a.s.r=a.s.f →
      Shape r (rootSlope B a p) ∧ 0 < centre B a p ∧
      ((r.s.V:ℝ)^2/r.params.p)*rationalDensity N/2 ≤ ((rational r).card:ℝ) ∧
      ((rational r).card:ℝ)*algebraicDensity N ≤ centre B a p := by
  have low : (9508/10000:ℝ) ≤ (B:ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr lo
    rw [show (((9508/10000:ℚ)):ℝ) = 9508/10000 by norm_num] at h
    exact h
  have bp := (by norm_num : (0:ℝ)<9508/10000).trans_le low
  have high : (B:ℝ)<9614997/10000000 := by
    have h : (B:ℝ) ≤ 24/25 := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hi
      rw [show (((24/25:ℚ)):ℝ) = 24/25 by norm_num] at h'
      exact h'
    linarith only [h]
  filter_upwards [MainTenSourceRationalLawCm.reached rh low hi,MainTenRootCountPriceCm.mean_floor rh grh bp high,
    MainMarkedLevelGeometryCm.numerals lo hi,base_small bp,eventually_gt_atTop (0:ℕ)] with N law lower cutoff baseRoom Npos
  intro k P S a p i e y r degreeEq above upper primeRange resident typical yp ps ys sq rough g family irr monic polynomial exactField
  have prime := (sourcePrimeData primeRange).1
  have data := law i p prime above upper
  have volume := data.vol
  have population := (data.box a.s.Q resident.Q a.s.r resident.r typical).1
  have carrier : ((rootWidth N B p:ℝ)^2/p)*rationalDensity N/2 ≤ ((rational r).card:ℝ) :=
    (div_le_div_of_nonneg_right volume (by norm_num)).trans population
  have fieldBelow : p < a.s.Q :=
    ((le_max_left p (rationalCutoff N)).trans ((le_max_left _ _).trans data.profile.fits)).trans_lt
      (fieldPrimeData resident.Q).2.1
  have boxRoom : 16 ≤ fieldHeight N*rootWidth N B p :=
    resident.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have targetFit : rootCutoff N B p ≤ rootWidth N B p/2 := cutoff.1 i
  have mass := lower i degreeEq primeRange resident.Q resident.r yp ps ys sq rough irr monic polynomial family
  have centreBound : ((rational r).card:ℝ)*algebraicDensity N ≤ centre B a p := by
    rw [rational_eq,centre,←exactField,algebraicDensity,←mul_assoc]
    rw [neg_mul] at mass
    exact mass
  have largeRef := data.referenceLarge
  have cardReal : 0 < ((rational r).card:ℝ) :=
    (div_pos (exp_pos _) (by norm_num)).trans_le ((div_le_div_of_nonneg_right largeRef (by norm_num)).trans population)
  have adPos : 0 < algebraicDensity N := by unfold algebraicDensity scalarConstant; positivity
  exact ⟨shape B a Npos prime resident fieldBelow boxRoom baseRoom targetFit,
    (mul_pos cardReal adPos).trans_le centreBound,carrier,centreBound⟩

/-- Assemble the native counter bounds from the measured sample's
ordinary count and reached clean-mask deletion. The finite-law price
of these two inequalities remains on the same coefficient sample. -/
theorem priced_counts :
    ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ),
      let r := request B a p
      let μ := centre B a p
      ∀ (bad : ∀ q : ℕ,ZMod q→Prop),
      a.s.xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs) →
      0 < μ →
      |((Wave3GMainRetimedIncidence.ordinaryPoints a.s.n (rationalCutoff N) (rootCutoff N B p)
        (fieldHeight N) (rootWidth N B p) p a.s.Q a.s.r a.s.f a.s.xs).card:ℝ)-μ| ≤ μ/2 →
      ((lost r bad).card:ℝ) ≤ μ/4 →
      ((r.s.V:ℝ)^2/r.params.p)*rationalDensity N/2 ≤ ((rational r).card:ℝ) →
      ((rational r).card:ℝ)*algebraicDensity N ≤ μ →
      Counts r bad μ (rationalDensity N) (algebraicDensity N) := by
  have cp : 0 < scalarConstant (1/512:ℝ) := by unfold scalarConstant; positivity
  filter_upwards [CofinalMainReachedCountsCm.prices (by norm_num : (0:ℝ)<1/1024) cp] with N price
  intro k B a p r μ bad complete positive typical erased carrier lower
  have exactCount : ordinary r =
      Wave3GMainRetimedIncidence.ordinaryPoints a.s.n (rationalCutoff N) (rootCutoff N B p)
        (fieldHeight N) (rootWidth N B p) p a.s.Q a.s.r a.s.f a.s.xs := ordinary_eq B a p complete
  exact price r bad μ positive (exactCount.symm ▸ typical) erased carrier lower

end CofinalMainRootReadinessGeometryCm

#print axioms CofinalMainRootReadinessGeometryCm.reached
#print axioms CofinalMainRootReadinessGeometryCm.priced_counts
