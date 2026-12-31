/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceCountTailCm
public import CofinalTenBandErasureSumCm

@[expose] public section

/-! Put the original unmarked address and ordinary count exceptions
on the law that carries the actual child erasure. -/
noncomputable section
namespace CofinalMainSourceCountMasksCm

open Filter Finset Real FiniteExpectation IntegerInputScales
open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (bad badChance mesh points rationalCutoff)
open MainRoutedRational (lowEdge)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenBoxes (Bin)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (band harmonicBudget)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma sigma_pos law)
open Wave3GMainRetimedIncidence (ordinaryPoints)
open Wave3GMainRetimedSmoothTail (centre)
open MainRetimedCutRecurrenceCm (base)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 8600000

def address {N : ℕ} (B : ℚ) (z : PhysicalRootedLaw.Tape) : Mask N :=
  fun i p=>bad (mesh N) (rationalCutoff N) (fieldHeight N)
    (width N B (levelBits N (route10 i.1))) p z.1.1 z.1.2

def countTail {N n : ℕ} {b : Polynomial (ZMod 2)} (B : ℚ)
    (family : BaseFamily N n (fieldHeight N) b) (z : PhysicalRootedLaw.Tape) : Mask N :=
  fun i p=>
    let M := fieldHeight N
    let V := width N B (levelBits N (route10 i.1))
    let cut := 2^levelBits N (route10 i.1+1)
    let y := rationalCutoff N
    let f := family.form z.1.1 z.1.2
    let μ := centre N n y cut M V p z.1.1 z.1.2 B f
    ¬address (N:=N) B z i p ∧ μ/2 < |((ordinaryPoints n y cut M V p z.1.1 z.1.2 f z.2).card:ℝ)-μ|

theorem address_eq {N : ℕ} (B : ℚ) (large : 64 ≤ N.size)
    (env : 0<envSize (fieldHeight N)) (i : Bin N) (p : ℕ) :
    (law N B large env).prob (fun z=>address B z i p)=badChance (mesh N) (rationalCutoff N)
      (fieldHeight N) (width N B (levelBits N (route10 i.1))) p := by
  unfold Law.prob
  rw [Wave3GPrivateTenMainInputs.integrate (f := fun (Q r : ℕ) (xs : List (Option ℤ)) => if address B ⟨(Q, r), xs⟩ i p then (1:ℝ) else 0)]
  unfold badChance address
  apply congrArg (originalMean (fieldHeight N))
  funext Q r
  by_cases badAddress : bad (mesh N) (rationalCutoff N) (fieldHeight N)
      (width N B (levelBits N (route10 i.1))) p Q r
  · simp only [badAddress,ite_true,Law.mean_const]
  · simp only [badAddress,ite_false,Law.mean_const]

theorem priced (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=degree N → ∀ (large : 64 ≤ N.size)
      (env : 0<envSize (fieldHeight N)) {b : Polynomial (ZMod 2)}
      (family : BaseFamily N n (fieldHeight N) b) (i : Bin N) (p : ℕ),
      let e := levelBits N (route10 i.1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      p∈band i → base N B ≤ e → LatePrivateCutoffs.units B N<p → p≤2^e →
      (∀ Q∈fieldPrimes M,∀ r∈offsets M,∀ v∈points y M V p Q r,
        IsCoprime (FieldIncidences.evaluation (family.form Q r) v) (FifthSourceUnit.step Q r v)) →
      (law N B large env).prob (fun z=>address B z i p)≤(D N)^(-8*IntegerInputScales.B N) ∧
      (law N B large env).prob (fun z=>countTail B family z i p)≤(D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [MainTenSourceRationalLawCm.reached rh lo hi,
    MainTenSourceCountTailCm.onGood rh grh lo hi,IntegerInputScales.geometry] with N rational typical geometry
  intro n deg large env b family i p e M V y hp baseFits above below unit
  refine ⟨(address_eq B large env i p).trans_le
    (rational i.1 p (sourcePrimeData hp).1 above below).addressBad,?_⟩
  unfold Law.prob
  rw [Wave3GPrivateTenMainInputs.integrate (f := fun (Q r : ℕ) (xs : List (Option ℤ)) => if countTail B family ⟨(Q, r), xs⟩ i p then (1:ℝ) else 0)]
  refine (originalMono M _ (fun _ _=>(D N)^(-6*IntegerInputScales.B N)) ?_).trans_eq ?_
  · intro Q hQ r hr
    by_cases badAddress : bad (mesh N) y M V p Q r
    · simp only [countTail,address,e,M,V,y,badAddress,not_true_eq_false,false_and,
        ite_false,Law.mean_const]
      exact rpow_nonneg (zero_le_one.trans geometry.1) _
    · have bound := (typical i.1 deg baseFits above below hp hQ hr badAddress family
        (unit Q hQ r hr)).2
      rw [OriginalFiniteCoefficientLaw.original,←deg]
      simpa only [countTail,address,e,M,V,y,badAddress,not_false_eq_true,true_and] using bound
  · rw [←PhysicalUnmarkedLaw.rationalMean M env,Law.mean_const]

theorem band_charge (P : ℕ) (positive : 0<P) (fee : ℝ) (nonnegative : 0 ≤ fee) :
    (∑ p∈sourcePrimes P,fee/(p:ℝ)) ≤ fee := by
  have cap : (sourcePrimes P).card ≤ P := by
    have h : sourcePrimes P⊆Ioc P (2*P) := filter_subset _ _
    have fit := card_le_card h
    rw [Nat.card_Ioc] at fit
    omega
  calc
    _ ≤ ∑ _∈sourcePrimes P,fee/(P:ℝ) := sum_le_sum (fun p hp=>
      div_le_div_of_nonneg_left nonnegative (Nat.cast_pos.mpr positive)
        (Nat.cast_le.mpr (sourcePrimeData hp).2.1.le))
    _ = ((sourcePrimes P).card:ℝ)*(fee/(P:ℝ)) := by simp
    _ ≤ (P:ℝ)*(fee/(P:ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (div_nonneg nonnegative (Nat.cast_nonneg _))
    _ = fee := by field_simp [Nat.cast_ne_zero.mpr positive.ne']

theorem harmonic {N : ℕ} {Ω : Type*} (L : Law Ω) (mask : Ω→Mask N)
    (fee : ℝ) (nonnegative : 0 ≤ fee)
    (bound : ∀ i p,p∈band i → L.prob (fun z=>mask z i p) ≤ fee) :
    harmonicBudget L mask≤(Fintype.card (Bin N):ℝ)*fee := by
  unfold harmonicBudget
  calc
    _ ≤ ∑ _ : Bin N,fee := by
      apply sum_le_sum
      intro i _
      refine (sum_le_sum (fun p hp=>div_le_div_of_nonneg_right (bound i p hp) (Nat.cast_nonneg _))).trans ?_
      exact band_charge _ (by unfold lowEdge; positivity) fee nonnegative
    _ = _ := by simp

end CofinalMainSourceCountMasksCm

#print axioms CofinalMainSourceCountMasksCm.address_eq
#print axioms CofinalMainSourceCountMasksCm.priced
#print axioms CofinalMainSourceCountMasksCm.harmonic
