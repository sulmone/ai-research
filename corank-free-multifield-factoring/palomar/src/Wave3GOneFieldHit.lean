/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPeelingRanges
public import Wave3GPositivePairs

@[expose] public section

noncomputable section
namespace Wave3GOneFieldHit

open Real Filter Finset IntegerInputScales FiniteExpectation StrongConcentration
open Coppersmith CoppersmithUnaryPeeling FifthIncoming FifthChildAlgebra AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open scoped Topology Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

/-- A scored source point on the actual dyadic draw. Incomplete words
are accounted for by the reached smoothness test. -/
def hitScore {n : ℕ} (cut Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (xs : List (Option ℤ)) : ℝ :=
  if Wave3GRawOrdinary.hit cut Q r f v xs then 1 else 0

private theorem mean_pair {n : ℕ} (cut Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (p : Law (List (Option ℤ))) (v w : ℕ×ℕ) :
    p.mean (fun x => hitScore cut Q r f v x * hitScore cut Q r f w x) =
      p.prob (fun x => Wave3GRawOrdinary.hit cut Q r f v x ∧ Wave3GRawOrdinary.hit cut Q r f w x) := by
  apply p.congr
  intro x _
  by_cases hv : Wave3GRawOrdinary.hit cut Q r f v x <;>
    by_cases hw : Wave3GRawOrdinary.hit cut Q r f w x <;>
    simp [hitScore,hv,hw]

/-- The one-field clean-hit floor for a concrete fixed-address draw.
The physical rational scan supplies its point count. The same-field
anchor and guard argument supplies the relative clean loss. -/
theorem one_field_source_hit (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B margin cap : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B ≤ 24/25) (mPos : 0 < margin)
    (Bstep : B ≤ s.pLo) (cap0 : 0<cap)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) :
    ∀ᶠ N : ℕ in atTop, ∀ (jp : 0<N.size) (n y Q r : ℕ) (phase : ZMod 1)
      (points : Finset (ℕ×ℕ)) (c e : ℕ → ℤ) (clean : List (Option ℤ) → ℝ),
      let W := (s.pHi+B)/2
      let V := alphabet kappa_u W N
      let M := height kappa_u N
      let ε := min (margin/48) (1/20)
      n+2=ActualFieldDegree.degree kappa_u N →
      Q∈fieldPrimes M → r∈offsets M →
      (∀ v∈points, PointData 1 y M V Q r phase v) →
      2≤points.card →
      exp ((B-1/(3*kappa_u*s.pLo)-3*ε)*H N)≤(points.card:ℝ) →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree kappa_u N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤ActualFieldDegree.degree kappa_u N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      (∀ v∈points, IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v)) →
      let p := SharedRootDrawCm.coefficientLaw N n jp
      let cut := alphabet kappa_u s.a1 N
      let raw := StrongConcentration.total points (hitScore cut Q r f)
      (∀ xs∈p.support,0≤clean xs) →
      (∀ xs∈p.support,clean xs≤raw xs) →
      p.mean (fun xs=>raw xs-clean xs)≤p.mean raw/2 →
      exp (-((eta_copp-margin/2)*H N)) ≤ p.prob (fun xs=>0<clean xs) := by
  let ε := min (margin/48) (1/20)
  let W := (s.pHi+B)/2
  let L := (1/kappa_u+kappa_u*W)/(3*s.a1)
  let C := Stage2PhysicalScales.pointConstant/2
  have ε0 : 0<ε := lt_min (div_pos mPos (by norm_num)) (by norm_num)
  have ε1 : ε≤1/10 := (min_le_right _ _).trans (by norm_num)
  have ε2 : 3*ε ≤ margin/16 := by
    have m : ε ≤ margin/48 := min_le_left _ _
    linarith only [m]
  have C0 : 0<C := half_pos Stage2PhysicalScales.pointConstant_pos
  obtain ⟨fit,_⟩ := Wave3GPeelingRanges.peelingFits close Bcap mPos.le ε1 Bstep valid
  have means := Wave3GSourceMoments.twoPoint rh grh fit.kappaLow fit.kappaHigh fit.widthLow
    fit.cutoffLow fit.cutoffHigh cap0 fit.box fit.spectral ε0 fit.rate fit.lowerRoom
  filter_upwards [means,timeTop.eventually_ge_atTop 0,
    timeTop.eventually_ge_atTop ((log 8)/(margin/4)),timeTop.eventually_ge_atTop (-(log C)/(2*ε))]
    with N known H0 timeReady timeConst
  intro jp n y Q r phase points c e clean W' V M ε' dg hQ hr pv two count
    anchor digits coeff f units p cut raw good cleanLe loss
  have paidTime : log 8≤(margin/4)*H N := by
    rw [mul_comm]
    exact (div_le_iff₀ (div_pos mPos (by norm_num))).mp timeReady
  have constPay : exp (-(2*ε*H N))≤C := by
    rw [←exp_log C0]
    apply exp_le_exp.mpr
    have z := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) ε0)).mp timeConst
    linarith only [z]
  have pull :
      exp (-((L+3*ε)*H N))≤C*exp (-((L+ε)*H N)) := by
    have z := mul_le_mul_of_nonneg_right constPay (exp_pos (-((L+ε)*H N))).le
    rw [←exp_add] at z
    convert z using 2
    ring
  have relaxed : exp (-((L-2*ε)*H N))≤exp (-((L-3*ε)*H N)) := by
    apply exp_le_exp.mpr
    linarith only [mul_nonneg ε0.le H0]
  have get (v w : ℕ×ℕ) (hv : v∈points) (hw : w∈points) (ne : v≠w) :=
    known jp n y Q r phase v w c e dg hQ hr (pv v hv) (pv w hw) ne
      anchor digits coeff (units v hv) (units w hw)
  have other (v : ℕ×ℕ) : ∃ w∈points,v≠w := by
    obtain ⟨u,w,hu,hw,ne⟩ := Finset.one_lt_card_iff.mp (by omega : 1<points.card)
    by_cases eq : v=u
    · exact ⟨w,hw,eq ▸ ne⟩
    · exact ⟨u,hu,eq⟩
  let h := hitScore cut Q r f
  have bounds : ∀ i∈points, ∀ xs∈p.support,0≤h i xs ∧ h i xs≤1 := by
    intro i _ xs _
    dsimp only [h,hitScore]
    split <;> norm_num
  have low : ∀ i∈points, exp (-((L+3*ε)*H N))≤p.mean (h i) := by
    intro i hi
    obtain ⟨w,hw,ne⟩ := other i
    exact pull.trans (get i w hi hw ne).1
  have high : ∀ i∈points, p.mean (h i)≤exp (-((L-3*ε)*H N)) := by
    intro i hi
    obtain ⟨w,hw,ne⟩ := other i
    exact (get i w hi hw ne).2.1.trans relaxed
  have cross : ∀ i∈points, ∀ j∈points, i≠j →
      p.mean (fun xs=>h i xs*h j xs)≤exp (-((2*L-3*ε)*H N)) := by
    intro i hi j hj ne
    dsimp only [h]
    rw [mean_pair]
    exact (get i j hi hj ne).2.2
  have sameL : (1/kappa_u+kappa_u*(s.pHi+B)/2)/(3*s.a1) = L := by
    dsimp only [L,W]
    ring
  exact Wave3GPositivePairs.peeling_clean_source_rate valid p points h clean mPos ε2 H0 paidTime
    count bounds good cleanLe loss
    (by simpa only [sameL,neg_mul] using low) (by simpa only [sameL,neg_mul] using high) (by simpa only [sameL,neg_mul] using cross)

end Wave3GOneFieldHit

#print axioms Wave3GOneFieldHit.one_field_source_hit
