/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GOneFieldHit

@[expose] public section

noncomputable section
namespace Wave3GSourceMean

open Real Filter Finset IntegerInputScales FiniteExpectation StrongConcentration
open Coppersmith CoppersmithUnaryPeeling FifthIncoming FifthChildAlgebra AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open Wave3GOneFieldHit (hitScore)
open scoped Topology Classical

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

/-- The original source mean normalizes the bad-label debit
before any exact ancestor availability check. -/
theorem mean_floor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B margin cap ε : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B ≤ 24/25) (mPos : 0 < margin)
    (Bstep : B ≤ s.pLo) (cap0 : 0<cap) (ε0 : 0<ε) (ε1 : ε≤1/20)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) :
    ∀ᶠ N : ℕ in atTop, ∀ (jp : 0<N.size) (n y Q r : ℕ) (phase : ZMod 1)
      (points : Finset (ℕ×ℕ)) (c e : ℕ → ℤ),
      let W := (s.pHi+B)/2
      let V := alphabet kappa_u W N
      let M := height kappa_u N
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
      let b := 1/(3*kappa_u*s.pLo)
      let L := (1/kappa_u+kappa_u*W)/(3*s.a1)
      exp (((B-b-3*ε)-(L+3*ε))*H N)≤p.mean raw := by
  let W := (s.pHi+B)/2
  let L := (1/kappa_u+kappa_u*W)/(3*s.a1)
  let C := Stage2PhysicalScales.pointConstant/2
  have C0 : 0<C := half_pos Stage2PhysicalScales.pointConstant_pos
  obtain ⟨fit,_⟩ := Wave3GPeelingRanges.peelingFits close Bcap mPos.le (ε1.trans (by norm_num)) Bstep valid
  have means := Wave3GSourceMoments.twoPoint rh grh fit.kappaLow fit.kappaHigh fit.widthLow
    fit.cutoffLow fit.cutoffHigh cap0 fit.box fit.spectral ε0 fit.rate fit.lowerRoom
  filter_upwards [means,timeTop.eventually_ge_atTop (-(log C)/(2*ε))] with N known timeConst
  intro jp n y Q r phase points c e W' V M dg hQ hr pv two count
    anchor digits coeff f units p cut raw b L'
  have constPay : exp (-(2*ε*H N))≤C := by
    rw [←exp_log C0]
    apply exp_le_exp.mpr
    have z := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) ε0)).mp timeConst
    linarith only [z]
  have scale : exp (-((L+3*ε)*H N))≤C*exp (-((L+ε)*H N)) := by
    have z := mul_le_mul_of_nonneg_right constPay (exp_pos (-((L+ε)*H N))).le
    rw [←exp_add] at z
    convert z using 2
    ring
  have side (v : ℕ×ℕ) (hv : v∈points) :
      exp (-((L+3*ε)*H N))≤p.mean (hitScore cut Q r f v) := by
    obtain ⟨w₁,w₂,h₁,h₂,ne⟩ := Finset.one_lt_card_iff.mp (by omega : 1<points.card)
    obtain ⟨w,hw,different⟩ : ∃ w∈points,v≠w := by
      by_cases same : v=w₁
      · exact ⟨w₂,h₂,same ▸ ne⟩
      · exact ⟨w₁,h₁,same⟩
    exact scale.trans ((known jp n y Q r phase v w c e dg hQ hr (pv v hv) (pv w hw) different
      anchor digits coeff (units v hv) (units w hw)).1)
  have sum := Finset.sum_le_sum (s:=points) side
  rw [←p.mean_sum] at sum
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  have mul := mul_le_mul_of_nonneg_right count (exp_pos (-((L+3*ε)*H N))).le
  change exp ((B-b-3*ε)*H N)*exp (-((L+3*ε)*H N))≤_ at mul
  rw [←exp_add] at mul
  have eq : (B-b-3*ε)*H N + -((L+3*ε)*H N) =
      (((B-b-3*ε)-(L+3*ε))*H N) := by ring
  change exp (((B-b-3*ε)-(L+3*ε))*H N)≤_
  rw [eq] at mul
  exact mul.trans sum

end Wave3GSourceMean

#print axioms Wave3GSourceMean.mean_floor
