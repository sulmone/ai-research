/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPeelingPlane
public import Wave3GFinitePair

@[expose] public section

noncomputable section
namespace Wave3GReachedPair

open Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 15000

/-- Positive smooth pair and marginal bounds on the finite, rounded
fixed-address field draw. The marked branch is conditioned on the
specified modular root and evaluates the two ordinary cofactors. -/
theorem finitePair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {κ width cutoff cap : ℝ} (κ0 : 0<κ) (κ2 : κ<2) (width0 : 0<width)
    (cut0 : (1/2:ℝ)<cutoff) (cut1 : cutoff≤1) (cap0 : 0<cap)
    (box : width<2*cutoff) (loss : 1/κ+κ*width<3*cutoff)
    (slack : (1/2:ℝ)≤15*κ*width-18/κ) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q y Q r : ℕ) (c e : ℕ → ℤ) (s : ZMod q)
      (v w : ℕ × ℕ),
      n+2=ActualFieldDegree.degree κ N → (q=1 ∨ q.Prime ∧ 2<q) →
      q≤alphabet κ cap N → (q=1 ∨ admissible q Q r s) →
      Q∈fieldPrimes (height κ N) → r∈offsets (height κ N) →
      PointData q y (height κ N) (alphabet κ width N) Q r s v →
      PointData q y (height κ N) (alphabet κ width N) Q r s w → v≠w →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree κ N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤ActualFieldDegree.degree κ N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      let dv := FixedContentBand.dens (bits κ cutoff N)
        ⌊AuxiliaryPointDensity.radius κ N q Q r v⌋₊ 1
      let dw := FixedContentBand.dens (bits κ cutoff N)
        ⌊AuxiliaryPointDensity.radius κ N q Q r w⌋₊ 1
      let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
      let test := ScalarPopulations.ordinary (alphabet κ cutoff N)
      let obs z x := test (FifthChildPointCase.value q Q r f z x)
      exp (-H N)≤dv ∧ exp (-H N)≤dw ∧
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s
        (fun x => obs v x * obs w x)|≤(8*(U^2+2)+1)*dv*dw ∧
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (obs v)|≤(8*(U*(2*(N.size:ℝ)+3)+2)+1)*dv := by
  have src := Wave3GPeelingPlane.idealPair rh grh κ0 κ2 width0 cut0 cut1 cap0 box loss slack
  filter_upwards [src,Wave3GFinitePair.finiteComparison κ0 κ2 cap0,
    timeTop.eventually_ge_atTop 0] with N pair compare H0
  intro n q y Q r c e s v w dg condition qCap phase hQ hr vv ww ne anchor digits coeff f uv uw
    dv dw U test obs
  obtain ⟨dvL,dwL,idealPair,idealOne⟩ :=
    pair n q y Q r c e s v w dg condition qCap phase hQ hr vv ww ne anchor digits coeff uv uw
  have small (z : ℕ × ℕ) (x : Fin (n+2)→ℤ) : |obs z x|≤1 := by
    change |ScalarPopulations.ordinary _ _|≤1
    unfold ScalarPopulations.ordinary
    split <;> norm_num
  have prodSmall (x : Fin (n+2)→ℤ) : |obs v x*obs w x|≤1 := by
    rw [abs_mul]
    exact (mul_le_mul (small v x) (small w x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have bothTape := compare n q Q r dg condition qCap f s phase _ prodSmall
  have oneTape := compare n q Q r dg condition qCap f s phase _ (small v)
  have dLower : exp (-H N)≤dv := dvL
  have eLower : exp (-H N)≤dw := dwL
  have d0 := (exp_pos (-H N)).le.trans dLower
  have e0 := (exp_pos (-H N)).le.trans eLower
  have pairDebt : (exp (-H N))^2≤dv*dw := by
    rw [pow_two]
    exact mul_le_mul dLower eLower (exp_pos _).le d0
  have oneDebt : (exp (-H N))^2≤dv := by
    have unit := exp_le_one_iff.mpr (neg_nonpos.mpr H0)
    rw [pow_two]
    exact (mul_le_of_le_one_right (exp_pos _).le unit).trans dLower
  refine ⟨dLower,eLower,?_,?_⟩
  · let x := AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (fun a => obs v a * obs w a)
    let x0 := AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s (fun a => obs v a * obs w a)
    have t := abs_sub_le x x0 0
    simp only [sub_zero] at t
    change |x-x0|≤_ at bothTape
    change |x0|≤8*(U^2+2)*dv*dw at idealPair
    change |x|≤_
    nlinarith only [t,bothTape,idealPair,pairDebt]
  · let x := AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (obs v)
    let x0 := AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s (obs v)
    have t := abs_sub_le x x0 0
    simp only [sub_zero] at t
    change |x-x0|≤_ at oneTape
    change |x0|≤8*(U*(2*(N.size:ℝ)+3)+2)*dv at idealOne
    change |x|≤_
    nlinarith only [t,oneTape,idealOne,oneDebt]

end Wave3GReachedPair

#print axioms Wave3GReachedPair.finitePair
