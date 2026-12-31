/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceProbability
public import Wave3GReachedPair

@[expose] public section

noncomputable section
namespace Wave3GSourceMoments

open Filter Real Finset IntegerInputScales
open FifthIncoming FifthChildAlgebra AuxiliaryPrintedScales AuxiliaryPrintedEndpoint AuxiliaryOuterReferences
open FifthOwnRationalPopulation (timeTop)
open scoped Topology Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 12000

/-- The ordinary raw source probabilities on two distinct reached
points of the same unmarked fixed-address draw. The bounds include
the rounded law's zero contribution on each incomplete word. -/
theorem twoPoint (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {κ W a cap ε : ℝ} (κ1 : 1<κ) (κ2 : κ<2) (W0 : (1/2:ℝ)<W)
    (a0 : (1/2:ℝ)<a) (a1 : a≤1) (cap0 : 0<cap) (box : W<2*a)
    (slack : (1/2:ℝ)≤15*κ*W-18/κ) (eps : 0<ε)
    (rate : (1/κ+κ*W)/(3*a)+ε<1) (room : a/10<1/κ+κ*W) :
    ∀ᶠ N : ℕ in atTop, ∀ (jp : 0<N.size) (n y Q r : ℕ) (s : ZMod 1)
      (v w : ℕ × ℕ) (c e : ℕ → ℤ),
      n+2=ActualFieldDegree.degree κ N →
      Q∈fieldPrimes (height κ N) → r∈offsets (height κ N) →
      PointData 1 y (height κ N) (alphabet κ W N) Q r s v →
      PointData 1 y (height κ N) (alphabet κ W N) Q r s w → v≠w →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree κ N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤ActualFieldDegree.degree κ N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      let price := (1/κ+κ*W)/(3*a)
      let p := SharedRootDrawCm.coefficientLaw N n jp
      let hit := Wave3GRawOrdinary.hit (alphabet κ a N) Q r f
      (Stage2PhysicalScales.pointConstant/2)*exp (-((price+ε)*H N)) ≤ p.prob (hit v) ∧
      p.prob (hit v) ≤ exp (-((price-2*ε)*H N)) ∧
      p.prob (fun xs => hit v xs ∧ hit w xs) ≤ exp (-((2*price-3*ε)*H N)) := by
  have κ0 := zero_lt_one.trans κ1
  have w0 := (by norm_num : (0:ℝ)<1/2).trans W0
  have cut0 := (by norm_num : (0:ℝ)<1/2).trans a0
  have loss : 1/κ+κ*W<3*a := by
    have ratio : (1/κ+κ*W)/(3*a)<1 := by linarith only [rate,eps]
    simpa only [one_mul] using (div_lt_iff₀ (by positivity : 0<3*a)).mp ratio
  filter_upwards [
    Wave3GSourceProbability.probabilityAt rh grh κ1 κ2 W0 a0 a1 cap0 slack eps rate room,
    Wave3GReachedPair.finitePair rh (Link1AcceptedClosure.production_character_grh grh) κ0 κ2 w0 a0 a1 cap0 box loss slack,
    Wave3GPairRates.referenceRate rh κ0 w0 cut0 cap0 eps,
    Wave3GPairRates.prefactor eps] with N lower pair refRate prefactor
  intro jp n y Q r s v w c e degree hQ hr pv pw diff anchor digits coeff f unitV unitW price p hit
  have low := lower jp n y Q r s v c e degree hQ hr pv anchor digits coeff unitV
  have qCap : 1≤alphabet κ cap N := Nat.pow_pos (by decide)
  obtain ⟨vLow,wLow,both,single⟩ := pair n 1 y Q r c e s v w degree (Or.inl rfl)
    qCap (Or.inl rfl) hQ hr pv pw diff anchor digits coeff unitV unitW
  let V := alphabet κ W N
  let M := height κ N
  obtain ⟨vb0,vt0,vt1⟩ := FifthChildPairAtSearch.strip pv
  obtain ⟨wb0,wt0,wt1⟩ := FifthChildPairAtSearch.strip pw
  let sv : Site M V := ⟨_,v.2,(v.1:ℝ)/v.2,Int.natAbs_pos.mpr (stepPositive pv).ne',
    AuxiliaryOriginalPair.stepLower pv,stepBound pv,vb0,denominatorLe pv.denominator,
    vt0,vt1.trans (by norm_num)⟩
  let sw : Site M V := ⟨_,w.2,(w.1:ℝ)/w.2,Int.natAbs_pos.mpr (stepPositive pw).ne',
    AuxiliaryOriginalPair.stepLower pw,stepBound pw,wb0,denominatorLe pw.denominator,
    wt0,wt1.trans (by norm_num)⟩
  let dv := FixedContentBand.dens (bits κ a N) ⌊AuxiliaryPointDensity.radius κ N 1 Q r v⌋₊ 1
  let dw := FixedContentBand.dens (bits κ a N) ⌊AuxiliaryPointDensity.radius κ N 1 Q r w⌋₊ 1
  have dvUp : dv≤exp (-((price-ε)*H N)) := (refRate 1 sv Nat.one_pos qCap).2
  have dwUp : dw≤exp (-((price-ε)*H N)) := (refRate 1 sw Nat.one_pos qCap).2
  have dv0 : 0≤dv := (exp_pos _).le.trans vLow
  have dw0 : 0≤dw := (exp_pos _).le.trans wLow
  refine ⟨low,?_,?_⟩
  · change (SharedRootDrawCm.coefficientLaw N n jp).prob (Wave3GRawOrdinary.hit (alphabet κ a N) Q r f v)≤_
    rw [Wave3GRawOrdinary.actual_single jp _ Q r f s v]
    apply (le_abs_self _).trans (le_trans single _)
    calc
      _ ≤ exp (ε*H N)*exp (-((price-ε)*H N)) :=
        mul_le_mul prefactor.2 dvUp dv0 (exp_pos _).le
      _ = _ := by rw [←exp_add]; congr 1; ring
  · change (SharedRootDrawCm.coefficientLaw N n jp).prob
      (fun x => Wave3GRawOrdinary.hit (alphabet κ a N) Q r f v x ∧
        Wave3GRawOrdinary.hit (alphabet κ a N) Q r f w x)≤_
    rw [Wave3GRawOrdinary.actual_pair jp _ Q r f s v w]
    apply (le_abs_self _).trans (le_trans both _)
    calc
      _ ≤ (exp (ε*H N)*exp (-((price-ε)*H N)))*exp (-((price-ε)*H N)) := by
        apply mul_le_mul _ dwUp dw0 (by positivity)
        exact mul_le_mul prefactor.1 dvUp dv0 (exp_pos _).le
      _ = _ := by rw [←exp_add,←exp_add]; congr 1; ring

end Wave3GSourceMoments

#print axioms Wave3GSourceMoments.twoPoint
