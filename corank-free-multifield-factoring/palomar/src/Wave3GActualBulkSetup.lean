/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkCandidate
public import Wave3GRationalBulkGrid

@[expose] public section

noncomputable section
namespace Wave3GActualBulkSetup

open Filter Real Finset
open Coppersmith CoppersmithUnaryPeeling IntegerInputScales AuxiliaryPrintedScales
open FifthIncoming FifthChildRationalGrid FifthChildAlgebra FieldIncidences
open Wave3GAncestorLaw (evaluation)
open Wave3GAncestorCofactor (mark_divides_determinant)
open FifthOwnRationalPopulation (rootScale timeTop)
open Wave3GPhysicalAxes (stretch)
open scoped Classical Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

theorem tag_bound (N : ℕ) (D1 : 1≤D N) {C : ℝ} (C0 : 0≤C) (upper : Finset ℕ)
    (num : (upper.card:ℝ)≤C*(rootScale N)^2) : (upper.card:ℝ)≤C*D N := by
  apply num.trans (mul_le_mul_of_nonneg_left ?_ C0)
  change ((D N)^(1/3:ℝ))^2≤D N
  rw [←rpow_natCast,←rpow_mul (zero_le_one.trans D1)]
  nth_rw 2 [←rpow_one (D N)]
  exact rpow_le_rpow_of_exponent_le D1 (by norm_num)

/-- The actual rational box leaves a large kept population. Every
kept point has the marked primitive cofactor progression. -/
theorem actual {B margin : ℝ} {s : PeelingStepR} (close : b_copp<B) (Bcap : B≤24/25)
    (mp : 0 < margin) (incoming : B ≤ s.pLo) (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (Cprime Cgrid Ccell : ℝ) (Cprime0 : 0<Cprime) :
    ∀ᶠ N : ℕ in atTop,∀ {n q Q r : ℕ} [Fact q.Prime] (f : Form (n+3)),
    let W := (s.pHi+B)/2
    let A := alphabet kappa_u W N
    let V := alphabet kappa_u B N
    let M := height kappa_u N
    let y := alphabet kappa_u s.pLo N
    let cut := alphabet kappa_u (B-eta_copp) N
    let ε := min (margin/48) (1/100)
    let a := 2*B-s.a1-1/(3*kappa_u*s.pLo)
    let m := childReference q y M V
    let j := N.size^3
    ∀(v : Point) (vb : 0<v.2) (vp : v.1.Coprime v.2) (_ : v.2.Coprime q)
      (_ : FifthSourceIdealPair.multiplier Q r v≠0)
      (_ : |(v.1:ℝ)/v.2|≤1)
      (_ : v.1≤A ∧ v.2≤A) (_ : V≤2*v.2) (_ : cut≤q)
      (label : ZMod q) (_ : FieldIncidences.slope q v=label.val)
      (_ : Q∈fieldPrimes M) (_ : r∈offsets M) (_ : admissible q Q r label)
      (c : Fin (n+3)→ℤ) (cutoff : ℕ) (upper : Finset ℕ),
    q∣(evaluation (Q:=Q) (r:=r) f v c).natAbs →
    ‖CoefficientFibres.coefficientVector c‖≤(noise N:ℝ)*(N.size:ℝ)^2 →
    (∀p : ℕ,p.Prime → cutoff<p → p∣(evaluation (Q:=Q) (r:=r) f v c).natAbs → p∈upper) →
    (∀p∈upper,cut≤p) → (upper.card:ℝ)≤Cprime*(rootScale N)^2 →
    exp ((a-ε)*H N)≤ m →
    ¬deficient q y M V Q r label →
    (∀i k,i∈range j → k∈range j →
      cellReference q y j M V Q i k+cellAllowance Cgrid q j M V Q i
        (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤Ccell*m/(j:ℝ)^2) →
    sumErrors Cgrid q y j M V Q r label≤ m^2/(j:ℝ)^4 →
    let S := childBox q y M V Q r label
    (∀w∈S,IsCoprime (FieldIncidences.evaluation f w) (FifthSourceIdealPair.multiplier Q r w)) →
    (∀w∈S,|(FieldIncidences.evaluation f w:ℝ)|≤(noise N:ℝ)*|stretch (n+1) Q r w|) →
    let P := Wave3GBulkRetained.retained S v upper q (1/(N.size:ℝ)^4)
    P⊆S ∧ m≤4*(P.card:ℝ) ∧ exp ((a-3*ε)*H N)≤(P.card:ℝ) ∧
    ∀w∈P,Nonempty (Wave3GBulkCandidate.Site (Q:=Q) (r:=r) f v w q cutoff N c vb vp) := by
  let ε := min (margin/48) (1/100)
  have ep : 0<ε := lt_min (by positivity) (by norm_num)
  filter_upwards [Wave3GBulkRetained.actual close Bcap mp incoming valid Cprime Cgrid Ccell Cprime0,
    geometry,timeTop.eventually_ge_atTop (log 4/(2*ε)),InputDegreeScale.sizeTop.eventually_ge_atTop 2]
    with N cardinal geo Hlarge large
  intro n q Q r prime f W A V M y cut ε' a m j v vb vp vu vStep vStrip vA vV qc label vl hQ hr hs
    c cutoff upper mark center all upperCut tagCount mR rational cell good S base height P
  have data (w : Point) (hw : w∈S) := pointData label hQ hr hw
  have bounds (w : Point) (hw : w∈S) : w.1≤V ∧ w.2≤V := by
    have b := denominatorLe (data w hw).denominator
    exact ⟨(data w hw).below.le.trans b,b⟩
  have marks (w : Point) (hw : w∈S) : (q:ℤ)∣Wave3GAncestorCofactor.determinant v w :=
    mark_divides_determinant v w vu (Wave3GBulkCandidate.point_unit (data w hw))
      ((Wave3GBulkCandidate.point_slope (data w hw)).trans vl.symm)
  have full : m/2≤(S.card:ℝ) := by
    apply le_of_not_gt
    intro h
    exact rational ⟨hs,by rw [childBoxCount hQ hr label hs];exact h⟩
  have survive := cardinal q Q r label hQ hr hs mR cell good full v vb vp vA vV qc bounds marks upper upperCut
    (tag_bound N geo.1 Cprime0.le upper tagCount)
  have pay := (div_le_iff₀ (show 0<2*ε by positivity)).mp Hlarge
  have pop : exp ((a-3*ε')*H N)≤(P.card:ℝ) := by
    apply le_trans _ survive
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_add]
    exact (exp_le_exp.mpr (by change (a-3*ε)*H N+log 4≤(a-ε)*H N;nlinarith only [pay])).trans mR
  exact ⟨fun w hw => (Wave3GBulkRetained.retained_support S v upper q _ w hw).1,
    (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp survive |>.trans_eq (by ring),
    pop,Wave3GBulkCandidate.sites f v vb vp vu vStep vStrip label vl hQ hr c mark large center upper all base height⟩

end Wave3GActualBulkSetup

#print axioms Wave3GActualBulkSetup.tag_bound
#print axioms Wave3GActualBulkSetup.actual
