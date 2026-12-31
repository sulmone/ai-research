/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedMarkRoot
public import Wave3GMainRetimedSmoothTail
import all Wave3GMainRetimedMarkRoot
import all Wave3GTerminalLaw
import all MainRoutedOwnPair

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedPairKernel

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open Wave3GPrivateTenMainInputs (sigma sigma_pos width top degree)
open PairGeometry BinaryCoefficientLaw CoefficientCellLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open OriginalSignedRootTape
open FifthChildPointCase (value)
open FifthOwnRationalPopulation (workScale timeTop)
open scoped Classical Topology

open private wide from Wave3GMainRetimedMarkRoot
open private degreeFits from Wave3GTerminalLaw
open private primitivePairGeometry observation from MainRoutedOwnPair

set_option maxHeartbeats 3600000
set_option maxRecDepth 16500

private theorem sigma_ge_one {N : ℕ} (B : ℚ) (big : 64 ≤ N.size) : 1 ≤ (sigma N B:ℝ) :=
  Nat.one_le_cast.mpr (sigma_pos B big)

theorem flat {N V : ℕ} (B : ℚ) (big : 64 ≤ N.size) (Vp : 0 < V) (cap : V ≤ width N B (top N)) :
    GaussianFibres.thetaError ((sigma N B:ℝ)/(sqrt 6*(V:ℝ)^2)) < 1 := by
  let V₀ := width N B (top N)
  have sj : (64:ℝ) ≤ N.size := Nat.cast_le.mpr big
  have b : (6:ℝ) ≤ (N.size:ℝ)^10 := (by norm_num : (6:ℝ) ≤ 64^10).trans
    (pow_le_pow_left₀ (by norm_num) sj 10)
  have root : (2:ℝ)*sqrt 6 ≤ 6 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 6),sqrt_nonneg 6]
  have u : 2*(sqrt 6*(V:ℝ)^2) ≤ sigma N B := by
    have v : (V:ℝ) ≤ V₀ := Nat.cast_le.mpr cap
    have power := pow_le_pow_left₀ (Nat.cast_nonneg V : (0:ℝ) ≤ V) v 2
    have r := mul_le_mul (root.trans b) power (sq_nonneg (V:ℝ)) (by positivity : (0:ℝ) ≤ (N.size:ℝ)^10)
    have eq : (sigma N B:ℝ)=(V₀:ℝ)^2*(N.size:ℝ)^10 := by unfold sigma V₀; push_cast; rfl
    rw [eq,mul_comm ((V₀:ℝ)^2),←mul_assoc]
    exact r
  have p : 0 < sqrt 6*(V:ℝ)^2 :=
    mul_pos (sqrt_pos.mpr (by norm_num)) (pow_pos (Nat.cast_pos.mpr Vp) 2)
  have z := (le_div_iff₀ p).mpr u
  exact ((GaussianFibres.thetaErrorAntitone (by norm_num : (0:ℝ) < 2) z).trans GaussianContent.flatTwo).trans_lt
    (by norm_num)

structure MarkedPlane (N : ℕ) (B : ℚ) {n q Q r : ℕ} (V : ℕ)
    (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ) where
  geom : Geometry
  root : Root geom n
  input : Input geom n root
  lv : (geom.a,geom.b)=((v.1:ℤ),(v.2:ℤ))
  rv : (geom.A,geom.B)=((w.1:ℤ),(w.2:ℤ))
  sigmaEq : geom.σ=(sigma N B:ℝ)
  widthEq : geom.width=V
  primeEq : root.q=q
  leftEval : input.F=FieldIncidences.evaluation f v
  rightEval : input.F'=FieldIncidences.evaluation f w
  leftStep : input.h=FifthSourceUnit.step Q r v
  rightStep : input.h'=FifthSourceUnit.step Q r w
  periodAngle : (root.k.natAbs:ℝ)/PhysicalCoefficientGrid.sinAngle geom n ≤ 8*(V:ℝ)^2/q

/-- The signed marked pair is read on the same exact affine coefficient
lattice with the retimed Main noise, for all actual points in the box.
This includes the projected period divided by the angle. -/
theorem marked_plane {N n q y M V Q r : ℕ} [Fact q.Prime] {B : ℚ} (big : 64 ≤ N.size)
    (cap : V ≤ width N B (top N)) (q2 : 2 < q) (s : ZMod q) (adm : admissible q Q r s)
    (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
    (pv : PointData q y M V Q r s v) (pw : PointData q y M V Q r s w) (ne : v≠w) :
    Nonempty (MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w) := by
  have Vp : 0 < V := (Nat.zero_le _).trans_lt (pv.below.trans_le (denominatorLe pv.denominator))
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry pv pw ne (sigma_ge_one B big) (flat B big Vp cap)
  have l : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  have r₁ : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  obtain ⟨root,a,rq,ev,ew,h₁,h₂,_⟩ := FifthChildAnyModulus.commonRootInput f q2 s adm pv pw g l r₁
  have qnat : root.q.natAbs=q := by rw [rq]; rfl
  have h := FifthChildPairAtSearch.period pv pw ne g root av bv aw bw
  rw [qnat] at h
  exact ⟨⟨g,root,a,l,r₁,gs,gV,rq,ev,ew,h₁,h₂,h⟩⟩

theorem marked_read {N n q y M V Q r : ℕ} [Fact q.Prime] {B : ℚ}
    (q2 : 2 < q) (s : ZMod q) (adm : admissible q Q r s)
    (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
    (pv : PointData q y M V Q r s v)
    (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w) (F G : ℕ→ℝ) :
    FibreWeights.conditioned (CoefficientLaw.raw (sigma N B:ℝ)) id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (fun x=>F (value q Q r f v x)*G (value q Q r f w x)) =
    FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (BinaryCoefficientLaw.target (n:=n) P.geom)
      (allowed P.geom n P.root) (tests P.geom n P.root P.input F G) := by
  have h := FifthChildAnyModulus.conditionalPlane f q2 s adm pv P.geom P.root P.input
    (congrArg Prod.fst P.lv) (congrArg Prod.snd P.lv) (congrArg Prod.fst P.rv) (congrArg Prod.snd P.rv)
    P.primeEq P.leftEval P.rightEval P.leftStep P.rightStep F G
  rw [←P.sigmaEq]
  exact h

/-- Affine-root normalization and the exact two-site chart introduce
only the elementary dyadic precision debt. The signed ideal estimate
can therefore be proved on the chart without altering the field law. -/
theorem marked_finite {N n q y M V Q r : ℕ} [Fact q.Prime] {B : ℚ}
    (big : 2000 ≤ N.size) (dim : n+2 ≤ N.size) (q2 : 2 < q) (qtop : q ≤ 2^topBits N)
    (s : ZMod q) (adm : admissible q Q r s)
    (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
    (pv : PointData q y M V Q r s v) (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w)
    (F G : ℕ→ℝ) (Fu : ∀m,|F m| ≤ 1) (Gu : ∀m,|G m| ≤ 1) :
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    |OriginalSignedRootTape.finiteMean N.size (sigma N B) R
      (fun x=>F (value q Q r f v x)*G (value q Q r f w x)) -
      FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (BinaryCoefficientLaw.target (n:=n) P.geom)
        (allowed P.geom n P.root) (tests P.geom n P.root P.input F G)| ≤ 
      16*(q:ℝ)*exp (-((N.size:ℝ)^10)) := by
  intro R
  have qp := (Fact.out : q.Prime).pos
  have sw := wide (B:=B) big qp qtop
  have t : topBits N ≤ N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have qj := qtop.trans (Nat.pow_le_pow_right (by decide) t)
  have j : (2000:ℝ) ≤ N.size := Nat.cast_le.mpr big
  have nj : ((n+2:ℕ):ℝ) ≤ N.size := Nat.cast_le.mpr dim
  have j0 : (0:ℝ) ≤ N.size := Nat.cast_nonneg _
  have logarithm : log (1024*((n+2:ℕ):ℝ)+1024) ≤ Real.pi*((sigma N B:ℝ)/q)^2 := by
    have b := log_le_sub_one_of_pos (by positivity : 0 < (1024:ℝ)*((n+2:ℕ):ℝ)+1024)
    have c := mul_le_mul_of_nonneg_right j j0
    have L : log (1024*((n+2:ℕ):ℝ)+1024) ≤ (N.size:ℝ)^2 := by nlinarith only [b,c,nj,j]
    exact L.trans ((pow_le_pow_left₀ j0 sw 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])))
  have band (x : Fin (n+2)→ℤ) : |F (value q Q r f v x)*G (value q Q r f w x)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Fu _) (Gu _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have actual := (affineRoot N.size (sigma N B) ((by decide : 64 ≤ 2000).trans big)
    (sigma_pos B ((by decide : 64 ≤ 2000).trans big)) dim qj q2 f s adm
    ((by linarith only [j] : (2:ℝ) ≤ N.size).trans sw) logarithm _ band).2.2
  rw [marked_read q2 s adm f pv P F G] at actual
  exact actual

end Wave3GMainRetimedPairKernel

#print axioms Wave3GMainRetimedPairKernel.marked_plane
#print axioms Wave3GMainRetimedPairKernel.marked_finite
