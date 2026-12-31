/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryPhysicalPair
public import AuxiliaryOriginalPair
public import PhysicalAuxiliaryLatticeTail
public import RetimedWidePairAxisCm
import all AuxiliaryPhysicalPair
import all AuxiliaryOriginalPair
import all PhysicalAuxiliaryLatticeTail

@[expose] public section

/-! Construct the common coefficient fibre for an actual pair of
retimed tagged rational points and pay its two projection prices. -/
noncomputable section
namespace RetimedWidePairGeometryCm

open Real Filter Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open FifthOwnRationalPopulation (workScale rootScale)
open OriginalUniformSignedScales (levelY)
open FieldIncidences (Point)
open scoped Classical Topology

set_option maxRecDepth 20500
set_option maxHeartbeats 6100000

theorem actual {B W Yc dc K : ℝ} (lo : 95/100 ≤ B)
    (geom : Window B W Yc) (cutDegree : 0 < dc) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y Q r : ℕ, 0 < p → (q=1 ∨ q.Prime ∧ 2<q) →
    log (q:ℝ) ≤ K*H N →
    let d := degreeRate B
    let M := height d N
    let V := alphabet d W N
    Q∈fieldPrimes M → r∈offsets M →
    ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) → ∀ f : FieldIncidences.Form (n+2),
    let S := AuxiliaryTaggedPoints.points q p y M V Q r s
    ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
    ∃ (g : Geometry) (root : Root g n) (input : Input g n root),
      (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
      g.σ=(noise N:ℝ) ∧ g.width=(V:ℝ) ∧ root.q=(q:ℤ) ∧
      input.F=FieldIncidences.evaluation f v ∧ input.F'=FieldIncidences.evaluation f w ∧
      input.h=FifthSourceUnit.step Q r v ∧ input.h'=FifthSourceUnit.step Q r w ∧
      ((q=1 ∧ root=FifthSourcePairCase.ownRoot g n) ∨
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val) ∧
      let price := MainInternalSpectralPair.price g n root
      let Y := levelY (bits dc Yc N)
      0 < price ∧ price ≤ 8*(V:ℝ)^2 ∧
      (∀ P : ℕ, 0<P → log (P:ℝ) ≤ K*H N →
        (workScale N+rootScale N*Y)/10 ≤
          15*log (AuxiliaryPointDensity.radius d N q Q r v)-
            33*log ((input.h.natAbs:ℝ)*price)-15*log (P:ℝ)) ∧
      (∀ P : ℕ, 0<P → log (P:ℝ) ≤ K*H N →
        (workScale N+rootScale N*Y)/10 ≤
          15*log (AuxiliaryPointDensity.radius d N q Q r w)-
            33*log ((input.h'.natAbs:ℝ)*price)-15*log (P:ℝ)) := by
  let d := degreeRate B
  have Bp := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<d := by unfold d degreeRate; positivity
  have wp := Bp.trans_le geom.wide
  filter_upwards [PhysicalAuxiliaryLatticeTail.room d W dp wp,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2,
    RetimedWidePairAxisCm.axis lo geom cutDegree (K:=K)] with N room large axis
  intro n q p y Q r pp kind limited d' M V hQ hr s phase f S v hv w hw diff
  have qp : 0<q := kind.elim (fun eq=>eq ▸ (by decide)) (fun z=>z.1.pos)
  have vv : PointData q (M*V) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physical s pp hQ hr hv)
  have ww : PointData q (M*V) M V Q r s w := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physical s pp hQ hr hw)
  have sigma : (1:ℝ) ≤ noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  change (N.size:ℝ)*sqrt 6*(V:ℝ)^2 ≤ (noise N:ℝ) at room
  rw [mul_assoc] at room
  have two : (2:ℝ) ≤ (noise N:ℝ)/(sqrt 6*(V:ℝ)^2) := by
    apply (le_div_iff₀ (mul_pos (sqrt_pos.mpr (by norm_num))
      (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))))).mpr
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr large) (by positivity)).trans room
  have flat : GaussianFibres.thetaError ((noise N:ℝ)/(sqrt 6*(V:ℝ)^2)) < 1 :=
    ((GaussianFibres.thetaErrorAntitone (by norm_num) two).trans GaussianContent.flatTwo).trans_lt (by norm_num)
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry vv ww diff sigma flat
  have left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  have right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  have anchor : ∃(root : Root g n) (input : Input g n root), root.q=(q:ℤ) ∧
      input.F=FieldIncidences.evaluation f v ∧ input.F'=FieldIncidences.evaluation f w ∧
      input.h=FifthSourceUnit.step Q r v ∧ input.h'=FifthSourceUnit.step Q r w ∧
      ((q=1 ∧ root=FifthSourcePairCase.ownRoot g n) ∨
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val) := by
    rcases kind with eq|⟨prime,largeQ⟩
    · let root := FifthSourcePairCase.ownRoot g n
      let x := FieldIncidences.evaluation f v
      let y := FieldIncidences.evaluation f w
      have bp : 0<g.b := bv ▸ Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt vv.below)
      have wp : 0<g.B := bw ▸ Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt ww.below)
      let input : Input g n root := ⟨bp,wp,x,y,FifthSourceUnit.step Q r v,FifthSourceUnit.step Q r w,
        stepPositive vv,stepPositive ww,x,y,by
          simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.left,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous],by
          simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.right,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous]⟩
      exact ⟨root,input,by rw [eq];rfl,rfl,rfl,rfl,rfl,Or.inl ⟨eq,rfl⟩⟩
    · let _ : Fact q.Prime := ⟨prime⟩
      obtain ⟨root,input,rq,ev,ew,hv',hw',base⟩ := FifthChildAnyModulus.commonRootInput f
        largeQ s (phase.resolve_left prime.ne_one) vv ww g left right
      exact ⟨root,input,rq,ev,ew,hv',hw',Or.inr base⟩
  obtain ⟨root,input,rq,ev,ew,hv',hw',base⟩ := anchor
  let price := MainInternalSpectralPair.price g n root
  have pricePos : 0<price := div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (kNonzero g n root))) (PhysicalPairOmission.angles g n).1
  have kcap := FifthChildPairAtSearch.period vv ww diff g root av bv aw bw
  have qpos : 1≤(root.q.natAbs:ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr root.qpos.ne')
  have bound : price≤8*(V:ℝ)^2 := kcap.trans (div_le_self (by positivity) qpos)
  have paid (z : Point) (ok : PointData q (M*V) M V Q r s z) (P : ℕ) (pos : 0<P)
      (limit : log (P:ℝ) ≤ K*H N) :
      (workScale N+rootScale N*levelY (bits dc Yc N))/10 ≤
        15*log (AuxiliaryPointDensity.radius d N q Q r z)-
          33*log (((FifthSourceUnit.step Q r z).natAbs:ℝ)*price)-15*log (P:ℝ) := by
    obtain ⟨denLower,slope0,slope1⟩ := FifthChildPairAtSearch.strip ok
    exact axis q (FifthSourceUnit.step Q r z).natAbs z.2 P ((z.1:ℝ)/z.2) price qp
      (Int.natAbs_pos.mpr (stepPositive ok).ne') pos pricePos (AuxiliaryOriginalPair.stepLower ok)
      (by exact_mod_cast stepBound ok) denLower (by exact_mod_cast denominatorLe ok.denominator)
      slope0 (slope1.trans (by norm_num)) limited limit bound
  exact ⟨g,root,input,left,right,gs,gV,rq,ev,ew,hv',hw',base,pricePos,bound,
    hv'.symm ▸ paid v vv, hw'.symm ▸ paid w ww⟩

end RetimedWidePairGeometryCm

#print axioms RetimedWidePairGeometryCm.actual
