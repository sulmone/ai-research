/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedPairKernel
import all MainRoutedOwnPair

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedUnmarkedPair

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open Wave3GMainRetimedPairKernel (MarkedPlane flat)
open Wave3GPrivateTenMainInputs (sigma sigma_pos width top)
open BinaryCoefficientLaw CoefficientCellLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open scoped Classical Topology

open private observation from MainRoutedOwnPair

set_option maxHeartbeats 2600000
set_option maxRecDepth 13500

/-- The native pair on the unconditioned retimed field uses the
same integer form and one shared coefficient vector at both points. -/
theorem plane {N n y M V Q r : ℕ} {B : ℚ} (big : 64 ≤ N.size) (cap : V ≤ width N B (top N))
    (f : FieldIncidences.Form (n+2)) (s : ZMod 1) {v w : ℕ×ℕ}
    (pv : PointData 1 y M V Q r s v) (pw : PointData 1 y M V Q r s w) (ne : v≠w) :
    Nonempty (MarkedPlane N B (q:=1) (Q:=Q) (r:=r) V f v w) := by
  have Vp : 0 < V := (Nat.zero_le _).trans_lt (pv.below.trans_le (denominatorLe pv.denominator))
  have sg : 1 ≤ (sigma N B:ℝ) := Nat.one_le_cast.mpr (sigma_pos B big)
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry pv pw ne sg (flat B big Vp cap)
  let root := FifthSourcePairCase.ownRoot g n
  let a : Input g n root := ⟨by rw [bv]; exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt pv.below),
    by rw [bw]; exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt pw.below),
    FieldIncidences.evaluation f v,FieldIncidences.evaluation f w,
    FifthSourceUnit.step Q r v,FifthSourceUnit.step Q r w,stepPositive pv,stepPositive pw,
    FieldIncidences.evaluation f v,FieldIncidences.evaluation f w,
    by simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.left,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous],
    by simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.right,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous]⟩
  have p := FifthChildPairAtSearch.period pv pw ne g root av bv aw bw
  have d : root.q.natAbs=1 := rfl
  rw [d] at p
  exact ⟨⟨g,root,a,Prod.ext av bv,Prod.ext aw bw,gs,gV,rfl,rfl,rfl,rfl,rfl,p⟩⟩

/-- Compare an ideal signed pair on the literal affine chart with
both scores on the same completed unconditioned retimed Main word. -/
theorem finite {N n Q r V : ℕ} {B : ℚ} (big : 64 ≤ N.size) (dim : n+2 ≤ N.size)
    (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
    (p : MarkedPlane N B (q:=1) (Q:=Q) (r:=r) V f v w)
    (F G : ℕ→ℝ) (F1 : ∀ m,|F m| ≤ 1) (G1 : ∀ m,|G m| ≤ 1) :
    |FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
        (fun a=>F (FifthOwnFieldCount.fieldValue n Q r f v a)*
          G (FifthOwnFieldCount.fieldValue n Q r f w a)) -
      FibreWeights.conditioned (CoefficientLaw.raw p.geom.σ) (target (n:=n) p.geom)
        (allowed p.geom n p.root) (tests p.geom n p.root p.input F G)| ≤ 2*exp (-((N.size:ℝ)^10)) := by
  have eq := observation p.geom n Q r p.root p.input v w f
    (congrArg Prod.fst p.lv) (congrArg Prod.snd p.lv) (congrArg Prod.fst p.rv) (congrArg Prod.snd p.rv)
    p.primeEq p.leftEval p.rightEval p.leftStep p.rightStep F G
  rw [eq,p.sigmaEq]
  exact DyadicSearchLaw.originalSigned N.size (sigma N B) (n+2) big (sigma_pos B big) dim
    (fun a=>F (FifthOwnFieldCount.fieldValue n Q r f v a)*G (FifthOwnFieldCount.fieldValue n Q r f w a))
    (fun a=>by rw [abs_mul]; exact (mul_le_mul (F1 _) (G1 _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num))

end Wave3GMainRetimedUnmarkedPair

#print axioms Wave3GMainRetimedUnmarkedPair.plane
#print axioms Wave3GMainRetimedUnmarkedPair.finite
