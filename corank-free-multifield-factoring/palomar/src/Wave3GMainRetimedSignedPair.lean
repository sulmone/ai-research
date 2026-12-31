/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedPairKernel
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedSignedPair

open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice CoefficientCellLaw PhysicalPointTest
open Wave3GPrivateTenMainInputs (sigma degree)
open Wave3GMainRetimedPairKernel (MarkedPlane marked_finite)
open FifthChildPointCase (value)
open OriginalSignedRootTape
open scoped Classical Topology

open private degreeFits from Wave3GTerminalLaw

set_option maxHeartbeats 4200000
set_option maxRecDepth 15500

/-- Apply Brown's ideal-grid normalization and exact retimed
coefficient comparison at a literal marked Main pair. The sole
analytic premise here is the signed ideal-grid bound on its own
paired phase chart. -/
theorem signed (C : ℝ) (C0 : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n q y M V Q r : ℕ} [Fact q.Prime],
      n+2=degree N → 2 < q → q ≤ 2^topBits N →
      ∀ (s : ZMod q),admissible q Q r s →
      ∀ (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ} (_pv : PointData q y M V Q r s v)
        (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w)
        {e e' : ℕ} (o : Request e) (o' : Request e') (X X' : ℕ)
        (F G : ℕ→ℝ) (_Fu : ∀ m,|F m| ≤ 1) (_Gu : ∀ m,|G m| ≤ 1),
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let h := P.input.h.natAbs
      let h' := P.input.h'.natAbs
      let d := ref o X h
      let d' := ref o' X' h'
      let W := SignedPhysicalPlane.bound o N X h C (OriginalUniformSignedScales.power 2048) (32*257*L N)
      let W' := SignedPhysicalPlane.bound o' N X' h' C (OriginalUniformSignedScales.power 2048) (32*257*L N)
      h ≤ N → h' ≤ N → exp (-H N) ≤ d → exp (-H N) ≤ d' →
      |FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (BinaryCoefficientLaw.target (n:=n) P.geom)
        (allowed P.geom n P.root) (tests P.geom n P.root P.input F G)| ≤ 
        74*(W*W')*(D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) →
      |finiteMean N.size (sigma N B) R (fun x=>F (value q Q r f v x)*G (value q Q r f w x))| ≤ 
          d*d'*(D N)^(-7*IntegerInputScales.B N) := by
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [degreeFits dp du,InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    OriginalMainVolumeBudget.normalize C C0,OriginalMainVolumeBudget.published,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),geometry]
    with N dim big norm combine precise geo
  intro B n q y M V Q r pr deg q2 qt s adm f v w pv P e e' o o' X X' F G Fu Gu
    R h h' d d' W W' hN h'N dL d'L estimate
  let ideal := FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (BinaryCoefficientLaw.target (n:=n) P.geom)
    (allowed P.geom n P.root) (tests P.geom n P.root P.input F G)
  let finite := finiteMean N.size (sigma N B) R (fun x=>F (value q Q r f v x)*G (value q Q r f w x))
  have g := marked_finite big (deg.trans_le dim) q2 qt s adm f pv P F G Fu Gu
  have weak := norm e e' X X' h h' o o' ideal hN h'N dL d'L estimate
  have jt : topBits N ≤ N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have qj := qt.trans (Nat.pow_le_pow_right (by decide) jt)
  have prec := precise q (Fact.out : q.Prime).pos qj (exp (-H N)) (by simp)
  have cap := mul_le_mul dL d'L (exp_pos _).le ((exp_pos _).le.trans dL)
  have r0 : 0 ≤ (D N)^(-8*IntegerInputScales.B N) := rpow_nonneg (zero_le_one.trans geo.1) _
  have restore : 16*(q:ℝ)*exp (-((N.size:ℝ)^10)) ≤ d*d'*(D N)^(-8*IntegerInputScales.B N) := by
    refine prec.trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right cap r0
  change |finite-ideal| ≤ _ at g
  change |ideal| ≤ _ at weak
  calc
    |finite| = |(finite-ideal)+ideal| := by rw [sub_add_cancel]
    _ ≤ |finite-ideal|+|ideal| := abs_add_le _ _
    _ ≤ d*d'*(D N)^(-8*IntegerInputScales.B N)+
        d*d'*(D N)^(-8*IntegerInputScales.B N+800001) := add_le_add (g.trans restore) weak
    _ ≤ _ := by
      rw [←mul_add,add_comm ((D N)^(-8*IntegerInputScales.B N))]
      exact mul_le_mul_of_nonneg_left combine
        (mul_nonneg ((exp_pos _).le.trans dL) ((exp_pos _).le.trans d'L))

end Wave3GMainRetimedSignedPair

#print axioms Wave3GMainRetimedSignedPair.signed
