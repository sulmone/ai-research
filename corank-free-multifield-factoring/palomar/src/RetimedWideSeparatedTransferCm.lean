/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideRootTransferCm
public import OriginalMainVolumeBudget
public import RetimedWideIdealPairBridgeCm
import all OriginalMainVolumeBudget

@[expose] public section

/-! Transfer a bounded ideal separated-pair residual to the actual
finite coefficient stream, using the same marked or unmarked fibre. -/
noncomputable section
namespace RetimedWideSeparatedTransferCm

open Filter Real Finset IntegerInputScales
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open FifthIncoming FifthChildAlgebra ActualFieldDegree
open AuxiliaryFiniteTransfer (finite ideal)
open PhysicalPointTest
open OriginalUniformSignedScales (power)
open scoped Classical Topology

set_option maxRecDepth 20000
set_option maxHeartbeats 5300000

theorem finite_pair (C : ℝ) (C0 : 0≤C) {δ K : ℝ} (δ0 : 0≤δ) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ {n q Q r e : ℕ},
    n+2=degree δ N → log (q:ℝ)≤K*H N →
    (q=1 ∨ q.Prime ∧ 2<q) → ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q),
    (q=1 ∨ admissible q Q r s) →
    ∀ (U U' h h' : ℕ) (o o' : Request e)
      (S : (Fin (n+2)→ℤ)→ℝ), (∀ x, |S x|≤1) →
    h≤N → h'≤N → exp (-H N)≤ref o U h → exp (-H N)≤ref o' U' h' →
    let W := SignedPhysicalPlane.bound o N U h C (power 2048) (32*257*L N)
    let W' := SignedPhysicalPlane.bound o' N U' h' C (power 2048) (32*257*L N)
    |ideal (Q:=Q) (r:=r) N f s S|≤74*(W*W')*(D N)^(-8*B N)+3*exp (-(100*H N)) →
    |finite (Q:=Q) (r:=r) N f s S|≤(ref o U h)*(ref o' U' h')*
      ((D N)^(-8*B N+800001)+(D N)^(-8*B N)) := by
  filter_upwards [RetimedWideRootTransferCm.finite δ0 K0,RetimedWideRootTransferCm.guards δ0 K0,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),OriginalMainVolumeBudget.normalize C C0,
    IntegerInputScales.geometry] with N transfer guards precision budget geo
  intro n q Q r e degree cap kind f s phase U U' h h' o o' S unit hN h'N dL dL' W W' est
  have qp : 0<q := kind.elim (fun eq => eq ▸ (by decide)) (fun v => v.1.pos)
  have normalized := budget e e U U' h h' o o' (ideal (Q:=Q) (r:=r) N f s S) hN h'N dL dL' est
  have difference := (transfer n q Q r degree cap kind f s phase S unit).2.2
  have fits := (guards q qp cap).2.2.1
  have tiny := precision q qp fits (exp (-H N)) (by simp)
  have product : (exp (-H N))^2≤ref o U h*ref o' U' h' := by
    rw [pow_two]
    exact mul_le_mul dL dL' (exp_pos _).le ((exp_pos _).le.trans dL)
  have bounded := difference.trans (tiny.trans
    (mul_le_mul_of_nonneg_right product (rpow_nonneg (zero_le_one.trans geo.1) _)))
  have compared := abs_sub_le (finite (Q:=Q) (r:=r) N f s S) (ideal (Q:=Q) (r:=r) N f s S) 0
  simp only [sub_zero] at compared
  exact compared.trans ((add_le_add bounded normalized).trans_eq (by ring))

end RetimedWideSeparatedTransferCm

#print axioms RetimedWideSeparatedTransferCm.ideal_pair
#print axioms RetimedWideSeparatedTransferCm.finite_pair
