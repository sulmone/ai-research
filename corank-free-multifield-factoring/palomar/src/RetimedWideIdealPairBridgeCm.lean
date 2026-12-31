/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryFiniteTransfer
public import FifthChildAnyModulus
import all AuxiliaryFiniteTransfer
import all FifthChildAnyModulus

@[expose] public section

/-! Transfer a bounded ideal separated-pair residual to the actual
finite coefficient stream, using the same marked or unmarked fibre. -/
noncomputable section
namespace RetimedWideSeparatedTransferCm

open Filter Real Finset IntegerInputScales
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open FifthIncoming FifthChildAlgebra ActualFieldDegree
open AuxiliaryPrintedScales (noise)
open AuxiliaryFiniteTransfer (finite ideal)
open PhysicalPointTest
open OriginalUniformSignedScales (power)
open scoped Classical Topology

set_option maxRecDepth 8000
set_option maxHeartbeats 700000

theorem ideal_pair {n q y M V Q r N : ℕ} {s : ZMod q}
    (kind : q=1 ∨ q.Prime ∧ 2<q) (phase : q=1 ∨ admissible q Q r s)
    (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
    (pv : PointData q y M V Q r s v)
    (g : Geometry) (root : Root g n) (a : Input g n root)
    (av : g.a=(v.1:ℤ)) (bv : g.b=(v.2:ℤ)) (aw : g.A=(w.1:ℤ)) (bw : g.B=(w.2:ℤ))
    (σ : g.σ=(noise N:ℝ)) (rq : root.q=(q:ℤ))
    (left : a.F=FieldIncidences.evaluation f v) (right : a.F'=FieldIncidences.evaluation f w)
    (hv : a.h=FifthSourceUnit.step Q r v) (hw : a.h'=FifthSourceUnit.step Q r w)
    (u t : ℕ→ℝ) :
    ideal (Q:=Q) (r:=r) N f s
      (fun c => u (FifthChildPointCase.value q Q r f v c)*t (FifthChildPointCase.value q Q r f w c)) =
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a u t) := by
  rcases kind with eq | ⟨prime, odd⟩
  · have one : root.q=1 := by simp only [rq,eq,Nat.cast_one]
    simp only [ideal,ite_eq_left eq]
    unfold FibreWeights.conditioned FibreWeights.mean
    simp_rw [Set.indicator_of_mem (FifthSourcePairCase.targetAllowed g n root one _),
      FifthChildPointCase.testsAt f v w g root a av bv aw bw rq left right hv hw u t,mul_one]
    rw [σ]
  · let _ : Fact q.Prime := ⟨prime⟩
    simp only [ideal,ite_eq_right prime.ne_one,←σ]
    exact FifthChildAnyModulus.conditionalPlane f odd s (phase.resolve_left prime.ne_one)
      pv g root a av bv aw bw rq left right hv hw u t

end RetimedWideSeparatedTransferCm

#print axioms RetimedWideSeparatedTransferCm.ideal_pair
