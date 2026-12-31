/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GFastSource
public import Wave3GRawOrdinary
public import Batteries.Tactic.OpenPrivate
import all FifthIncomingDebit

@[expose] public section

noncomputable section
namespace Wave3GSourceProbability

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales

/-- The lower bound as an event on the exact fixed-address coefficient
reader. The guard and the scheduler's later acceptance remain separate. -/
theorem probabilityAt (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {κ W a cap ε : ℝ} (κ1 : 1<κ) (κ2 : κ<2) (W0 : (1/2:ℝ)<W)
    (a0 : (1/2:ℝ)<a) (a1 : a≤1) (cap0 : 0<cap)
    (slack : (1/2:ℝ)≤15*κ*W-18/κ) (eps : 0<ε)
    (rate : (1/κ+κ*W)/(3*a)+ε<1) (room : a/10<1/κ+κ*W) :
    ∀ᶠ N : ℕ in atTop, ∀ (jp : 0<N.size) (n y Q r : ℕ) (s : ZMod 1) (v : ℕ × ℕ)
      (c e : ℕ → ℤ),
      n+2=ActualFieldDegree.degree κ N →
      Q∈fieldPrimes (height κ N) → r∈offsets (height κ N) →
      PointData 1 y (height κ N) (alphabet κ W N) Q r s v →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree κ N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤ActualFieldDegree.degree κ N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      (Stage2PhysicalScales.pointConstant/2)*
        exp (-(((1/κ+κ*W)/(3*a)+ε)*H N))≤
        (SharedRootDrawCm.coefficientLaw N n jp).prob
          (Wave3GRawOrdinary.hit (alphabet κ a N) Q r f v) := by
  filter_upwards [Wave3GFastSource.finitePoint rh grh κ1 κ2 W0 a0 a1 cap0 slack eps rate room]
    with N lower
  intro jp n y Q r s v c e dg hQ hr pv anchor digits parity f unit
  rw [Wave3GRawOrdinary.actual_single jp _ Q r f s v]
  exact lower n y Q r s v c e dg hQ hr pv anchor digits parity unit

open private decoded from FifthIncomingDebit

/-- For a word which reaches the physical guard's field result, the
ordinary source event is exactly smoothness of that returned field's
homogeneous norm. -/
theorem reachedField {N n : ℕ} [NeZero N] (cut Q r : ℕ) (v : ℕ×ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (hLen : xs.length=n+2)
    (G : FieldIncidences.Form (n+2))
    (draw : PhysicalFieldSetup.run (N:=N) Q r f xs=.row G) :
    Wave3GRawOrdinary.hit cut Q r f v xs ↔ SmoothIntervals.smooth cut (FieldIncidences.norm G v) := by
  have h := PhysicalFieldSetup.returned Q r f xs G draw
  have complete := (decoded hLen).mp h.complete
  have form : G=sampledForm Q r f (VectorCoefficientLaw.listed
      (PhysicalFiniteSampler.decode (n+2) xs)) := h.coefficients
  rw [form]
  unfold Wave3GRawOrdinary.hit FifthChildPointCase.value FieldIncidences.norm
  simp only [iff_true_intro complete,true_and,Nat.cast_one,Int.ediv_one]

end Wave3GSourceProbability

#print axioms Wave3GSourceProbability.probabilityAt
#print axioms Wave3GSourceProbability.reachedField
