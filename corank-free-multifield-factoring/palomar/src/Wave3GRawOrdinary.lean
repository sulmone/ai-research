/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NativeAuxiliarySamplerLaw
public import AuxiliaryFiniteTransfer
public import SharedRootDrawCm
import all NativeAuxiliarySamplerLaw
import all AuxiliaryFiniteTransfer

@[expose] public section

noncomputable section
namespace Wave3GRawOrdinary

open FiniteExpectation NativeAuxiliarySamplerLaw
open scoped Classical

/-- A successful ordinary source observation requires a complete
coefficient word and smoothness of its actual homogeneous evaluation. -/
def hit {n : ℕ} (cut Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (xs : List (Option ℤ)) : Prop :=
  let x := PhysicalFiniteSampler.decode (n+2) xs
  xs=VectorCoefficientLaw.listed x ∧
    SmoothIntervals.smooth cut (FifthChildPointCase.value 1 Q r f v x)

def score {n : ℕ} (cut Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) : ℝ :=
  ScalarPopulations.ordinary cut (FifthChildPointCase.value 1 Q r f v x)

theorem actual_single {n N : ℕ} (jp : 0<N.size) (cut Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (s : ZMod 1) (v : ℕ×ℕ) :
    (SharedRootDrawCm.coefficientLaw N n jp).prob (hit cut Q r f v) =
      AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (score cut Q r f v) := by
  change (coeff n N jp).prob _ = _
  unfold Law.prob
  have p (F : List (Option ℤ) → ℝ) : (coeff n N jp).mean F =
      DyadicCoefficientDraw.tape (AuxiliaryPrintedScales.noise N) N.size (n+2) F :=
    OriginalFiniteCoefficientLaw.original _ _ (SharedRootDrawCm.noise_pos N) jp _ F
  rw [p,AuxiliaryFiniteTransfer.finite,ite_eq_left rfl]
  congr 1
  funext xs
  unfold hit DyadicSearchLaw.completed score ScalarPopulations.ordinary
  by_cases complete : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · simp only [iff_true_intro complete, true_and, ite_true]
  · simp only [iff_false_intro complete, false_and, ite_false]

/-- One coefficient word is shared by the two evaluations. Incomplete
words make zero contribution to the joint smooth observation. -/
theorem actual_pair {n N : ℕ} (jp : 0<N.size) (cut Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (s : ZMod 1) (v w : ℕ×ℕ) :
    (SharedRootDrawCm.coefficientLaw N n jp).prob (fun xs => hit cut Q r f v xs ∧ hit cut Q r f w xs) =
      AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s
        (fun x => score cut Q r f v x * score cut Q r f w x) := by
  change (coeff n N jp).prob _ = _
  unfold Law.prob
  have p (F : List (Option ℤ) → ℝ) : (coeff n N jp).mean F =
      DyadicCoefficientDraw.tape (AuxiliaryPrintedScales.noise N) N.size (n+2) F :=
    OriginalFiniteCoefficientLaw.original _ _ (SharedRootDrawCm.noise_pos N) jp _ F
  rw [p,AuxiliaryFiniteTransfer.finite,ite_eq_left rfl]
  congr 1
  funext xs
  unfold hit DyadicSearchLaw.completed score ScalarPopulations.ordinary
  by_cases complete : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · simp only [iff_true_intro complete,true_and,ite_true]
    by_cases hv : SmoothIntervals.smooth cut
        (FifthChildPointCase.value 1 Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) <;>
      by_cases hw : SmoothIntervals.smooth cut
        (FifthChildPointCase.value 1 Q r f w (PhysicalFiniteSampler.decode (n+2) xs)) <;>
      simp [hv,hw]
  · simp only [iff_false_intro complete,false_and,ite_false]

end Wave3GRawOrdinary

#print axioms Wave3GRawOrdinary.actual_single
#print axioms Wave3GRawOrdinary.actual_pair
