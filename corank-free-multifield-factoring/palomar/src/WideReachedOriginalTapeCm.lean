/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedErasureRawMixCm
public import NativeAuxiliarySamplerLaw
public import PhysicalUnmarkedLaw
public import AuxiliaryCleanTape
import all NativeAuxiliarySamplerLaw
import all PhysicalUnmarkedLaw
import all AuxiliaryCleanTape

@[expose] public section

/-! Identify the mixed-field bad-event debit with the checked original
marked-debit input law on literal coefficients. -/
noncomputable section
namespace WideReachedOriginalTapeCm

open FiniteExpectation FifthIncoming
open OriginalFieldLaw (Tape joint)
open RelaxedDispatchCm (Mount)
open WideReachedTreeDebitCm (Good)
open WideReachedErasureRawMixCm (bad)
open scoped Classical

set_option maxRecDepth 23000
set_option maxHeartbeats 4400000

abbrev Raw := Tape (ℕ×ℕ) (List (Option ℤ))

def law (N n M : ℕ) (large : 64≤N.size) (positive : 0<envSize M) : Law Raw :=
  joint (PhysicalUnmarkedLaw.rational M positive) (fun _=>NativeAuxiliarySamplerLaw.coeff n N (by omega))

def reached {N : ℕ} (keep : ℕ→ℕ→List (Option ℤ)→Prop) (mount : ℕ→ℕ→List (Option ℤ)→Mount N) (z : Raw) :
    Option (Mount N) :=
  if keep z.1.1 z.1.2 z.2 then some (mount z.1.1 z.1.2 z.2) else none

theorem tape (N n M : ℕ) (large : 64≤N.size) (positive : 0<envSize M)
    (f : ℕ→ℕ→List (Option ℤ)→ℝ) :
    (law N n M large positive).mean (fun z=>f z.1.1 z.1.2 z.2)=
      AuxiliaryCleanTape.tapeMean (AuxiliaryActualRootLaw.sampler N large) M (n+2) f := by
  rw [AuxiliaryCleanTape.tapeEq]
  refine (PhysicalUnmarkedLaw.integrate (NativeAuxiliarySamplerLaw.coeff n N (by omega)) M positive f).trans ?_
  apply congrArg (originalMean M)
  funext Q r
  exact OriginalFiniteCoefficientLaw.original _ _ _ _ _ _

theorem bad_exact {N : ℕ} (n M p : ℕ) (large : 64≤N.size) (positive : 0<envSize M)
    (keep : ℕ→ℕ→List (Option ℤ)→Prop) (mount : ℕ→ℕ→List (Option ℤ)→Mount N) :
    (law N n M large positive).mean (bad (reached keep mount) p)=
      AuxiliaryCleanTape.tapeMean (AuxiliaryActualRootLaw.sampler N large) M (n+2) (fun Q r xs=>
        let c := mount Q r xs
        if keep Q r xs ∧ ¬Good c (.source p) (c.field.S.first::c.field.S.tail) then 1 else 0) := by
  rw [←tape N n M large positive]
  apply Law.congr
  intro z _
  by_cases k : keep z.1.1 z.1.2 z.2
  · by_cases good : Good (mount z.1.1 z.1.2 z.2) (.source p)
        ((mount z.1.1 z.1.2 z.2).field.S.first::(mount z.1.1 z.1.2 z.2).field.S.tail)
    · simp [bad,reached,k,good]
    · simp [bad,reached,k,good]
  · simp [bad,reached,k]

end WideReachedOriginalTapeCm

#print axioms WideReachedOriginalTapeCm.tape
#print axioms WideReachedOriginalTapeCm.bad_exact
