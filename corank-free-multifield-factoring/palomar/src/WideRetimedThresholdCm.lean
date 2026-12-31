/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideAuxHandoffCm
public import Batteries.Tactic.OpenPrivate
import all LatePrivateCutoffs

@[expose] public section

/-! Match each physical cutoff to its rounded analytic alphabet.
The terminal threshold uses the shared rational-base degree. -/
noncomputable section
namespace WideRetimedThresholdCm

open AuxiliaryPrintedScales (alphabet)
open RetimedWideGeometryCm (degreeRate)
open WideAuxNumericScheduleCm (Rates threshold frame first)
open private ceilCast from LatePrivateCutoffs

set_option maxRecDepth 25000
set_option maxHeartbeats 3100000

theorem common (b : ℚ) (N : ℕ) : LatePrivateCutoffs.units b N = alphabet (83/100) b N := by
  unfold LatePrivateCutoffs.units AuxiliaryPrintedScales.alphabet AuxiliaryPrintedScales.bits
  congr 1
  rw [←ceilCast, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  norm_num [FifthWindowCase.timeBits,AuxiliaryPrintedScales.time,FifthWindowCase.mainDegree]

def cutDegree (r : Rates) (x : ℚ) : ℝ :=
  if x = r.base then 83/100 else degreeRate r.base

theorem positive (r : Rates) (basePos : 0 < (r.base : ℝ)) (x : ℚ) : 0 < cutDegree r x := by
  unfold cutDegree
  split
  · norm_num
  · unfold degreeRate
    positivity

theorem exact (r : Rates) {N d : ℕ}
    (degree : d = ActualFieldDegree.degree (degreeRate r.base) N) (x : ℚ) :
    threshold r N d x = alphabet (cutDegree r x) x N := by
  unfold threshold cutDegree
  by_cases base : x = r.base
  · subst x
    simp [WideAuxNumericScheduleCm.algebraicBase, common]
  · rw [ite_eq_right base, ite_eq_right base]
    exact WideAuxHandoffCm.alphabet r degree x

theorem inner (r : Rates) {N d : ℕ}
    (degree : d = ActualFieldDegree.degree (degreeRate r.base) N) (i : ℕ) :
    let child := r.iter (i+1)
    (frame r N d i).child = alphabet (cutDegree r child) child N := exact r degree _

theorem source (r : Rates) {N d : ℕ}
    (degree : d = ActualFieldDegree.degree (degreeRate r.base) N) :
    let child := r.iter 0
    (first r N d).child = alphabet (cutDegree r child) child N := exact r degree _

end WideRetimedThresholdCm

#print axioms WideRetimedThresholdCm.inner
#print axioms WideRetimedThresholdCm.source
