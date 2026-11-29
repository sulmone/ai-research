import Ledger.Parameters
import Mathlib.Analysis.Real.Sqrt

namespace Ledger

-- Sections 7 and 13 only supply *leading* coefficients, after dropping o(1).
-- A row is the charge allowed by the ledger, not a runtime on a finite input.
def rationalLoss := 1 / (3*κ*b)
def nearPoint := κ*g/3 + (1+2*H)*rationalLoss
def farPoint := κ*s/(3*r)
def topPoint := κ/(3*ratio)
def nearJoint := nearPoint + rationalLoss
def farJoint := farPoint + rationalLoss*(1+s*x m)
def topJoint := topPoint + rationalLoss
def quota := b + 2*ξ

def rawNear := quota + nearJoint
def rawFar := quota + farJoint
def rawTop := quota + topJoint
def recognitionNear := quota + nearPoint
def internalPrice : ℚ := 201/100
def farRadicand := 2*r*x m/(3*κ)
def topRadicand := 2*x m/(3*κ)
-- Frozen ledger sqrt_above rounds *up* on the 10^-15 grid.
-- farRoot replaces sqrt(2*r*x_m/(3κ)); topRoot replaces sqrt(2*x_m/(3κ)).
def farRoot : ℚ := 154995871599235/10^15
def topRoot : ℚ := 303971913004161/10^15
def recognitionFar := quota + farPoint + internalPrice*farRoot
def recognitionTop := quota + topPoint + τ*topRoot
def trialDivisionSetup := b
def assembly := 2*b
def dependence := 2*b
def multiplier : ℚ := 18/17
def products := b + multiplier*b
def rootVerification := (1+multiplier)*b
def shortProbes : ℚ := 0
def retainedSigns := b
def sorting := b
def expandedSigns := 2*b
def admissions := b+ξ
-- At stage i count all m-i interior masses still outstanding, then the terminal mass.
def tailMass (i : ℕ) := ((m-i : ℕ) : ℚ)*interiorMass + lastMass
def shapeDraws := b+ξ+tailMass 1/3
def privateScreen (i : ℕ) := b+ξ+tailMass i/3 + τ*w i

inductive OtherRow
  | rawNear | rawFar | rawTop | recognitionNear | recognitionFar | recognitionTop
  | trialDivisionSetup | assembly | dependence | products | rootVerification
  | shortProbes | retainedSigns | sorting | expandedSigns | admissions | shapeDraws
  deriving DecidableEq, Repr

def charge : OtherRow → ℚ
  | .rawNear => rawNear
  | .rawFar => rawFar
  | .rawTop => rawTop
  | .recognitionNear => recognitionNear
  | .recognitionFar => recognitionFar
  | .recognitionTop => recognitionTop
  | .trialDivisionSetup => trialDivisionSetup
  | .assembly => assembly
  | .dependence => dependence
  | .products => products
  | .rootVerification => rootVerification
  | .shortProbes => shortProbes
  | .retainedSigns => retainedSigns
  | .sorting => sorting
  | .expandedSigns => expandedSigns
  | .admissions => admissions
  | .shapeDraws => shapeDraws

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem other_lt (j : OtherRow) : charge j < budget := by
  cases j <;> decide +kernel

theorem sqrtBrackets :
    0 < farRoot - 1/10^15 ∧ (farRoot-1/10^15)^2 ≤ farRadicand ∧ farRadicand < farRoot^2 ∧
    0 < topRoot - 1/10^15 ∧ (topRoot-1/10^15)^2 ≤ topRadicand ∧ topRadicand < topRoot^2 := by
  decide +kernel

theorem realRecognition :
    (quota + farPoint : ℚ) + (internalPrice : ℝ)*Real.sqrt (farRadicand : ℝ) ≤
        (recognitionFar : ℝ) ∧
    (quota + topPoint : ℚ) + (τ : ℝ)*Real.sqrt (topRadicand : ℝ) ≤
        (recognitionTop : ℝ) := by
  obtain ⟨_, _, hf, _, _, ht⟩ := sqrtBrackets
  have upper (a u : ℚ) (hu : 0 ≤ u) (ha : a < u^2) :
      Real.sqrt (a : ℝ) ≤ (u : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by exact_mod_cast hu, by exact_mod_cast ha.le⟩
  constructor
  · unfold recognitionFar
    push_cast
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (upper farRadicand farRoot (by decide +kernel) hf) (show (0 : ℝ) ≤ (internalPrice : ℝ) by norm_num [internalPrice]))
  · unfold recognitionTop
    push_cast
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (upper topRadicand topRoot (by decide +kernel) ht) (show (0 : ℝ) ≤ (τ : ℝ) by norm_num [τ, scalar, trials]))

end Ledger
