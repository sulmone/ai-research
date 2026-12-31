/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainRoutedRational
public import Wave3GMainPooledCells
public import Wave3GMainMarkedAllowance
import all MainRoutedRational

@[expose] public section

/-! The marked source rational square at the literal pooled octave.
This form also applies when the denominator strip exceeds the parent octave. -/
noncomputable section
namespace MainTenSourceRationalSquareCm

open Finset Filter Real FifthIncoming FifthOwnRationalPopulation
open scoped Classical Topology BigOperators

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000

theorem finite (grh : CharacterAbel.GRH) :
    ∃ C : ℝ,0≤C ∧
      ∀ (q y M V P : ℕ) [Fact q.Prime], 4≤M → 0<envSize M → y≤P →
        q≤V/2 → q≤P → V≤3*M/4 → 2*P≤3*M/4 →
        (∀Q∈fieldPrimes M,sourceAllowance C q M V P Q ≤ sourceReference q y M V P) →
        MainRoutedPooledCells.paidError q y M V P≤(sourceReference q y M V P)^2 →
        sourceSquareMean q y M V P≤52*(sourceReference q y M V P)^2 := by
  obtain ⟨C,C0,square⟩ := MainRoutedPooled.pooledSecondMoment grh
  refine ⟨C,C0,?_⟩
  intro q y M V P prime m4 env yp qv qp vm pm allowance small
  have debt := square q y M V P m4 env yp qv qp vm pm allowance
  change sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q) ≤
    (sourceReference q y M V P)^2 at small
  rw [mul_div_assoc] at debt
  linarith only [debt,small]

end MainTenSourceRationalSquareCm

#print axioms MainTenSourceRationalSquareCm.finite
