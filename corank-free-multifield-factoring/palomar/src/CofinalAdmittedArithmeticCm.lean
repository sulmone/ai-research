/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitYProbability
public import CompiledBatchCm
public import Batteries.Tactic.OpenPrivate
import all BitYProbability
import all CompiledBatchCm

@[expose] public section

/-! Reuse the existing preprocessing split and the exact finite sampler scale. -/
noncomputable section
namespace CofinalAdmittedArithmeticCm

open Filter
open KalaiClassLaw (Reduced cap)
open KalaiOuterAcceptance (scale)
open private primeTest from CompiledBatchCm

theorem sampler_scale : ∀ᶠ N : ℕ in atTop,3 ≤ scale N := by
  filter_upwards [eventually_ge_atTop (16:ℕ)] with N large
  have capWidth : 8≤cap N := Nat.le_sqrt.mpr (by change (8:ℕ)^2≤4*N; omega)
  by_contra tooSmall
  have exponent : scale N≤2 := by omega
  have upper : 2^scale N≤4 := Nat.pow_le_pow_right (by decide) exponent
  have covered := KalaiOuterAcceptance.scale_covers N
  omega

theorem split (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
      0<N ∧ Odd N ∧ MainPrivateGenusLimit.Rough N ∧ 3 ≤ scale N ∧ Nonempty (Reduced N) ∧
      ∃ u v : ℕ,u*v=N ∧ 2<u ∧ 2<v ∧ u.Coprime (3*v) := by
  have correct := primeTest rh grh
  filter_upwards [sampler_scale,eventually_ge_atTop (2:ℕ)] with N large enough
  intro composite ok
  have notPrime : ¬N.Prime := fun prime=>by
    have yes := (correct N).mpr prime
    rw [composite] at yes
    cases yes
  have positive : 0<N := by omega
  exact ⟨positive,ok.2.1,ok.2.2.1,large,KalaiClassLaw.nonempty_reduced positive,
    KalaiAdaptiveTranscript.split_after_preprocessing N (by omega) ok.1 notPrime ok.2.2.2⟩

end CofinalAdmittedArithmeticCm

#print axioms CofinalAdmittedArithmeticCm.split
