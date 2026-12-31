/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveLoadCm

@[expose] public section

/-! A positive actual Main cofactor incidence has the full child mark
on the same reached coefficient vector. Exchange the finite parent
bands without changing the physical carrier or retained field. -/
noncomputable section
namespace MainMarkedNativeChildExchangeCm

open Finset FifthIncoming FifthIncomingPublic FieldIncidences
open MainParentChildIncidences (tapeForm carrier)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5100000

theorem term {N n q y M V Y Q r P : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (len : xs.length=n+2)
    (full : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (Qq : Q.Coprime q) (Nq : ¬q∣N) (anchor : evaluation f (r,Q)=(N:ℤ))
    (s : ZMod q) (w : ℕ→ℝ) (w0 : ∀ p∈CompleteBandMoment.band P,0 ≤ w p)
    (parent : ℕ→ℕ→Prop) (bad : Prop) :
    let F := tapeForm Q r f xs
    let S := carrier y M V Q r
    (∑p∈CompleteBandMoment.band P,∑t∈range p,
      if parent p t ∧ bad then w p*(X F S Y p t q s.val:ℝ) else 0)  ≤ 
    if marked Q r f s xs ∧ bad then MainMarkedOctaveLoadCm.load y M V Y P Q r f s xs w else 0 := by
  intro F S
  by_cases h : marked Q r f s xs ∧ bad
  · rw [ite_eq_left h]
    unfold MainMarkedOctaveLoadCm.load
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro t _
    split
    · exact le_rfl
    · exact mul_nonneg (w0 p hp) (Nat.cast_nonneg _)
  · rw [ite_eq_right h]
    refine sum_nonpos fun p hp => sum_nonpos fun t _ => ?_
    split
    · rename_i hit
      have none : X F S Y p t q s.val=0 := by
        by_contra H
        have pos := Nat.pos_of_ne_zero H
        exact h ⟨AuxiliaryActualIncidence.completeChild f S Y t s xs len full Qq Nq anchor pos,hit.2⟩
      simp only [none,Nat.cast_zero,mul_zero,le_refl]
    · exact le_rfl

end MainMarkedNativeChildExchangeCm

#print axioms MainMarkedNativeChildExchangeCm.term
