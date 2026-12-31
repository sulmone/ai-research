/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainPrivateGenusLimit
public import KalaiCompositeRow
import all MainPrivateGenusLimit
import all KalaiCompositeRow

@[expose] public section

/-! Cardinality of any squaring-map fibre in `KalaiCompositeRow.Classes u v`
is bounded by `MainPrivateGenusLimit.squareMapCard (u * v)`. -/
noncomputable section
namespace Wave3GConcreteAuxPoolSetupCm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem card_sq_congr {d₁ d₂ : ℤ}
    [i₁ : IsDomain (Zsqrtd d₁)] [i₂ : IsDomain (Zsqrtd d₂)] (h : d₁ = d₂) :
    Nat.card {g : ClassGroup (Zsqrtd d₁) // g ^ 2 = 1} =
      Nat.card {g : ClassGroup (Zsqrtd d₂) // g ^ 2 = 1} := by
  subst h
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi
  rfl

theorem sq_fibre_card_le_squareMapCard {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (pos : 0 < u * v) (a : KalaiCompositeRow.Classes u v) :
    ((Finset.univ : Finset (KalaiCompositeRow.Classes u v)).filter
        (fun T => T ^ 2 = a ^ 2)).card ≤
      MainPrivateGenusLimit.squareMapCard (u * v) := by
  let f : KalaiCompositeRow.Classes u v → KalaiCompositeRow.Classes u v := fun T => a⁻¹ * T
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h := congrArg (fun z => a * z) hxy
    simpa [f, mul_assoc] using h
  have h1 : ((Finset.univ : Finset (KalaiCompositeRow.Classes u v)).filter
        (fun T => T ^ 2 = a ^ 2)).card ≤
      ((Finset.univ : Finset (KalaiCompositeRow.Classes u v)).filter
        (fun S => S ^ 2 = 1)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro T hT
      have hsq : T ^ 2 = a ^ 2 := (Finset.mem_filter.mp hT).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [f, mul_pow, hsq, inv_pow, inv_mul_cancel]
    · intro x _ y _ hxy
      exact hf_inj hxy
  letI : IsDomain (Zsqrtd (KalaiClassLaw.disc (u * v))) := MainPrivateGenusLimit.orderDomain pos
  have hdisc : (-3 * (u : ℤ) * (v : ℤ)) = KalaiClassLaw.disc (u * v) := by
    unfold KalaiClassLaw.disc
    push_cast
    ring
  have h2 : ((Finset.univ : Finset (KalaiCompositeRow.Classes u v)).filter
        (fun S => S ^ 2 = 1)).card =
      Nat.card (MainPrivateGenusLimit.SquareClasses (u * v)) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_sq_congr hdisc
  rw [MainPrivateGenusLimit.squareMapCard_eq pos]
  exact h1.trans_eq h2

end Wave3GConcreteAuxPoolSetupCm

#print axioms Wave3GConcreteAuxPoolSetupCm.sq_fibre_card_le_squareMapCard
