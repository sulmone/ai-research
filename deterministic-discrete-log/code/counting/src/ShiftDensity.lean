import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Defs

namespace DirectionAudit

/-- For any labeling, at most half of the known exponents can satisfy both
a zero test and a translated test at a distinct requested label. -/
theorem two_tests {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq R]
    (f : G → R) (a : G) (z v : R) (hne : z ≠ v) :
    2 * (Finset.univ.filter (fun x : G => f x = z ∧ f (x+a) = v)).card
      ≤ Fintype.card G := by
  classical
  let s := Finset.univ.filter (fun x : G => f x = z ∧ f (x+a) = v)
  let t := s.image (fun x => x+a)
  have ce : t.card = s.card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  have dis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    have h1 : f (y+a) = z := (Finset.mem_filter.mp hx).2.1
    have h2 : f (y+a) = v := (Finset.mem_filter.mp hy).2.2
    exact hne (h1.symm.trans h2)
  have h := Finset.card_le_card (Finset.subset_univ (s ∪ t))
  rw [Finset.card_union_of_disjoint dis,ce,Finset.card_univ,← Nat.two_mul] at h
  exact h

end DirectionAudit
#print axioms DirectionAudit.two_tests
