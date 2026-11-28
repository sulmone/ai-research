import PacketModes

namespace OneStepIndex
open Polynomial Finset DetDLP.AppendixD4
set_option autoImplicit false

variable {a u l p : ℕ} {G : Graph} {lbl : Label a G} {hu : u ≤ a} {f : ℤ[X]}

/-- Count complete branch records by grid position. A record contains all 64 groups. -/
def blockSize (s : Step lbl hu f l p) (j : Fin (2^(a+1))) :=
  if h : node j ≠ 0 ∧ level j < u then points G.nE a * (s.modes ⟨j,h⟩).count else 0

def branchCount (s : Step lbl hu f l p) := ∑ j, blockSize s j

private def blocks (s : Step lbl hu f l p) :
    ((j : Fin (2^(a+1))) × Fin (blockSize s j)) ≃ Branch s where
  toFun z := if h : node z.1 ≠ 0 ∧ level z.1 < u then
    ⟨⟨z.1,h⟩, finProdFinEquiv.symm (z.2.cast (by simp [blockSize, h]))⟩
    else False.elim (by have hz := z.2.isLt; simp [blockSize, h] at hz)
  invFun z := ⟨z.1.val, (finProdFinEquiv z.2).cast (by simp [blockSize, z.1.property])⟩
  left_inv := by
    rintro ⟨j,k⟩
    have h : node j ≠ 0 ∧ level j < u := by
      by_contra hh
      have hk := k.isLt
      simp [blockSize,hh] at hk
    dsimp only
    rw [dif_pos h]
    simp only [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
  right_inv := by
    rintro ⟨⟨j,h⟩,k,b⟩
    simp [h]

/-- Reverse prefix-sum lookup, followed by quotient and remainder in the selected block. -/
def branchAt (s : Step lbl hu f l p) : Fin (branchCount s) ≃ Branch s :=
  finSigmaFinEquiv.symm.trans (blocks s)

theorem branchCount_eq (s : Step lbl hu f l p) :
    branchCount s = Fintype.card (Branch s) := by simpa using Fintype.card_congr (branchAt s)

def branchOrder (s : Step lbl hu f l p) : Fin (Fintype.card (Branch s)) ≃ Branch s :=
  (finCongr (branchCount_eq s).symm).trans (branchAt s)

theorem branch_rank_formula (s : Step lbl hu f l p) (z : Branch s) :
    ((branchAt s).symm z).val =
      (∑ j : Fin z.1.val.val, blockSize s (Fin.castLE z.1.val.isLt.le j)) +
        (z.2.2.val + (s.modes z.1).count * z.2.1.val) := by
  change (finSigmaFinEquiv ((blocks s).symm z)).val = _
  rw [finSigmaFinEquiv_apply]
  rfl

#print axioms branchOrder
#print axioms branch_rank_formula
end OneStepIndex
