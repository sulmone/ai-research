import Modes
import Packet

namespace OneStepIndex
open Polynomial Finset DetDLP.AppendixD4 Cslib.Circuits.Frontier
set_option autoImplicit false

abbrev Addr (P H r : ℕ) := Fin P × Fin H × Fin r

def flat (P H r : ℕ) : Addr P H r ≃ Fin (P*(H*r)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

def price (P H r : ℕ) (z : Fin (P*(H*r))) := ((flat P H r).symm z).2.2.val + 1

private theorem price_fiber (P H r b : ℕ) :
    (univ.filter fun z => price P H r z = b).card ≤ P*H := by
  let s := univ.filter fun z => price P H r z = b
  let addr (z : s) := (flat P H r).symm z.val
  let stripe (z : s) : Fin P × Fin H := ((addr z).1, (addr z).2.1)
  have hinj : Function.Injective stripe := by
    intro x y h
    apply Subtype.ext
    apply (flat P H r).symm.injective
    have hx := (mem_filter.mp x.property).2
    have hy := (mem_filter.mp y.property).2
    refine Prod.ext ?_ ?_
    · exact congrArg (fun z : Fin P × Fin H => z.1) h
    refine Prod.ext ?_ ?_
    · exact congrArg (fun z : Fin P × Fin H => z.2) h
    apply Fin.ext
    exact Nat.add_right_cancel (hx.trans hy.symm)
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective stripe hinj

/-- Use precisely the packet/tile/degree addresses with degree + 1 < q. -/
def packetModes {a : ℕ} {G : Graph} {lbl : Label a G} (pk : Packing lbl) (i : Fin a) (r : ℕ) :
    Modes G.nE (tileScale a i.val) (r+1) :=
  let H := 2^(i.val+1)
  modes (Nat.succ_pos _) (price pk.count H r)
    (fun z => ⟨Nat.succ_pos _, Nat.succ_lt_succ ((flat pk.count H r).symm z).2.2.isLt⟩)
    (fun b => by
      have hp := Nat.mul_le_mul_right (tileScale a i.val) (price_fiber pk.count H r b)
      have he : H * tileScale a i.val = 2^a*2 := by
        dsimp [H, tileScale]
        rw [← pow_add, show i.val + 1 + (a-i.val) = a+1 by have := i.isLt; omega, pow_succ]
      rw [Nat.mul_assoc, he] at hp
      exact hp.trans (by rw [← Nat.mul_assoc]; have := pk.bounded; omega))

abbrev Compact (P H r : ℕ) :=
  {x : Fin (P*(H*r)) → Fin (r+1) // ∑ z, price P H r z * (x z).val < r+1}

private def extend {P H r : ℕ} (x : Fin (P*(H*r)) → Fin (r+1)) (z : Addr P H (r+1)) : ℕ :=
  Fin.lastCases 0 (fun b => (x (flat P H r (z.1,z.2.1,b))).val) z.2.2

private theorem extend_cost {P H r : ℕ} (x : Fin (P*(H*r)) → Fin (r+1)) :
    (∑ z : Addr P H (r+1), (z.2.2.val+1) * extend x z) = ∑ k, price P H r k * (x k).val := by
  rw [← (flat P H r).sum_comp (fun k => price P H r k * (x k).val)]
  simp only [Fintype.sum_prod_type, price, Equiv.symm_apply_apply]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro y _
  rw [Fin.sum_univ_castSucc]
  simp [extend]

abbrev Full (P H r : ℕ) :=
  {x // x ∈ TensorNetwork.modeBudget (fun z : Addr P H (r+1) => z.2.2.val+1) (r+1)}

private theorem full_cost {P H r : ℕ} (x : Full P H r) :
    ∑ z, (z.2.2.val+1) * x.val z < r+1 :=
  (TensorNetwork.mem_modeBudget (fun _ => Nat.succ_pos _)).mp x.property

private theorem term_lt {P H r : ℕ} (x : Full P H r) (z : Addr P H (r+1)) :
    (z.2.2.val+1) * x.val z < r+1 :=
  (single_le_sum (fun j _ => Nat.zero_le ((j.2.2.val+1) * x.val j)) (mem_univ z)).trans_lt (full_cost x)

private def restrict {P H r : ℕ} (x : Full P H r) (k : Fin (P*(H*r))) : Fin (r+1) :=
  let z := (flat P H r).symm k
  let j : Addr P H (r+1) := (z.1,z.2.1,z.2.2.castSucc)
  ⟨x.val j, (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt (term_lt x j)⟩

private theorem extend_restrict {P H r : ℕ} (x : Full P H r) : extend (restrict x) = x.val := by
  funext ⟨p,y,b⟩
  refine Fin.lastCases ?_ (fun j => ?_) b
  · simp only [extend, Fin.lastCases_last]
    have h := term_lt x (p,y,Fin.last r)
    simp only [Fin.val_last] at h
    by_contra hn
    have hh := Nat.mul_le_mul_left (r+1) (show 1 ≤ x.val (p,y,Fin.last r) by omega)
    simp only [Nat.mul_one] at hh
    omega
  · simp [extend, restrict]

/-- Dropping precisely the forced-zero digits preserves the whole Frontier budget set. -/
def fullEquiv (P H r : ℕ) : Compact P H r ≃ Full P H r where
  toFun x := ⟨extend x.val, (TensorNetwork.mem_modeBudget (fun _ => Nat.succ_pos _)).mpr
    (by rw [extend_cost]; exact x.property)⟩
  invFun x := ⟨restrict x, by rw [← extend_cost, extend_restrict]; exact full_cost x⟩
  left_inv x := by
    apply Subtype.ext
    funext k
    apply Fin.ext
    simp [restrict, extend]
  right_inv x := Subtype.ext (extend_restrict x)

def packetOrder {a : ℕ} {G : Graph} {lbl : Label a G} (pk : Packing lbl) (i : Fin a) (r : ℕ) :
    Fin (packetModes pk i r).count ≃ Full pk.count (2^(i.val+1)) r :=
  (packetModes pk i r).tuples.trans (fullEquiv ..)

/-- D.16 after reindexing the Frontier sum by the new public mode ranks. -/
theorem deformation_by_rank {a u : ℕ} {G : Graph} {lbl : Label a G} (pk : Packing lbl)
    {f : ℤ[X]} (hf : f.Monic) {l p : ℕ} (T : Tensor G (DetDLP.ResidualScalarOracle.B f l p))
    (r : ℕ) (hu : u ≤ a) (t : Node a u) (k : ℕ) :
    deformation pk hf (r+1) (node t.val) k T =
      ∑ b : Fin (packetModes pk (coord hu t) r).count, ∏ g : Fin 64,
        (((DlpBridge.splitting pk hf (r+1) T hu t k).child
          (packetOrder pk (coord hu t) r b).val g).contraction) := by
  rw [DlpBridge.deformation_eq_sum_children pk hf (r+1) T hu t k]
  let e := packetOrder pk (coord hu t) r
  rw [← Finset.sum_attach]
  exact (e.sum_comp _).symm

#print axioms packetModes
#print axioms packetOrder
#print axioms deformation_by_rank
end OneStepIndex
