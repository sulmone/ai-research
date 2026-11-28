import FrontierKernel
import Definitions.Def_DetDLP_OpenAIAppendixD

open Polynomial Finset Cslib.Circuits.Frontier
open DetDLP.ResidualScalarOracle DetDLP.AppendixD4
open scoped Cslib.Circuits.Frontier.TensorNetwork

namespace DlpBridge
noncomputable section

theorem node_mem {a : ℕ} (j : Fin (2^(a+1))) : node j ∈ cauchyGrid (2^a) := by
  rw [mem_cauchyGrid]
  have hj : j.val < 2^a * 2 := lt_of_lt_of_eq j.isLt (pow_succ _ _)
  simp only [node, Nat.cast_pow, Nat.cast_ofNat]
  have hj' : (j.val : ℤ) < 2^a * 2 := by exact_mod_cast hj
  omega

/-- Remove one grid point before transporting the product. This works also when the
    point to remove lies outside the grid. -/
theorem prod_nodes {S : Type*} [CommMonoid S] (a : ℕ) (d : ℤ) (g : ℤ → S) :
    ∏ j ∈ univ.filter (fun j : Fin (2^(a+1)) => node j ≠ d), g (node j) =
      ∏ z ∈ (cauchyGrid (2^a)).erase d, g z := by
  refine prod_bij (fun j _ => node j) (fun j hj => mem_erase.mpr
    ⟨(mem_filter.mp hj).2, node_mem j⟩) ?_ ?_ (fun _ _ => rfl)
  · intro j _ k _ h
    apply Fin.ext
    simpa [node] using h
  · intro z hz
    obtain ⟨hne, hgrid⟩ := mem_erase.mp hz
    obtain ⟨hlo, hhi⟩ := mem_cauchyGrid.mp hgrid
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hlo hhi
    have hnat : ((z + 2^a).toNat : ℤ) = z + 2^a := Int.toNat_of_nonneg (by omega)
    have hb : (z + 2^a).toNat < 2^(a+1) := by
      rw [pow_succ]
      exact_mod_cast (show (((z + 2^a).toNat : ℕ) : ℤ) < 2^a * 2 by omega)
    let j : Fin (2^(a+1)) := ⟨_, hb⟩
    have hj : node j = z := by simp [node, j, hnat]
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj ▸ hne⟩, hj⟩

theorem kernel_eq (a : ℕ) (x y : Fin (2^a)) :
    kernel a x y = cauchyKernel (2^a) ((y.val : ℤ) - x.val) := by
  unfold kernel cauchyKernel
  rw [Lagrange.eval_nodal, Lagrange.nodal]
  simp only [zero_sub]
  rw [prod_nodes a 0 (fun z => -(z : ℚ)),
      prod_nodes a ((y.val : ℤ) - x.val) (fun z => X - C (z : ℚ))]

/-- Reduce a 2-integral rational, then include the constant in the given quotient. -/
def reduce (f : ℤ[X]) (q : ℕ) : ℤ₍₂₎ →+* U f q :=
  (AdjoinRoot.of _).comp (Rat.padicIntegerToZModPow 2 q)

theorem reduce_eq (f : ℤ[X]) (q : ℕ) (c : ℤ₍₂₎) :
    reduce f q c = ((c : ℚ).num : U f q) * Ring.inverse ((c : ℚ).den : U f q) := by
  have hpad := PadicInt.isUnit_den (p := 2) (c : ℚ)
    (Padic.norm_rat_le_one (Rat.padicValuation_le_one_iff.mp c.2))
  have hu : IsUnit ((c : ℚ).den : U f q) := by
    simpa using (hpad.map ((AdjoinRoot.of _).comp (PadicInt.toZModPow q) : ℤ_[2] →+* U f q))
  have h : reduce f q c * ((c : ℚ).den : U f q) = ((c : ℚ).num : U f q) := by
    simpa [reduce] using congrArg (AdjoinRoot.of _ : ZMod (2^q) →+* U f q)
      (Rat.padicIntegerToZModPow_mul_den 2 q c)
  rw [← h, Ring.mul_inverse_cancel_right _ _ hu]

theorem localW_eq_kernelValue (f : ℤ[X]) (a q : ℕ) {t : ℤ} (ht : t ∈ cauchyGrid (2^a))
    (k : ℕ) (x y : Fin (2^a)) :
    localW f a q t k x y = kernelValue (reduce f q) (point f q k) a t ((y.val : ℤ) - x.val) := by
  unfold localW
  rw [kernel_eq, ← map_localKernel ht (sub_mem_cauchyGrid x.isLt y.isLt)]
  dsimp only
  rw [support_map_of_injective _ Subtype.val_injective, kernelValue, eval₂_eq_sum, Polynomial.sum]
  apply sum_congr rfl
  intro j _
  rw [coeff_map, reduce_eq]
  rfl

theorem packed_matrix {G : Graph} {a : ℕ} {lbl : Label a G} (pk : Packing lbl)
    (f : ℤ[X]) (q : ℕ) (j : Fin (2^(a+1))) (k : ℕ) :
    (fun e e' => if pk.packet e = pk.packet e' then
      localW f a q (node j) k (pk.slot e) (pk.slot e') else 0) =
    TensorNetwork.cauchyValueMatrix (reduce f q) (point f q k) a (node j) pk.packet
      (fun e => (pk.slot e).val) := by
  funext e e'
  simp only [TensorNetwork.cauchyValueMatrix, localW_eq_kernelValue f a q (node_mem j)]

theorem packing_orientation {G : Graph} {a : ℕ} {lbl : Label a G} (pk : Packing lbl)
    (i : Fin a) (e : Fin G.nE) :
    (lbl i (ends G e).1, lbl i (ends G e).2) =
      if (pk.slot e).val.testBit i.val then
        (pk.symbols (pk.packet e) i false, pk.symbols (pk.packet e) i true).swap
      else (pk.symbols (pk.packet e) i false, pk.symbols (pk.packet e) i true) := by
  rw [pk.row, pk.col]
  cases (pk.slot e).val.testBit i.val <;> rfl

end
end DlpBridge
