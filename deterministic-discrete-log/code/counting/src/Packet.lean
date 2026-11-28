import Bridge
import FrontierSplitting

open Polynomial Finset Cslib.Circuits.Frontier
open DetDLP.ResidualScalarOracle DetDLP.AppendixD4
open scoped Cslib.Circuits.Frontier.TensorNetwork

namespace DlpBridge
noncomputable section

theorem two_pow_U (f : ℤ[X]) (q : ℕ) : (2 : U f q)^q = 0 := by
  have hz : (2 : ZMod (2^q))^q = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.natCast_self (2^q))
  simpa only [map_pow, map_ofNat, map_zero] using congrArg (AdjoinRoot.of _ : ZMod (2^q) →+* U f q) hz

theorem two_pow_B (f : ℤ[X]) (l q : ℕ) : (2 : B f l q)^q = 0 := by
  simpa only [map_pow, map_ofNat, map_zero] using congrArg (AdjoinRoot.of _ : U f q →+* B f l q) (two_pow_U f q)

theorem node_level {a u : ℕ} (t : Node a u) :
    (2 : ℤ)^(level t.val) ∣ node t.val ∧ ¬ (2 : ℤ)^(level t.val + 1) ∣ node t.val := by
  have h : level t.val = padicValInt 2 (node t.val) :=
    Nat.factorization_def _ Nat.prime_two
  rw [h]
  constructor
  · exact_mod_cast padicValInt_dvd (p := 2) (node t.val)
  · intro hd
    have := (padicValInt_dvd_iff (p := 2) _ _).mp (by exact_mod_cast hd)
    exact this.elim t.property.1 (by omega)

/-- The residue of a column slot selects its tile in one packet. -/
def tile {a : ℕ} (i : Fin a) (y : Fin (2^a)) : Fin (2^a) :=
  ⟨y.val % 2^(i.val+1), lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by decide) i.isLt)⟩

theorem crossing_bits {G : Graph} {a : ℕ} {lbl : Label a G} (pk : Packing lbl) (i : Fin a)
    {e e' : Fin G.nE} (hq : pk.packet e = pk.packet e')
    (hg : lbl i (ends G e).1 ≠ lbl i (ends G e').2) :
    (pk.slot e).val.testBit i.val = (pk.slot e').val.testBit i.val := by
  rw [pk.row, pk.col, hq] at hg
  cases he : (pk.slot e).val.testBit i.val <;> cases he' : (pk.slot e').val.testBit i.val <;>
    simp_all

/-- The explicit crossing-entry D.12 sum and the divisibility of each coefficient. -/
theorem packet_expansion {G : Graph} {a u : ℕ} {lbl : Label a G} (pk : Packing lbl)
    (hu : u ≤ a) (t : Node a u) (f : ℤ[X]) (q k : ℕ) (e e' : Fin G.nE)
    (hq : pk.packet e = pk.packet e')
    (hg : lbl (coord hu t) (ends G e).1 ≠ lbl (coord hu t) (ends G e').2) :
    let i := coord hu t
    let x := pk.slot e
    let y := pk.slot e'
    let y₀ := tile i y
    let ρ := crossRatio a i.val (node t.val) ((y₀.val : ℤ) - x.val) (point f q k)
    let A := fun b : ℕ => localW f a q (node t.val) k x y₀ * ρ^b
    localW f a q (node t.val) k x y = ∑ b ∈ range q, A b * ((y.val / 2^(i.val+1) : ℕ) : U f q)^b ∧
      ∀ b, (2 : U f q)^(b+1) ∣ A b := by
  let i := coord hu t
  let x := pk.slot e
  let y := pk.slot e'
  let y₀ := tile i y
  have hb : x.val.testBit i.val = y₀.val.testBit i.val := by
    simpa [y₀, tile, y, Nat.testBit_mod_two_pow] using crossing_bits pk i hq hg
  have hc := not_dvd_sub_sub_of_testBit_eq (node_level t).1 (node_level t).2
    (show y₀.val < 2^(i.val+1) from Nat.mod_lt _ (by positivity)) hb
  have hy : (y.val : ℤ) - x.val = (y₀.val : ℤ) - x.val + 2^(i.val+1) * (y.val / 2^(i.val+1) : ℕ) := by
    have hs : (y.val : ℤ) = y₀.val + 2^(i.val+1) * (y.val / 2^(i.val+1) : ℕ) := by
      exact_mod_cast (Nat.mod_add_div y.val (2^(i.val+1))).symm
    linarith
  dsimp only
  simp only [localW_eq_kernelValue f a q (node_mem t.val)]
  constructor
  · simpa only [Int.cast_natCast] using kernelValue_eq_sum (reduce f q) (point f q k)
      (two_pow_U f q) (node_mem t.val) (sub_mem_cauchyGrid x.isLt y₀.isLt)
      (sub_mem_cauchyGrid x.isLt y.isLt) hy hc i.isLt.le
  · exact two_pow_dvd_kernelValue_mul_crossRatio_pow (reduce f q) (point f q k)
      (node_mem t.val) (sub_mem_cauchyGrid x.isLt y₀.isLt) hc

/-- Orient row to column. Read incident edges in the original DetDLP port order. -/
def network {G : Graph} {R : Type} (T : Tensor G R) :
    TensorNetwork R Bool (Fin G.nV) (Fin G.nE) where
  src e := (ends G e).1
  tgt e := (ends G e).2
  tensor v bits := T v fun j => bits ((G.ports v).get j)
  tensor_congr v x y h := by
    congr 1
    funext j
    apply h
    have hm := List.get_mem (G.ports v) j
    have hinc := (List.mem_filter.mp hm).2
    simp only [decide_eq_true_eq] at hinc
    simp only [ends]
    split <;> simp_all [or_comm]

theorem side_ends (G : Graph) (e : Fin G.nE) :
    G.side (ends G e).1 = false ∧ G.side (ends G e).2 = true := by
  have h := G.bipartite e
  unfold ends
  cases h₁ : G.side (G.endpoints e).1 <;> cases h₂ : G.side (G.endpoints e).2 <;>
    simp_all

variable {G : Graph} {a : ℕ} {lbl : Label a G} (pk : Packing lbl)
variable {f : ℤ[X]} {l p : ℕ} (hf : f.Monic) (q : ℕ) (T : Tensor G (B f l p))

def liftedNetwork := network (G := G) (fun v α => lift hf q (T v α))

def reduceB (f : ℤ[X]) (l q : ℕ) : ℤ₍₂₎ →+* B f l q := (AdjoinRoot.of _).comp (reduce f q)

theorem deformation_eq (j : Fin (2^(a+1))) (k : ℕ) :
    deformation pk hf q (node j) k T =
    (liftedNetwork hf q T).deformedContraction (fun v => !(G.side v))
      (TensorNetwork.cauchyValueMatrix (reduceB f l q) (AdjoinRoot.of _ (point f q k)) a (node j)
        pk.packet (fun e => (pk.slot e).val)) := by
  unfold deformation TensorNetwork.deformedContraction
  refine sum_congr rfl fun Xb _ => sum_congr rfl fun Yb _ => congrArg₂ (· * ·) ?_ ?_
  · calc
      _ = ∏ v, (if G.side v then (liftedNetwork hf q T).tensor v Xb else
          (liftedNetwork hf q T).tensor v Yb) := by
        apply prod_congr rfl
        intro v _
        cases G.side v <;> rfl
      _ = _ := by rw [prod_ite, mul_comm]; simp
  · refine prod_congr rfl fun e _ => congrArg (affine (Yb e)) ?_
    unfold Matrix.mulVec dotProduct
    apply sum_congr rfl
    intro e' _
    by_cases he : pk.packet e = pk.packet e' <;> cases hbit : Xb e' <;>
      simp [he, hbit, TensorNetwork.cauchyValueMatrix,
        localW_eq_kernelValue _ _ _ (node_mem j), kernelValue, hom_eval₂, reduceB]

/-- The actual Frontier splitting for this DetDLP packing and lifted tensor. -/
def splitting {u : ℕ} (hu : u ≤ a) (t : Node a u) (k : ℕ) :=
  TensorNetwork.cauchyModeSplitting (N := liftedNetwork hf q T)
    (group := lbl (coord hu t)) (sym := fun r =>
      (pk.symbols r (coord hu t) false, pk.symbols r (coord hu t) true))
    (packet := pk.packet) (slot := fun e => (pk.slot e).val)
    (fun v => !(G.side v))
    (fun e => by change (!(G.side (ends G e).1)) = true; simp [(side_ends G e).1])
    (fun e => by change (!(G.side (ends G e).2)) = false; simp [(side_ends G e).2])
    (packing_orientation pk (coord hu t)) (fun e => (pk.slot e).isLt) (coord hu t).isLt
    (reduceB f l q) (AdjoinRoot.of _ (point f q k)) (two_pow_B f l q)
    (node_mem t.val) (node_level t).1 (node_level t).2

/-- D.16 with the original DetDLP deformation on the left and explicit Frontier children
    on the right. The working precision and point are shared by both sides. -/
theorem deformation_eq_sum_children {u : ℕ} (hu : u ≤ a) (t : Node a u) (k : ℕ) :
    deformation pk hf q (node t.val) k T =
      ∑ β ∈ TensorNetwork.modeBudget
        (fun Z : Fin pk.count × Fin (2^((coord hu t).val+1)) × Fin q => Z.2.2.val+1) q,
        ∏ g : Fin 64, (((splitting pk hf q T hu t k).child β g).contraction) := by
  rw [deformation_eq]
  let S := splitting pk hf q T hu t k
  exact TensorNetwork.deformedContraction_cauchyValueMatrix_eq_sum
    (N := liftedNetwork hf q T) (sym := fun r =>
      (pk.symbols r (coord hu t) false, pk.symbols r (coord hu t) true))
    (fun v => !(G.side v)) S.side_src S.side_tgt (packing_orientation pk (coord hu t))
    (fun e => (pk.slot e).isLt) (coord hu t).isLt (reduceB f l q)
    (AdjoinRoot.of _ (point f q k)) (two_pow_B f l q) (node_mem t.val)
    (node_level t).1 (node_level t).2

end
end DlpBridge
