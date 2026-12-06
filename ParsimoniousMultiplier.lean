module

public import Mathlib

@[expose] public section

/-! M5's multiplier contract, adapted from the S2 bridge. The boundary holds two
input words followed by the low and high words of their product. M8 supplies
the separate uniform evaluator certificate. -/
set_option autoImplicit false
namespace DLP
def bitsOf {d : ℕ} (w : Fin d → Bool) : ℕ := ∑ i : Fin d, (if w i then 2 ^ (i : ℕ) else 0)
def sliceOf (b off : ℕ) (h : off ≤ 3 * b) (α : Fin (4 * b) → Bool) : Fin b → Bool :=
  fun i => α (Fin.castLE (by omega) (Fin.natAdd off i))
def mulRelB (b : ℕ) (α : Fin (4 * b) → Bool) : Bool :=
  bitsOf (sliceOf b 0 (by omega) α) * bitsOf (sliceOf b b (by omega) α) ==
    (bitsOf (sliceOf b (2 * b) (by omega) α) +
      2 ^ b * bitsOf (sliceOf b (3 * b) (by omega) α))
structure BipartiteMultigraph where
  nV : ℕ
  nE : ℕ
  endpoints : Fin nE → Fin nV × Fin nV
  side : Fin nV → Bool
  bipartite : ∀ e, side (endpoints e).1 ≠ side (endpoints e).2
namespace BipartiteMultigraph
@[reducible] def ports (G : BipartiteMultigraph) (v : Fin G.nV) : List (Fin G.nE) :=
  (List.finRange G.nE).filter (fun e => decide ((G.endpoints e).1 = v ∨ (G.endpoints e).2 = v))
@[reducible] def deg (G : BipartiteMultigraph) (v : Fin G.nV) : ℕ := (G.ports v).length
def maxDeg (G : BipartiteMultigraph) : ℕ := Finset.univ.sup G.deg
end BipartiteMultigraph
def polyBound (K d : ℕ) : ℝ := (K : ℝ) * (((d : ℝ) + 1) ^ (K : ℕ))
def IsParsimonious (G : BipartiteMultigraph)
    (T : (v : Fin G.nV) → (Fin (G.deg v) → Bool) → Bool)
    {k : ℕ} (ext : Fin k → Fin G.nE) (R : (Fin k → Bool) → Prop) : Prop :=
  Function.Injective ext ∧
  ∀ xext : Fin k → Bool,
    (R xext →
      ∃! x : Fin G.nE → Bool,
        (∀ i, x (ext i) = xext i) ∧
        (∀ v : Fin G.nV, T v (fun j => x ((G.ports v).get j)) = true)) ∧
    (¬ R xext →
      ¬ ∃ x : Fin G.nE → Bool,
        (∀ i, x (ext i) = xext i) ∧
        (∀ v : Fin G.nV, T v (fun j => x ((G.ports v).get j)) = true))
/-- Boolean tensors on a finite numbered bipartite graph. -/
structure ParsimoniousMultiplier (b : ℕ) where
  G : BipartiteMultigraph
  T : (v : Fin G.nV) → (Fin (G.deg v) → Bool) → Bool
  ext : Fin (4 * b) → Fin G.nE
  edgeBound : G.nE < 1100 * (b + 1)
  degreeBound : ((G.maxDeg : ℝ) < 136 * ((b : ℝ) + 1) ^ ((3 : ℝ) / 4))
  vertexBound : ∃ K : ℕ, ((G.nV : ℝ) ≤ polyBound K b)
  parsimonious : IsParsimonious G T ext (fun x => mulRelB b x = true)
end DLP
