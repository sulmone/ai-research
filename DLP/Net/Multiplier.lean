module

public import DLP.Net.Multiplier.Metadata
public import DLP.Net.Procs.Assembly

@[expose] public section

namespace DLP.Net

open Groundwork Eight.SecNetworks
open DetDLP.w4_M5GraphBounds
open DetDLP.w4_M5Dispatch
open DetDLP.w4_M5Evaluator

private theorem bitsToNat_eq {w : ℕ} (bits : Fin w → Bool) :
    DetDLP.bitsToNat bits = DLP.bitsOf bits := by
  unfold DetDLP.bitsToNat DLP.bitsOf
  apply Finset.sum_congr rfl
  intro i _
  cases bits i <;> simp

private theorem product_bits {w : ℕ} (a : Fin (4 * w) → Bool) :
    DetDLP.bitsToNat (fun i : Fin (2 * w) => a ⟨2 * w + i.val, by omega⟩) =
      bitsOf (readWord a 2) + 2 ^ w * bitsOf (readWord a 3) := by
  let z : Fin (w + w) → Bool := fun i => a ⟨2 * w + i.val, by omega⟩
  rw [bitsToNat_eq]
  change (∑ i : Fin (2 * w), if a ⟨2 * w + i.val, by omega⟩ then 2 ^ i.val else 0) = _
  rw [← Fintype.sum_equiv (finCongr (show w + w = 2 * w by omega))
    (fun i => if z i then 2 ^ i.val else 0) _ (fun _ => rfl)]
  rw [Fin.sum_univ_add, bitsOf, bitsOf, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hbit : z (Fin.castAdd w i) = readWord a 2 i := by
      apply congrArg a
      apply Fin.ext
      change 2 * w + i.val = i.val + w * 2
      omega
    rw [hbit]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    have hbit : z (Fin.natAdd w i) = readWord a 3 i := by
      apply congrArg a
      apply Fin.ext
      change 2 * w + (w + i.val) = i.val + w * 3
      omega
    rw [hbit]
    split <;> simp [pow_add, Nat.mul_comm]

private theorem lzr_relation {w : ℕ} (a : Fin (4 * w) → Bool) :
    (DetDLP.bitsToNat (fun i : Fin w => a ⟨i.val, by omega⟩) *
      DetDLP.bitsToNat (fun i : Fin w => a ⟨w + i.val, by omega⟩) =
      DetDLP.bitsToNat (fun i : Fin (2 * w) => a ⟨2 * w + i.val, by omega⟩)) ↔
      mulRelB w a = true := by
  rw [mulRelB_iff, product_bits, bitsToNat_eq, bitsToNat_eq]
  have h₀ : (fun i : Fin w => a ⟨i.val, by omega⟩) = readWord a 0 := by
    funext i
    apply congrArg a
    apply Fin.ext
    change i.val = i.val + w * 0
    omega
  have h₁ : (fun i : Fin w => a ⟨w + i.val, by omega⟩) = readWord a 1 := by
    funext i
    apply congrArg a
    apply Fin.ext
    change w + i.val = i.val + w * 1
    omega
  rw [h₀, h₁]

def emptyGraph : DLP.BipartiteMultigraph where
  nV := 0
  nE := 0
  endpoints e := e.elim0
  side _ := false
  bipartite e := e.elim0

def emptyMultiplier : DLP.ParsimoniousMultiplier 0 where
  G := emptyGraph
  T v := v.elim0
  ext i := i.elim0
  edgeBound := by decide
  degreeBound := by
    norm_num [DLP.BipartiteMultigraph.maxDeg, emptyGraph]
  vertexBound := ⟨1, by norm_num [emptyGraph, DLP.polyBound]⟩
  parsimonious := by
    refine ⟨fun i => i.elim0, fun a => ⟨fun _ => ?_, fun h => ?_⟩⟩
    · exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun v => v.elim0⟩,
        fun x _ => funext fun i => i.elim0⟩
    · exact (h (by simp [mulRelB, bitsOf])).elim

def lzrPositive (w : ℕ) (hw : 1 ≤ w) : DLP.ParsimoniousMultiplier w where
  G := graph w hw
  T := DetDLP.w4_M5PortTensor.tensor hw
  ext := DetDLP.w4_M5PortTensor.ext hw
  edgeBound := graph_edge_bound hw
  degreeBound := graph_maxDeg_bound hw
  vertexBound := ⟨256, graph_vertex_bound hw⟩
  parsimonious := by
    have h := DetDLP.w4_M5PortTensor.parsimonious hw
    refine ⟨h.1, fun a => ⟨?_, ?_⟩⟩
    · exact fun ha => (h.2 a).1 ((lzr_relation a).mpr ha)
    · exact fun ha => (h.2 a).2 (fun hp => ha ((lzr_relation a).mp hp))

/-- Two-layer Fermat-ring multiplication with a full double-width product. -/
def lzrMultiplier (w : ℕ) : DLP.ParsimoniousMultiplier w :=
  match w with
  | 0 => emptyMultiplier
  | n + 1 => lzrPositive (n + 1) (Nat.succ_pos n)

theorem lzr_vertexBound (w : ℕ) : ((lzrMultiplier w).G.nV : ℝ) ≤ DLP.polyBound 256 w := by
  cases w with
  | zero => norm_num [lzrMultiplier, emptyMultiplier, emptyGraph, DLP.polyBound]
  | succ n => exact graph_vertex_bound (Nat.succ_pos n)

theorem lzr_bounds (w : ℕ) :
    let G := (lzrMultiplier w).G
    G.nE < 1100 * (w + 1) ∧
      (G.maxDeg : ℝ) < 136 * ((w : ℝ) + 1) ^ ((3 : ℝ) / 4) ∧
      (G.nV : ℝ) ≤ DLP.polyBound 256 w :=
  ⟨(lzrMultiplier w).edgeBound, (lzrMultiplier w).degreeBound, lzr_vertexBound w⟩

private theorem range_map_eq_ofFn {A : Type} (n : ℕ) (f : ℕ → A) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The executable metadata lists describe the same numbered graph and boundary
as the proof-level multiplier. -/
theorem lzrGraphCode_eq (q : List Unit) :
    let P := lzrMultiplier q.length
    lzrGraphCode q =
      (List.ofFn (fun v : Fin P.G.nV => (P.G.ports v).map Fin.val),
        List.ofFn (fun e : Fin P.G.nE => ((P.G.endpoints e).1.val, (P.G.endpoints e).2.val)),
        List.ofFn (fun i : Fin (4 * q.length) => (P.ext i).val)) := by
  dsimp only
  generalize hq : q.length = w
  cases w with
  | zero =>
    simp [lzrGraphCode, hq, lzrVertexCount, lzrEdgeCount, lzrMultiplier, emptyMultiplier, emptyGraph]
  | succ n =>
    simp only [lzrGraphCode, hq, lzrVertexCount, lzrEdgeCount, Nat.succ_ne_zero, ite_false,
      lzrMultiplier, lzrPositive, range_map_eq_ofFn]
    refine Prod.ext (congrArg List.ofFn (funext fun v => ?_))
      (Prod.ext (congrArg List.ofFn (funext fun e => ?_))
        (congrArg List.ofFn (funext fun i => ?_)))
    · exact lzrPorts_eq q hq (Nat.succ_pos n) v
    · exact DetDLP.w4_M5EdgeNat.endpointsNat_eq (Nat.succ_pos n) e
    · exact lzrBoundaryId_eq (Nat.succ_pos n) i

/-- Fix the boundary and contract over the full edge set. The boundary mask is
equivalent to summing only over assignments of the remaining edges. -/
theorem lzr_contract (w : ℕ) (a : Fin (4 * w) → Bool) :
    (∑ x : Fin (lzrMultiplier w).G.nE → Bool,
      (if ∀ i, x ((lzrMultiplier w).ext i) = a i then
        (multiplierFactors (lzrMultiplier w)).eval x else 0)) =
      NetGraph.ind (bitsOf (readWord a 0) * bitsOf (readWord a 1) =
        bitsOf (readWord a 2) + 2 ^ w * bitsOf (readWord a 3)) := by
  classical
  let P := lzrMultiplier w
  let ok (x : Fin P.G.nE → Bool) := (∀ i, x (P.ext i) = a i) ∧ MultOK P x
  have eval (x : Fin P.G.nE → Bool) : (multiplierFactors P).eval x = NetGraph.ind (MultOK P x) := by
    unfold NetGraph.eval
    exact NetGraph.prod_ind _
  have summand (x : Fin P.G.nE → Bool) :
      (if ∀ i, x (P.ext i) = a i then (multiplierFactors P).eval x else 0) = NetGraph.ind (ok x) := by
    rw [eval]
    by_cases hx : ∀ i, x (P.ext i) = a i <;> simp [ok, NetGraph.ind, hx]
  change (∑ x : Fin P.G.nE → Bool,
    if ∀ i, x (P.ext i) = a i then (multiplierFactors P).eval x else 0) = _
  simp only [summand, ← mulRelB_iff]
  by_cases ha : mulRelB w a = true
  · obtain ⟨x, hx, unique⟩ := (P.parsimonious.2 a).1 ha
    rw [Finset.sum_eq_single x]
    · rw [NetGraph.ind, ite_eq_left (show ok x from hx), NetGraph.ind, ite_eq_left ha]
    · intro y _ hy
      exact ite_eq_right (fun h => hy (unique y h))
    · simp
  · rw [Finset.sum_eq_zero]
    · exact ite_eq_right ha |>.symm
    · intro x _
      exact ite_eq_right (fun hx => (P.parsimonious.2 a).2 ha ⟨x, hx⟩)

/-- The edges outside the external interface are the actual summation variables. -/
abbrev MultiplierInternalEdge {w : ℕ} (P : DLP.ParsimoniousMultiplier w) :=
  {e : Fin P.G.nE // ¬ ∃ i, P.ext i = e}

def multiplierFill {w : ℕ} (P : DLP.ParsimoniousMultiplier w) (a : Fin (4 * w) → Bool)
    (u : MultiplierInternalEdge P → Bool) (e : Fin P.G.nE) : Bool :=
  match hfind : (List.finRange (4 * w)).find? (fun i => P.ext i == e) with
  | some i => a i
  | none => u ⟨e, by
      intro ⟨i, hi⟩
      have h := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simp [hi] at h⟩

private theorem multiplierFill_ext {w : ℕ} (P : DLP.ParsimoniousMultiplier w)
    (a : Fin (4 * w) → Bool) (u : MultiplierInternalEdge P → Bool) (i : Fin (4 * w)) :
    multiplierFill P a u (P.ext i) = a i := by
  unfold multiplierFill
  split
  · rename_i j hj
    have he := List.find?_some hj
    exact congrArg a (P.parsimonious.1 (beq_iff_eq.mp he))
  · rename_i h
    have he := List.find?_eq_none.mp h i (List.mem_finRange i)
    simp at he

private theorem multiplierFill_internal {w : ℕ} (P : DLP.ParsimoniousMultiplier w)
    (a : Fin (4 * w) → Bool) (u : MultiplierInternalEdge P → Bool) (e : MultiplierInternalEdge P) :
    multiplierFill P a u e.val = u e := by
  unfold multiplierFill
  split
  · rename_i i hi
    have he : (P.ext i == e.val) = true :=
      List.find?_some (p := fun j : Fin (4 * w) => P.ext j == e.val) (a := i) hi
    exact (e.property ⟨i, beq_iff_eq.mp he⟩).elim
  · rfl

theorem lzr_contract_internal (w : ℕ) (a : Fin (4 * w) → Bool) :
    let P := lzrMultiplier w
    (∑ u : MultiplierInternalEdge P → Bool,
      (multiplierFactors P).eval (multiplierFill P a u)) =
        NetGraph.ind (bitsOf (readWord a 0) * bitsOf (readWord a 1) =
          bitsOf (readWord a 2) + 2 ^ w * bitsOf (readWord a 3)) := by
  classical
  dsimp only
  rw [← lzr_contract w a]
  let P := lzrMultiplier w
  symm
  apply NetGraph.sum_supported (fun x : Fin P.G.nE → Bool => ∀ i, x (P.ext i) = a i)
    (fun _ : MultiplierInternalEdge P → Bool => True) _ _ (fun x e => x e.val)
  · intro x hx
    exact ite_eq_right hx
  · simp
  · simp
  · intro x y hx hy he
    funext e
    by_cases h : ∃ i, P.ext i = e
    · obtain ⟨i, rfl⟩ := h
      exact (hx i).trans (hy i).symm
    · exact congrFun he ⟨e, h⟩
  · intro u _
    exact ⟨multiplierFill P a u, multiplierFill_ext P a u, funext (multiplierFill_internal P a u)⟩
  · intro x hx
    rw [ite_eq_left hx]
    congr 1
    funext e
    by_cases h : ∃ i, P.ext i = e
    · obtain ⟨i, rfl⟩ := h
      exact (hx i).trans (multiplierFill_ext P a _ i).symm
    · exact (multiplierFill_internal P a (fun e => x e.val) ⟨e, h⟩).symm

/-- The evaluator receives width in unary, followed by M8's vertex and local
port word. The unary width pays for the bounded graph scans. -/
def lzrEvaluator : MultiplierEvaluator (List Unit) where
  eval q := evalNat q.1 q.2.1 q.2.2
  poly := evalNat_poly (by fun_prop) (by fun_prop) (by fun_prop)

theorem lzrEvaluator_realizes (w : ℕ) :
    lzrEvaluator.Realizes (List.replicate w ()) (lzrMultiplier w) := by
  intro v bits
  cases w with
  | zero => exact v.elim0
  | succ n => exact evalNat_ofFn (Nat.succ_pos n) v bits

end DLP.Net
