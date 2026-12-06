module

public import DLP.Net.Wiring
public import DLP.Net.Greedy
public import Eight.SecNetworks_Defs

@[expose] public section

/-! Greedy whole-vertex packing and the integer-valued grouped section network. -/

namespace DLP.Net.NetGraph

open Finset Groundwork Groundwork.Prog Eight.SecNetworks

/-- Orders for vertices and edge labels, and the two ports of each edge. The end numbering
is allowed to give two ports of the same vertex. Parallel edges keep distinct labels. -/
structure PortOrdering {E : Type} [Fintype E] (G : NetGraph E) where
  vertices : Fin G.V ≃ G.Vertex
  edges : Fin G.N ≃ E
  ends : E × Bool ≃ G.Port
  label_ends : ∀ p, G.label (ends p) = p.1

namespace PortOrdering

variable {E : Type} [Fintype E] {G : NetGraph E} {g : ℕ}

/-- Use M5's closed-graph certificate directly. End lookup is finite search. -/
def ofClosed [DecidableEq E] (c : G.Closed) (vertices : Fin G.V ≃ G.Vertex) (edges : Fin G.N ≃ E) :
    PortOrdering G where
  vertices := vertices
  edges := edges
  ends :=
    { toFun := Fintype.bijInv c.twoEnds
      invFun := c.address
      left_inv := Fintype.rightInverse_bijInv c.twoEnds
      right_inv := Fintype.leftInverse_bijInv c.twoEnds }
  label_ends p := congrArg Prod.fst (Fintype.rightInverse_bijInv c.twoEnds p)

/-- Use a bipartiteness proof when the orientation is supplied only existentially. -/
noncomputable def ofBipartite [DecidableEq E] (h : G.Bipartite)
    (vertices : Fin G.V ≃ G.Vertex) (edges : Fin G.N ≃ E) : PortOrdering G :=
  ofClosed ⟨fun p => Classical.choose h p.1, Classical.choose_spec h⟩ vertices edges

/-- Bin assignment in the supplied vertex order. `Greedy.choose` breaks ties by bin number. -/
def greedy (L : PortOrdering G) (hg : 0 < g) : G.Vertex → Fin g :=
  let assignment := Greedy.pack hg (fun i => G.arity (L.vertices i))
  fun v => assignment (L.vertices.symm v)

/-- The load on a bin is the number of all its incident ports. -/
def load (χ : G.Vertex → Fin g) (a : Fin g) : ℕ :=
  ∑ v, if χ v = a then G.arity v else 0

theorem load_greedy_le (L : PortOrdering G) (hg : 0 < g) (a : Fin g) :
    load (L.greedy hg) a ≤ G.incidence / g + G.Δ := by
  have hload := Fintype.sum_equiv L.vertices
    (fun i => if L.greedy hg (L.vertices i) = a then G.arity (L.vertices i) else 0)
    (fun v => if L.greedy hg v = a then G.arity v else 0) (fun _ => rfl)
  have htotal := Fintype.sum_equiv L.vertices (G.arity ∘ L.vertices) G.arity (fun _ => rfl)
  rw [load, ← hload, G.incidence_eq, ← htotal]
  simpa only [greedy, Equiv.symm_apply_apply, Greedy.load, sum_filter, Function.comp_apply] using
    (Greedy.load_pack_le hg (fun i => G.arity (L.vertices i)) (fun i => G.arity_le_Δ (L.vertices i)) a)

/-- The paper's size `N` counts ports, so each ordinary edge contributes two. -/
theorem incidence_eq_twice_edges (L : PortOrdering G) : G.incidence = 2 * G.N := by
  rw [NetGraph.incidence, ← Fintype.card_congr L.ends, Fintype.card_prod]
  simp [NetGraph.N, Nat.mul_comm]

/-- Which bin contains the given end of an edge. -/
def binAt (L : PortOrdering G) (χ : G.Vertex → Fin g) (p : E × Bool) : Fin g :=
  χ (L.ends p).1

/-- Edges in the supplied order. -/
def edgeList (L : PortOrdering G) : List E :=
  (List.finRange G.N).map L.edges

@[simp] theorem mem_edgeList (L : PortOrdering G) (e : E) : e ∈ L.edgeList := by
  exact List.mem_map.mpr ⟨L.edges.symm e, List.mem_finRange _, L.edges.apply_symm_apply e⟩

private theorem edgeList_nodup (L : PortOrdering G) : L.edgeList.Nodup :=
  (List.nodup_finRange _).map L.edges.injective

/-- All port slots in edge order, with the `false` end first. -/
def allPorts (L : PortOrdering G) : List (E × Bool) :=
  L.edgeList.flatMap fun e => [(e, false), (e, true)]

@[simp] theorem mem_allPorts (L : PortOrdering G) (p : E × Bool) : p ∈ L.allPorts := by
  rcases p with ⟨e, s⟩
  apply List.mem_flatMap.mpr
  exact ⟨e, L.mem_edgeList e, by cases s <;> simp⟩

private theorem allPorts_nodup (L : PortOrdering G) : L.allPorts.Nodup := by
  rw [allPorts, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro e _
    simp
  · apply L.edgeList_nodup.imp
    intro e e' h
    change List.Disjoint [(e, false), (e, true)] [(e', false), (e', true)]
    rw [List.disjoint_left]
    intro p hp hp'
    have eq₁ : p.1 = e := by simpa using List.mem_map_of_mem (f := Prod.fst) hp
    have eq₂ : p.1 = e' := by simpa using List.mem_map_of_mem (f := Prod.fst) hp'
    exact h (eq₁.symm.trans eq₂)

/-- Ordered slots in a node setting. -/
def portsAt (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) : List (E × Bool) :=
  L.allPorts.filter fun p => decide (L.binAt χ p = a)

@[simp] theorem mem_portsAt (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g)
    (p : E × Bool) : p ∈ L.portsAt χ a ↔ L.binAt χ p = a := by
  simp [portsAt]

private theorem portsAt_nodup (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) :
    (L.portsAt χ a).Nodup := L.allPorts_nodup.filter _

/-- The length passed to `Net.len`. -/
def len (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) : ℕ :=
  (L.portsAt χ a).length

private theorem card_portsAt (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) :
    #{p : E × Bool | L.binAt χ p = a} = L.len χ a := by
  classical
  have h : (L.portsAt χ a).toFinset = ( {p : E × Bool | L.binAt χ p = a} : Finset (E × Bool)) := by ext p; simp
  rw [← h, List.card_toFinset, (L.portsAt_nodup χ a).dedup]
  rfl

theorem len_eq_load (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) :
    L.len χ a = load χ a := by
  rw [← L.card_portsAt, load, card_eq_sum_ones, sum_filter]
  unfold binAt
  rw [Fintype.sum_equiv L.ends _ (fun p => if χ (p : G.Port).1 = a then (1 : ℕ) else 0)
    (fun _ => rfl), Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : χ v = a <;> simp [h]

/-- The two ends are split across the specified, distinct bins. -/
def Crosses (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) (e : E) : Prop :=
  a ≠ b ∧ ((L.binAt χ (e, false) = a ∧ L.binAt χ (e, true) = b) ∨
    (L.binAt χ (e, true) = a ∧ L.binAt χ (e, false) = b))

instance (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) (e : E) :
    Decidable (L.Crosses χ a b e) := by unfold Crosses; infer_instance

/-- Shared edges in a common order at both endpoints. -/
def crossing (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) : List E :=
  L.edgeList.filter fun e => decide (L.Crosses χ a b e)

@[simp] theorem mem_crossing (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g)
    (e : E) : e ∈ L.crossing χ a b ↔ L.Crosses χ a b e := by simp [crossing]

theorem crossing_symm (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) :
    L.crossing χ a b = L.crossing χ b a := by
  unfold crossing
  congr 1
  funext e
  congr 1
  apply propext
  unfold Crosses
  tauto

/-- The length passed to `Net.c` and the length of each factorization word. -/
def cap (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) : ℕ :=
  (L.crossing χ a b).length

@[simp] theorem cap_self (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) :
    L.cap χ a a = 0 := by
  simp [cap, crossing, Crosses]

/-- If the edge crosses from `a`, select its unique end in `a`. -/
def sideAt (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) (e : E) : Bool :=
  if L.binAt χ (e, false) = a then false else true

private theorem sideAt_spec (L : PortOrdering G) (χ : G.Vertex → Fin g) {a b : Fin g} {e : E}
    (h : L.Crosses χ a b e) :
    L.binAt χ (e, L.sideAt χ a e) = a ∧ L.binAt χ (e, !L.sideAt χ a e) = b := by
  rcases h with ⟨hne, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
  · simp [sideAt, ha, hb]
  · simp [sideAt, ha, hb, hne.symm]

private theorem sideAt_swap (L : PortOrdering G) (χ : G.Vertex → Fin g) {a b : Fin g} {e : E}
    (h : L.Crosses χ a b e) : L.sideAt χ b e = !L.sideAt χ a e := by
  rcases h with ⟨hne, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
  · simp [sideAt, ha, hne]
  · simp [sideAt, hb, hne.symm]

private theorem cap_eq_card (L : PortOrdering G) (χ : G.Vertex → Fin g) {a b : Fin g} (h : a ≠ b) :
    L.cap χ a b = #{p : E × Bool | L.binAt χ p = a ∧ L.binAt χ (p.1, !p.2) = b} := by
  classical
  have hedges : (L.crossing χ a b).toFinset = ({e | L.Crosses χ a b e} : Finset E) := by ext e; simp
  have hnd : (L.crossing χ a b).Nodup := L.edgeList_nodup.filter _
  rw [cap, ← hnd.dedup, ← List.card_toFinset, hedges]
  refine card_bij' (fun e _ => (e, L.sideAt χ a e)) (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, L.sideAt_spec χ (mem_filter.mp he).2⟩
  · rintro ⟨e, s⟩ hp
    obtain ⟨ha, hb⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, h, by cases s; exact Or.inl ⟨ha, hb⟩; exact Or.inr ⟨ha, hb⟩⟩
  · intro e _
    rfl
  · rintro ⟨e, s⟩ hp
    obtain ⟨ha, hb⟩ := (mem_filter.mp hp).2
    cases s
    · simp [sideAt, ha]
    · change L.binAt χ (e, false) = b at hb
      simp [sideAt, hb, h.symm]

/-- A crossing edge uses one distinct port in its bin. -/
theorem cap_sum_le_len (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) :
    ∑ b ∈ univ.erase a, L.cap χ a b ≤ L.len χ a := by
  let ports : Finset (E × Bool) := {p | L.binAt χ p = a}
  let other := fun (p : E × Bool) => L.binAt χ (p.1, !p.2)
  calc
    _ = ∑ b ∈ univ.erase a, #{p ∈ ports | other p = b} := by
      refine sum_congr rfl fun b hb => ?_
      rw [L.cap_eq_card χ (mem_erase.mp hb).1.symm, filter_filter]
    _ ≤ ∑ b, #{p ∈ ports | other p = b} :=
      sum_le_sum_of_subset (erase_subset _ _)
    _ = #ports := (card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _).symm
    _ = L.len χ a := L.card_portsAt χ a

theorem cap_le_len (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) :
    L.cap χ a b ≤ L.len χ a := by
  by_cases h : a = b
  · subst b
    simp
  · exact (single_le_sum (f := L.cap χ a) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨Ne.symm h, mem_univ b⟩)).trans (L.cap_sum_le_len χ a)

/-- The total capacity counts a subset of the original ports. -/
theorem sum_cap_le_incidence (L : PortOrdering G) (χ : G.Vertex → Fin g) :
    ∑ a, ∑ b ∈ univ.erase a, L.cap χ a b ≤ G.incidence := by
  calc
    _ ≤ ∑ a, L.len χ a := sum_le_sum fun a _ => L.cap_sum_le_len χ a
    _ = G.incidence := by
      simp_rw [L.len_eq_load, load, ← sum_filter]
      rw [sum_fiberwise univ χ G.arity, G.incidence_eq]

/-- Positive engine capacity, including the instance with no ports. -/
def P (G : NetGraph E) (g : ℕ) : ℕ := max 1 (G.incidence / g + G.Δ)

theorem len_greedy_le (L : PortOrdering G) (hg : 0 < g) (a : Fin g) :
    L.len (L.greedy hg) a ≤ G.incidence / g + G.Δ := by
  rw [L.len_eq_load]
  exact L.load_greedy_le hg a

theorem cap_greedy_le (L : PortOrdering G) (hg : 0 < g) (a : Fin g) :
    ∑ b ∈ univ.erase a, L.cap (L.greedy hg) a b ≤ G.incidence / g + G.Δ :=
  (L.cap_sum_le_len _ _).trans (L.len_greedy_le hg a)

variable [DecidableEq E]

/-- Position of an original port in its bin word. -/
def portIndex (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) (p : E × Bool) : ℕ :=
  (L.portsAt χ a).idxOf p

/-- Read a port slot in a node setting. Out-of-range list accesses default to `false`. -/
def readPort (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) (z : List Bool)
    (p : E × Bool) : Bool :=
  z.getD (L.portIndex χ a p) false

/-- The local setting induced by a single assignment to the original edges. -/
def encode (L : PortOrdering G) (χ : G.Vertex → Fin g) (x : E → Bool) (a : Fin g) : List Bool :=
  (L.portsAt χ a).map fun p => x p.1

@[simp] theorem readPort_encode (L : PortOrdering G) (χ : G.Vertex → Fin g) (x : E → Bool)
    {a : Fin g} {p : E × Bool} (h : L.binAt χ p = a) :
    L.readPort χ a (L.encode χ x a) p = x p.1 := by
  have hi := List.idxOf_lt_length_iff.mpr ((L.mem_portsAt χ a p).2 h)
  have hm : (L.portsAt χ a).idxOf p < (L.encode χ x a).length := by
    simpa [encode] using hi
  simp only [readPort, portIndex, List.getD, List.getElem?_eq_getElem hm, Option.getD_some]
  simp [encode, List.getElem_idxOf hi]

/-- Positions of the shared edge bits as seen from `a`, ordered by edge label. -/
def outgoing (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) : List ℕ :=
  (L.crossing χ a b).map fun e => L.portIndex χ a (e, L.sideAt χ a e)

@[simp] theorem length_outgoing (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) :
    (L.outgoing χ a b).length = L.cap χ a b := by simp [outgoing, cap]

/-- The bits of the edges shared with `b`, as seen from `a`. -/
def project (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g) (z : List Bool) : List Bool :=
  (L.outgoing χ a b).map fun i => z.getD i false

@[simp] theorem length_project (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g)
    (z : List Bool) : (L.project χ a b z).length = L.cap χ a b := by simp [project]

private theorem project_eq_map (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g)
    (z : List Bool) : L.project χ a b z =
      (L.crossing χ a b).map (fun e => L.readPort χ a z (e, L.sideAt χ a e)) := by
  simp [project, outgoing, readPort, List.map_map, Function.comp_def]

/-- Positions of a vertex's ports in its bin, in the order required by its tensor. -/
def vertexIndices (L : PortOrdering G) (χ : G.Vertex → Fin g) (v : G.Vertex) : List ℕ :=
  List.ofFn fun i => L.portIndex χ (χ v) (L.ends.symm ⟨v, i⟩)

theorem vertexInput_eq (L : PortOrdering G) (χ : G.Vertex → Fin g) (v : G.Vertex) (z : List Bool) :
    List.ofFn (fun i => L.readPort χ (χ v) z (L.ends.symm ⟨v, i⟩)) =
      (L.vertexIndices χ v).map (fun i => z.getD i false) := by
  simp [vertexIndices, readPort, List.map_ofFn, Function.comp_def]

/-- Pairs of positions to compare for the edges internal to a bin. -/
def internalIndices (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) : List (ℕ × ℕ) :=
  (L.edgeList.filter fun e => decide (L.binAt χ (e, false) = a ∧ L.binAt χ (e, true) = a)).map
    fun e => (L.portIndex χ a (e, false), L.portIndex χ a (e, true))

/-- Membership is exactly the fixed length check. -/
def mem (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) (z : List Bool) : Bool :=
  decide (z.length = L.len χ a)

/-- Node weight, with a zero for any disagreeing internal edge. -/
def weight (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) (z : List Bool) : ℤ :=
  if (L.internalIndices χ a).all (fun p => decide (z.getD p.1 false = z.getD p.2 false)) then
    ∏ v with χ v = a, G.tensor v (fun j => L.readPort χ a z (L.ends.symm ⟨v, j⟩))
  else 0

private theorem weight_eq (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g)
    (z : List Bool) :
    L.weight χ a z =
      if ∀ e : E, L.binAt χ (e, false) = a → L.binAt χ (e, true) = a →
          L.readPort χ a z (e, false) = L.readPort χ a z (e, true) then
        ∏ v with χ v = a, G.tensor v (fun j => L.readPort χ a z (L.ends.symm ⟨v, j⟩))
      else 0 := by
  classical
  have h : (L.internalIndices χ a).all (fun p => decide (z.getD p.1 false = z.getD p.2 false)) = true ↔
      ∀ e : E, L.binAt χ (e, false) = a → L.binAt χ (e, true) = a →
        L.readPort χ a z (e, false) = L.readPort χ a z (e, true) := by
    simp only [internalIndices, List.all_map, List.all_eq_true, decide_eq_true_eq,
      List.mem_filter, mem_edgeList, true_and, Function.comp_apply, readPort, and_imp]
  unfold weight
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (h.mp h₁)).elim
  · exact (h₁ (h.mpr h₂)).elim
  · rfl

/-- Pair factor: the bins agree on the shared edge word. -/
def pairFactor (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g)
    (z z' : List Bool) : ℤ :=
  if L.project χ a b z = L.project χ b a z' then 1 else 0

/-- One half of the pair factorization through a word of length `cap a b`. -/
def halfFactor (L : PortOrdering G) (χ : G.Vertex → Fin g) (a b : Fin g)
    (z θ : List Bool) : ℤ :=
  if L.project χ a b z = θ then 1 else 0

/-- The exact eth section network of a whole-vertex partition. -/
def toNet (L : PortOrdering G) (χ : G.Vertex → Fin g) : Net g where
  len := L.len χ
  S a := words (L.len χ a)
  W := L.weight χ
  Ψ := L.pairFactor χ
  c := L.cap χ
  f := L.halfFactor χ

/-- The exact eth section network for the deterministic least-load assignment. -/
def greedyNet (L : PortOrdering G) (hg : 0 < g) : Net g := L.toNet (L.greedy hg)

theorem mem_iff (L : PortOrdering G) (χ : G.Vertex → Fin g) (a : Fin g) (z : List Bool) :
    L.mem χ a z = true ↔ z ∈ (L.toNet χ).S a := by
  simp [mem, toNet]

private theorem factorization (L : PortOrdering G) (χ : G.Vertex → Fin g)
    (a b : Fin g) (z z' : List Bool) :
    L.pairFactor χ a b z z' = ∑ θ ∈ words (L.cap χ a b),
      L.halfFactor χ a b z θ * L.halfFactor χ b a z' θ := by
  let A := L.project χ a b z
  let A' := L.project χ b a z'
  have hA : A ∈ words (L.cap χ a b) := mem_words.mpr (L.length_project χ a b z)
  symm
  calc
    _ = L.halfFactor χ a b z A * L.halfFactor χ b a z' A := by
      refine sum_eq_single_of_mem A hA fun θ _ hθ => ?_
      simp [halfFactor, show A ≠ θ from Ne.symm hθ, A]
    _ = L.pairFactor χ a b z z' := by simp [halfFactor, pairFactor, eq_comm, A]

/-- A caller-supplied uniform bound on bin weights gives the semantic engine certificate. -/
theorem greedyNet_is_of_weight_bound (L : PortOrdering G) (hg : 0 < g) {B : ℕ}
    (hB : 1 ≤ B)
    (hW : ∀ a z, z.length = L.len (L.greedy hg) a →
      |L.weight (L.greedy hg) a z| < (2 : ℤ) ^ B) :
    (L.greedyNet hg).Is (P G g) B := by
  let χ := L.greedy hg
  refine
    { P_pos := le_max_left ..
      B_pos := hB
      len_S := fun _ _ hz => mem_words.mp hz
      len_le := fun a => (L.len_greedy_le hg a).trans (le_max_right ..)
      Ψ_symm := ?_
      c_symm := ?_
      fact := fun a b _ z _ z' _ => L.factorization χ a b z z'
      i := fun a => (L.cap_greedy_le hg a).trans (le_max_right ..)
      ii_W := fun a z hz => hW a z (mem_words.mp hz)
      ii_Ψ := ?_
      ii_f := ?_ }
  · intro a b _ z _ z' _
    change L.pairFactor χ b a z' z = L.pairFactor χ a b z z'
    simp [pairFactor, eq_comm]
  · intro a b
    exact congrArg List.length (L.crossing_symm χ a b)
  · have hb : (1 : ℤ) < 2 ^ B := one_lt_pow₀ (by norm_num) (by omega)
    intro a b _ z _ z' _
    change |L.pairFactor χ a b z z'| < _
    unfold pairFactor
    split_ifs <;> simp_all
  · have hb : (1 : ℤ) < 2 ^ B := one_lt_pow₀ (by norm_num) (by omega)
    intro a b _ z _ θ _
    change |L.halfFactor χ a b z θ| < _
    unfold halfFactor
    split_ifs <;> simp_all

/-- A uniform bit budget derived from separate vertex bit budgets. -/
def B (G : NetGraph E) (bits : G.Vertex → ℕ) : ℕ := 1 + ∑ v, bits v

theorem weight_lt (L : PortOrdering G) (χ : G.Vertex → Fin g)
    (bits : G.Vertex → ℕ) (hbits : ∀ v z, |G.tensor v z| ≤ (2 : ℤ) ^ bits v)
    (a : Fin g) (z : List Bool) : |L.weight χ a z| < (2 : ℤ) ^ B G bits := by
  classical
  rw [L.weight_eq]
  split_ifs
  · rw [Finset.abs_prod]
    calc
      _ ≤ ∏ v with χ v = a, (2 : ℤ) ^ bits v :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun v _ => hbits v _)
      _ = (2 : ℤ) ^ (∑ v with χ v = a, bits v) := by rw [Finset.prod_pow_eq_pow_sum]
      _ < _ := by
        apply pow_lt_pow_right₀ (by norm_num)
        have hle : ∑ v with χ v = a, bits v ≤ ∑ v, bits v :=
          sum_le_sum_of_subset (filter_subset _ _)
        unfold B
        omega
  · simp

/-- The vertex bit budgets and the packing bound suffice for `Net.Is`. -/
theorem greedyNet_is (L : PortOrdering G) (hg : 0 < g) (bits : G.Vertex → ℕ)
    (hbits : ∀ v z, |G.tensor v z| ≤ (2 : ℤ) ^ bits v) :
    (L.greedyNet hg).Is (P G g) (B G bits) :=
  L.greedyNet_is_of_weight_bound hg (by simp [B]) (fun a z _ => L.weight_lt _ bits hbits a z)

theorem greedyNet_U_le (L : PortOrdering G) (hg : 0 < g) :
    (L.greedyNet hg).U ≤ G.incidence :=
  L.sum_cap_le_incidence (L.greedy hg)

section Value

variable (L : PortOrdering G) (χ : G.Vertex → Fin g)

private def bit (z : Fin g → List Bool) (p : E × Bool) : Bool :=
  L.readPort χ (L.binAt χ p) (z (L.binAt χ p)) p

private def Agrees (z : Fin g → List Bool) : Prop :=
  ∀ e, L.bit χ z (e, false) = L.bit χ z (e, true)

private def decode (z : Fin g → List Bool) (e : E) : Bool := L.bit χ z (e, false)

private theorem agrees_encode (x : E → Bool) : L.Agrees χ (L.encode χ x) := by
  intro e
  simp [bit, L.readPort_encode χ x rfl]

private theorem decode_encode (x : E → Bool) : L.decode χ (L.encode χ x) = x := by
  funext e
  simp [decode, bit, L.readPort_encode χ x rfl]

private theorem bit_eq_decode {z : Fin g → List Bool} (hz : L.Agrees χ z) (p : E × Bool) :
    L.bit χ z p = L.decode χ z p.1 := by
  rcases p with ⟨e, s⟩
  cases s
  · rfl
  · exact (hz e).symm

private theorem encode_decode {z : Fin g → List Bool}
    (hz : ∀ a, (z a).length = L.len χ a) (hag : L.Agrees χ z) :
    L.encode χ (L.decode χ z) = z := by
  funext a
  have hlen : (L.encode χ (L.decode χ z) a).length = (z a).length := by
    rw [hz a]; simp [encode, len]
  apply List.ext_getElem hlen
  intro i hi hi'
  have hp : i < (L.portsAt χ a).length := by simpa [encode] using hi
  let p := (L.portsAt χ a)[i]'hp
  have ha : L.binAt χ p = a := (L.mem_portsAt χ a p).1 (List.getElem_mem hp)
  have hidx : (L.portsAt χ a).idxOf p = i := (L.portsAt_nodup χ a).idxOf_getElem i hp
  have hbit : L.bit χ z p = (z a)[i]'hi' := by
    unfold bit
    rw [ha]
    simp [readPort, portIndex, hidx, List.getD, List.getElem?_eq_getElem hi']
  rw [← hbit, L.bit_eq_decode χ hag p]
  simp [encode, p]

private theorem project_eq_of_agrees {z : Fin g → List Bool} (hz : L.Agrees χ z) (a b : Fin g) :
    L.project χ a b (z a) = L.project χ b a (z b) := by
  simp only [L.project_eq_map]
  conv_rhs => rw [← L.crossing_symm χ a b]
  apply List.map_congr_left
  intro e he
  have hc := (L.mem_crossing χ a b e).mp he
  have ⟨ha, hb⟩ := L.sideAt_spec χ hc
  have hba : L.binAt χ (e, L.sideAt χ b e) = b := by rw [L.sideAt_swap χ hc]; exact hb
  calc
    _ = L.bit χ z (e, L.sideAt χ a e) := by simp only [bit, ha]
    _ = L.decode χ z e := L.bit_eq_decode χ hz _
    _ = L.bit χ z (e, L.sideAt χ b e) := (L.bit_eq_decode χ hz (e, L.sideAt χ b e)).symm
    _ = _ := by simp only [bit, hba]

private theorem agrees_of_project_eq {z : Fin g → List Bool} {a b : Fin g} {e : E}
    (hc : L.Crosses χ a b e) (hz : L.project χ a b (z a) = L.project χ b a (z b)) :
    L.bit χ z (e, false) = L.bit χ z (e, true) := by
  have hmem := (L.mem_crossing χ a b e).mpr hc
  have hi := List.idxOf_lt_length_iff.mpr hmem
  have heq := congrArg (fun w : List Bool => w.getD ((L.crossing χ a b).idxOf e) false) hz
  simp only [L.project_eq_map] at heq
  rw [← L.crossing_symm χ a b] at heq
  have hlen (f : E → Bool) : (L.crossing χ a b).idxOf e < ((L.crossing χ a b).map f).length := by
    simpa using hi
  simp only [List.getD, List.getElem?_eq_getElem (hlen _), Option.getD_some, List.getElem_map,
    List.getElem_idxOf hi] at heq
  have ⟨ha, hb⟩ := L.sideAt_spec χ hc
  rw [L.sideAt_swap χ hc] at heq
  have h : L.bit χ z (e, L.sideAt χ a e) = L.bit χ z (e, !L.sideAt χ a e) := by
    simpa only [bit, ha, hb] using heq
  cases hs : L.sideAt χ a e
  · simpa [hs] using h
  · simpa [hs] using h.symm

private def term (z : Fin g → List Bool) : ℤ :=
  (∏ a, L.weight χ a (z a)) * ∏ p ∈ pairs (Fin g), L.pairFactor χ p.1 p.2 (z p.1) (z p.2)

/-- A disagreement forces either an internal node weight or a crossing pair factor to zero. -/
private theorem term_eq_zero {z : Fin g → List Bool} (hz : ¬ L.Agrees χ z) : L.term χ z = 0 := by
  classical
  obtain ⟨e, he⟩ : ∃ e : E, L.bit χ z (e, false) ≠ L.bit χ z (e, true) := not_forall.mp hz
  let a := L.binAt χ (e, false)
  let b := L.binAt χ (e, true)
  by_cases hab : a = b
  · have hw : L.weight χ a (z a) = 0 := by
      rw [L.weight_eq]
      exact ite_eq_right fun h => he (by
        change L.readPort χ a (z a) (e, false) = L.readPort χ b (z b) (e, true)
        rw [← hab]
        exact h e rfl hab.symm)
    unfold term
    rw [prod_eq_zero (mem_univ a) hw, zero_mul]
  · have hp : ∀ c d, L.Crosses χ c d e → L.pairFactor χ c d (z c) (z d) = 0 := by
      intro c d hc
      exact ite_eq_right (fun h => he (L.agrees_of_project_eq χ hc h))
    have hm {c d : Fin g} (h : c < d) : (c, d) ∈ pairs (Fin g) := by simp [pairs, h]
    unfold term
    rcases lt_or_gt_of_ne hab with h | h
    · rw [prod_eq_zero (hm h) (hp a b ⟨hab, Or.inl ⟨rfl, rfl⟩⟩), mul_zero]
    · rw [prod_eq_zero (hm h) (hp b a ⟨Ne.symm hab, Or.inr ⟨rfl, rfl⟩⟩), mul_zero]

private theorem weight_encode (x : E → Bool) (a : Fin g) :
    L.weight χ a (L.encode χ x a) = ∏ v with χ v = a, G.tensor v (fun j => x (G.port v j)) := by
  classical
  rw [L.weight_eq, ite_eq_left]
  · refine prod_congr rfl fun v hv => congrArg (G.tensor v) (funext fun j => ?_)
    let p := L.ends.symm ⟨v, j⟩
    have h : L.binAt χ p = a := by simpa [binAt, p] using (mem_filter.mp hv).2
    rw [L.readPort_encode χ x h]
    change x p.1 = x (G.label ⟨v, j⟩)
    rw [← L.label_ends p, show L.ends p = ⟨v, j⟩ from L.ends.apply_symm_apply _]
  · intro e ha hb
    rw [L.readPort_encode χ x ha, L.readPort_encode χ x hb]

private theorem term_encode (x : E → Bool) : L.term χ (L.encode χ x) = G.eval x := by
  unfold term
  have hp : ∏ p ∈ pairs (Fin g), L.pairFactor χ p.1 p.2
      (L.encode χ x p.1) (L.encode χ x p.2) = 1 := by
    refine prod_eq_one fun p _ => ?_
    exact ite_eq_left (L.project_eq_of_agrees χ (L.agrees_encode χ x) p.1 p.2)
  rw [hp, mul_one]
  simp_rw [L.weight_encode χ]
  exact prod_fiberwise univ χ _

/-- Regrouping preserves the exact contraction. Filter out zero terms, then reindex the consistent
port settings by the single Boolean assignment they give on the original edges. -/
theorem toNet_value : (L.toNet χ).value = G.val := by
  classical
  change (∑ z ∈ Fintype.piFinset (fun a => words (L.len χ a)), L.term χ z) =
    ∑ x : E → Bool, G.eval x
  rw [← sum_filter_of_ne (p := L.Agrees χ) fun z _ hne => by
    by_contra h; exact hne (L.term_eq_zero χ h)]
  symm
  refine sum_nbij' (L.encode χ) (L.decode χ) ?_ ?_ ?_ ?_ ?_
  · intro x _
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => mem_words.mpr ?_, L.agrees_encode χ x⟩
    simp [encode, len]
  · intro z _
    exact mem_univ _
  · intro x _
    exact L.decode_encode χ x
  · intro z hz
    obtain ⟨hw, ha⟩ := mem_filter.mp hz
    exact L.encode_decode χ (fun a => mem_words.mp (Fintype.mem_piFinset.mp hw a)) ha
  · intro x _
    exact (L.term_encode χ x).symm

end Value

theorem greedyNet_value (L : PortOrdering G) (hg : 0 < g) :
    (L.greedyNet hg).value = G.val := L.toNet_value (L.greedy hg)

/-- The paper's prescribed number of bins. -/
def pathBNet (L : PortOrdering G) (K : ℕ) (hK : 0 < K) : Net (3 * K ^ 8) :=
  L.greedyNet (Nat.mul_pos (by decide) (pow_pos hK _))

theorem pathBNet_is (L : PortOrdering G) (K : ℕ) (hK : 0 < K) (bits : G.Vertex → ℕ)
    (hbits : ∀ v z, |G.tensor v z| ≤ (2 : ℤ) ^ bits v) :
    (L.pathBNet K hK).Is (P G (3 * K ^ 8)) (B G bits) :=
  L.greedyNet_is _ bits hbits

theorem pathBNet_value (L : PortOrdering G) (K : ℕ) (hK : 0 < K) :
    (L.pathBNet K hK).value = G.val := L.greedyNet_value _

end PortOrdering
end DLP.Net.NetGraph
