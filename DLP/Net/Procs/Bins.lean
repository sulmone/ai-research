module

public import DLP.Net.Procs
public import DLP.Net.Bins
public import Mathlib.Tactic

@[expose] public section

namespace DLP.Net
open Groundwork Eight.SecNetworks

/-- The uniform evaluator agrees with the local tensors of this multiplier instance. -/
def MultiplierEvaluator.Realizes {M : Type} [Enc M] (E : MultiplierEvaluator M)
    (m : M) {b : ℕ} (P : DLP.ParsimoniousMultiplier b) : Prop :=
  ∀ (v : Fin P.G.nV) (bits : Fin (P.G.deg v) → Bool),
    E.eval (m, v.val, List.ofFn bits) = P.T v bits

theorem MultiplierEvaluator.tensorWeight_eq {M : Type} [Enc M] (E : MultiplierEvaluator M)
    (m : M) {b : ℕ} (P : DLP.ParsimoniousMultiplier b) (h : E.Realizes m P)
    (F : FieldCode) (radix : ℕ) (v : Fin P.G.nV) (bits : Fin (P.G.deg v) → Bool) :
    tensorWeight E m F radix (.inl v.val) (List.ofFn bits) = if P.T v bits then 1 else 0 := by
  simp [tensorWeight, h v bits]

namespace NetGraph.PortOrdering
open Finset

variable {A M : Type} [Fintype A] [DecidableEq A] {G : NetGraph A} {g : ℕ}

def verticesAt (L : G.PortOrdering) (χ : G.Vertex → Fin g) (a : Fin g) : List G.Vertex :=
  ((List.finRange G.V).map L.vertices).filter (fun v => decide (χ v = a))

def vertexPorts (L : G.PortOrdering) (χ : G.Vertex → Fin g) (a : Fin g)
    (v : G.Vertex) : List ℕ :=
  List.ofFn fun j : Fin (G.arity v) => L.portIndex χ a (L.ends.symm ⟨v, j⟩)

def equalityCode (p : ℕ × ℕ) : VertexCode :=
  (.inr (.inl [[false, false], [true, true]]), [p.1, p.2])

def describeBin (L : G.PortOrdering) (χ : G.Vertex → Fin g) (code : G.Vertex → TensorCode)
    (a : Fin g) : BinCode :=
  (List.replicate (L.len χ a) (),
    ((verticesAt L χ a).map (fun v => (code v, vertexPorts L χ a v))) ++
      (L.internalIndices χ a).map equalityCode,
    List.ofFn (L.outgoing χ a))

/-- The procedures' input description for a partition already computed by M7. -/
def describe (L : G.PortOrdering) (χ : G.Vertex → Fin g) (code : G.Vertex → TensorCode)
    (m : M) (F : FieldCode) (radix P B : ℕ) : ProcContext M :=
  (m, F, radix, List.replicate P (), List.replicate B (), List.ofFn (describeBin L χ code))

private theorem list_size_bound {X : Type} [HasSize X] {l : List X} {n s : ℕ}
    (hn : l.length ≤ n) (hs : ∀ x ∈ l, size x ≤ s) :
    size l ≤ n * (s + 1) + 1 := by
  rw [size_list]
  suffices (l.map fun x => size x + 1).sum ≤ l.length * (s + 1) by
    exact Nat.add_le_add_right (this.trans (Nat.mul_le_mul_right _ hn)) _
  clear hn
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hs x List.mem_cons_self
    have hl := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem unary_size (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [size_list, size_unit] at ih
    simp only [List.replicate_succ, size_list, List.map_cons, List.sum_cons, size_unit]
    omega

/-- The explicit description has polynomial size in the layout and maximum local code size. -/
theorem describe_size_le [HasSize M] (L : G.PortOrdering) (χ : G.Vertex → Fin g)
    (code : G.Vertex → TensorCode) (m : M) (F : FieldCode) (radix P B q : ℕ)
    (hP : ∀ a, L.len χ a ≤ P) (hq : ∀ v, size (code v) ≤ q) :
    let e := 15
    let eSize := q + e + (G.Δ + 2) * (P + 2) + 1
    let rowSize := 2 * P + 1 + ((G.V + G.N) * (eSize + 1) + 1) +
      (g * (G.N * (P + 2) + 2) + 1)
    size (describe L χ code m F radix P B) ≤
      size m + size F + size radix + (2 * P + 1) + (2 * B + 1) + (g * (rowSize + 1) + 1) := by
  let e := 15
  let eSize := q + e + (G.Δ + 2) * (P + 2) + 1
  let rowSize := 2 * P + 1 + ((G.V + G.N) * (eSize + 1) + 1) +
      (g * (G.N * (P + 2) + 2) + 1)
  have hidx (a : Fin g) (p : A × Bool) : size (L.portIndex χ a p) ≤ P + 1 := by
    apply (Groundwork.Prog.size_nat_le _).trans
    exact Nat.add_le_add_right ((List.idxOf_le_length (l := L.portsAt χ a) (a := p)).trans (hP a)) _
  have hcode (a : Fin g) (v : G.Vertex) : size ((code v, vertexPorts L χ a v) : VertexCode) ≤ eSize := by
    have hl : size (vertexPorts L χ a v) ≤ G.Δ * (P + 2) + 1 := by
      apply list_size_bound
      · simpa [vertexPorts] using G.arity_le_Δ v
      · intro i hi
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
        exact hidx a _
    have := hq v
    unfold eSize
    rw [size_prod, Nat.add_mul]
    dsimp only
    omega
  have hedges : L.edgeList.length = G.N := by simp [edgeList]
  have heq (a : Fin g) (p : ℕ × ℕ) (hp : p ∈ L.internalIndices χ a) :
      size (equalityCode p) ≤ eSize := by
    obtain ⟨ed, _, rfl⟩ := List.mem_map.mp hp
    have h₁ := hidx a (ed, false)
    have h₂ := hidx a (ed, true)
    have hSize : size (equalityCode (L.portIndex χ a (ed, false), L.portIndex χ a (ed, true))) =
        e + (size (L.portIndex χ a (ed, false)) + 1) +
          (size (L.portIndex χ a (ed, true)) + 1) + 1 := by
      simp [e, equalityCode, Nat.add_assoc]
    rw [hSize]
    unfold eSize
    rw [Nat.add_mul]
    omega
  have hrow (a : Fin g) : size (describeBin L χ code a) ≤ rowSize := by
    have hverts : (verticesAt L χ a).length ≤ G.V := by
      simpa [verticesAt] using
        (List.length_filter_le (l := (List.finRange G.V).map L.vertices) (fun v => decide (χ v = a)))
    have hint : (L.internalIndices χ a).length ≤ G.N := by
      simpa only [internalIndices, List.length_map, hedges] using
        (List.length_filter_le (l := L.edgeList)
          (fun e => decide (L.binAt χ (e, false) = a ∧ L.binAt χ (e, true) = a)))
    have hV : size (((verticesAt L χ a).map (fun v => (code v, vertexPorts L χ a v))) ++
        (L.internalIndices χ a).map equalityCode) ≤ (G.V + G.N) * (eSize + 1) + 1 := by
      apply list_size_bound
      · simp only [List.length_append, List.length_map]
        omega
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
          exact hcode a v
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
          exact heq a p hp
    have hOut : size (List.ofFn (L.outgoing χ a)) ≤ g * (G.N * (P + 2) + 2) + 1 := by
      apply list_size_bound (s := G.N * (P + 2) + 1) (by simp)
      intro r hr
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hr
      apply list_size_bound
      · simpa only [outgoing, crossing, List.length_map, hedges] using
          (List.length_filter_le (l := L.edgeList) (fun e => decide (L.Crosses χ a b e)))
      · intro i hi
        obtain ⟨ed, _, rfl⟩ := List.mem_map.mp hi
        exact hidx a _
    have ha := hP a
    simp only [describeBin, size_prod, unary_size]
    unfold rowSize
    omega
  have hBins : size (List.ofFn (describeBin L χ code)) ≤ g * (rowSize + 1) + 1 := by
    apply list_size_bound (by simp)
    intro b hb
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
    exact hrow a
  change size (describe L χ code m F radix P B) ≤
    size m + size F + size radix + (2 * P + 1) + (2 * B + 1) + (g * (rowSize + 1) + 1)
  simp only [describe, size_prod, unary_size]
  omega

private theorem binAt_describe (L : G.PortOrdering) (χ : G.Vertex → Fin g)
    (code : G.Vertex → TensorCode) (m : M) (F : FieldCode) (radix P B : ℕ) (a : Fin g) :
    DLP.Net.binAt (describe L χ code m F radix P B) a.val = describeBin L χ code a := by
  simp [DLP.Net.binAt, describe, List.getD, a.isLt]

private theorem indicator_eq (a b : Bool) :
    (if [a, b] ∈ [[false, false], [true, true]] then 1 else 0 : ℕ) =
      if a = b then 1 else 0 := by
  cases a <;> cases b <;> decide

private theorem internal_prod (z : List Bool) (ps : List (ℕ × ℕ)) :
    ((ps.map fun p => if z.getD p.1 false = z.getD p.2 false then 1 else 0).prod : ℕ) =
    if ps.all (fun p => decide (z.getD p.1 false = z.getD p.2 false)) then 1 else 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : z.getD p.1 false = z.getD p.2 false
    · simp only [List.map_cons, List.prod_cons, List.all_cons, h, ite_true, decide_true,
        Bool.true_and, one_mul, ih]
    · simp only [List.map_cons, List.prod_cons, List.all_cons, h, ite_false, decide_false,
        Bool.false_and, Bool.false_eq_true, zero_mul]

omit [DecidableEq A] in
private theorem vertices_prod (L : G.PortOrdering) (χ : G.Vertex → Fin g) (a : Fin g)
    (f : G.Vertex → ℤ) :
    ((verticesAt L χ a).map f).prod = ∏ v with χ v = a, f v := by
  classical
  have hn : (verticesAt L χ a).Nodup :=
    ((List.nodup_finRange _).map L.vertices.injective).filter _
  rw [← List.prod_toFinset f hn]
  congr 1
  ext v
  simp only [verticesAt, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_finRange,
    true_and, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
  exact and_iff_right ⟨L.vertices.symm v, L.vertices.apply_symm_apply v⟩

variable [Enc M]

private theorem weight_describe (L : G.PortOrdering) (χ : G.Vertex → Fin g)
    (E : MultiplierEvaluator M) (code : G.Vertex → TensorCode)
    (m : M) (F : FieldCode) (radix P B : ℕ)
    (h : ∀ (v : G.Vertex) (bits : Fin (G.arity v) → Bool),
      (tensorWeight E m F radix (code v) (List.ofFn bits) : ℤ) = G.tensor v bits)
    (a : Fin g) (z : List Bool) :
    binWeight E (describe L χ code m F radix P B, a.val, z) = L.weight χ a z := by
  let c := describe L χ code m F radix P B
  rw [binWeight_eq_prod]
  change (↑(((DLP.Net.binAt c a.val).2.1.map (vertexWeight E c z)).prod) : ℤ) = _
  rw [binAt_describe, describeBin]
  simp only [List.map_append, List.prod_append, Nat.cast_mul, List.map_map]
  have hv (v : G.Vertex) :
      (vertexWeight E c z (code v, vertexPorts L χ a v) : ℤ) =
        G.tensor v (fun j => L.readPort χ a z (L.ends.symm ⟨v, j⟩)) := by
    unfold vertexWeight
    simp only [vertexPorts, projectPorts, List.map_ofFn, Function.comp_def,
      c, describe, readPort]
    apply h
  have he (p : ℕ × ℕ) :
      vertexWeight E c z (equalityCode p) =
        if z.getD p.1 false = z.getD p.2 false then 1 else 0 :=
    indicator_eq _ _
  have hlist (l : List G.Vertex) :
      (↑((l.map (fun v => vertexWeight E c z (code v, vertexPorts L χ a v))).prod) : ℤ) =
        (l.map (fun v => G.tensor v (fun j => L.readPort χ a z (L.ends.symm ⟨v, j⟩)))).prod := by
    induction l with
    | nil => rfl
    | cons v l ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, hv, ih]
  simp only [Function.comp_def, he]
  rw [hlist, vertices_prod]
  rw [internal_prod, PortOrdering.weight]
  split <;> simp

/-- M7's precise grouped network is the network described by the M8 context. -/
theorem describedNet_eq_toNet (L : G.PortOrdering) (χ : G.Vertex → Fin g)
    (E : MultiplierEvaluator M) (code : G.Vertex → TensorCode)
    (m : M) (F : FieldCode) (radix P B : ℕ)
    (h : ∀ (v : G.Vertex) (bits : Fin (G.arity v) → Bool),
      (tensorWeight E m F radix (code v) (List.ofFn bits) : ℤ) = G.tensor v bits) :
    describedNet E (describe L χ code m F radix P B) g = L.toNet χ := by
  let c := describe L χ code m F radix P B
  have hl (a : Fin g) : settingLength c a.val = L.len χ a := by
    simp [settingLength, c, binAt_describe, describeBin]
  have ho (a b : Fin g) : DLP.Net.outgoing c a.val b.val = L.outgoing χ a b := by
    rw [DLP.Net.outgoing, binAt_describe, describeBin]
    simp [List.getD, b.isLt]
  have hp (a b : Fin g) (z : List Bool) :
      projectPorts z (DLP.Net.outgoing c a.val b.val) = L.project χ a b z := by
    rw [ho]
    rfl
  unfold describedNet PortOrdering.toNet
  change Net.mk _ _ _ _ _ _ = _
  congr 1
  · funext a; exact hl a
  · funext a; rw [hl]
  · funext a z; exact weight_describe L χ E code m F radix P B h a z
  · funext a b z z'
    change crossingWeight (c, (a.val, b.val), (z, z')) = _
    simp only [crossingWeight, PortOrdering.pairFactor, hp]
  · funext a b
    change (DLP.Net.outgoing c a.val b.val).length = _
    rw [ho, L.length_outgoing]
  · funext a b z θ
    change crossingIndex (c, (a.val, b.val), (z, θ)) = _
    simp only [crossingIndex, PortOrdering.halfFactor, hp]

variable [HasSize M] [Carried M]

/-- Use the M7 greedy network directly in the M9 engine. -/
theorem greedyNet_isGivenNetwork (L : G.PortOrdering) (hg : 0 < g)
    (E : MultiplierEvaluator M) (code : G.Vertex → TensorCode)
    (m : M) (F : FieldCode) (radix : ℕ) (bits : G.Vertex → ℕ)
    (h : ∀ (v : G.Vertex) (z : Fin (G.arity v) → Bool),
      (tensorWeight E m F radix (code v) (List.ofFn z) : ℤ) = G.tensor v z)
    (hbits : ∀ v z, |G.tensor v z| ≤ (2 : ℤ) ^ bits v) :
    let c := describe L (L.greedy hg) code m F radix (P G g) (B G bits)
    Given.IsGivenNetwork (Given.ofProcs (procedures E)) Given.noTable c
      (L.greedyNet hg) (P G g) (B G bits) 1 (procedureSpace c g) := by
  dsimp only
  let c := describe L (L.greedy hg) code m F radix (P G g) (B G bits)
  have hP : maxPorts c = P G g := by simp [c, maxPorts, describe]
  have hB : weightBits c = B G bits := by simp [c, weightBits, describe]
  have he : describedNet E c g = L.greedyNet hg :=
    describedNet_eq_toNet L _ E code m F radix _ _ h
  have hi : (describedNet E c g).Is (maxPorts c) (weightBits c) := by
    rw [he, hP, hB]
    exact L.greedyNet_is hg bits hbits
  have hG := isGivenNetwork E c g hi
  rw [he, hP, hB] at hG
  exact hG

end NetGraph.PortOrdering
end DLP.Net
