import DLP.Net.Procs.Assembly
import DLP.Algorithm.Network
import ToTuring.Lib.List3

namespace DLP.Algorithm

open Groundwork Groundwork.PolyT DLP.Net DLP.Net.NetGraph

/-- A vertex record lists its bin, tensor code, and local ports in tensor order. -/
abbrev AssignedVertex (A : Type) := ℕ × TensorCode × List (A × Bool)

/-- An assigned graph comes with its edge order and one token per bin. -/
abbrev AssignedGraph (A : Type) := List (AssignedVertex A) × List A × List Unit

section Layout

variable {A : Type} [DecidableEq A]

def assignedBin (G : AssignedGraph A) (p : A × Bool) : ℕ :=
  (G.1.find? fun v => decide (p ∈ v.2.2)).elim 0 Prod.fst

def assignedPorts (G : AssignedGraph A) (a : ℕ) : List (A × Bool) :=
  (G.2.1.flatMap fun e => [(e,false), (e,true)]).filter fun p => decide (assignedBin G p = a)

private def vertexRecord (slots : List (A × Bool)) (v : AssignedVertex A) : VertexCode :=
  (v.2.1, v.2.2.map slots.idxOf)

private def localEqualities (G : AssignedGraph A) (a : ℕ) (slots : List (A × Bool)) :
    List VertexCode :=
  (G.2.1.filter fun e => decide (assignedBin G (e,false) = a ∧ assignedBin G (e,true) = a)).map
    fun e => (.inr (.inl [[false,false],[true,true]]), [slots.idxOf (e,false), slots.idxOf (e,true)])

private def outgoingSlots (G : AssignedGraph A) (a b : ℕ) (slots : List (A × Bool)) : List ℕ :=
  (G.2.1.filter fun e => decide (a ≠ b ∧ ((assignedBin G (e,false) = a ∧ assignedBin G (e,true) = b) ∨
    (assignedBin G (e,true) = a ∧ assignedBin G (e,false) = b)))).map
      fun e => slots.idxOf (e, if assignedBin G (e,false) = a then false else true)

def describeAssignedBin (G : AssignedGraph A) (a : ℕ) : BinCode :=
  let slots := assignedPorts G a
  (slots.map (fun _ => ()),
    ((G.1.filter fun v => decide (v.1 = a)).map (vertexRecord slots)) ++ localEqualities G a slots,
    (List.range G.2.2.length).map (fun b => outgoingSlots G a b slots))

abbrev ContextHeader (M : Type) := M × FieldCode × ℕ × List Unit × List Unit

/-- Construct the explicit M8 context from the assigned graph. Every table is
obtained by scanning finite lists, and no Boolean setting is enumerated. -/
def describeAssigned {M : Type} (header : ContextHeader M) (G : AssignedGraph A) : ProcContext M :=
  (header.1, header.2.1, header.2.2.1, header.2.2.2.1, header.2.2.2.2,
    (List.range G.2.2.length).map (describeAssignedBin G))

section Polynomial

variable [Enc A] [EqT A] [BEq A] [LawfulBEq A]

@[fun_prop] theorem assignedBin_poly :
    PolyT (fun p : AssignedGraph A × (A × Bool) => assignedBin p.1 p.2) := by
  unfold assignedBin
  fun_prop

@[fun_prop] theorem assignedPorts_poly :
    PolyT (fun p : AssignedGraph A × ℕ => assignedPorts p.1 p.2) := by
  unfold assignedPorts
  fun_prop

@[fun_prop] private theorem vertexRecord_poly :
    PolyT (fun p : List (A × Bool) × AssignedVertex A => vertexRecord p.1 p.2) := by
  unfold vertexRecord
  fun_prop

@[fun_prop] private theorem localEqualities_poly :
    PolyT (fun p : AssignedGraph A × ℕ × List (A × Bool) => localEqualities p.1 p.2.1 p.2.2) := by
  unfold localEqualities
  fun_prop

@[fun_prop] private theorem outgoingSlots_poly :
    PolyT (fun p : AssignedGraph A × ℕ × ℕ × List (A × Bool) =>
      outgoingSlots p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold outgoingSlots
  fun_prop

private theorem binIndices_poly : PolyT (fun G : AssignedGraph A => List.range G.2.2.length) :=
  PolyT.range (Unary.of_length (by fun_prop))

@[fun_prop] theorem describeAssignedBin_poly :
    PolyT (fun p : AssignedGraph A × ℕ => describeAssignedBin p.1 p.2) := by
  have hr := binIndices_poly (A := A)
  unfold describeAssignedBin
  fun_prop

@[fun_prop] theorem describeAssigned_poly {M : Type} [Enc M] :
    PolyT (fun p : ContextHeader M × AssignedGraph A => describeAssigned p.1 p.2) := by
  have hr := binIndices_poly (A := A)
  unfold describeAssigned
  fun_prop

end Polynomial

section Correctness

open private DLP.Net.NetGraph.PortOrdering.describeBin DLP.Net.NetGraph.PortOrdering.verticesAt
  DLP.Net.NetGraph.PortOrdering.vertexPorts DLP.Net.NetGraph.PortOrdering.equalityCode
  from DLP.Net.Procs.Bins

variable [Fintype A] {G : NetGraph A} {g : ℕ}

def assignedGraph (order : G.PortOrdering) (χ : G.Vertex → Fin g) (code : G.Vertex → TensorCode) :
    AssignedGraph A :=
  (List.ofFn (fun i =>
    let v := order.vertices i
    ((χ v).val, code v, List.ofFn fun j => order.ends.symm ⟨v, j⟩)),
    order.edgeList, List.replicate g ())

private theorem fin_cast_heq {n m : ℕ} (h : n = m) (i : Fin n) :
    HEq (Fin.cast h i) i := by cases h; rfl

private theorem assignedBin_eq (order : G.PortOrdering) (χ : G.Vertex → Fin g)
    (code : G.Vertex → TensorCode) (p : A × Bool) :
    assignedBin (assignedGraph order χ code) p = (order.binAt χ p).val := by
  let rows := (assignedGraph order χ code).1
  let accepts := fun v : AssignedVertex A => decide (p ∈ v.2.2)
  have hr (v : AssignedVertex A) (hv : v ∈ rows) (hp : accepts v = true) :
      v.1 = (order.binAt χ p).val := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    obtain ⟨j, he⟩ := List.mem_ofFn.mp (of_decide_eq_true hp)
    have hi := congrArg (fun b : A × Bool => (order.ends b).1) he
    simpa [PortOrdering.binAt] using congrArg (fun v => (χ v).val) hi
  unfold assignedBin
  change (rows.find? accepts).elim 0 Prod.fst = _
  cases h : rows.find? accepts with
  | some v => exact hr v (List.mem_of_find?_eq_some h) (List.find?_some h)
  | none =>
    let v := (order.ends p).1
    let i := order.vertices.symm v
    let r : AssignedVertex A := ((χ (order.vertices i)).val, code (order.vertices i),
      List.ofFn fun j => order.ends.symm ⟨order.vertices i, j⟩)
    have hm : r ∈ rows := List.mem_ofFn.mpr ⟨i,rfl⟩
    have hP : accepts r = true := by
      have he : order.vertices i = (order.ends p).1 := order.vertices.apply_symm_apply v
      let j : Fin (G.arity (order.vertices i)) := Fin.cast (congrArg G.arity he.symm) (order.ends p).2
      have hport : (⟨order.vertices i, j⟩ : G.Port) = order.ends p := by
        apply Sigma.ext he
        exact fin_cast_heq (congrArg G.arity he.symm) (order.ends p).2
      change decide (p ∈ List.ofFn fun j => order.ends.symm ⟨order.vertices i,j⟩) = true
      exact decide_eq_true (List.mem_ofFn.mpr ⟨j, by rw [hport, Equiv.symm_apply_apply]⟩)
    exact (List.find?_eq_none.mp h r hm hP).elim

private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem assignedPorts_eq (order : G.PortOrdering) (χ : G.Vertex → Fin g)
    (code : G.Vertex → TensorCode) (a : Fin g) :
    assignedPorts (assignedGraph order χ code) a.val = order.portsAt χ a := by
  change order.allPorts.filter (fun p => decide (assignedBin (assignedGraph order χ code) p = a.val)) =
    order.portsAt χ a
  simp [PortOrdering.portsAt, assignedBin_eq, Fin.ext_iff]

private theorem describeAssignedBin_eq (order : G.PortOrdering) (χ : G.Vertex → Fin g)
    (code : G.Vertex → TensorCode) (a : Fin g) :
    describeAssignedBin (assignedGraph order χ code) a.val = order.describeBin χ code a := by
  let graph := assignedGraph order χ code
  let slots := order.portsAt χ a
  have hb (p : A × Bool) : assignedBin graph p = (order.binAt χ p).val :=
    assignedBin_eq order χ code p
  have hp : assignedPorts graph a.val = slots := assignedPorts_eq order χ code a
  have eqVertices :
      ((graph.1.filter fun v => decide (v.1 = a.val)).map (vertexRecord slots)) =
        (order.verticesAt χ a).map (fun v => (code v, order.vertexPorts χ a v)) := by
    simp only [graph, assignedGraph, DLP.Net.NetGraph.PortOrdering.verticesAt, List.ofFn_eq_map,
      List.filter_map, List.map_map, Function.comp_def, vertexRecord, DLP.Net.NetGraph.PortOrdering.vertexPorts,
      PortOrdering.portIndex, slots, Fin.ext_iff]
  have eqLocal : localEqualities graph a.val slots =
      (order.internalIndices χ a).map DLP.Net.NetGraph.PortOrdering.equalityCode := by
    unfold localEqualities PortOrdering.internalIndices
    simp only [hb, show graph.2.1 = order.edgeList from rfl, PortOrdering.portIndex,
      slots, List.map_map, Function.comp_def, DLP.Net.NetGraph.PortOrdering.equalityCode, Fin.ext_iff]
  have eqOut (b : Fin g) : outgoingSlots graph a.val b.val slots = order.outgoing χ a b := by
    unfold outgoingSlots PortOrdering.outgoing PortOrdering.crossing PortOrdering.Crosses PortOrdering.sideAt
    simp only [hb, show graph.2.1 = order.edgeList from rfl, PortOrdering.portIndex, slots, Fin.ext_iff]
    simp [Fin.ext_iff]
  have eqOutList : (List.range graph.2.2.length).map (fun b => outgoingSlots graph a.val b slots) =
      List.ofFn (order.outgoing χ a) := by
    rw [show graph.2.2.length = g by simp [graph, assignedGraph],
      ← finRange_values, List.map_map, List.ofFn_eq_map]
    exact List.map_congr_left fun b _ => eqOut b
  change describeAssignedBin graph a.val = _
  unfold describeAssignedBin DLP.Net.NetGraph.PortOrdering.describeBin
  rw [hp]
  dsimp only
  rw [eqVertices, eqLocal, eqOutList]
  simp [slots, PortOrdering.len]

/-- The list constructor produces exactly M8's description of the supplied
partition, including the order shared by both sides of crossing edges. -/
theorem describeAssigned_eq {M : Type} (order : G.PortOrdering) (χ : G.Vertex → Fin g)
    (code : G.Vertex → TensorCode) (m : M) (F : FieldCode) (R P B : ℕ) :
    describeAssigned (m, F, R, List.replicate P (), List.replicate B ())
      (assignedGraph order χ code) = order.describe χ code m F R P B := by
  have h : (List.range g).map (describeAssignedBin (assignedGraph order χ code)) =
      List.ofFn (order.describeBin χ code) := by
    rw [List.ofFn_eq_map, ← finRange_values, List.map_map]
    exact List.map_congr_left fun i _ => describeAssignedBin_eq order χ code i
  unfold describeAssigned PortOrdering.describe
  rw [show (assignedGraph order χ code).2.2.length = g by simp [assignedGraph], h]

end Correctness
end Layout
/-- Assemble a certified layout from a polynomial producer of assigned records.
The mass is read in unary from the same records with a single bin. -/
def IntervalLayout.ofAssigned {M : Type} [Enc M] [HasSize M] [Carried M]
    {E : MultiplierEvaluator M} (interval : List Bool → Interval M) (valid : List Bool → Prop)
    (hvalid : ∀ x, valid x → (interval x).Valid E)
    (order : ∀ x, (interval x).graph.PortOrdering)
    (prepare : List Bool × List Unit → ContextHeader M × AssignedGraph ℕ)
    (hprepare : PolyT prepare)
    (hmass : ∀ x, valid x →
      ((prepare (x, [()])).2.1.flatMap (fun v => v.2.2)).length = (interval x).graph.incidence)
    (hcontext : ∀ x, valid x → ∀ g (hg : 0 < g),
      describeAssigned (prepare (x,List.replicate g ())).1 (prepare (x,List.replicate g ())).2 =
        (interval x).describe (order x) g hg)
    (hsize : ∃ d : ℕ, ∀ x, valid x → ∀ g (hg : 0 < g),
      let c := (interval x).describe (order x) g hg
      weightBits c + 1 + Groundwork.size c + procedureSpace c g + x.length ≤
        ((interval x).b + g + 1)^d) : IntervalLayout M E where
  interval := interval
  valid := valid
  valid_interval := hvalid
  order := order
  mass x := ((prepare (x,[()])).2.1.flatMap (fun v => v.2.2)).length
  mass_eq := hmass
  mass_unary := by
    have : PolyT (fun x : List Bool => (prepare (x,[()])).2.1) := by fun_prop
    exact Unary.of_length (PolyT.flatMap (by fun_prop) this)
  context x := describeAssigned (prepare x).1 (prepare x).2
  context_poly := describeAssigned_poly.comp hprepare
  context_eq := hcontext
  polynomial := hsize

end DLP.Algorithm
