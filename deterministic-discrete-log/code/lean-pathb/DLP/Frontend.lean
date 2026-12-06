/- SPDX-License-Identifier: Apache-2.0 -/
import DLP.Frontend.Prepared

namespace DLP.Frontend
open Groundwork Groundwork.PolyT DLP.Algorithm DLP.Net DLP.Net.NetGraph

set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

attribute [local irreducible] lzrMultiplier lzrGraphCode inverseByPower codeWidth codePrecision
set_option allowUnsafeReducibility true
attribute [local reducible] requestInterval requestOrder lzrInterval Interval.fromMultiplier lzrFamily
  Interval.code codeRadix requestAssembly graphRecords

open private DLP.Frontend.expandedId DLP.Frontend.expandedId_injective
  DLP.Frontend.wireId DLP.Frontend.wireId_injective from DLP.Frontend.Graph

private def edgeLabel (x : List Bool) :=
  let I := requestInterval x
  let T := rawAssembly I.multiplier I.lower I.upper I.limit
    (packedOn I.field (2 ^ I.precision) I.target)
    (packedOn I.field (2 ^ I.precision) I.inverse)
  DLP.Frontend.expandedId T (DLP.Frontend.wireId I.multiplier)

private def orderedRecords {E : Type} [Fintype E] {G : NetGraph E}
    (L : G.PortOrdering) (C : G.Vertex → TensorCode) (id : E → ℕ) :
    List ClosedRow × List ℕ :=
  (List.ofFn (fun i =>
    let v := L.vertices i
    (C v, List.ofFn fun j =>
      let p := L.ends.symm (⟨v,j⟩ : G.Port)
      (id p.1,p.2))), L.edgeList.map id)

private theorem expansionAtWidth (q : List Unit) (w l u m : ℕ) (hw : q.length = w)
    (F : FieldCode) (R : ℕ) (h ai : List ℕ) :
    let P := lzrMultiplier w
    let L := assemblePortOrdering P l u m (packedOn F R h) (packedOn F R ai)
    let C := weightedAssemblyCode P l u m F R h ai
    let id := lzrEdgeId w l u m F R h ai
    expanded (rawRows (q,lzrGraphCode q,l,u,m,h,ai)) (rawEdges q (lzrGraphCode q)) =
      orderedRecords L C id := by
  subst w
  exact expanded_lzr_eq q l u m F R h ai

private theorem graphRecords_eq (x : List Bool) :
    graphRecords x =
      orderedRecords (requestOrder x) (requestInterval x).code (edgeLabel x) := by
  let p := parseRequest x
  let q := List.replicate (2 * codeWidth p.1.1) ()
  have h := expansionAtWidth q (2 * codeWidth p.1.1) 0 p.2 (fieldCardCode p.1.1 - 1)
    List.length_replicate p.1.1 (codeRadix p.1.1) p.1.2.2 (inverseByPower p.1.1 p.1.2.1)
  exact h

private theorem zip_ofFn {A B : Type} {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn fun i => (a i,b i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem assignOrdered {E : Type} [Fintype E] {G : NetGraph E}
    (L : G.PortOrdering) (C : G.Vertex → TensorCode) (id : E → ℕ) {g : ℕ} (hg : 0 < g) :
    (assignRows (orderedRecords L C id).1 (List.replicate g ()),
      (orderedRecords L C id).2, List.replicate g ()) =
      relabel id (assignedGraph L (L.greedy hg) C) := by
  unfold orderedRecords assignRows relabel assignedGraph
  dsimp only
  rw [List.map_ofFn, assign_eq hg, zip_ofFn]
  simp only [List.length_map, List.length_ofFn, List.map_ofFn, Function.comp_def,
    PortOrdering.greedy, Equiv.symm_apply_apply, labelPort]

private theorem assigned_eq (x : List Bool) {g : ℕ} (hg : 0 < g) :
    (prepare (x,List.replicate g ())).2 =
      relabel (edgeLabel x) (assignedGraph (requestOrder x) ((requestOrder x).greedy hg)
        (requestInterval x).code) := by
  change (assignRows (graphRecords x).1 (List.replicate g ()),
    (graphRecords x).2, List.replicate g ()) = _
  rw [graphRecords_eq]
  exact assignOrdered (requestOrder x) (requestInterval x).code (edgeLabel x) hg

private theorem maxDegree_eq {E : Type} (G : NetGraph E) (a : Fin G.V ≃ G.Vertex)
    (rows : List ClosedRow) (f : Fin G.V → ClosedRow)
    (h : rows = List.ofFn f) (hd : ∀ i, (f i).2.length = G.arity (a i)) :
    maxDegree rows = G.Δ := by
  subst rows
  apply le_antisymm
  · apply maxDegreeFold_le _ _ _ (Nat.zero_le _)
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    rw [hd]
    exact G.arity_le_Δ _
  · have hl (rs : List ClosedRow) (n : ℕ) :
        n ≤ rs.foldl (fun n r => max n r.2.length) n ∧
        ∀ r ∈ rs, r.2.length ≤ rs.foldl (fun n r => max n r.2.length) n := by
      induction rs generalizing n with
      | nil => simp
      | cons r rs ih =>
        rw [List.foldl_cons]
        have h := ih (max n r.2.length)
        refine ⟨(le_max_left ..).trans h.1, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (le_max_right ..).trans h.1
        · exact h.2 _ hy
    apply Finset.sup_le
    intro v _
    rw [← a.apply_symm_apply v, ← hd]
    exact (hl _ 0).2 _ (List.mem_ofFn.mpr ⟨a.symm v,rfl⟩)

private theorem orderedDegree {E : Type} [Fintype E] {G : NetGraph E}
    (L : G.PortOrdering) (C : G.Vertex → TensorCode) (id : E → ℕ) :
    maxDegree (orderedRecords L C id).1 = G.Δ :=
  maxDegree_eq G L.vertices _ _ rfl (fun _ => List.length_ofFn)

private theorem orderedCapacity {E : Type} [Fintype E] {G : NetGraph E}
    (L : G.PortOrdering) (C : G.Vertex → TensorCode) (id : E → ℕ) (g : ℕ) :
    capacity (orderedRecords L C id,List.replicate g ()) = PortOrdering.P G g := by
  have hd := orderedDegree L C id
  have hN : (orderedRecords L C id).2.length = G.N := by simp [orderedRecords, PortOrdering.edgeList]
  unfold capacity PortOrdering.P
  dsimp only
  rw [hd, hN, List.length_replicate, ← L.incidence_eq_twice_edges]

private theorem header_eq (x : List Bool) (g : ℕ) :
    let I := requestInterval x
    (prepare (x,List.replicate g ())).1 =
      (I.parameter, I.field, 2 ^ I.precision, List.replicate (PortOrdering.P I.graph g) (),
        List.replicate (1 + I.graph.V * (I.precision * I.field.2.length)) ()) := by
  let I := requestInterval x
  let L := requestOrder x
  have hr := graphRecords_eq x
  have hc := orderedCapacity L I.code (edgeLabel x) g
  have hv : (orderedRecords L I.code (edgeLabel x)).1.length = I.graph.V := List.length_ofFn
  change ((requestAssembly x).1, (parseRequest x).1.1, codeRadix (parseRequest x).1.1,
    List.replicate (capacity (graphRecords x,List.replicate g ())) (),
    List.replicate (1 + (graphRecords x).1.length *
      (codePrecision (parseRequest x).1.1 * (parseRequest x).1.1.2.length)) ()) = _
  rw [hr, hc, hv]

theorem prepare_context (x : List Bool) (g : ℕ) (hg : 0 < g) :
    describeAssigned (prepare (x,List.replicate g ())).1 (prepare (x,List.replicate g ())).2 =
      (requestInterval x).describe (requestOrder x) g hg := by
  rw [assigned_eq x hg, header_eq]
  rw [describe_relabel]
  · exact describeAssigned_eq .. 
  · exact DLP.Frontend.expandedId_injective _ _ (DLP.Frontend.wireId_injective _)

private theorem relabel_mass {E : Type} [Fintype E] {G : NetGraph E}
    (L : G.PortOrdering) {g : ℕ} (χ : G.Vertex → Fin g) (C : G.Vertex → TensorCode) (id : E → ℕ) :
    ((relabel id (assignedGraph L χ C)).1.flatMap (fun v => v.2.2)).length = G.incidence := by
  unfold relabel assignedGraph
  simp only [List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
    List.length_ofFn, List.map_ofFn, Fin.sum_ofFn]
  rw [NetGraph.incidence_eq]
  exact Fintype.sum_equiv L.vertices _ _ (fun _ => rfl)

theorem prepare_mass (x : List Bool) :
    ((prepare (x,[()])).2.1.flatMap (fun v => v.2.2)).length = (requestInterval x).graph.incidence := by
  have hg : 0 < (1 : ℕ) := by decide
  change ((prepare (x,List.replicate 1 ())).2.1.flatMap (fun v => v.2.2)).length = _
  rw [assigned_eq x hg]
  exact relabel_mass (requestOrder x) ((requestOrder x).greedy hg) (requestInterval x).code (edgeLabel x)

private class SizeLeWord (α : Type) [Enc α] [HasSize α] : Prop where
  le_len : ∀ x : α, size x ≤ len x

private instance : SizeLeWord Unit where
  le_len _ := by simp [len_unit]

private instance : SizeLeWord Bool where
  le_len _ := by simp [len_bool]

private instance : SizeLeWord ℕ where
  le_len x := by simp only [size_nat, len_nat]; omega

private instance {A B : Type} [Enc A] [HasSize A] [Enc B] [HasSize B]
    [SizeLeWord A] [SizeLeWord B] : SizeLeWord (A × B) where
  le_len := by
    rintro ⟨a,b⟩
    rw [size_prod, len_pair]
    dsimp only
    have ha := SizeLeWord.le_len a
    have hb := SizeLeWord.le_len b
    omega

private instance {A B : Type} [Enc A] [HasSize A] [Enc B] [HasSize B]
    [SizeLeWord A] [SizeLeWord B] : SizeLeWord (A ⊕ B) where
  le_len := by
    intro x
    cases x with
    | inl a => rw [size_inl, len_inl]; have ha := SizeLeWord.le_len a; omega
    | inr b => rw [size_inr, len_inr]; have hb := SizeLeWord.le_len b; omega

private instance {A : Type} [Enc A] [HasSize A] [SizeLeWord A] : SizeLeWord (List A) where
  le_len xs := by
    induction xs with
    | nil => simp [len_nil]
    | cons a xs ih =>
      rw [len_cons]
      have ha := SizeLeWord.le_len a
      simp only [size_list, List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem context_measure (c : ProcContext (List Unit)) (g : ℕ) (x : List Bool) :
    weightBits c + 1 + size c + procedureSpace c g + x.length ≤
      8 * len c + 2 * g + 6 + x.length := by
  have hs := SizeLeWord.le_len c
  have hp := length_le_len c.2.2.2.1
  have hb := length_le_len c.2.2.2.2.1
  have hg := Groundwork.Prog.size_nat_le g
  rw [size_nat] at hg
  rcases c with ⟨p,F,R,P,B,table⟩
  simp only [maxPorts, weightBits, procedureSpace, len_pair] at *
  omega

private theorem polynomial_size :
    ∃ d : ℕ, ∀ x, ValidRequest x → ∀ g (hg : 0 < g),
      let c := (requestInterval x).describe (requestOrder x) g hg
      weightBits c + 1 + size c + procedureSpace c g + x.length ≤
        ((requestInterval x).b + g + 1)^d := by
  have hc : PolyT (fun x : List Bool × List Unit => describeAssigned (prepare x).1 (prepare x).2) :=
    describeAssigned_poly.comp prepare_poly
  obtain ⟨_,k,_,h⟩ := hc
  let t := fun n : ℕ => 8 * (k * (39*n^2 + 1)^k) + 2*n + 6 + 11*n^2
  have ht : PB t := by
    have h0 : PB (fun n => 39*n^2 + 1) := ((PB.const 39).mul (PB.id'.pow 2)).add (PB.const 1)
    exact (((((PB.const 8).mul ((PB.const k).mul (h0.pow k))).add
      ((PB.const 2).mul PB.id')).add (PB.const 6)).add ((PB.const 11).mul (PB.id'.pow 2)))
  obtain ⟨s, hs⟩ := ht
  refine ⟨s*3, fun x hx g hg => ?_⟩
  obtain ⟨i,m,hi,hm,hx⟩ := hx
  have hwidth : (requestInterval x).b = i.width := by
    rw [hx]
    simp only [requestInterval, parseRequest_request, lzrInterval, Interval.fromMultiplier]
    exact inputWidth i
  let n := i.width + g + 1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hn2 : 2*n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_right n hn
  have hl := request_length i hm
  rw [← hx] at hl
  have hl' : x.length ≤ 11*n^2 := hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [n]; omega) _))
  have hin : len (x,List.replicate g ()) ≤ 39*n^2 := by
    rw [len_pair, len_bools, len_units, List.length_replicate]
    have hgn : g ≤ n := by dsimp [n]; omega
    omega
  let c := (requestInterval x).describe (requestOrder x) g hg
  have hlen : len c ≤ k * (39*n^2 + 1)^k := by
    have h' := h (x,List.replicate g ())
    dsimp only at h'
    rw [prepare_context x g hg] at h'
    exact h'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) _))
  have hsum := context_measure c g x
  change weightBits c + 1 + size c + procedureSpace c g + x.length ≤
    ((requestInterval x).b+g+1)^(s*3)
  rw [hwidth]
  change weightBits c + 1 + size c + procedureSpace c g + x.length ≤ n^(s*3)
  have habs : s * (n+1)^s ≤ n^(s*3) := by
    have h1 : s ≤ n^s := by
      have h := Nat.lt_two_pow_self (n := s)
      exact h.le.trans (Nat.pow_le_pow_left hn _)
    have h2 : n+1 ≤ n^2 := by omega
    calc
      _ ≤ n^s * (n^2)^s := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  apply (hsum.trans (le_trans _ ((hs n).trans habs)))
  have hgn : g ≤ n := by dsimp [n]; omega
  dsimp only [t]
  omega

/-- Concrete M10 layout for binary prefix requests. -/
noncomputable def layout : IntervalLayout (List Unit) lzrEvaluator :=
  IntervalLayout.ofAssigned requestInterval ValidRequest interval_valid requestOrder prepare
    prepare_poly (fun x _ => prepare_mass x) (fun x _ => prepare_context x) polynomial_size

/-- The concrete binary field format used by the outer TM2 controller. -/
noncomputable def fieldFormat : FieldFormat layout where
  encode := encode
  parse := parse
  request := request
  parse_poly := parse_poly
  request_poly := request_poly
  input_length := ⟨8,2,encode_length⟩
  field_facts := fieldFacts
  request_valid i hb _ m hm := ⟨i,m,hb,hm,rfl⟩
  request_agrees i _ _ m _ := by
    dsimp only [layout, IntervalLayout.ofAssigned]
    rw [parseRequest_request]
    exact ⟨inputWidth i, rfl, rfl, inputLimit i, rfl, rfl, rfl, rfl⟩

end DLP.Frontend
