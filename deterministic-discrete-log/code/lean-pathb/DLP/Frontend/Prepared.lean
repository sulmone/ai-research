/- SPDX-License-Identifier: Apache-2.0 -/
import DLP.Frontend.Binary
import DLP.Frontend.Graph

namespace DLP.Frontend
open Groundwork Groundwork.PolyT DLP.Algorithm DLP.Net DLP.Net.NetGraph

set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def requestInterval (bits : List Bool) : DLP.Algorithm.Interval (List Unit) :=
  let packet := parseRequest bits
  let code := packet.1
  lzrInterval (codeWidth code.1) 0 packet.2 (fieldCardCode code.1 - 1) code.1
    (codePrecision code.1) code.2.2 (inverseByPower code.1 code.2.1)

def requestOrder (bits : List Bool) : (requestInterval bits).graph.PortOrdering :=
  let I := requestInterval bits
  assemblePortOrdering I.multiplier I.lower I.upper I.limit
    (packedOn I.field (2 ^ I.precision) I.target)
    (packedOn I.field (2 ^ I.precision) I.inverse)

def ValidRequest (bits : List Bool) : Prop :=
  ∃ (i : Input) (m : ℕ), 2 ≤ i.width ∧ m ≤ i.limit ∧ bits = request (encode i,m)

theorem inputWidth (i : Input) : codeWidth (parse (encode i)).1 = i.width := by
  have hf := fieldFacts i
  rw [codeWidth, ← clog_two_eq_size, fieldCardCode, hf.characteristic, hf.degree]
  rfl

theorem inputLimit (i : Input) : fieldCardCode (parse (encode i)).1 - 1 = i.limit := by
  have hf := fieldFacts i
  rw [fieldCardCode, hf.characteristic, hf.degree]
  rfl

private theorem radix_ge_prime (code : FieldCode) (hn : 0 < code.2.length) :
    code.1 ≤ 2 ^ codePrecision code := by
  have hq : code.1 ≤ fieldCardCode code := Nat.le_self_pow hn.ne' _
  have hw : fieldCardCode code ≤ 2 ^ codeWidth code := by
    rw [codeWidth, ← clog_two_eq_size]
    exact Nat.le_pow_clog (by decide) _
  have hs : codeWidth code ≤ codePrecision code := by
    unfold codePrecision packS
    omega
  exact (hq.trans hw).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) hs)

theorem interval_valid (x : List Bool) (hx : ValidRequest x) : (requestInterval x).Valid lzrEvaluator := by
  obtain ⟨i,m,hb,hm,rfl⟩ := hx
  have hf := fieldFacts i
  have hp : 1 < (parse (encode i)).1.1 := by rw [hf.characteristic]; exact i.prime.one_lt
  letI : Fact i.p.Prime := ⟨i.prime⟩
  have hn : 0 < (parse (encode i)).1.2.length := by rw [hf.degree]; exact i.irreducible.natDegree_pos
  unfold requestInterval
  rw [parseRequest_request]
  dsimp only
  apply Interval.fromMultiplier_valid lzrFamily _ 0 _ _ _ _ _ _
  · exact (inputWidth i).symm ▸ hb
  · rw [inputWidth]
    exact hm.trans i.limit_lt.le
  · rw [inputWidth, inputLimit]
    exact i.limit_lt.le
  · exact hp
  · exact hn
  · exact radix_ge_prime _ hn

def requestAssembly (bits : List Bool) : AssemblyData :=
  let (code, m) := parseRequest bits
  let q := List.replicate (2 * codeWidth code.1) ()
  (q, lzrGraphCode q, 0, m, fieldCardCode code.1 - 1, code.2.2, inverseByPower code.1 code.2.1)

@[fun_prop] theorem requestAssembly_poly : PolyT requestAssembly := by
  have h : PolyT (fun bits : List Bool => List.replicate (2 * codeWidth (parseRequest bits).1.1) ()) :=
    ((Unary.const 2).mul (codeWidth_unary.comp (by fun_prop)))
  have hlzr := lzrGraphCode_poly
  unfold requestAssembly
  fun_prop

def graphRecords (bits : List Bool) : List ClosedRow × List ℕ :=
  let x := requestAssembly bits
  expanded (rawRows x) (rawEdges x.1 x.2.1)

@[fun_prop] theorem graphRecords_poly : PolyT graphRecords := by
  unfold graphRecords
  fun_prop

def assignRows (rows : List ClosedRow) (bins : List Unit) : List (AssignedVertex ℕ) :=
  let a := assign bins (rows.map fun r => r.2.map fun _ => ())
  a.zip rows

@[fun_prop] theorem assignRows_poly :
    PolyT (fun x : List ClosedRow × List Unit => assignRows x.1 x.2) := by
  unfold assignRows
  fun_prop

def maxDegree (rows : List ClosedRow) : ℕ :=
  rows.foldl (fun n r => max n r.2.length) 0

theorem maxDegreeFold_le (rows : List ClosedRow) (a n : ℕ) (ha : a ≤ n)
    (h : ∀ r ∈ rows, r.2.length ≤ n) :
    rows.foldl (fun n r => max n r.2.length) a ≤ n := by
  induction rows generalizing a with
  | nil => exact ha
  | cons r rows ih =>
    exact ih _ (max_le ha (h r List.mem_cons_self))
      (fun r hr => h r (List.mem_cons_of_mem _ hr))

private theorem degree_le_flattened (rows : List ClosedRow) (r : ClosedRow) (h : r ∈ rows) :
    r.2.length ≤ (rows.flatMap Prod.snd).length := by
  induction rows with
  | nil => simp at h
  | cons a rows ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

@[fun_prop] private theorem maxDegree_poly : PolyT maxDegree := by
  unfold maxDegree
  refine PolyT.foldl (g := fun _ n (r : ClosedRow) => max n r.2.length)
    (PolyT.id' (α := List ClosedRow)) (PolyT.const 0) (by fun_prop)
    ⟨fun n => 3*n+2, ((PB.const 3).mul PB.id').add (PB.const 2), ?_⟩
  intro rows k
  rw [len_nat]
  have h := maxDegreeFold_le (rows.take k) 0 (len rows) (Nat.zero_le _) (by
    intro r hr
    have hrow := len_le_of_mem (List.mem_of_mem_take hr)
    have hl := length_le_len r.2
    rw [len_pair] at hrow
    omega)
  have hs := Groundwork.Prog.size_nat_le ((rows.take k).foldl (fun n r => max n r.2.length) 0)
  rw [size_nat] at hs
  dsimp only
  omega

def capacity (x : (List ClosedRow × List ℕ) × List Unit) : ℕ :=
  max 1 (2 * x.1.2.length / x.2.length + maxDegree x.1.1)

private theorem capacity_unary : Unary capacity := by
  let f := fun x : (List ClosedRow × List ℕ) × List Unit => x.1.1.flatMap Prod.snd
  have hf : PolyT f := by unfold f; fun_prop
  have hm := (Unary.of_length (w := fun x : (List ClosedRow × List ℕ) × List Unit => x.1.2)
    (by fun_prop))
  apply ((Unary.const 1).add (((Unary.const 2).mul hm).add (Unary.of_length hf))).of_le
  · unfold capacity
    fun_prop
  · intro x
    have h := Nat.div_le_self (2*x.1.2.length) x.2.length
    have hd := maxDegreeFold_le x.1.1 0 (f x).length (Nat.zero_le _)
      (fun r hr => degree_le_flattened _ r hr)
    unfold capacity maxDegree
    omega

def prepare (x : List Bool × List Unit) : ContextHeader (List Unit) × AssignedGraph ℕ :=
  let G := graphRecords x.1
  let F := (parseRequest x.1).1.1
  let B := 1 + G.1.length * (codePrecision F * F.2.length)
  let header : ContextHeader (List Unit) :=
    ((requestAssembly x.1).1, F, codeRadix F, List.replicate (capacity (G,x.2)) (), List.replicate B ())
  (header, assignRows G.1 x.2, G.2, x.2)

@[fun_prop] theorem prepare_poly : PolyT prepare := by
  have hF : PolyT (fun x : List Bool × List Unit => (parseRequest x.1).1.1) := by fun_prop
  have hG : PolyT (fun x : List Bool × List Unit => graphRecords x.1) := by fun_prop
  have hB : Unary (fun x : List Bool × List Unit =>
      1 + (graphRecords x.1).1.length * (codePrecision (parseRequest x.1).1.1 * (parseRequest x.1).1.1.2.length)) :=
    (Unary.const 1).add ((Unary.of_length (by fun_prop)).mul
      ((codePrecision_unary.comp hF).mul (Unary.of_length (by fun_prop))))
  have hb : PolyT (fun x : List Bool × List Unit => x.2) := by fun_prop
  have hP : Unary (fun x : List Bool × List Unit => capacity (graphRecords x.1,x.2)) :=
    capacity_unary.comp (hG.prodMk hb)
  have hpw : PolyT (fun x : List Bool × List Unit =>
      List.replicate (capacity (graphRecords x.1,x.2)) ()) := hP
  have hbw : PolyT (fun x : List Bool × List Unit =>
      List.replicate (1 + (graphRecords x.1).1.length *
        (codePrecision (parseRequest x.1).1.1 * (parseRequest x.1).1.1.2.length)) ()) := hB
  have hparam : PolyT (fun x : List Bool × List Unit => (requestAssembly x.1).1) := by fun_prop
  have hheader := hparam.prodMk (hF.prodMk ((codeRadix_poly.comp hF).prodMk (hpw.prodMk hbw)))
  have hrows := assignRows_poly.comp (hG.fst.prodMk hb)
  exact hheader.prodMk (hrows.prodMk (hG.snd.prodMk hb))

theorem request_length (i : Input) {m : ℕ} (hm : m ≤ i.limit) :
    (request (encode i,m)).length ≤ 11 * (i.width+1)^2 := by
  have hi := encode_length i
  have hs : (Nat.bits m).length ≤ i.width :=
    (Nat.size_eq_bits_len _).trans_le (Nat.size_le.2 (hm.trans_lt i.limit_lt))
  unfold request frame
  simp only [List.length_append, List.length_replicate, List.length_cons]
  have h : 2*i.width+1 ≤ 3*(i.width+1)^2 := by nlinarith
  omega

section Relabel

variable {E : Type} [DecidableEq E]

def labelPort (label : E → ℕ) (p : E × Bool) : ℕ × Bool := (label p.1,p.2)

def relabel (label : E → ℕ) (G : AssignedGraph E) : AssignedGraph ℕ :=
  (G.1.map (fun r => (r.1,r.2.1,r.2.2.map (labelPort label))), G.2.1.map label, G.2.2)

open private DLP.Algorithm.vertexRecord DLP.Algorithm.localEqualities DLP.Algorithm.outgoingSlots
  from DLP.Algorithm.Context

theorem describe_relabel {M : Type} (header : ContextHeader M)
    (label : E → ℕ) (h : Function.Injective label) (G : AssignedGraph E) :
    describeAssigned header (relabel label G) = describeAssigned header G := by
  have hp : Function.Injective (labelPort label) := by
    rintro ⟨e,b⟩ ⟨e',b'⟩ hi
    exact Prod.ext (h (congrArg Prod.fst hi)) (congrArg (fun p : ℕ × Bool => p.2) hi)
  have hb (p : E × Bool) : assignedBin (relabel label G) (labelPort label p) = assignedBin G p := by
    unfold assignedBin relabel
    simp only [List.find?_map, Function.comp_def]
    have hpred (r : AssignedVertex E) :
        (decide (labelPort label p ∈ List.map (labelPort label) r.2.2)) =
          decide (p ∈ r.2.2) := by simp [List.mem_map, hp.eq_iff]
    simp only [hpred]
    cases G.1.find? _ <;> rfl
  let H := relabel label G
  have he : H.2.1 = G.2.1.map label := rfl
  have hv : H.1 = G.1.map (fun r => (r.1,r.2.1,r.2.2.map (labelPort label))) := rfl
  have ht : H.2.2 = G.2.2 := rfl
  have hb' (e : E) (b : Bool) : assignedBin H (label e,b) = assignedBin G (e,b) := hb (e,b)
  have hports (a : ℕ) : assignedPorts H a =
      (assignedPorts G a).map (labelPort label) := by
    unfold assignedPorts
    rw [he, List.flatMap_map]
    have hh : G.2.1.flatMap (fun e => [(label e,false),(label e,true)]) =
        (G.2.1.flatMap fun e => [(e,false),(e,true)]).map (labelPort label) := by
      rw [List.map_flatMap]
      rfl
    rw [hh, List.filter_map]
    congr 1
    apply List.filter_congr
    rintro ⟨e,b⟩ _
    simp only [Function.comp_apply, labelPort, hb']
  have hrow (a : ℕ) : describeAssignedBin H a = describeAssignedBin G a := by
    unfold describeAssignedBin DLP.Algorithm.localEqualities DLP.Algorithm.outgoingSlots
    dsimp only
    rw [hports, hv, he, ht]
    have hi (e : E) (b : Bool) :
        ((assignedPorts G a).map (labelPort label)).idxOf (label e,b) =
          (assignedPorts G a).idxOf (e,b) :=
      idxOf_map_injective (labelPort label) hp (assignedPorts G a) (e,b)
    simp only [List.map_map, List.filter_map, Function.comp_def, DLP.Algorithm.vertexRecord, hb',
      hi, h.eq_iff, idxOf_map_injective _ hp]
    rfl
  change describeAssigned header H = _
  unfold describeAssigned
  rw [ht, List.map_congr_left (fun a _ => hrow a)]

end Relabel

end DLP.Frontend
