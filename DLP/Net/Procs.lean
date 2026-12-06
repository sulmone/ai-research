module

public import DLP.Net.Procs.Arithmetic
public import GivenStatement
public import QueryMachines.Poly
public import ToTuring.Poly.IsPoly
import Mathlib.Tactic

@[expose] public section

namespace DLP.Net
open Groundwork Groundwork.Prog Eight.SecNetworks QueryMachines QueryMachines.QueryMachine

/-- A uniform multiplier evaluator. The context may hold the multiplier description and
its input width. The query gives a vertex number and its incident bits in port order. -/
structure MultiplierEvaluator (M : Type) [Enc M] where
  eval : M × WQ → Bool
  poly : PolyT eval

/-- Multiplier vertex ID, bounded-arity truth table, or power base and unary bit offset. -/
abbrev TensorCode := ℕ ⊕ (List (List Bool) ⊕ (List ℕ × List Unit))

/-- Tensor description with its local-order port positions in the bin. Power ports are
little endian. -/
abbrev VertexCode := TensorCode × List ℕ

/-- Ports (one token each), vertices (including internal edge equalities), and
the lists of outgoing port positions indexed by destination bin. -/
abbrev BinCode := List Unit × List VertexCode × List (List ℕ)

/-- Multiplier data, field code, Kronecker radix, unary P and B, and bin descriptions. -/
abbrev ProcContext (M : Type) := M × FieldCode × ℕ × List Unit × List Unit × List BinCode

variable {M : Type}

def maxPorts (c : ProcContext M) : ℕ := c.2.2.2.1.length
def weightBits (c : ProcContext M) : ℕ := c.2.2.2.2.1.length

def binAt (c : ProcContext M) (a : ℕ) : BinCode :=
  c.2.2.2.2.2.getD a ([], [], [])

def settingLength (c : ProcContext M) (a : ℕ) : ℕ :=
  (binAt c a).1.length

def outgoing (c : ProcContext M) (a b : ℕ) : List ℕ :=
  (binAt c a).2.2.getD b []

def projectPorts (z : List Bool) (ports : List ℕ) : List Bool :=
  ports.map fun i => z.getD i false

@[simp] theorem projectPorts_length (z : List Bool) (ports : List ℕ) :
    (projectPorts z ports).length = ports.length := by simp [projectPorts]

def binMem (q : ProcContext M × WQ) : Bool :=
  decide (q.2.2.length = settingLength q.1 q.2.1)

def crossingWeight (q : ProcContext M × PsiQ) : ℤ :=
  if projectPorts q.2.2.1 (outgoing q.1 q.2.1.1 q.2.1.2) =
    projectPorts q.2.2.2 (outgoing q.1 q.2.1.2 q.2.1.1) then 1 else 0

def crossingIndex (q : ProcContext M × FQ) : ℤ :=
  if projectPorts q.2.2.1 (outgoing q.1 q.2.1.1 q.2.1.2) = q.2.2.2 then 1 else 0

variable [Enc M]

def tensorWeight (E : MultiplierEvaluator M) (m : M) (F : FieldCode) (radix : ℕ)
    (t : TensorCode) (bits : List Bool) : ℕ :=
  t.elim
    (fun v => if E.eval (m, v, bits) then 1 else 0)
    (fun gate => gate.elim
      (fun accepts => if bits ∈ accepts then 1 else 0)
      (fun w => if bits.any id then
        pack radix (fieldPow F w.1 (w.2.map (fun _ => false) ++ bits)) else 1))

def vertexWeight (E : MultiplierEvaluator M) (c : ProcContext M)
    (z : List Bool) (v : VertexCode) : ℕ :=
  tensorWeight E c.1 c.2.1 c.2.2.1 v.1 (projectPorts z v.2)

/-- Multiply exactly in the integers, after computing the local packed field weights. -/
def binWeight (E : MultiplierEvaluator M) (q : ProcContext M × WQ) : ℤ :=
  Int.ofNat ((binAt q.1 q.2.1).2.1.foldl
    (fun acc v => acc * vertexWeight E q.1 q.2.2 v) 1)

theorem binWeight_eq_prod (E : MultiplierEvaluator M) (q : ProcContext M × WQ) :
    binWeight E q = (((binAt q.1 q.2.1).2.1.map
      (vertexWeight E q.1 q.2.2)).prod : ℕ) := by
  unfold binWeight
  congr 1
  suffices ∀ (vs : List VertexCode) (acc : ℕ),
      vs.foldl (fun n v => n * vertexWeight E q.1 q.2.2 v) acc =
        acc * (vs.map (vertexWeight E q.1 q.2.2)).prod by simp [this]
  intro vs
  induction vs with
  | nil => simp
  | cons v vs ih => intro acc; simp [ih, Nat.mul_assoc]

@[fun_prop] theorem binAt_poly : PolyT (fun p : ProcContext M × ℕ => binAt p.1 p.2) := by
  unfold binAt
  fun_prop

@[fun_prop] theorem settingLength_poly :
    PolyT (fun p : ProcContext M × ℕ => settingLength p.1 p.2) := by
  unfold settingLength
  fun_prop

@[fun_prop] theorem outgoing_poly :
    PolyT (fun p : ProcContext M × ℕ × ℕ => outgoing p.1 p.2.1 p.2.2) := by
  unfold outgoing
  fun_prop

@[fun_prop] theorem projectPorts_poly :
    PolyT (fun p : List Bool × List ℕ => projectPorts p.1 p.2) := by
  unfold projectPorts
  fun_prop

theorem binMem_poly : PolyT (binMem (M := M)) := by
  unfold binMem
  fun_prop

theorem crossingWeight_poly : PolyT (crossingWeight (M := M)) := by
  unfold crossingWeight
  fun_prop

theorem crossingIndex_poly : PolyT (crossingIndex (M := M)) := by
  unfold crossingIndex
  fun_prop

theorem vertexWeight_poly (E : MultiplierEvaluator M) :
    PolyT (fun p : (ProcContext M × List Bool) × VertexCode => vertexWeight E p.1.1 p.1.2 p.2) := by
  have he := E.poly
  unfold vertexWeight tensorWeight
  fun_prop

theorem binWeight_poly (E : MultiplierEvaluator M) : PolyT (binWeight E) := by
  let factors : (ProcContext M × WQ) → List VertexCode := fun q => (binAt q.1 q.2.1).2.1
  let weight : (ProcContext M × WQ) → VertexCode → ℕ := fun q v => vertexWeight E q.1 q.2.2 v
  have hf : PolyT factors := by dsimp [factors]; fun_prop
  have hw : PolyT fun p : (ProcContext M × WQ) × VertexCode => weight p.1 p.2 := by
    exact PolyT.comp (g := fun p : (ProcContext M × WQ) × VertexCode => ((p.1.1, p.1.2.2), p.2))
      (vertexWeight_poly E) (by fun_prop)
  have hm : PolyT fun q => (factors q).foldl (fun acc v => acc * weight q v) 1 := by
    apply PolyT.foldl_add hf (by fun_prop)
    · fun_prop
    · obtain ⟨s, hs, hb⟩ := PolyT.len_bound_mem hw hf
      exact ⟨s, hs, fun q acc v hv =>
        (PolyT.len_mul_le acc (weight q v)).trans (Nat.add_le_add_left (hb q v hv) _)⟩
  exact PolyT.natCast hm

/-- The explicit time bound obtained from a PolyT certificate on the sized encoding.
The same bound controls the output word length. -/
theorem polyT_size_bound {A B : Type} [Enc A] [Enc B] [HasSize A] [Carried A]
    {f : A → B} (h : PolyT f) :
    ∃ (fragment : TM.Fr) (k : ℕ),
      (∀ x (main aux₁ aux₂ scratch : List TM.Sym),
        fragment.Within (TM.st (wd x ++ main) aux₁ aux₂ scratch)
          (k * (7 * size x + 1) ^ k) (TM.st (wd (f x) ++ main) aux₁ aux₂ scratch)) ∧
      ∀ x, len (f x) ≤ k * (7 * size x + 1) ^ k := by
  obtain ⟨fragment, k, hrun, hlen⟩ := h
  have hb (x : A) : k * (len x + 1) ^ k ≤ k * (7 * size x + 1) ^ k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := Carried.le x; omega) k)
  refine ⟨fragment, k, ?_, fun x => (hlen x).trans (hb x)⟩
  intro x main aux₁ aux₂ scratch
  obtain ⟨n, hn, hr⟩ := hrun x main aux₁ aux₂ scratch
  exact ⟨n, hn.trans (hb x), hr⟩

variable [HasSize M] [Carried M]

def procedures (E : MultiplierEvaluator M) : Procs (ProcContext M) where
  P := maxPorts
  B := weightBits
  len := settingLength
  cap c a b := (outgoing c a b).length
  mem := Stepped.ofFun binMem
  W := Stepped.ofFun (binWeight E)
  Ψ := Stepped.ofFun crossingWeight
  f := Stepped.ofFun crossingIndex

private theorem lifted_poly {A B : Type} [Enc A] [Enc B] [HasSize A] [HasSize B]
    [Carried A] [Carried B] {f : A → B} (hf : PolyT f) :
    (QueryMachine.lift (Stepped.ofFun f) : QueryMachine Unit Unit A B).PolyTimeSteps :=
  ⟨@IsPolyQ.lift _ _ _ _ _ _ _ _ _ (IsPolyT.ofFun hf)⟩

theorem procedures_poly (E : MultiplierEvaluator M) :
    Given.PolyTimeProcs (Given.ofProcs (procedures E)) := by
  refine ⟨?_, ?_, ?_, ?_, lifted_poly binMem_poly, lifted_poly (binWeight_poly E),
    lifted_poly crossingWeight_poly, lifted_poly crossingIndex_poly⟩
  · exact Unary.of_length (by fun_prop)
  · exact Unary.of_length (by fun_prop)
  · exact Unary.of_length (by unfold binAt; fun_prop)
  · exact Unary.of_length (by fun_prop)

omit [HasSize M] [Carried M] in
/-- The network denoted by the port and vertex descriptions. Settings are all port words
of the right length. Inconsistent internal wires have weight zero via local gates. -/
def describedNet (E : MultiplierEvaluator M) (c : ProcContext M) (g : ℕ) : Net g where
  len a := settingLength c a
  S a := words (settingLength c a)
  W a z := binWeight E (c, a, z)
  Ψ a b z z' := crossingWeight (c, (a, b), (z, z'))
  c a b := (outgoing c a b).length
  f a b z θ := crossingIndex (c, (a, b), (z, θ))

/-- The largest stepped state needed by the four procedures on a lawful network. -/
def procedureSpace (c : ProcContext M) (g : ℕ) : ℕ :=
  size c + 2 * Nat.size g + 4 * maxPorts c + weightBits c + 5

private theorem size_of_abs_lt {v : ℤ} {B : ℕ} (h : |v| < 2 ^ B) : size v ≤ B + 1 := by
  have hn : v.natAbs < 2 ^ B := by
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hs := Nat.size_le.2 hn
  simp only [size_int]
  omega

private theorem run_ofFun {A B : Type} [HasSize A] [HasSize B]
    (f : A → B) (a : A) (S : ℕ) (ha : size a + 1 ≤ S) (hb : size (f a) + 1 ≤ S) :
    (Stepped.ofFun f).Runs a 1 S (f a) :=
  (Stepped.ofFun_runs f a).mono (by omega) (by omega)

/-- M7 supplies Net.Is for the described network. The procedures use one own step,
with a polynomial-time transition, and ask no queries. -/
theorem isGivenNetwork (E : MultiplierEvaluator M) (c : ProcContext M) (g : ℕ)
    (h : (describedNet E c g).Is (maxPorts c) (weightBits c)) :
    Given.IsGivenNetwork (Given.ofProcs (procedures E)) Given.noTable c
      (describedNet E c g) (maxPorts c) (weightBits c) 1 (procedureSpace c g) := by
  have ha (a : Fin g) : size a.val ≤ Nat.size g + 1 := by
    rw [size_nat]
    exact Nat.add_le_add_right (Nat.size_le_size a.isLt.le) _
  have hz (a : Fin g) (z : List Bool) (hz : z ∈ (describedNet E c g).S a) :
      z.length ≤ maxPorts c := by
    rw [h.len_S a z hz]
    exact h.len_le a
  refine ⟨⟨h, by decide, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩⟩,
    procedures_poly E⟩
  · intro a z hl
    have e : binMem (c, a.val, z) = decide (z ∈ (describedNet E c g).S a) := by
      simp [binMem, describedNet]
    rw [← e]
    apply run_ofFun
    · have := ha a
      have := h.len_le a
      simp only [procedureSpace, size_prod, size_bools]
      omega
    · simp only [procedureSpace, size_bool]
      omega
  · intro a z hzm
    apply run_ofFun
    · have := ha a
      have := hz a z hzm
      simp only [procedureSpace, size_prod, size_bools]
      omega
    · have := size_of_abs_lt (h.ii_W a z hzm)
      change size (binWeight E (c, a.val, z)) ≤ weightBits c + 1 at this
      unfold procedureSpace
      omega
  · intro a b hab z hzm z' hz'm
    apply run_ofFun
    · have := ha a
      have := hz a z hzm
      have := ha b
      have := hz b z' hz'm
      simp only [procedureSpace, size_prod, size_bools]
      omega
    · have := size_of_abs_lt (h.ii_Ψ a b hab z hzm z' hz'm)
      change size (crossingWeight (c, (a.val, b.val), (z, z'))) ≤ weightBits c + 1 at this
      unfold procedureSpace
      omega
  · intro a b hab z hzm θ hθ
    apply run_ofFun
    · have := ha a
      have := ha b
      have hz' := hz a z hzm
      have hθ' := mem_words.1 hθ
      have hi := Finset.single_le_sum (fun x _ => Nat.zero_le ((describedNet E c g).c a x))
        (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ _⟩)
      have hc := hi.trans (h.i a)
      simp only [procedureSpace, size_prod, size_bools]
      omega
    · have := size_of_abs_lt (h.ii_f a b hab z hzm θ hθ)
      change size (crossingIndex (c, (a.val, b.val), (z, θ))) ≤ weightBits c + 1 at this
      unfold procedureSpace
      omega

end DLP.Net
