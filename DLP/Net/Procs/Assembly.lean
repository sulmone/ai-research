module

public import DLP.Net.Procs.Bins
public import DLP.Net.Procs.Correctness
public import DLP.Net.Graph

@[expose] public section

namespace DLP.Net
open Groundwork NetGraph Eight.SecNetworks

/-- Enumerate the accepted input words of a bounded-arity Boolean tensor.
The assembly uses this only at arities one, two, and three. -/
def truthTable {d : ℕ} (f : (Fin d → Bool) → Bool) : TensorCode :=
  .inr (.inl (((List.finRange (2 ^ d)).filter (fun i => f ((wordEquiv d).symm i))).map
    (fun i => List.ofFn ((wordEquiv d).symm i))))

private theorem eval_truthTable {M : Type} [Enc M] (E : MultiplierEvaluator M) (m : M)
    (F : FieldCode) (radix : ℕ) {d : ℕ} (f : (Fin d → Bool) → Bool) (z : Fin d → Bool) :
    (tensorWeight E m F radix (truthTable f) (List.ofFn z) : ℤ) = NetGraph.ind (f z = true) := by
  have hm : List.ofFn z ∈ ((List.finRange (2 ^ d)).filter
      (fun i => f ((wordEquiv d).symm i))).map (fun i => List.ofFn ((wordEquiv d).symm i)) ↔
      f z = true := by
    constructor
    · intro hz
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hz
      rw [← List.ofFn_injective he]
      exact (List.mem_filter.mp hi).2
    · intro hz
      exact List.mem_map.mpr ⟨wordEquiv d z, by simp [hz], by simp⟩
  simp [truthTable, tensorWeight, NetGraph.ind, hm]

def borrowCode (d L : ℕ) (lt : Bool) (v : (borrowGraph d L lt).Vertex) : TensorCode :=
  match v with
  | .inl i => truthTable (fun (z : Fin 3 → Bool) =>
      decide (z 2 = borrowStep (z 0) (publicWord d L i) (z 1)))
  | .inr false => truthTable (fun (z : Fin 1 → Bool) => decide (z 0 = false))
  | .inr true => truthTable (fun (z : Fin 1 → Bool) => decide ((if L < 2 ^ d then z 0 else true) = lt))

private theorem eval_borrowCode {M : Type} [Enc M] (E : MultiplierEvaluator M) (m : M)
    (F : FieldCode) (radix d L : ℕ) (lt : Bool) (v : (borrowGraph d L lt).Vertex)
    (z : Fin ((borrowGraph d L lt).arity v) → Bool) :
    (tensorWeight E m F radix (borrowCode d L lt v) (List.ofFn z) : ℤ) =
      (borrowGraph d L lt).tensor v z := by
  rcases v with i | (_ | _) <;>
    simp only [borrowCode, borrowGraph, eval_truthTable, decide_eq_true_eq]

/-- Coordinates computed for an on-bit at position k. -/
def poweredCoeffs (F : FieldCode) (base : List ℕ) (k : ℕ) : List ℕ :=
  fieldPow F base (List.replicate k false ++ [true])

theorem eval_poweredCoeffs {R : Type} [CommRing R] (r : R) (F : FieldCode)
    (hp : 0 < F.1) (hchar : (F.1 : R) = 0)
    (hroot : r ^ F.2.length + evalCoeffs r F.2 = 0) (hn : 0 < F.2.length)
    (base : List ℕ) (k : ℕ) :
    evalCoeffs r (poweredCoeffs F base k) = evalCoeffs r base ^ (2 ^ k) := by
  unfold poweredCoeffs
  rw [eval_fieldPow r F hp hchar hroot hn]
  have he := exponentValue_shift (List.replicate k ()) [true]
  simpa [exponentValue] using congrArg (fun n => evalCoeffs r base ^ n) he

/-- The packed on-entry for an exponent bit at position k. -/
def packedOn (F : FieldCode) (radix : ℕ) (base : List ℕ) (k : ℕ) : ℤ :=
  pack radix (poweredCoeffs F base k)

private theorem eval_powerBit {M : Type} [Enc M] (E : MultiplierEvaluator M) (m : M)
    (F : FieldCode) (radix : ℕ) (base : List ℕ) (k : ℕ) (z : Fin 1 → Bool) :
    (tensorWeight E m F radix (.inr (.inr (base, List.replicate k ()))) (List.ofFn z) : ℤ) =
      bitWeight (packedOn F radix base k) (z 0) := by
  have hz : List.ofFn z = [z 0] := by simp [List.ofFn_succ]
  rw [hz]
  cases z 0 <;> simp [tensorWeight, bitWeight, packedOn, poweredCoeffs]

/-- Code every raw DLP vertex from the two field bases, public comparisons, and multiplier
vertex indices. The two weight families use little-endian exponent bits. -/
def rawAssemblyCode {w : ℕ} (P : DLP.ParsimoniousMultiplier w) (L₁ L₂ M : ℕ)
    (F : FieldCode) (radix : ℕ) (h aInv : List ℕ) :
    (rawAssembly P L₁ L₂ M (packedOn F radix h) (packedOn F radix aInv)).Vertex → TensorCode
  | .inl (.inl (.inl v)) => .inl v.val
  | .inl (.inl (.inr _)) => truthTable (fun (z : Fin 1 → Bool) => decide (z 0 = false))
  | .inl (.inr (.inl v)) => borrowCode w L₁ false v
  | .inl (.inr (.inr (.inl v))) => borrowCode w L₂ true v
  | .inl (.inr (.inr (.inr v))) => borrowCode w M true v
  | .inr (.inl i) => .inr (.inr (h, List.replicate i.val ()))
  | .inr (.inr i) => .inr (.inr (aInv, List.replicate i.val ()))

theorem eval_rawAssemblyCode {M : Type} [Enc M] (E : MultiplierEvaluator M) (m : M)
    {w : ℕ} (P : DLP.ParsimoniousMultiplier w) (hm : E.Realizes m P) (L₁ L₂ limit : ℕ)
    (F : FieldCode) (radix : ℕ) (h aInv : List ℕ) :
    let G := rawAssembly P L₁ L₂ limit (packedOn F radix h) (packedOn F radix aInv)
    ∀ (v : G.Vertex) (z : Fin (G.arity v) → Bool),
      (tensorWeight E m F radix (rawAssemblyCode P L₁ L₂ limit F radix h aInv v)
        (List.ofFn z) : ℤ) = G.tensor v z := by
  dsimp only
  rintro (((v | i) | (v | (v | v))) | (i | i)) z
  · change Fin P.G.nV at v
    change Fin (P.G.deg v) → Bool at z
    change (tensorWeight E m F radix (.inl v.val) (List.ofFn z) : ℤ) =
      NetGraph.ind (P.T v z = true)
    exact (congrArg Int.ofNat (E.tensorWeight_eq m P hm F radix v z)).trans (by cases P.T v z <;> rfl)
  · change Fin 1 → Bool at z
    let p : (Fin 1 → Bool) → Bool := fun y => decide (y 0 = false)
    change (tensorWeight E m F radix (truthTable p) (List.ofFn z) : ℤ) =
      NetGraph.ind (z 0 = false)
    rw [eval_truthTable]
    simp [p, NetGraph.ind]
  · exact eval_borrowCode E m F radix w L₁ false v z
  · exact eval_borrowCode E m F radix w L₂ true v z
  · exact eval_borrowCode E m F radix w limit true v z
  · exact eval_powerBit E m F radix h i.val z
  · exact eval_powerBit E m F radix aInv i.val z

def splitCode {V Fork Cap : Type} (code : V → TensorCode) :
    V ⊕ (Fork ⊕ Cap) → TensorCode
  | .inl v => code v
  | .inr (.inl _) => truthTable (fun (z : Fin 3 → Bool) => decide (z 0 = z 1 ∧ z 0 = z 2))
  | .inr (.inr _) => truthTable (fun (_ : Fin 1 → Bool) => true)

private theorem eval_splitCode {A M : Type} [Fintype A] [DecidableEq A] [Enc M]
    (G : NetGraph A) (E : MultiplierEvaluator M) (m : M) (F : FieldCode) (radix : ℕ)
    (code : G.Vertex → TensorCode)
    (hc : ∀ (v : G.Vertex) (z : Fin (G.arity v) → Bool),
      (tensorWeight E m F radix (code v) (List.ofFn z) : ℤ) = G.tensor v z)
    (v : G.split.Vertex) (z : Fin (G.split.arity v) → Bool) :
    (tensorWeight E m F radix (splitCode code v) (List.ofFn z) : ℤ) = G.split.tensor v z := by
  rcases v with v | (v | v)
  · exact hc v z
  · simp only [splitCode, split, eval_truthTable, decide_eq_true_eq]
  · simp only [splitCode, split, eval_truthTable, NetGraph.ind, ite_true]

def subdivideCode {V A : Type} (code : V → TensorCode) : V ⊕ A → TensorCode
  | .inl v => code v
  | .inr _ => truthTable (fun (z : Fin 2 → Bool) => decide (z 0 = z 1))

private theorem eval_subdivideCode {A M : Type} [Fintype A] [Enc M]
    (G : NetGraph A) (c : G.Closed) (E : MultiplierEvaluator M) (m : M) (F : FieldCode)
    (radix : ℕ) (code : G.Vertex → TensorCode)
    (hc : ∀ (v : G.Vertex) (z : Fin (G.arity v) → Bool),
      (tensorWeight E m F radix (code v) (List.ofFn z) : ℤ) = G.tensor v z)
    (v : (G.subdivide c).Vertex) (z : Fin ((G.subdivide c).arity v) → Bool) :
    (tensorWeight E m F radix (subdivideCode code v) (List.ofFn z) : ℤ) =
      (G.subdivide c).tensor v z := by
  cases v with
  | inl v => exact hc v z
  | inr e => simp only [subdivideCode, subdivide, eval_truthTable, decide_eq_true_eq]

/-- The geometric wiring of M5, with M8's executable definitions of the packed entries. -/
noncomputable abbrev weightedAssembly {w : ℕ} (P : DLP.ParsimoniousMultiplier w) (L₁ L₂ limit : ℕ)
    (F : FieldCode) (radix : ℕ) (h aInv : List ℕ) :=
  assemble P L₁ L₂ limit (packedOn F radix h) (packedOn F radix aInv)

/-- Vertex codes after equality-tree expansion and edge subdivision. -/
def weightedAssemblyCode {w : ℕ} (P : DLP.ParsimoniousMultiplier w) (L₁ L₂ limit : ℕ)
    (F : FieldCode) (radix : ℕ) (h aInv : List ℕ) :
    (weightedAssembly P L₁ L₂ limit F radix h aInv).Vertex → TensorCode :=
  subdivideCode (splitCode (rawAssemblyCode P L₁ L₂ limit F radix h aInv))

theorem eval_weightedAssemblyCode {M : Type} [Enc M] (E : MultiplierEvaluator M) (m : M)
    {w : ℕ} (P : DLP.ParsimoniousMultiplier w) (hm : E.Realizes m P) (L₁ L₂ limit : ℕ)
    (F : FieldCode) (radix : ℕ) (h aInv : List ℕ) :
    let G := weightedAssembly P L₁ L₂ limit F radix h aInv
    ∀ (v : G.Vertex) (z : Fin (G.arity v) → Bool),
      (tensorWeight E m F radix (weightedAssemblyCode P L₁ L₂ limit F radix h aInv v)
        (List.ofFn z) : ℤ) = G.tensor v z :=
  eval_subdivideCode _ _ E m F radix _ (eval_splitCode _ E m F radix _
    (eval_rawAssemblyCode E m P hm L₁ L₂ limit F radix h aInv))

theorem tensorWeight_le_pow {M : Type} [Enc M] (E : MultiplierEvaluator M) (m : M)
    (F : FieldCode) (hp : 1 < F.1) (hn : 0 < F.2.length) (s : ℕ) (hr : F.1 ≤ 2 ^ s)
    (t : TensorCode) (z : List Bool) :
    tensorWeight E m F (2 ^ s) t z ≤ 2 ^ (s * F.2.length) := by
  have h1 : 1 ≤ 2 ^ (s * F.2.length) := Nat.one_le_pow _ _ (by decide)
  rcases t with v | (t | ⟨base, off⟩)
  · unfold tensorWeight
    dsimp only [Sum.elim_inl]
    split <;> omega
  · unfold tensorWeight
    dsimp only [Sum.elim_inr, Sum.elim_inl]
    split <;> omega
  · unfold tensorWeight
    dsimp only [Sum.elim_inr]
    split
    · let x := fieldPow F base (off.map (fun _ => false) ++ z)
      have hc : x.length ≤ F.2.length ∧ ∀ a ∈ x, a < F.1 :=
        fieldPow_canonical F hp hn _ _
      rw [pow_mul]
      exact (pack_lt_radix_pow _ x (fun a ha => (hc.2 a ha).trans_le hr)).le.trans
        (Nat.pow_le_pow_right (Nat.two_pow_pos _) hc.1)
    · exact h1

/-- The M5 graph after wiring has the M7 greedy section network and M8's one-step
procedures with an explicit integer weight budget. -/
theorem weightedAssembly_isGivenNetwork {M : Type} [Enc M] [HasSize M] [Carried M]
    (E : MultiplierEvaluator M) (m : M) {w g : ℕ} (hg : 0 < g)
    (P : DLP.ParsimoniousMultiplier w) (hm : E.Realizes m P) (L₁ L₂ limit : ℕ)
    (F : FieldCode) (hp : 1 < F.1) (hn : 0 < F.2.length) (s : ℕ) (hr : F.1 ≤ 2 ^ s)
    (h aInv : List ℕ)
    (L : (weightedAssembly P L₁ L₂ limit F (2 ^ s) h aInv).PortOrdering) :
    let G := weightedAssembly P L₁ L₂ limit F (2 ^ s) h aInv
    let code := weightedAssemblyCode P L₁ L₂ limit F (2 ^ s) h aInv
    let bound := 1 + G.V * (s * F.2.length)
    let capacity := NetGraph.PortOrdering.P G g
    let c := L.describe (L.greedy hg) code m F (2 ^ s) capacity bound
    Given.IsGivenNetwork (Given.ofProcs (procedures E)) Given.noTable c
      (L.greedyNet hg) capacity bound 1 (procedureSpace c g) := by
  dsimp only
  let G := weightedAssembly P L₁ L₂ limit F (2 ^ s) h aInv
  have hc := eval_weightedAssemblyCode E m P hm L₁ L₂ limit F (2 ^ s) h aInv
  have hb (v : G.Vertex) (z : Fin (G.arity v) → Bool) :
      |G.tensor v z| ≤ (2 : ℤ) ^ (s * F.2.length) := by
    rw [← hc v z, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast tensorWeight_le_pow E m F hp hn s hr _ _
  have he : NetGraph.PortOrdering.B G (fun _ => s * F.2.length) =
      1 + G.V * (s * F.2.length) := by
    simp [NetGraph.PortOrdering.B, NetGraph.V]
  unfold G at he
  have hG := L.greedyNet_isGivenNetwork hg E _ m F (2 ^ s) _ hc hb
  dsimp only at hG
  rw [he] at hG
  exact hG

/-- The exact contraction passed to M9 on the frozen multiplier interface.
The fit restriction is in the frozen product relation itself. -/
theorem weightedAssembly_greedyNet_value {w g : ℕ} (hg : 0 < g)
    (P : DLP.ParsimoniousMultiplier w) (L₁ L₂ limit : ℕ)
    (F : FieldCode) (radix : ℕ) (h aInv : List ℕ)
    (L : (weightedAssembly P L₁ L₂ limit F radix h aInv).PortOrdering) :
    (L.greedyNet hg).value =
      packedZFit w L₁ L₂ limit (packedOn F radix h) (packedOn F radix aInv) := by
  rw [L.greedyNet_value hg, weightedAssembly, assemble_val]

/-- At width 2b the checked product slice contains the entire product of b-bit inputs. -/
theorem weightedAssembly_full_value {b g : ℕ} (hg : 0 < g)
    (P : DLP.ParsimoniousMultiplier (2 * b)) (L₁ L₂ limit : ℕ)
    (hL : L₂ ≤ 2 ^ b) (hM : limit ≤ 2 ^ b)
    (F : FieldCode) (radix : ℕ) (h aInv : List ℕ)
    (L : (weightedAssembly P L₁ L₂ limit F radix h aInv).PortOrdering) :
    (L.greedyNet hg).value =
      packedZ b L₁ L₂ limit (packedOn F radix h) (packedOn F radix aInv) := by
  rw [L.greedyNet_value hg, weightedAssembly, assemble_full_val P L₁ L₂ limit hL hM]

end DLP.Net
