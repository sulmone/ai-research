module

public import DLP.Net.Multiplier
public import DLP.Net.Multiplier.Metadata

@[expose] public section

namespace DLP.Net

open Groundwork Eight.SecNetworks NetGraph

/-- M7's concrete ordering of M5's closed, subdivided graph. The inversion in
`ofClosed` searches the finite port set for its unique labelled end. -/
def assemblePortOrdering {w : ℕ} (P : DLP.ParsimoniousMultiplier w)
    (L₁ L₂ limit : ℕ) (J Z : ℕ → ℤ) : (assemble P L₁ L₂ limit J Z).PortOrdering :=
  let R := rawAssembly P L₁ L₂ limit J Z
  let o := rawAssemblyOccurrences P L₁ L₂ limit J Z
  let split := R.split o
  let closed := R.split_closed o
  let rawEdges := rawAssemblyEdges P
  let copyEdges := numberSigma rawEdges (fun e => 1 + 2 * (R.fanout e - 1))
  let forks := numberSigma rawEdges (fun e => R.fanout e - 1)
  let caps := numberSigma rawEdges (fun e => 1 + if R.fanout e = 0 then 1 else 0)
  let rawVertices := rawAssemblyVertices P L₁ L₂ limit J Z
  let splitVertices := numberSum rawVertices (numberSum forks caps)
  let assembledClosed : (split.subdivide closed).Closed :=
    ⟨fun p => split.subdivideSide closed p.1, split.subdivide_twoEnds closed⟩
  PortOrdering.ofClosed assembledClosed
    (numberSum splitVertices copyEdges) (numberProd copyEdges numberBool)

/-- Instantiate M8's context with the concrete graph numbering and M7 greedy bin assignment. -/
def lzrContext (b : ℕ) {g : ℕ} (hg : 0 < g) (L₁ L₂ limit : ℕ)
    (F : FieldCode) (radix s : ℕ) (h aInv : List ℕ) : ProcContext (List Unit) :=
  let P := lzrMultiplier (2 * b)
  let G := assemble P L₁ L₂ limit (packedOn F radix h) (packedOn F radix aInv)
  let L := assemblePortOrdering P L₁ L₂ limit (packedOn F radix h) (packedOn F radix aInv)
  L.describe (L.greedy hg) (weightedAssemblyCode P L₁ L₂ limit F radix h aInv)
    (List.replicate (2 * b) ()) F radix (PortOrdering.P G g) (1 + G.V * (s * F.2.length))

theorem lzrContext_given (b L₁ L₂ limit : ℕ) {g : ℕ} (hg : 0 < g)
    (F : FieldCode) (hp : 1 < F.1) (hn : 0 < F.2.length)
    (s : ℕ) (hr : F.1 ≤ 2 ^ s) (h aInv : List ℕ) :
    let P := lzrMultiplier (2 * b)
    let G := weightedAssembly P L₁ L₂ limit F (2 ^ s) h aInv
    let L := assemblePortOrdering P L₁ L₂ limit (packedOn F (2 ^ s) h) (packedOn F (2 ^ s) aInv)
    let c := lzrContext b hg L₁ L₂ limit F (2 ^ s) s h aInv
    Given.IsGivenNetwork (Given.ofProcs (procedures lzrEvaluator)) Given.noTable c
      (L.greedyNet hg) (PortOrdering.P G g) (1 + G.V * (s * F.2.length)) 1
      (procedureSpace c g) :=
  weightedAssembly_isGivenNetwork lzrEvaluator _ hg _ (lzrEvaluator_realizes (2 * b))
    L₁ L₂ limit F hp hn s hr h aInv _

theorem lzr_grouped_value (b L₁ L₂ limit : ℕ) {g : ℕ} (hg : 0 < g)
    (hL : L₂ ≤ 2 ^ b) (hM : limit ≤ 2 ^ b) (F : FieldCode) (radix : ℕ)
    (h aInv : List ℕ) :
    let L := assemblePortOrdering (lzrMultiplier (2 * b)) L₁ L₂ limit
      (packedOn F radix h) (packedOn F radix aInv)
    (L.greedyNet hg).value =
      packedZ b L₁ L₂ limit (packedOn F radix h) (packedOn F radix aInv) :=
  weightedAssembly_full_value hg _ L₁ L₂ limit hL hM F radix h aInv _

/-- A public linear upper bound on the incidence mass and the degree budget.
M9 can pad this mass further for its fixed small-input cutoff. -/
def lzrMass (b : ℕ) : ℕ := 44400 * (b + 1)

theorem lzrMass_unary : Unary (fun q : List Unit => lzrMass q.length) := by
  unfold lzrMass
  exact Unary.mul (Unary.const 44400) (Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1))

theorem lzrMass_linear {b : ℕ} (hb : 1 ≤ b) : lzrMass b ≤ 88800 * b := by
  unfold lzrMass
  omega

theorem lzr_assembly_budget (b L₁ L₂ limit : ℕ) (J Z : ℕ → ℤ) :
    let G := assemble (lzrMultiplier (2 * b)) L₁ L₂ limit J Z
    G.incidence ≤ lzrMass b ∧ G.Δ ^ 4 ≤ lzrMass b ^ 3 := by
  dsimp only
  let P := lzrMultiplier (2 * b)
  let G := assemble P L₁ L₂ limit J Z
  have hs := assemble_full_size P L₁ L₂ limit J Z
  have hi := (assemblePortOrdering P L₁ L₂ limit J Z).incidence_eq_twice_edges
  refine ⟨?_, ?_⟩
  · change G.incidence ≤ lzrMass b
    rw [hi, lzrMass]
    omega
  · have hΔ : (G.Δ : ℝ) ≤ 272 * ((b : ℝ) + 1) ^ ((3 : ℝ) / 4) := hs.2.2.2
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (G.Δ : ℝ)) hΔ 4
    rw [mul_pow, ← Real.rpow_natCast (_ ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by positivity : 0 ≤ (b : ℝ) + 1)] at hp
    norm_num [Real.rpow_natCast] at hp
    have hd : (G.Δ : ℝ) ^ 4 ≤ (44400 * ((b : ℝ) + 1)) ^ 3 := by
      rw [mul_pow]
      exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have hcast : (lzrMass b : ℝ) = 44400 * ((b : ℝ) + 1) := by simp [lzrMass]
    rw [← hcast] at hd
    exact_mod_cast hd

end DLP.Net
