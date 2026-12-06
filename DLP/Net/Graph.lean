module

public import DLP.Net.Assembly

@[expose] public section

namespace DLP.Net
open NetGraph

variable {w : ℕ}

private theorem multPort_mem (m : ParsimoniousMultiplier w) (v : Fin m.G.nV)
    (e : Fin m.G.nE) : e ∈ m.G.ports v ↔
      (m.G.endpoints e).1 = v ∨ (m.G.endpoints e).2 = v := by
  simp [BipartiteMultigraph.ports]

private theorem multPort_incidence (m : ParsimoniousMultiplier w) :
    (multiplierFactors m).incidence = 2 * m.G.nE := by
  let G := multiplierFactors m
  let f : G.Port → Fin m.G.nE × Bool :=
    fun p => (G.label p, decide ((m.G.endpoints (G.label p)).1 ≠ p.1))
  have ends (e : Fin m.G.nE) : (m.G.endpoints e).1 ≠ (m.G.endpoints e).2 :=
    fun h => m.G.bipartite e (congrArg m.G.side h)
  have v_eq (p : G.Port) :
      p.1 = if (f p).2 then (m.G.endpoints (f p).1).2 else (m.G.endpoints (f p).1).1 := by
    have hp := (multPort_mem m p.1 (G.label p)).mp (List.get_mem _ _)
    rcases hp with h | h
    · have hx : (m.G.endpoints (G.label p)).1 = p.1 := h
      simp [f, hx]
    · have hx : (m.G.endpoints (G.label p)).1 ≠ p.1 := fun he => ends _ (he.trans h.symm)
      simpa [f, hx] using h.symm
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨v, i⟩ ⟨u, j⟩ h
      have hv : v = u := (v_eq ⟨v, i⟩).trans (h ▸ (v_eq ⟨u, j⟩).symm)
      subst u
      apply congrArg (Sigma.mk v)
      apply (List.nodup_iff_injective_get.mp ((List.nodup_finRange _).filter _))
      exact congrArg Prod.fst h
    · rintro ⟨e, c⟩
      let v := if c then (m.G.endpoints e).2 else (m.G.endpoints e).1
      have hm : e ∈ m.G.ports v := (multPort_mem m v e).mpr (by cases c <;> simp [v])
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      have he : G.label ⟨v, i⟩ = e := hi
      refine ⟨⟨v, i⟩, Prod.ext he ?_⟩
      change decide ((m.G.endpoints (G.label ⟨v, i⟩)).1 ≠ v) = c
      rw [he]
      cases c <;> simp [v, ends]
  unfold incidence
  rw [Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_prod]
  simp [Nat.mul_comm]

private theorem rawAssembly_size (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ)
    (J Z : ℕ → ℤ) :
    (rawAssembly m L₁ L₂ M J Z).N = m.G.nE + 3 * (w + 1) ∧
    (rawAssembly m L₁ L₂ M J Z).V = m.G.nV + 6 * w + 6 ∧
    (rawAssembly m L₁ L₂ M J Z).incidence = 2 * m.G.nE + 12 * w + 6 ∧
    (rawAssembly m L₁ L₂ M J Z).Δ ≤ max m.G.maxDeg 3 := by
  have b₁ := borrowGraph_size w L₁ false
  have b₂ := borrowGraph_size w L₂ true
  have b₃ := borrowGraph_size w M true
  refine ⟨?_, ?_, ?_, Δ_le _ ?_⟩
  · simp [N, Fintype.card_sum, Fintype.card_prod]
  · simp only [rawAssembly, V_join]
    change (Fintype.card (Fin m.G.nV) + Fintype.card (Fin w)) +
      ((borrowGraph w L₁ false).V + ((borrowGraph w L₂ true).V + (borrowGraph w M true).V)) +
      (Fintype.card (Fin w) + Fintype.card (Fin w)) = _
    simp only [Fintype.card_fin]
    rw [b₁.2.1, b₂.2.1, b₃.2.1]
    omega
  · simp only [rawAssembly, incidence_join]
    have hu {E : Type} (loc : Fin w → E) (f : Fin w → Bool → ℤ) :
        (unaryFactors loc f).incidence = w := by
      simp [incidence_eq]
    rw [hu, hu, hu]
    change ((multiplierFactors m).incidence + w) + ((borrowGraph w L₁ false).incidence +
      ((borrowGraph w L₂ true).incidence + (borrowGraph w M true).incidence)) + (w + w) = _
    rw [multPort_incidence, b₁.2.2.1, b₂.2.2.1, b₃.2.2.1]
    omega
  · have hm (v : Fin m.G.nV) : m.G.deg v ≤ max m.G.maxDeg 3 :=
      ((multiplierFactors m).arity_le_Δ v).trans (le_max_left ..)
    have hb {L : ℕ} {lt : Bool} (v : (borrowGraph w L lt).Vertex) :
        (borrowGraph w L lt).arity v ≤ max m.G.maxDeg 3 :=
      ((borrowGraph w L lt).arity_le_Δ v).trans
        ((borrowGraph_size w L lt).2.2.2.trans (le_max_right ..))
    have hun : 1 ≤ max m.G.maxDeg 3 := (show 1 ≤ 3 by decide).trans (le_max_right ..)
    rintro (((v | v) | (v | (v | v))) | (v | v))
    · exact hm v
    · exact hun
    · exact hb (L := L₁) (lt := false) v
    · exact hb (L := L₂) (lt := true) v
    · exact hb (L := M) (lt := true) v
    · exact hun
    · exact hun

/-- Closed bipartite network using the multiplier at its supplied width. -/
def assemble (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) :
    NetGraph ((rawAssembly m L₁ L₂ M J Z).CopyEdge × Bool) :=
  let G := rawAssembly m L₁ L₂ M J Z
  let o := rawAssemblyOccurrences m L₁ L₂ M J Z
  (G.split o).subdivide (G.split_closed o)

theorem assemble_bipartite (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) :
    (assemble m L₁ L₂ M J Z).Bipartite :=
  subdivide_bipartite _ _

theorem assemble_val (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) :
    (assemble m L₁ L₂ M J Z).val = packedZFit w L₁ L₂ M J Z := by
  rw [assemble, subdivide_val, split_val _ (rawAssemblyOccurrences m L₁ L₂ M J Z), rawAssembly_val]

theorem assemble_size (m : ParsimoniousMultiplier w) (L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) :
    let G := assemble m L₁ L₂ M J Z
    8 * w ≤ G.N ∧ G.N ≤ 10 * m.G.nE + 54 * w + 30 ∧
      G.V ≤ m.G.nV + 9 * m.G.nE + 51 * w + 33 ∧ G.Δ ≤ max m.G.maxDeg 3 := by
  let G := rawAssembly m L₁ L₂ M J Z
  let o := rawAssemblyOccurrences m L₁ L₂ M J Z
  obtain ⟨hN, hV, hI, hD⟩ := rawAssembly_size m L₁ L₂ M J Z
  obtain ⟨hSlo, hShi, hSV, hSD⟩ := G.split_size o
  obtain ⟨hCN, hCV, hCD⟩ := (G.split o).subdivide_size (G.split_closed o)
  have hExt : 4 * w ≤ m.G.nE := by
    simpa using Fintype.card_le_of_injective m.ext m.parsimonious.1
  change 8 * w ≤ ((G.split o).subdivide (G.split_closed o)).N ∧ _
  have ht : G.N = m.G.nE + 3 * (w + 1) := hN
  have hv : G.V = m.G.nV + 6 * w + 6 := hV
  have hi : G.incidence = 2 * m.G.nE + 12 * w + 6 := hI
  refine ⟨by omega, ?_, ?_, ?_⟩
  · change ((G.split o).subdivide (G.split_closed o)).N ≤ _
    omega
  · change ((G.split o).subdivide (G.split_closed o)).V ≤ _
    omega
  · change ((G.split o).subdivide (G.split_closed o)).Δ ≤ _
    exact hCD.trans (max_le (hSD.trans (max_le (hD) (le_max_right ..)))
      ((show 2 ≤ 3 by decide).trans (le_max_right ..)))

/-- The product of the selected integer entries for the first d bits of n. -/
def numericWeight (d n : ℕ) (table : ℕ → ℤ) : ℤ :=
  ∏ t : Fin d, bitWeight (table t.val) (n.testBit t.val)

theorem wordWeight_numeric (table : ℕ → ℤ) (x : Fin w → Bool) :
    wordWeight table x = numericWeight w (bitsOf x) table := by
  simp [wordWeight, numericWeight, testBit_bitsOf]

private theorem numericWeight_shrink {b n : ℕ} (hn : n < 2 ^ b) (J : ℕ → ℤ) :
    numericWeight (2 * b) n J = numericWeight b n J := by
  rw [two_mul]
  unfold numericWeight
  apply Fin.prod_trunc
  intro j
  have h : n < 2 ^ (j.val + b) := hn.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  simp [bitWeight, Nat.testBit_lt_two_pow h]

/-- The exact integer Z(I) for a half-open interval. Its j word has b bits and
its product word has 2b bits. -/
def packedZ (b L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) : ℤ :=
  ∑ p : Fin L₂ × Fin M, if L₁ ≤ p.1.val then
    numericWeight b p.2.val J * numericWeight (2 * b) (p.1.val * p.2.val) Z
  else 0

private theorem packedZFit_full (b L₁ L₂ M : ℕ) (hL : L₂ ≤ 2 ^ b) (hM : M ≤ 2 ^ b)
    (J Z : ℕ → ℤ) : packedZFit (2 * b) L₁ L₂ M J Z = packedZ b L₁ L₂ M J Z := by
  have hwide : 2 ^ b ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
  have hprod {i j : ℕ} (hi : i < L₂) (hj : j < M) : i * j < 2 ^ (2 * b) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (hi.trans_le hL) (hj.trans_le hM)
  let embed : Fin L₂ × Fin M → Fin (2 ^ (2 * b)) × Fin (2 ^ (2 * b)) :=
    fun p => (Fin.castLE (hL.trans hwide) p.1, Fin.castLE (hM.trans hwide) p.2)
  unfold packedZFit packedZ
  symm
  apply sum_supported (fun p : Fin L₂ × Fin M => L₁ ≤ p.1.val)
    (fun p => Accepted L₁ L₂ M p.1.val p.2.val ∧ p.1.val * p.2.val < 2 ^ (2 * b)) _ _ embed
  · intro p h
    exact ite_eq_right h
  · intro p h
    exact ite_eq_right h
  · intro p hp
    exact ⟨⟨hp, p.1.isLt, p.2.isLt⟩, hprod p.1.isLt p.2.isLt⟩
  · intro p q _ _ h
    exact Prod.ext (Fin.ext (congrArg (fun a => a.1.val) h))
      (Fin.ext (congrArg (fun a => a.2.val) h))
  · intro p h
    exact ⟨(⟨p.1.val, h.1.2.1⟩, ⟨p.2.val, h.1.2.2⟩), h.1.1, rfl⟩
  · intro p hp
    have hh : Accepted L₁ L₂ M (embed p).1.val (embed p).2.val ∧
        (embed p).1.val * (embed p).2.val < 2 ^ (2 * b) :=
      ⟨⟨hp, p.1.isLt, p.2.isLt⟩, hprod p.1.isLt p.2.isLt⟩
    rw [ite_eq_left hp, ite_eq_left hh, wordWeight_numeric, wordWeight_numeric, bitsOf_word]
    simp only [publicWord, bitsOf_word, Nat.mod_eq_of_lt hh.2]
    change numericWeight b p.2.val J * numericWeight (2 * b) (p.1.val * p.2.val) Z =
      numericWeight (2 * b) p.2.val J * numericWeight (2 * b) (p.1.val * p.2.val) Z
    rw [numericWeight_shrink (p.2.isLt.trans_le hM) J]

/-- Use the unchanged S2 interface at width 2b so that its checked slice
contains all product bits. The upper bounds on i and j then enforce b-bit
inputs, and the unused fourth external slice is pinned by the assembly. -/
theorem assemble_full_val {b : ℕ} (m : ParsimoniousMultiplier (2 * b)) (L₁ L₂ M : ℕ)
    (hL : L₂ ≤ 2 ^ b) (hM : M ≤ 2 ^ b) (J Z : ℕ → ℤ) :
    (assemble m L₁ L₂ M J Z).val = packedZ b L₁ L₂ M J Z := by
  rw [assemble_val, packedZFit_full b L₁ L₂ M hL hM]

/-- The paper's two packed tables, with the inverse of a passed through field
exponentiation before taking the canonical lift. -/
theorem assemble_packed_val {b : ℕ} {K : Type} [Group K]
    (m : ParsimoniousMultiplier (2 * b)) (L₁ L₂ M : ℕ) (hL : L₂ ≤ 2 ^ b) (hM : M ≤ 2 ^ b)
    (R : ℤ) (lift : K → Polynomial ℤ) (h a : K) :
    (assemble m L₁ L₂ M (packedTable R lift h) (packedTable R lift a⁻¹)).val =
      packedZ b L₁ L₂ M (packedTable R lift h) (packedTable R lift a⁻¹) :=
  assemble_full_val m L₁ L₂ M hL hM _ _

/-- The unreduced product of the canonical lifts selected by an exponent. -/
noncomputable def polynomialWeight {K : Type} [Monoid K] (d n : ℕ) (lift : K → Polynomial ℤ)
    (g : K) : Polynomial ℤ :=
  ∏ t : Fin d, if n.testBit t.val then lift (g ^ (2 ^ t.val)) else 1

/-- The polynomial P_I before Kronecker evaluation and before any field reduction. -/
noncomputable def packedPolynomial {K : Type} [Group K] (b L₁ L₂ M : ℕ)
    (lift : K → Polynomial ℤ) (h a : K) : Polynomial ℤ :=
  ∑ p : Fin L₂ × Fin M, if L₁ ≤ p.1.val then
    polynomialWeight b p.2.val lift h *
      polynomialWeight (2 * b) (p.1.val * p.2.val) lift a⁻¹
  else 0

private theorem polynomialWeight_eval {K : Type} [Monoid K] (d n : ℕ) (R : ℤ)
    (lift : K → Polynomial ℤ) (g : K) :
    (polynomialWeight d n lift g).eval R = numericWeight d n (packedTable R lift g) := by
  rw [polynomialWeight, Polynomial.eval_prod, numericWeight]
  apply Finset.prod_congr rfl
  intro t _
  cases n.testBit t.val <;> simp [packedTable, bitWeight]

theorem assemble_polynomial_val {b : ℕ} {K : Type} [Group K]
    (m : ParsimoniousMultiplier (2 * b)) (L₁ L₂ M : ℕ) (hL : L₂ ≤ 2 ^ b) (hM : M ≤ 2 ^ b)
    (R : ℤ) (lift : K → Polynomial ℤ) (h a : K) :
    (assemble m L₁ L₂ M (packedTable R lift h) (packedTable R lift a⁻¹)).val =
      (packedPolynomial b L₁ L₂ M lift h a).eval R := by
  rw [assemble_packed_val m L₁ L₂ M hL hM, packedZ, packedPolynomial]
  change _ = Polynomial.evalRingHom R (∑ p : Fin L₂ × Fin M, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : L₁ ≤ p.1.val
  · simp [hp, Polynomial.eval_mul, polynomialWeight_eval]
  · simp [hp]

theorem assemble_full_size {b : ℕ} (m : ParsimoniousMultiplier (2 * b))
    (L₁ L₂ M : ℕ) (J Z : ℕ → ℤ) :
    let G := assemble m L₁ L₂ M J Z
    16 * b ≤ G.N ∧ G.N ≤ 22200 * (b + 1) ∧
      (∃ K : ℕ, (G.V : ℝ) ≤ polyBound K (2 * b) + 20000 * ((b : ℝ) + 1)) ∧
      (G.Δ : ℝ) ≤ 272 * ((b : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  dsimp only
  obtain ⟨hlo, hN, hV, hD⟩ := assemble_size m L₁ L₂ M J Z
  have he := m.edgeBound
  refine ⟨by omega, by omega, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := m.vertexBound
    refine ⟨K, ?_⟩
    have hV' : (assemble m L₁ L₂ M J Z).V ≤ m.G.nV + 20000 * (b + 1) := by omega
    have hc : ((assemble m L₁ L₂ M J Z).V : ℝ) ≤ (m.G.nV : ℝ) + 20000 * ((b : ℝ) + 1) := by
      exact_mod_cast hV'
    linarith
  · have hpow := Real.rpow_le_rpow (show 0 ≤ (2 : ℝ) * b + 1 by positivity)
      (show (2 : ℝ) * b + 1 ≤ 2 * ((b : ℝ) + 1) by linarith)
      (show 0 ≤ (3 : ℝ) / 4 by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
    have htwo : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    have hpos : 0 ≤ ((b : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
    have hmax : (m.G.maxDeg : ℝ) ≤ 272 * ((b : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
      have hb := m.degreeBound
      push_cast at hb
      have ht := mul_le_mul_of_nonneg_right htwo hpos
      linarith
    have hthree : (3 : ℝ) ≤ 272 * ((b : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
      have hh : 1 ≤ ((b : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) b]) (by norm_num)
      linarith
    exact (show ((assemble m L₁ L₂ M J Z).Δ : ℝ) ≤ max (m.G.maxDeg : ℝ) 3 by
      exact_mod_cast hD).trans (max_le hmax hthree)

end DLP.Net
