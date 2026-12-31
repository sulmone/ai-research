/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTripleKernel

@[expose] public section

noncomputable section
namespace Wave3GTripleMass

open Polynomial CoefficientFibres KernelSmoothing Wave3GTripleKernel
open EvaluationKernel (line lineNonzero degreeLine)
open scoped Polynomial Classical

def columns (n : ℕ) (f : ℝ[X]) (i : Fin n) : Space (n+3) :=
  coefficients (n+3) (f * X^(i:ℕ))

private theorem columns_sum (n : ℕ) (f : ℝ[X]) (x : Fin n → ℝ) :
    (∑ i, x i • columns n f i) = coefficients (n+3) (f*pack x) := by
  simp only [pack, Finset.mul_sum, map_sum, columns, ←map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [←C_mul_X_pow_eq_monomial, smul_eq_C_mul]
  ring

private theorem columns_independent (n : ℕ) (f : ℝ[X]) (nonzero : f ≠ 0) (degree : f.natDegree ≤ 3) :
    LinearIndependent ℝ (columns n f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hz j
  rw [columns_sum] at hz
  have fprod : f*pack c = 0 := by
    apply coefficients_injective (k := n+3) _ _ _ (by rw [degree_zero]; exact WithBot.bot_lt_coe _) (by simpa using hz)
    calc
      (f*pack c).degree ≤ f.degree+(pack c).degree := degree_mul_le _ _
      _ ≤ (3:ℕ)+(pack c).degree := add_le_add_left (degree_le_of_natDegree_le degree) _
      _ < (n+3:ℕ) := by
        have ht := WithBot.add_lt_add_left (show (3:WithBot ℕ) ≠ ⊥ by decide) (packDegree c)
        simpa [Nat.cast_add, add_comm] using ht
  have pack0 := (mul_eq_zero.mp fprod).resolve_left nonzero
  rw [←packCoeff c j, pack0, coeff_zero]

def basis (n : ℕ) (p q r : PrimitivePoint) := columns n ((lines p q r).map (Int.castRingHom ℝ))

def fibreEquiv {n : ℕ} (p q r : PrimitivePoint) (pq : separate p q) (pr : separate p r)
    (qr : separate q r) (c : Fin (n+3)→ℤ) :
    Coords n ≃ {z : Fin (n+3)→ℤ // Wave3GTripleKernel.sameValues p q r c z} := by
  let toFibre (z : Fin n→ℤ) : {z : Fin (n+3)→ℤ // Wave3GTripleKernel.sameValues p q r c z} :=
    ⟨param p q r c z, by
      have diff : Wave3GTripleKernel.sameValues p q r c (param p q r c z) ↔
          lines p q r ∣ pack (param p q r c z) - pack c := by
        rw [←kernel p q r pq pr qr]
        simp only [Wave3GTripleKernel.sameValues, EvaluationKernel.atPoint, eval₂_sub, sub_eq_zero]
      apply diff.mpr
      refine ⟨pack z, ?_⟩
      rw [param_poly]
      abel⟩
  apply (tupleEquiv n).trans
  apply Equiv.ofBijective toFibre
  constructor
  · intro x y same
    have hz := (chart p q r pq pr qr c (param p q r c x)).mp (toFibre x).property
    obtain ⟨one, h, unique⟩ := hz
    have hx : x = one := unique x rfl
    have hy : y = one := unique y (congrArg Subtype.val same).symm
    exact hx.trans hy.symm
  · rintro ⟨z,hz⟩
    obtain ⟨x, hx, _⟩ := (chart p q r pq pr qr c z).mp hz
    exact ⟨x, Subtype.ext hx⟩

private theorem vector_eq {n : ℕ} (p q r : PrimitivePoint) (c : Fin (n+3)→ℤ) (z : Coords n) :
    coefficientVector (param p q r c (tupleEquiv n z)) =
      coefficientVector c + vector (basis n p q r) z := by
  rw [coefficientVector, param_poly, Polynomial.map_add, Polynomial.map_mul, map_pack,
    map_add, vector_sum]
  change _ = coefficientVector c +
    ∑ i, ((tupleEquiv n z i : ℤ) : ℝ) • columns n ((lines p q r).map (Int.castRingHom ℝ)) i
  rw [columns_sum]
  simp only [coefficientVector, map_pack]
  rfl

/-- The three observed values determine a single affine lattice with a
shifted Gaussian mass. The lattice basis need only satisfy the given
column norm bound. -/
theorem gaussian_fibre {n : ℕ} (p q r : PrimitivePoint) (pq : separate p q) (pr : separate p r)
    (qr : separate q r) (c : Fin (n+3) → ℤ) {s W : ℝ}
    (spos : 0 < s) (Wpos : 0 < W) (bound : ∀ j, ‖basis n p q r j‖ ≤ W)
    (small : GaussianFibres.thetaError (s/W) < 1) :
    let e := GaussianFibres.thetaError (s/W)
    let ref := reference s (basis n p q r) (coefficientVector c)
    let M := ∑' z : {z // Wave3GTripleKernel.sameValues p q r c z}, CoefficientLaw.raw s z.val
    (1-e)^n*ref ≤ M ∧ M ≤ (1+e)^n*ref := by
  intro e ref M
  have nz (p : PrimitivePoint) : line p.a p.b ≠ 0 := lineNonzero p.a p.b p.nonzero
  have linesNot : lines p q r ≠ 0 := mul_ne_zero (mul_ne_zero (nz p) (nz q)) (nz r)
  have linesDegree : (lines p q r).natDegree = 3 := by
    unfold lines
    rw [natDegree_mul (mul_ne_zero (nz p) (nz q)) (nz r), natDegree_mul (nz p) (nz q),
      degreeLine _ _ p.nonzero, degreeLine _ _ q.nonzero, degreeLine _ _ r.nonzero]
  have mapNz : (lines p q r).map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℝ) Int.cast_injective).mpr linesNot
  have deg : ((lines p q r).map (Int.castRingHom ℝ)).natDegree ≤ 3 :=
    (natDegree_map_le (f:=Int.castRingHom ℝ)).trans linesDegree.le
  let eqv := fibreEquiv p q r pq pr qr c
  have matchMass (t : Coords n) :
      CoefficientLaw.raw s (eqv t).val = mass s (basis n p q r) (coefficientVector c) t := by
    change GaussianFibres.gaussian s ‖coefficientVector (param p q r c (tupleEquiv n t))‖ = _
    rw [vector_eq]
    rfl
  have sums := eqv.tsum_eq (fun z => CoefficientLaw.raw s z.val)
  simp_rw [matchMass] at sums
  dsimp only [M]
  rw [←sums]
  exact (shiftedLattice _ (columns_independent _ _ mapNz deg) Wpos spos bound small _).2

end Wave3GTripleMass

#print axioms Wave3GTripleMass.gaussian_fibre
