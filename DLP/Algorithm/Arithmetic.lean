module

public import DLP.Field
public import DLP.Pack
public import DLP.Net.Procs.Assembly

@[expose] public section

namespace DLP.Algorithm

open Groundwork BigOperators Finset Polynomial DLP.Net

set_option maxHeartbeats 800000

/-- Decode the requested number of little-endian digits, including high zero digits. -/
def unpack (radix z : ℕ) (digits : List Unit) : List ℕ :=
  (List.range digits.length).map (fun i => z / radix ^ i % radix)

@[fun_prop] theorem unpack_poly :
    PolyT (fun x : ℕ × ℕ × List Unit => unpack x.1 x.2.1 x.2.2) := by
  unfold unpack
  exact PolyT.map (by fun_prop) (PolyT.range (Unary.of_length (by fun_prop)))

/-- The field multiplication routine evaluates the unpacked polynomial by Horner's
rule. Multiplication by one leaves its reduced field value unchanged. -/
def reducePacked (F : FieldCode) (radix : ℕ) (digits : List Unit) (z : ℤ) : List ℕ :=
  fieldMul F [1] (unpack radix z.natAbs digits)

@[fun_prop] theorem reducePacked_poly :
    PolyT (fun x : FieldCode × ℕ × List Unit × ℤ =>
      reducePacked x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold reducePacked
  exact fieldMul_poly.comp (g := fun x : FieldCode × ℕ × List Unit × ℤ =>
    (x.1, ([1] : List ℕ), unpack x.2.1 x.2.2.2.natAbs x.2.2.1)) (by fun_prop)

private theorem evalCoeffs_range {R : Type} [CommSemiring R] (r : R) (c : ℕ → ℕ) (d : ℕ) :
    evalCoeffs r ((List.range d).map c) = ∑ i ∈ Finset.range d, (c i : R) * r ^ i := by
  induction d generalizing c with
  | zero => simp [evalCoeffs]
  | succ d ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, evalCoeffs]
    change (c 0 : R) + r * evalCoeffs r ((List.range d).map (fun i => c (i + 1))) = _
    rw [ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

/-- Unpacking and reducing the contraction recovers the polynomial's value at the
chosen root. This applies to the zero polynomial and to all carry-safe inputs. -/
theorem reducePacked_correct {R : Type} [CommRing R] (r : R) (F : FieldCode)
    (hp : 0 < F.1) (hchar : (F.1 : R) = 0)
    (hroot : r ^ F.2.length + evalCoeffs r F.2 = 0) (hn : 0 < F.2.length)
    (radix : ℕ) (hr : 1 < radix) (P : ℕ[X]) (digits : List Unit)
    (hd : P.natDegree < digits.length) (hc : ∀ i, P.coeff i < radix) :
    evalCoeffs r (reducePacked F radix digits ((P.eval radix : ℕ) : ℤ)) =
      P.eval₂ (Nat.castRingHom R) r := by
  have hdigit (i : ℕ) : P.eval radix / radix ^ i % radix = P.coeff i := by
    by_cases hz : P = 0
    · simp [hz]
    · exact (coeff_of_packed radix hr P hz hc i).symm
  unfold reducePacked unpack
  rw [eval_fieldMul r F hp hchar hroot _ _ (by simpa using Nat.succ_le_of_lt hn)]
  simp only [Int.natAbs_natCast]
  rw [evalCoeffs_range, Polynomial.eval₂_eq_sum_range' (Nat.castRingHom R) hd]
  simp [hdigit, evalCoeffs]

/-- Application of M4's strict coefficient bound to the executable decoder. -/
theorem reducePackData_correct {R : Type} [CommRing R] (r : R) (F : FieldCode)
    (hp : 0 < F.1) (hchar : (F.1 : R) = 0)
    (hroot : r ^ F.2.length + evalCoeffs r F.2 = 0) (hn : 0 < F.2.length)
    {b k C M d : ℕ} (hC : 1 ≤ C) (hM : M < 2 ^ b) (data : PackData b k C M d) :
    let P := ∑ q ∈ data.pairs, data.W q
    evalCoeffs r (reducePacked F (packR b k C) (List.replicate (d + 1) ()) ((P.eval (packR b k C) : ℕ) : ℤ)) =
      P.eval₂ (Nat.castRingHom R) r := by
  dsimp only
  apply reducePacked_correct r F hp hchar hroot hn _ (one_lt_packR ..)
  · rw [List.length_replicate]
    exact Nat.lt_succ_of_le ((Polynomial.natDegree_sum_le_of_forall_le _ _ data.deg_le))
  · intro i
    exact (pack_carry_safe b k C M d hC hM data i).trans_le (Nat.div_le_self _ _)

section Field

variable {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)} [Fact (Irreducible f)]

/-- Normalize the constant gcd produced by the polynomial extended Euclidean
algorithm and reduce its Bézout coefficient to a field representative. -/
noncomputable def inverseEEA (f a : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  let g := EuclideanDomain.gcd a f
  (C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA a f) % f

theorem inverseEEA_correct (a : Polynomial (ZMod p)) (ha : AdjoinRoot.mk f a ≠ 0) :
    AdjoinRoot.mk f (inverseEEA f a) = (AdjoinRoot.mk f a)⁻¹ := by
  classical
  let g := EuclideanDomain.gcd a f
  have hcop : IsCoprime f a :=
    ((Fact.out : Irreducible f).isCoprime_or_dvd a).resolve_right
      (fun h => ha (AdjoinRoot.mk_eq_zero.mpr h))
  have hu : IsUnit g := EuclideanDomain.gcd_isUnit_iff.mpr hcop.symm
  have hg : g = C (g.coeff 0) :=
    eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit hu)
  have h0 : g.coeff 0 ≠ 0 := by
    intro h
    exact hu.ne_zero (by simpa [h] using hg)
  have hb := congrArg (AdjoinRoot.mk f) (EuclideanDomain.gcd_eq_gcd_ab a f)
  change AdjoinRoot.mk f g = _ at hb
  rw [hg] at hb
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hb
  have hm (u : Polynomial (ZMod p)) : AdjoinRoot.mk f (u % f) = AdjoinRoot.mk f u := by
    have h := congrArg (AdjoinRoot.mk f) (EuclideanDomain.mod_add_div u f)
    simpa using h
  unfold inverseEEA
  rw [hm, map_mul, ← mul_eq_one_iff_eq_inv₀ ha]
  change (AdjoinRoot.mk f (C (g.coeff 0)⁻¹) * AdjoinRoot.mk f (EuclideanDomain.gcdA a f)) *
    AdjoinRoot.mk f a = 1
  rw [mul_right_comm, mul_assoc, ← hb, ← map_mul, ← map_mul, inv_mul_cancel₀ h0, map_one, map_one]

/-- Binary powering is a second inverse computation, used in the paper.
The field code stores the lower coefficients of a monic defining polynomial. -/
def inverseByPower (F : FieldCode) (a : List ℕ) : List ℕ :=
  fieldPow F a (Nat.bits (F.1 ^ F.2.length - 2))

@[fun_prop] theorem inverseByPower_poly :
    PolyT (fun x : FieldCode × List ℕ => inverseByPower x.1 x.2) := by
  have hp : PolyT (fun x : FieldCode × List ℕ => x.1.1 ^ x.1.2.length) :=
    PolyT.pow_unary (by fun_prop) (Unary.of_length (by fun_prop))
  unfold inverseByPower
  exact fieldPow_poly.comp (g := fun x : FieldCode × List ℕ =>
    (x.1, x.2, Nat.bits (x.1.1 ^ x.1.2.length - 2))) (by fun_prop)

theorem exponentValue_bits (n : ℕ) : exponentValue (Nat.bits n) = n := by
  suffices ∀ bs, exponentValue bs = PolyT.bval bs by rw [this, PolyT.bval_bits]
  intro bs
  induction bs with
  | nil => rfl
  | cons bit bs ih =>
    cases bit <;> simp [exponentValue, PolyT.bval, Nat.bit] at ih ⊢ <;> omega

theorem inverseByPower_correct (F : FieldCode) (a : List ℕ)
    (hp : F.1 = p) (hd : F.2.length = f.natDegree)
    (hr : (AdjoinRoot.root f) ^ F.2.length + evalCoeffs (AdjoinRoot.root f) F.2 = 0)
    (ha : evalCoeffs (AdjoinRoot.root f) a ≠ 0) :
    evalCoeffs (AdjoinRoot.root f) (inverseByPower F a) =
      (evalCoeffs (AdjoinRoot.root f) a)⁻¹ := by
  have hp' : 0 < F.1 := hp.symm ▸ (Fact.out : p.Prime).pos
  have hh : (F.1 : AdjoinRoot f) = 0 := by rw [hp]; exact char_eq
  have hn : 0 < F.2.length := hd.symm ▸ natDegree_pos (f := f)
  rw [inverseByPower, eval_fieldPow _ F hp' hh hr hn, exponentValue_bits, hp, hd, ← DLP.card_eq]
  rw [← mul_eq_one_iff_eq_inv₀ ha, ← pow_succ]
  have hcard := card_pos (f := f)
  rw [show Fintype.card (AdjoinRoot f) - 2 + 1 = Fintype.card (AdjoinRoot f) - 1 by omega]
  exact FiniteField.pow_card_sub_one_eq_one _ ha

end Field
end DLP.Algorithm
