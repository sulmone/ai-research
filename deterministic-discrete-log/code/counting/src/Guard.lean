import Taper
import Points
import Packet

namespace OneStepGuard
open Polynomial Finset Cslib.Circuits.Frontier DetDLP.AppendixD4 DetDLP.ResidualScalarOracle
open scoped WithZero
noncomputable section
set_option autoImplicit false

def multiplicityAt (M u : ℕ) (s : ℤ) := mult M u * (u - padicValInt 2 s)

def origin (M a u : ℕ) (s : ℤ) : ℚ :=
  basisAtZero ((Ico (-(2 : ℤ)^a) (2^a)).erase 0) (fun z => (z : ℚ)) (multiplicityAt M u) s

def scalar (M a u : ℕ) (s : ℤ) (j : ℕ) : ℚ :=
  origin M a u s * (-(s : ℚ) / 2^(a+1))^j

theorem loss_le_guard (M a u i : ℕ) : loss M a u i ≤ loss M a u 0 := by
  unfold loss tileScale
  gcongr <;> omega

theorem loss_le_increase (M a u i : ℕ) : loss M a u i ≤ increase M a u i := by
  unfold loss increase
  gcongr <;> decide

private theorem mult_bound {M u : ℕ} (huM : u ≤ M) (s : ℤ) : multiplicityAt M u s ≤ 4*M := by
  unfold multiplicityAt mult
  calc
    _ ≤ ((3*M+u-1)/u)*u := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ ≤ 3*M+u-1 := Nat.div_mul_le_self .. 
    _ ≤ 4*M := by omega

private theorem rat_mem {x : ℚ} (hne : x ≠ 0) (hv : 0 ≤ padicValRat 2 x) : x ∈ Local := by
  change Rat.padicValuation 2 x ≤ 1
  simp only [Rat.padicValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    hne, ↓reduceIte]
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

/-- The sharp node loss suffices for each jet multiplier, at the actual DetDLP grid node. -/
theorem cleared_mem {M a u : ℕ} (huM : u ≤ M) (t : Node a u) {j : ℕ}
    (hj : j < multiplicityAt M u (node t.val)) :
    (2 : ℚ) ^ loss M a u (level t.val) * scalar M a u (node t.val) j ∈ Local := by
  let s := node t.val
  let i := level t.val
  have hi : i = padicValInt 2 s := Nat.factorization_def _ Nat.prime_two
  have hs : s ∈ Ico (-(2 : ℤ)^a) (2^a) := by
    simpa [cauchyGrid, s] using DlpBridge.node_mem t.val
  have hs0 : s ≠ 0 := t.property.1
  have hE : -(6 * (mult M u : ℤ) * 2^(a-i)) ≤ padicValRat 2 (origin M a u s) := by
    simpa only [hi, origin, show multiplicityAt M u = (fun s => mult M u * (u - padicValInt 2 s)) from rfl] using
      neg_le_padicValRat_eval_zero_hermiteBasis_taper u (mult M u) hs hs0
  change 2 ^ loss M a u i * (origin M a u s * (-(s : ℚ) / 2^(a+1))^j) ∈ Local
  by_cases hzero : origin M a u s = 0
  · simp [hzero]
  have hn : -(s : ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hs0)
  have hx : -(s : ℚ) / 2^(a+1) ≠ 0 := div_ne_zero hn (by positivity)
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
  apply rat_mem (mul_ne_zero (by positivity) (mul_ne_zero hzero (pow_ne_zero _ hx)))
  rw [padicValRat.mul (by positivity) (mul_ne_zero hzero (pow_ne_zero _ hx)),
    padicValRat.mul hzero (pow_ne_zero _ hx), padicValRat.pow, padicValRat.pow,
    padicValRat.div hn (by positivity), padicValRat.neg, padicValRat.of_int, padicValRat.pow, h2]
  have hj' : j ≤ 4*M := hj.le.trans (mult_bound huM _)
  simp only [loss, tileScale, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_one, mul_one]
  have hb := Nat.mul_le_mul_right (a+1) hj'
  zify at hb
  nlinarith [mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg (padicValInt 2 s))]

private def cleared {M a u : ℕ} (huM : u ≤ M) (t : Node a u)
    (j : Fin (multiplicityAt M u (node t.val))) : Local :=
  ⟨2 ^ loss M a u (level t.val) * scalar M a u (node t.val) j, cleared_mem huM t j.isLt⟩

/-- Normalized local Hermite product, with unit constant coefficient. -/
def localBasis {a u : ℕ} (M : ℕ) (t : Node a u) : Local[X] :=
  ∏ q ∈ (((Ico (-(2 : ℤ)^a) (2^a)).erase 0).erase (node t.val)).attach,
    (1 + C (⟨(2 : ℚ)^(a+1) / ((node t.val : ℚ) - q.val), by
      have hq := mem_erase.mp q.property
      have hgrid : q.val ∈ cauchyGrid (2^a) := by
        simpa [cauchyGrid] using (mem_erase.mp hq.2).2
      have hne : (node t.val : ℚ) - q.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.1.symm)
      change Rat.padicValuation 2 (_ / _) ≤ 1
      rw [map_div₀, div_le_one₀ ((Rat.padicValuation 2).pos_iff.mpr hne)]
      apply le_trans _ (padicValuation_two_pow_le_sub (DlpBridge.node_mem t.val) hgrid hq.1)
      have hv (m : ℕ) : Rat.padicValuation 2 ((2 : ℚ)^m) = WithZero.exp (-(m : ℤ)) := by
        exact_mod_cast Rat.padicValuation_pow_self 2 m
      rw [hv, hv, WithZero.exp_le_exp]
      omega⟩ : Local) * X)^multiplicityAt M u q.val

/-- The characteristic-zero Hermite basis before shifting to local coordinates. -/
def hermiteBasis (M a u : ℕ) (t : ℤ) : ℚ[X] :=
  ∏ q ∈ ((Ico (-(2 : ℤ)^a) (2^a)).erase 0).erase t,
    (C ((t : ℚ) - q)⁻¹ * (X - C (q : ℚ))) ^ multiplicityAt M u q

theorem hermiteBasis_zero (M a u : ℕ) (t : ℤ) :
    (hermiteBasis M a u t).eval 0 = origin M a u t := by
  simp [hermiteBasis, origin, basisAtZero, eval_prod, Ring.inverse_eq_inv]

theorem localBasis_eq_shift {a u : ℕ} (M : ℕ) (t : Node a u) :
    (localBasis M t).map Local.subtype =
    (hermiteBasis M a u (node t.val)).comp (C (node t.val : ℚ) + C ((2 : ℚ)^(a+1)) * X) := by
  classical
  dsimp only [localBasis, hermiteBasis]
  rw [Polynomial.map_prod, Polynomial.prod_comp]
  refine Eq.trans ?_ (Finset.prod_attach _ _)
  apply prod_congr rfl
  intro q _
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Subring.subtype_apply, pow_comp, mul_comp, C_comp, sub_comp,
    X_comp]
  congr 1
  have hne : (node t.val : ℚ) - q.val ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp q.property).1.symm)
  have hc : C (node t.val : ℚ) + C ((2 : ℚ)^(a+1))*X - C (q.val : ℚ) =
      C ((node t.val : ℚ)-q.val) + C ((2 : ℚ)^(a+1))*X := by rw [C_sub]; ring
  rw [hc, mul_add, ← C_mul, inv_mul_cancel₀ hne, C_1, ← mul_assoc, ← C_mul]
  simp [div_eq_mul_inv, mul_comm]

theorem localBasis_const {a u : ℕ} (M : ℕ) (t : Node a u) :
    (localBasis M t).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [localBasis, eval_prod]

/-- Lagrange's cardinal polynomial for the binary-coordinate points in the 2-local order. -/
def basis (f : ℤ[X]) {n : ℕ} (k : Fin n) : (Integral f)[X] :=
  ∏ j ∈ univ.erase k, C (Ring.inverse (digitPoint Local f k - digitPoint Local f j)) *
    (X - C (digitPoint Local f j))

theorem eval_basis {f : ℤ[X]} (hf : f.Monic) (hok : RingOK f) {n : ℕ} (hcap : n ≤ 2^f.natDegree)
    (k j : Fin n) : (basis f k).eval (digitPoint Local f j) = if j = k then 1 else 0 := by
  rw [basis, eval_prod]
  by_cases h : j = k
  · subst j
    rw [if_pos rfl]
    apply prod_eq_one
    intro y hy
    have hyk := (mem_erase.mp hy).1
    have hu := point_sub_unit hf hok (k.isLt.trans_le hcap) (y.isLt.trans_le hcap)
      (fun he => hyk (Fin.ext he.symm))
    simpa using Ring.inverse_mul_cancel _ hu
  · rw [if_neg h]
    exact prod_eq_zero (mem_erase.mpr ⟨h, mem_univ j⟩) (by simp)

/-- The series to truncate in the Hermite functional for one interpolation point. -/
def jetSeries {a u n : ℕ} (M : ℕ) (t : Node a u) (f : ℤ[X]) (k : Fin n) :
    PowerSeries (Integral f) :=
  (basis f k : PowerSeries (Integral f)) *
    PowerSeries.invOfUnit ((localBasis M t).map (AdjoinRoot.of _) : (Integral f)[X]) 1

theorem jet_mul_basis {a u n : ℕ} (M : ℕ) (t : Node a u) (f : ℤ[X]) (k : Fin n) :
    jetSeries M t f k * (((localBasis M t).map (AdjoinRoot.of _) : (Integral f)[X]) :
        PowerSeries (Integral f)) = (basis f k : PowerSeries (Integral f)) := by
  rw [jetSeries, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), PowerSeries.mul_invOfUnit, mul_one]
  rw [Polynomial.constantCoeff_coe, coeff_map, localBasis_const, map_one]; rfl

def incl (f : ℤ[X]) := baseChange Local.subtype f
def reduce (f : ℤ[X]) (N : ℕ) := baseChange (Rat.padicIntegerToZModPow 2 N) f

/-- Characteristic-zero point weight, obtained by applying the Hermite functional to a
Lagrange basis polynomial. The coefficients of its local quotient are represented integrally. -/
def rawWeight {a u n : ℕ} (M : ℕ) (t : Node a u) (f : ℤ[X]) (k : Fin n) : Rational f :=
  ∑ j : Fin (multiplicityAt M u (node t.val)),
    AdjoinRoot.of _ (scalar M a u (node t.val) j) *
    incl f (PowerSeries.coeff j.val (jetSeries M t f k))

def normalized {M a u n : ℕ} (huM : u ≤ M) (t : Node a u) (f : ℤ[X]) (k : Fin n) :
    Integral f :=
  2^(loss M a u 0 - loss M a u (level t.val)) *
    ∑ j : Fin (multiplicityAt M u (node t.val)),
      AdjoinRoot.of _ (cleared huM t j) * PowerSeries.coeff j.val (jetSeries M t f k)

theorem normalized_eq {M a u n : ℕ} (huM : u ≤ M) (t : Node a u) (f : ℤ[X]) (k : Fin n) :
    incl f (normalized huM t f k) = 2^(loss M a u 0) * rawWeight M t f k := by
  simp only [normalized, map_mul, map_sum, map_pow, map_ofNat, rawWeight, mul_sum]
  apply sum_congr rfl
  intro j _
  have h : incl f (AdjoinRoot.of _ (cleared huM t j)) =
      2^loss M a u (level t.val) * AdjoinRoot.of _ (scalar M a u (node t.val) j) := by
    unfold incl baseChange
    rw [AdjoinRoot.map_of]
    change AdjoinRoot.of _ ((2 : ℚ)^_ * _) = _
    rw [map_mul, map_pow, map_ofNat]
  rw [h, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (loss_le_guard ..), mul_assoc]

def weight {M a u : ℕ} (p : ℕ) (huM : u ≤ M) (t : Node a u) (f : ℤ[X])
    (k : Fin (points M a)) : U f (p + loss M a u 0) :=
  reduce f _ (normalized huM t f k)

theorem weight_guard {M a u : ℕ} (p : ℕ) (huM : u ≤ M) (t : Node a u) (f : ℤ[X])
    (k : Fin (points M a)) :
    (2 : U f (p + loss M a u 0))^(loss M a u 0 - loss M a u (level t.val)) ∣ weight p huM t f k := by
  simp only [weight, normalized, map_mul, map_pow, map_ofNat]
  exact dvd_mul_right .. 

/-- Congruent local representatives give identical guarded contributions, including when
the child's creation precision exceeds the output precision. -/
theorem guarded_error {R : Type*} [CommRing R] {G d p q : ℕ} {w x y : R}
    (hd : d ≤ G) (hq : p+d ≤ q) (hz : (2 : R)^(p+G) = 0)
    (hw : (2 : R)^(G-d) ∣ w) (he : (2 : R)^q ∣ x-y) : w*x = w*y := by
  rcases hw with ⟨b, hb⟩
  rcases he with ⟨e, he⟩
  apply sub_eq_zero.mp
  rw [← mul_sub, he, hb, mul_mul_mul_comm, ← pow_add]
  have h : (2 : R)^(G-d+q) = 0 := by
    obtain ⟨z, hz'⟩ := pow_dvd_pow (2 : R) (show p+G ≤ G-d+q by omega)
    rw [hz', hz, zero_mul]
  rw [h, zero_mul]

theorem step_error {M a u : ℕ} (p l : ℕ) (huM : u ≤ M) (t : Node a u) (f : ℤ[X])
    (k : Fin (points M a)) {x y : B f l (p + loss M a u 0)}
    (he : (2 : B f l (p + loss M a u 0)) ^ (p + increase M a u (level t.val)) ∣ x-y) :
    AdjoinRoot.of _ (weight p huM t f k) * x = AdjoinRoot.of _ (weight p huM t f k) * y :=
  guarded_error (loss_le_guard ..) (Nat.add_le_add_left (loss_le_increase ..) p)
    (DlpBridge.two_pow_B ..) (by simpa only [map_pow, map_ofNat] using map_dvd (AdjoinRoot.of _) (weight_guard p huM t f k)) he

end
end OneStepGuard
