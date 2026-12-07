module

public import DLP.Algorithm.Arithmetic
import all ToTuring.Lib.Nat1b

@[expose] public section

namespace DLP.Algorithm

open Groundwork DLP.Net

open private Groundwork.PolyT.log2_eq_size_sub from ToTuring.Lib.Nat1b

/-- Compute the field size from a dense monic modulus code. Its degree is given
by the length of the coefficient list. -/
def fieldCardCode (F : FieldCode) : ℕ := F.1 ^ F.2.length

@[fun_prop] theorem fieldCardCode_poly : PolyT fieldCardCode :=
  PolyT.pow_unary (by fun_prop) (Unary.of_length (by fun_prop))

def codeWidth (F : FieldCode) : ℕ := Nat.size (fieldCardCode F - 1)

theorem clog_two_eq_size (n : ℕ) : Nat.clog 2 n = Nat.size (n - 1) := by
  by_cases h : n = 0
  · simp [h]
  have hb := Nat.le_pow_clog (b := 2) (by decide) n
  have hs := Nat.lt_size_self (n - 1)
  exact le_antisymm (Nat.clog_le_of_le_pow (by omega)) (Nat.size_le.2 (by omega))

@[fun_prop] theorem codeWidth_poly : PolyT codeWidth := by
  unfold codeWidth
  fun_prop

theorem codeWidth_unary : Unary codeWidth :=
  (Unary.of_length (w := fun F => Nat.bits (fieldCardCode F - 1)) (by fun_prop)).congr
    (fun F => by simp [Nat.size_eq_bits_len, codeWidth])

def codeCoeffBudget (F : FieldCode) : ℕ := 1 + F.2.length * F.1

@[fun_prop] theorem codeCoeffBudget_poly : PolyT codeCoeffBudget := by
  unfold codeCoeffBudget
  fun_prop

private theorem ceilLog2_eq_size (n : ℕ) :
    ceilLog2 n = if n ≤ 1 then 0 else Nat.size n := by
  unfold ceilLog2
  split
  · rfl
  · rw [Groundwork.PolyT.log2_eq_size_sub]
    have : 0 < Nat.size n := Nat.size_pos.2 (by omega)
    omega

private theorem budgetLog_unary : Unary (fun F : FieldCode => ceilLog2 (codeCoeffBudget F)) := by
  have hb : Unary (fun F : FieldCode => Nat.size (codeCoeffBudget F)) :=
    (Unary.of_length (w := fun F => Nat.bits (codeCoeffBudget F)) (by fun_prop)).congr
      (fun F => by simp [Nat.size_eq_bits_len])
  apply hb.of_le
  · simp_rw [ceilLog2_eq_size]
    fun_prop
  · intro F
    rw [ceilLog2_eq_size]
    split <;> omega

def codePrecision (F : FieldCode) : ℕ := packS (codeWidth F) (3 * codeWidth F) (codeCoeffBudget F)

theorem codePrecision_unary : Unary codePrecision :=
  ((Unary.const 1).add ((Unary.const 2).mul codeWidth_unary)).add
    (((Unary.const 3).mul codeWidth_unary).mul budgetLog_unary)

def codeRadix (F : FieldCode) : ℕ := 2 ^ codePrecision F

@[fun_prop] theorem codeRadix_poly : PolyT codeRadix := PolyT.two_pow codePrecision_unary

def codeDigits (F : FieldCode) : List Unit :=
  List.replicate (((3 * codeWidth F) * F.2.length) + 1) ()

@[fun_prop] theorem codeDigits_poly : PolyT codeDigits :=
  (((Unary.const 3).mul codeWidth_unary).mul (Unary.of_length (by fun_prop))).add (Unary.const 1)

/-- Scalar inversion in the prime field, represented as the quotient by X. -/
def inverseScalar (p a : ℕ) : ℕ :=
  (inverseByPower (p,[0]) [a]).headD 0

@[fun_prop] theorem inverseScalar_poly :
    PolyT (fun x : ℕ × ℕ => inverseScalar x.1 x.2) := by
  unfold inverseScalar
  fun_prop

theorem inverseScalar_correct {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    (inverseScalar p a : ZMod p) = (a : ZMod p)⁻¹ := by
  have hp := (Fact.out : p.Prime).pos
  have hn : 0 < ([0] : List ℕ).length := by decide
  have hr : (0 : ZMod p) ^ ([0] : List ℕ).length + evalCoeffs (0 : ZMod p) [0] = 0 := by
    simp [evalCoeffs]
  have he := eval_fieldPow (0 : ZMod p) (p,[0]) hp (ZMod.natCast_self p) hr hn [a]
    (Nat.bits (p ^ ([0] : List ℕ).length - 2))
  have evalAtZero (xs : List ℕ) : evalCoeffs (0 : ZMod p) xs = (xs.headD 0 : ZMod p) := by
    cases xs <;> simp [evalCoeffs]
  rw [evalAtZero, exponentValue_bits] at he
  have he' : (inverseScalar p a : ZMod p) = (a : ZMod p) ^ (p - 2) := by
    simpa [inverseScalar, inverseByPower, evalCoeffs] using he
  rw [he', ← mul_eq_one_iff_eq_inv₀ ha, ← pow_succ]
  rw [show p - 2 + 1 = p - 1 by have := (Fact.out : p.Prime).two_le; omega]
  have h := FiniteField.pow_card_sub_one_eq_one (a : ZMod p) ha
  rw [ZMod.card] at h
  exact h

/-- Normalize the dense lower coefficients by the inverse of the supplied
leading coefficient. The implicit leading coefficient of the result is one. -/
def normalizeField (p leading : ℕ) (lower : List ℕ) : FieldCode :=
  (p, lower.map (fun c => (inverseScalar p leading * c) % p))

@[fun_prop] theorem normalizeField_poly :
    PolyT (fun x : ℕ × ℕ × List ℕ => normalizeField x.1 x.2.1 x.2.2) := by
  unfold normalizeField
  fun_prop

theorem normalizeField_root {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (algebra : ZMod p →+* R) (r : R) (leading : ℕ) (lower : List ℕ)
    (hl : (leading : ZMod p) ≠ 0) (hroot : (leading : R) * r ^ lower.length + evalCoeffs r lower = 0) :
    r ^ (normalizeField p leading lower).2.length + evalCoeffs r (normalizeField p leading lower).2 = 0 := by
  have hp : (p : R) = 0 := by
    rw [← map_natCast algebra, ZMod.natCast_self, map_zero]
  have castMod (n : ℕ) : (↑(n % p) : R) = (n : R) := by
    have h := congrArg (fun k : ℕ => (k : R)) (Nat.mod_add_div n p)
    simpa [hp] using h
  let u := inverseScalar p leading
  have he (xs : List ℕ) :
      evalCoeffs r (xs.map (fun c => (u * c) % p)) = (u : R) * evalCoeffs r xs := by
    induction xs with
    | nil => simp [evalCoeffs]
    | cons a xs ih =>
      change (↑((u * a) % p) : R) + r * evalCoeffs r (xs.map (fun c => (u*c)%p)) = _
      rw [castMod, Nat.cast_mul, ih]
      change (u : R) * a + r * (↑u * evalCoeffs r xs) = ↑u * (↑a + r * evalCoeffs r xs)
      ring
  have huv : (u : R) * leading = 1 := by
    have hu : (u : ZMod p) * leading = 1 :=
      (mul_eq_one_iff_eq_inv₀ hl).mpr (inverseScalar_correct leading hl)
    simpa only [map_mul, map_natCast, map_one] using congrArg algebra hu
  simp only [normalizeField, List.length_map]
  rw [he]
  calc
    _ = (u : R) * ((leading : R) * r ^ lower.length + evalCoeffs r lower) := by
      rw [mul_add, ← mul_assoc, huv, one_mul]
    _ = 0 := by rw [hroot, mul_zero]

end DLP.Algorithm
