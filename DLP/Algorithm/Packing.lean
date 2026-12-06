module

public import DLP.Algorithm.Arithmetic
public import DLP.Algorithm.Recovery
public import DLP.Algorithm.Network

@[expose] public section

namespace DLP.Algorithm

open Groundwork BigOperators Finset Polynomial DLP.Net
open DLP.Net.NetGraph

set_option maxHeartbeats 900000

noncomputable def digitPoly {R : Type} [Semiring R] (xs : List ℕ) : R[X] :=
  evalCoeffs X xs

private theorem ringHom_digitPoly {R S : Type} [Semiring R] [Semiring S]
    (φ : R[X] →+* S) (xs : List ℕ) :
    φ (digitPoly (R := R) xs) = evalCoeffs (φ X) xs := by
  induction xs with
  | nil => simp [digitPoly, evalCoeffs]
  | cons a xs ih =>
    change φ ((a : R[X]) + X * digitPoly xs) = (a : S) + φ X * evalCoeffs (φ X) xs
    rw [map_add, map_mul, map_natCast, ih]

private theorem natDegree_digitPoly {R : Type} [Semiring R] (xs : List ℕ) :
    (digitPoly (R := R) xs).natDegree ≤ xs.length - 1 := by
  induction xs with
  | nil => simp [digitPoly, evalCoeffs]
  | cons a xs ih =>
    cases xs with
    | nil => simp [digitPoly, evalCoeffs]
    | cons h ys =>
      change ((a : R[X]) + X * digitPoly (h :: ys)).natDegree ≤ _
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · refine natDegree_mul_le.trans ?_
        simp only [List.length_cons] at ih ⊢
        have hn : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
        omega

private theorem coeff_digitPoly {R : Type} [Semiring R] (xs : List ℕ) (i : ℕ) :
    (digitPoly (R := R) xs).coeff i = (xs.getD i 0 : R) := by
  induction xs generalizing i with
  | nil => simp [digitPoly, evalCoeffs]
  | cons a xs ih =>
    change ((a : R[X]) + X * digitPoly xs).coeff i = _
    cases i with
    | zero =>
      rw [← C_eq_natCast, coeff_add, coeff_C, coeff_X_mul_zero]
      simp
    | succ i =>
      rw [← C_eq_natCast, coeff_add, coeff_C, coeff_X_mul, ih]
      simp [List.getD]

private theorem coeffSum_eq (P : ℕ[X]) : coeffSum P = P.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum, coeffSum]
  simp

noncomputable def weightPoly (F : FieldCode) (base : List ℕ) (d n : ℕ) : ℕ[X] :=
  ∏ t : Fin d, if n.testBit t.val then digitPoly (poweredCoeffs F base t.val) else 1

private theorem poweredCoeffs_bounds (F : FieldCode) (hp : 1 < F.1) (hn : 0 < F.2.length)
    (base : List ℕ) (t : ℕ) :
    (poweredCoeffs F base t).length ≤ F.2.length ∧
      ∀ a ∈ poweredCoeffs F base t, a < F.1 :=
  fieldPow_canonical F hp hn _ _

private theorem weightPoly_degree (F : FieldCode) (hp : 1 < F.1) (hn : 0 < F.2.length)
    (base : List ℕ) (d n : ℕ) : (weightPoly F base d n).natDegree ≤ d * F.2.length := by
  unfold weightPoly
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, F.2.length := by
      apply Finset.sum_le_sum
      intro t _
      split
      · have h := natDegree_digitPoly (R := ℕ) (poweredCoeffs F base t.val)
        have hb := (poweredCoeffs_bounds F hp hn base t.val).1
        omega
      · simp
    _ = _ := by simp

private theorem evalCoeffs_one_bound (p : ℕ) (xs : List ℕ) (h : ∀ a ∈ xs, a ≤ p) :
    evalCoeffs (1 : ℕ) xs ≤ xs.length * p := by
  induction xs with
  | nil => simp [evalCoeffs]
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hxs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change a + 1 * evalCoeffs (1 : ℕ) xs ≤ (xs.length + 1) * p
    rw [one_mul, Nat.succ_mul]
    omega

private theorem weightPoly_eval_one (F : FieldCode) (hp : 1 < F.1) (hn : 0 < F.2.length)
    (base : List ℕ) (d n : ℕ) :
    (weightPoly F base d n).eval 1 ≤ (1 + F.2.length * F.1)^d := by
  rw [weightPoly, Polynomial.eval_prod]
  calc
    _ ≤ ∏ _ : Fin d, (1 + F.2.length * F.1) := by
      apply Finset.prod_le_prod (s := Finset.univ)
      intro t _
      split
      · change evalRingHom 1 (digitPoly (poweredCoeffs F base t.val)) ≤ _
        rw [ringHom_digitPoly, show evalRingHom 1 (X : ℕ[X]) = 1 from eval_X]
        have h := poweredCoeffs_bounds F hp hn base t.val
        exact (evalCoeffs_one_bound _ _ (fun a ha => (h.2 a ha).le)).trans
          ((Nat.mul_le_mul_right _ h.1).trans (Nat.le_add_left _ _))
      · simp
    _ = _ := by simp

private theorem weightPoly_eval (F : FieldCode) (base : List ℕ) (radix d n : ℕ) :
    (((weightPoly F base d n).eval radix : ℕ) : ℤ) =
      numericWeight d n (packedOn F radix base) := by
  rw [weightPoly, Polynomial.eval_prod, Nat.cast_prod, numericWeight]
  apply Finset.prod_congr rfl
  intro t _
  by_cases h : n.testBit t.val
  · simp only [h, ite_true, bitWeight, packedOn]
    change (↑(evalRingHom radix (digitPoly (poweredCoeffs F base t.val))) : ℤ) = _
    rw [ringHom_digitPoly, show evalRingHom radix (X : ℕ[X]) = radix from eval_X, pack_eq_evalCoeffs]
  · simp [h, bitWeight]

private theorem bitsOf_testBit {d n : ℕ} (h : n < 2 ^ d) :
    bitsOf (fun t : Fin d => n.testBit t.val) = n := by
  let x := (wordEquiv d).symm ⟨n,h⟩
  have hx : bitsOf x = n := bitsOf_word ⟨n,h⟩
  have he : (fun t : Fin d => n.testBit t.val) = x := by
    funext t
    rw [← hx, testBit_bitsOf]
  rw [he,hx]

private theorem weightPoly_at_root {R : Type} [CommRing R] (r : R) (F : FieldCode)
    (hp : 0 < F.1) (hchar : (F.1 : R) = 0)
    (hroot : r ^ F.2.length + evalCoeffs r F.2 = 0) (hn : 0 < F.2.length)
    (base : List ℕ) (d n : ℕ) (hfit : n < 2 ^ d) :
    (weightPoly F base d n).eval₂ (Nat.castRingHom R) r = evalCoeffs r base ^ n := by
  let φ := eval₂RingHom (Nat.castRingHom R) r
  change φ (weightPoly F base d n) = _
  rw [weightPoly, map_prod]
  have he (t : Fin d) :
      φ (if n.testBit t.val then digitPoly (poweredCoeffs F base t.val) else 1) =
          (evalCoeffs r base) ^ ((n.testBit t.val).toNat * 2 ^ t.val) := by
    cases n.testBit t.val <;> simp [ringHom_digitPoly, φ,
      eval_poweredCoeffs r F hp hchar hroot hn]
  rw [Finset.prod_congr rfl (fun t _ => he t), Finset.prod_pow_eq_pow_sum]
  have hs : (∑ t : Fin d, (n.testBit t.val).toNat * 2 ^ t.val) =
      bitsOf (fun t : Fin d => n.testBit t.val) := by
    unfold bitsOf
    apply Finset.sum_congr rfl
    intro t _
    cases hb : n.testBit t.val <;> simp [hb]
  rw [hs, bitsOf_testBit hfit]

/-- Test the canonical coefficient vector after reduction. -/
def reducedNonzero (F : FieldCode) (radix : ℕ) (digits : List Unit) (z : ℤ) : Bool :=
  !(reducePacked F radix digits z).all (· == 0)

@[fun_prop] theorem reducedNonzero_poly :
    PolyT (fun x : FieldCode × ℕ × List Unit × ℤ =>
      reducedNonzero x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold reducedNonzero
  fun_prop

theorem evalCoeffs_eq_zero_iff {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} [Fact (Irreducible f)]
    (xs : List ℕ) (hl : xs.length ≤ f.natDegree) (hc : ∀ a ∈ xs, a < p) :
    evalCoeffs (AdjoinRoot.root f) xs = 0 ↔ ∀ a ∈ xs, a = 0 := by
  constructor
  · intro h a ha
    have hmk : AdjoinRoot.mk f (digitPoly xs) = 0 := by
      rwa [ringHom_digitPoly, AdjoinRoot.mk_X]
    have hz : digitPoly (R := ZMod p) xs = 0 := by
      by_contra hn
      have hd := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hmk) hn
      have hb := natDegree_digitPoly (R := ZMod p) xs
      have hpos := DLP.natDegree_pos (f := f)
      omega
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    have he := congrArg (coeff · i.val) hz
    rw [coeff_digitPoly, coeff_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem i.isLt] at he
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
    by_contra hn
    exact (Nat.not_le_of_lt (hc _ ha)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  · intro h
    induction xs with
    | nil => simp [evalCoeffs]
    | cons a xs ih =>
      have ha := h a List.mem_cons_self
      have hxs := ih (by simp at hl; omega)
        (fun a ha => hc a (List.mem_cons_of_mem _ ha))
        (fun a ha => h a (List.mem_cons_of_mem _ ha))
      change (a : AdjoinRoot f) + AdjoinRoot.root f * evalCoeffs (AdjoinRoot.root f) xs = 0
      simp [ha, hxs]

theorem reducedNonzero_correct {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} [Fact (Irreducible f)]
    (F : FieldCode) (hp : F.1 = p) (hl : F.2.length = f.natDegree)
    (radix : ℕ) (digits : List Unit) (z : ℤ) :
    reducedNonzero F radix digits z =
      decide (evalCoeffs (AdjoinRoot.root f) (reducePacked F radix digits z) ≠ 0) := by
  let xs := reducePacked F radix digits z
  have hlen : xs.length ≤ f.natDegree :=
    (fieldMul_length_le F _ _).trans_eq hl
  have hcoeff : ∀ a ∈ xs, a < p := by
    have hp' : 0 < F.1 := hp.symm ▸ (Fact.out : p.Prime).pos
    intro a ha
    unfold xs reducePacked fieldMul at ha
    rw [List.foldl_reverse] at ha
    cases he : unpack radix z.natAbs digits with
    | nil => simp [he] at ha
    | cons d ds =>
      rw [he, List.foldr_cons, ite_eq_right hp'.ne'] at ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      exact hp ▸ (Nat.mod_lt _ hp')
  have hzero := evalCoeffs_eq_zero_iff xs hlen hcoeff
  unfold reducedNonzero
  change (!xs.all (· == 0)) = _
  by_cases h : evalCoeffs (AdjoinRoot.root f) xs = 0
  · have he : xs.all (· == 0) = true := by
      rw [List.all_eq_true]
      simpa using hzero.mp h
    simp [he, h, xs]
  · have he : xs.all (· == 0) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      apply h
      apply hzero.mpr
      simpa using List.all_eq_true.mp he
    change (!xs.all (· == 0)) = decide (evalCoeffs (AdjoinRoot.root f) xs ≠ 0)
    simp [he, h]

namespace Interval

variable {M : Type}

/-- A safe coefficient-sum budget for each power selected by a bit. -/
def coeffBudget (I : Interval M) : ℕ := 1 + I.field.2.length * I.field.1

def degreeBudget (I : Interval M) : ℕ := (3 * I.b) * I.field.2.length

/-- Pack all permitted digit products with the M4 coefficient and degree bounds. -/
noncomputable def packData (I : Interval M) (hp : 1 < I.field.1) (hn : 0 < I.field.2.length)
    (hu : I.upper ≤ I.limit) : PackData I.b (3*I.b) I.coeffBudget I.limit I.degreeBudget where
  pairs := (Ico I.lower I.upper) ×ˢ (range I.limit)
  W p := weightPoly I.field I.target I.b p.2 *
    weightPoly I.field I.inverse (2*I.b) (p.1*p.2)
  card_le := by
    rw [card_product, card_range, Nat.card_Ico]
    exact Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans hu)
  deg_le p _ := by
    have h₁ := weightPoly_degree I.field hp hn I.target I.b p.2
    have h₂ := weightPoly_degree I.field hp hn I.inverse (2*I.b) (p.1*p.2)
    refine natDegree_mul_le.trans ((Nat.add_le_add h₁ h₂).trans_eq ?_)
    unfold degreeBudget
    ring
  sum_le p _ := by
    rw [coeffSum_eq, Polynomial.eval_mul]
    have h₁ := weightPoly_eval_one I.field hp hn I.target I.b p.2
    have h₂ := weightPoly_eval_one I.field hp hn I.inverse (2*I.b) (p.1*p.2)
    exact (Nat.mul_le_mul h₁ h₂).trans_eq (by rw [← pow_add, show I.b + 2 * I.b = 3 * I.b by omega]; rfl)

theorem packedValue_eq_eval (I : Interval M) (hp : 1 < I.field.1) (hn : 0 < I.field.2.length)
    (hu : I.upper ≤ I.limit) :
    let D := I.packData hp hn hu
    I.packedValue = (( (∑ p ∈ D.pairs, D.W p).eval (2 ^ I.precision) : ℕ) : ℤ) := by
  dsimp only
  unfold packedValue packedZ
  rw [Polynomial.eval_finsetSum, Nat.cast_sum]
  rw [Fintype.sum_prod_type]
  have he : Ico I.lower I.upper = (range I.upper).filter (I.lower ≤ ·) := by
    ext i
    simp [and_comm]
  simp only [packData, sum_product, he, sum_filter, Polynomial.eval_mul, Nat.cast_mul, weightPoly_eval]
  let funAt (i : ℕ) := ∑ j : Fin I.limit, if I.lower ≤ i then
    numericWeight I.b j.val (packedOn I.field (2^I.precision) I.target) *
    numericWeight (2*I.b) (i*j.val) (packedOn I.field (2^I.precision) I.inverse) else 0
  change (∑ i : Fin I.upper, funAt i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  by_cases hi : I.lower ≤ i
  · simp only [funAt, ite_eq_left hi]
    exact Fin.sum_univ_eq_sum_range (fun j =>
      numericWeight I.b j (packedOn I.field (2^I.precision) I.target) *
      numericWeight (2*I.b) (i*j) (packedOn I.field (2^I.precision) I.inverse)) I.limit
  · simp [funAt, hi]

/-- Reduce the actual M5/M8 packed interval value. The roots and coordinates
agree with the field representation, and the radix uses the M4 precision. -/
theorem reduce_packedValue {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} [Fact (Irreducible f)]
    (I : Interval M) (hp : I.field.1 = p) (hn : 0 < I.field.2.length)
    (hroot : (AdjoinRoot.root f) ^ I.field.2.length + evalCoeffs (AdjoinRoot.root f) I.field.2 = 0)
    (hu : I.upper ≤ I.limit) (hlim : I.limit = ordBound p f) (hfit : I.limit < 2 ^ I.b)
    (hs : I.precision = packS I.b (3 * I.b) I.coeffBudget)
    (a h : AdjoinRoot f) (ht : evalCoeffs (AdjoinRoot.root f) I.target = h)
    (ha : evalCoeffs (AdjoinRoot.root f) I.inverse = a⁻¹) :
    evalCoeffs (AdjoinRoot.root f)
      (reducePacked I.field (2 ^ I.precision) (List.replicate (I.degreeBudget + 1) ()) I.packedValue) =
      intervalSum a h I.lower I.upper := by
  have hp' : 1 < I.field.1 := hp.symm ▸ (Fact.out : p.Prime).one_lt
  have hc : (I.field.1 : AdjoinRoot f) = 0 := by rw [hp]; exact char_eq
  have hradix : 2 ^ I.precision = packR I.b (3 * I.b) I.coeffBudget := by rw [packR, hs]
  rw [I.packedValue_eq_eval hp' hn hu]
  rw [hradix, reducePackData_correct _ I.field (by omega) hc hroot hn
    (by unfold coeffBudget; omega) hfit (I.packData hp' hn hu)]
  dsimp only [packData]
  let φ := eval₂RingHom (Nat.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
  change φ (∑ p ∈ (Ico I.lower I.upper) ×ˢ range I.limit, _) = _
  rw [map_sum, sum_product]
  unfold intervalSum
  rw [← hlim]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hi' := (Finset.mem_Ico.mp hi).2.trans_le hu
  have hj' := Finset.mem_range.mp hj
  have hprod : i*j < 2 ^ (2*I.b) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (hi'.trans hfit) (hj'.trans hfit)
  rw [map_mul]
  change (weightPoly I.field I.target I.b j).eval₂ _ _ *
      (weightPoly I.field I.inverse (2*I.b) (i*j)).eval₂ _ _ = _
  rw [weightPoly_at_root _ _ (by omega) hc hroot hn _ _ _ (hj'.trans hfit),
    weightPoly_at_root _ _ (by omega) hc hroot hn _ _ _ hprod, ht, ha]

/-- The decoder returns the exact zero test needed by the doubling and
bisection controller. -/
theorem nonzero_packedValue {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} [Fact (Irreducible f)]
    (I : Interval M) (hp : I.field.1 = p) (hl : I.field.2.length = f.natDegree)
    (hroot : (AdjoinRoot.root f) ^ I.field.2.length + evalCoeffs (AdjoinRoot.root f) I.field.2 = 0)
    (hu : I.upper ≤ I.limit) (hlim : I.limit = ordBound p f) (hfit : I.limit < 2 ^ I.b)
    (hs : I.precision = packS I.b (3 * I.b) I.coeffBudget)
    (a h : AdjoinRoot f) (ht : evalCoeffs (AdjoinRoot.root f) I.target = h)
    (ha : evalCoeffs (AdjoinRoot.root f) I.inverse = a⁻¹) :
    reducedNonzero I.field (2 ^ I.precision) (List.replicate (I.degreeBudget + 1) ()) I.packedValue =
      decide (intervalSum a h I.lower I.upper ≠ 0) := by
  have hn : 0 < I.field.2.length := hl.symm ▸ DLP.natDegree_pos (f := f)
  rw [reducedNonzero_correct I.field hp hl, I.reduce_packedValue hp hn hroot hu hlim hfit hs a h ht ha]

end Interval
end DLP.Algorithm
