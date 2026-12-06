module

public import DLP.Space.HalfPieceMachine
public import DLP.Space.ModeEvaluatorSpec
public import ClauseBound.Rec.Window

@[expose] public section

namespace DLP.Space

open Groundwork Groundwork.Prog Finset MvPolynomial AppHalfPieces
open GeneralPieces (ptn toPNats toN)
open GeneralPieces.Ring ClauseBound.Inst.Half ClauseBound.Inst.Rec

private def posPart (h : ℕ) : Fin h ↪ ℕ+ :=
  ⟨fun i => ⟨i.val + 1, Nat.succ_pos _⟩, fun _ _ e => Fin.ext (Nat.succ.inj (congrArg Subtype.val e))⟩

private theorem posPart_eq (h : ℕ) (i : Fin h) :
    posPart h i = (i.val + 1).toPNat' := by
  apply Subtype.ext
  exact (PNat.toPNat'_coe (Nat.succ_pos _)).symm

def familyCoefficientInput (h : ℕ) (ξ ν : List ℕ) : DifferenceInput :=
  encodeCoefficient (familyPowers h ν) (familyRows h ξ)

private def familyIndex (h : ℕ) (ξ ν : List ℕ) :
    Fin (familyCoefficientInput h ξ ν).1.length ↪ ℕ+ :=
  (finCongr ((encodeCoefficient_width _ _).trans (by simp [familyPowers]))).toEmbedding.trans (posPart h)

private theorem familyIndex_val (h : ℕ) (ξ ν : List ℕ)
    (i : Fin (familyCoefficientInput h ξ ν).1.length) :
    ((familyIndex h ξ ν i : ℕ+) : ℕ) = i.val + 1 := rfl

private theorem familyExponent_eq (h : ℕ) (ξ ν : List ℕ)
    (hν : ∀ n ∈ ν, 0 < n ∧ n ≤ h) :
    (targetExponent (familyCoefficientInput h ξ ν)).embDomain (familyIndex h ξ ν) =
      (ptn ν).toFinsupp := by
  classical
  let p := familyCoefficientInput h ξ ν
  let e := familyIndex h ξ ν
  have hw : p.1.length = h := (encodeCoefficient_width _ _).trans (by simp [familyPowers])
  ext k
  by_cases hk : (k : ℕ) ≤ h
  · let j : Fin p.1.length := ⟨(k : ℕ) - 1, by rw [hw]; have := k.pos; omega⟩
    have he : e j = k := by
      apply Subtype.ext
      have hk0 : 0 < (k : ℕ) := k.pos
      change (k : ℕ) - 1 + 1 = _
      exact Nat.sub_add_cancel hk0
    rw [← he, Finsupp.embDomain_apply_self]
    have heg : targetExponent p j = (familyPowers h ν).getD j.val 0 :=
      targetExponent_encode (familyPowers h ν) (familyRows h ξ) j
    rw [heg, familyPowers, getD_map_range _ _ (j.isLt.trans_le hw.le),
      Multiset.toFinsupp_apply, he, ← count_toN, GeneralPieces.Half.toN_ptn (fun n hn => (hν n hn).1),
      Multiset.coe_count]
    congr 1
    have hk0 : 0 < (k : ℕ) := k.pos
    change (k : ℕ) - 1 + 1 = _
    exact Nat.sub_add_cancel hk0
  · have he : k ∉ Set.range e := by
      rintro ⟨j, rfl⟩
      exact hk (by
        change j.val + 1 ≤ h
        exact j.isLt.trans_le hw.le)
    rw [Finsupp.embDomain_of_notMem_range e _ k he, Multiset.toFinsupp_apply]
    rw [← count_toN, GeneralPieces.Half.toN_ptn (fun n hn => (hν n hn).1), Multiset.coe_count]
    exact (List.count_eq_zero_of_not_mem (fun hn => hk (hν _ hn).2)).symm

private theorem signedUnit_eq (n : ℕ) : (sgnZ (n : ℤ) : ℚ) = (-1 : ℚ) ^ n := by
  rw [sgnZ_eq, ClauseBound.Rec.ite_even_natCast]
  push_cast
  rfl

private theorem familyRow_eq (h : ℕ) (ξ ν : List ℕ) {n : ℕ}
    (hn : 0 < n) (hnh : n ≤ h) :
    let p := familyCoefficientInput h ξ ν
    let e := familyIndex h ξ ν
    let f := Int.castRingHom ℚ
    rename e (MvPolynomial.map f (∑ i : Fin p.1.length,
      C (((List.range h).map fun j => sgnZ ((n - 1 : ℕ) : ℤ) *
        chooseZ (n : ℤ) (j + 1)).getD i.val 0) * X i)) =
      (-1 : ℚ) ^ (n - 1) • y n.toPNat' := by
  intro p e f
  have hw : p.1.length = h := (encodeCoefficient_width _ _).trans (by simp [familyPowers])
  simp only [map_sum, map_mul, map_C, map_X, rename_C, rename_X]
  let term (j : ℕ) : V :=
    (-1 : ℚ) ^ (n - 1) • ((n.choose (j + 1) : ℚ) • X (j + 1).toPNat')
  have he : (∑ i : Fin p.1.length,
      C (f (((List.range h).map fun j => sgnZ ((n - 1 : ℕ) : ℤ) *
        chooseZ (n : ℤ) (j + 1)).getD i.val 0)) * X (e i)) = ∑ j ∈ range h, term j := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv (finCongr hw)
    intro i
    have hi := i.isLt.trans_le hw.le
    have hei : e i = (i.val + 1).toPNat' := by
      apply Subtype.ext
      exact (familyIndex_val h ξ ν i).trans (PNat.toPNat'_coe (Nat.succ_pos _)).symm
    rw [getD_map_range _ _ hi]
    change C ((sgnZ ((n - 1 : ℕ) : ℤ) * chooseZ (n : ℤ) (i.val + 1) : ℤ) : ℚ) * X (e i) = _
    rw [Int.cast_mul,
      chooseZ_eq, Ring.choose_natCast, Int.cast_natCast, signedUnit_eq, hei]
    simp only [term, smul_eq_C_mul, map_mul, mul_assoc]
    rfl
  rw [he, y, PNat.toPNat'_coe hn, Finset.smul_sum]
  have hs : (∑ j ∈ range n, term j) =
      ∑ j ∈ Icc 1 n, (-1 : ℚ) ^ (n - 1) • (n.choose j : ℚ) • X j.toPNat' := by
    refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      exact mem_Icc.mpr ⟨by omega, mem_range.mp hj⟩
    · intro j _ k _ e
      omega
    · intro j hj
      obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
      exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
  rw [← hs]
  symm
  refine sum_subset (range_subset_range.mpr hnh) fun j _ hj => ?_
  have hnj : n < j + 1 := by
    have := mt mem_range.mpr hj
    omega
  simp [term, Nat.choose_eq_zero_of_lt hnj]

/-- The explicit linear forms supplied to finite differences have the
coefficient of the requested monomial in the original family `aFam`. -/
theorem familyCoefficient_eq (h : ℕ) (ξ ν : List ℕ)
    (hξ : ∀ n ∈ ξ, 0 < n ∧ n ≤ h) (hν : ∀ n ∈ ν, 0 < n ∧ n ≤ h) :
    (((formProduct (familyCoefficientInput h ξ ν)).coeff
      (targetExponent (familyCoefficientInput h ξ ν)) : ℤ) : ℚ) = coef (ptn ν) (aFam (ptn ξ)) := by
  classical
  let p := familyCoefficientInput h ξ ν
  let e := familyIndex h ξ ν
  let f := Int.castRingHom ℚ
  change f ((formProduct p).coeff (targetExponent p)) = _
  rw [← coeff_map f, ← coeff_rename_embDomain e,
    familyExponent_eq h ξ ν hν]
  unfold coef
  refine congrArg (fun q : MvPolynomial ℕ+ ℚ => q.coeff (ptn ν).toFinsupp) ?_
  let row (n : ℕ) : MvPolynomial (Fin p.1.length) ℤ := ∑ i,
    C (((List.range h).map fun j => sgnZ ((n - 1 : ℕ) : ℤ) *
      chooseZ (n : ℤ) (j + 1)).getD i.val 0) * X i
  have hp : formProduct p = (ξ.map row).prod := by
    simp only [formProduct, coefficientRows, p, familyCoefficientInput, encodeCoefficient,
      familyRows, List.map_map, Function.comp_def, row]
  rw [hp, map_list_prod (MvPolynomial.map f), map_list_prod (rename (R := ℚ) e)]
  unfold aFam ptn toPNats
  simp only [Multiset.map_coe, Multiset.prod_coe, List.map_map, Function.comp_def]
  refine congrArg List.prod (List.map_congr_left fun n hn => ?_)
  have he := familyRow_eq h ξ ν (hξ n hn).1 (hξ n hn).2
  simpa only [PNat.toPNat'_coe (hξ n hn).1] using he

/-- A coefficient query for the linear product uses a subpartition grid,
so its number of finite-difference points is single-exponential. -/
theorem familyRadix_halfPieces_time :
    ∃ c, ∀ lam, 1 ≤ lam → ∀ h (ν : List ℕ), ClauseBound.Boson.Pos ν →
      ν.sum ≤ 4 * hOf lam → gridRadix (familyPowers h ν) ≤ 2 ^ (c * lam) := by
  obtain ⟨c, hc⟩ := modeRadix_halfPieces_time
  refine ⟨c, fun lam hlam h ν hpos hsum => ?_⟩
  let a : ModeInput := (List.replicate h (), [], 0, [], ν)
  have hN := hc lam hlam a (by simp [a, ClauseBound.Boson.Pos]) hpos (by simp [a]) hsum
  have he : modeBounds a = familyPowers h ν ++ ((List.range h).map (h + ·)).map (fun _ => 0) := by
    have hsplit : List.range (2 * h) = List.range h ++ (List.range h).map (h + ·) := by
      rw [two_mul, List.range_add]
    simp only [modeBounds, modeWindow, a, List.length_replicate, List.map_map,
      Function.comp_def, hsplit, List.map_append, familyPowers]
    congr 1
    · apply List.map_congr_left
      intro i hi
      have hil := List.mem_range.mp hi
      simp [modeAt, hil, show (0 : ℤ) < (i : ℤ) + 1 by omega,
        show ((i : ℤ) + 1).natAbs = i + 1 by omega]
    · apply List.map_congr_left
      intro i hi
      have hil : h ≤ h + i := Nat.le_add_right _ _
      simp [modeAt, Nat.not_lt.mpr hil, show ¬ (1 : ℤ) < -(i : ℤ) by omega]
  rw [he] at hN
  refine le_trans ?_ hN
  simp [gridRadix, Function.comp_def, List.map_const']

end DLP.Space
