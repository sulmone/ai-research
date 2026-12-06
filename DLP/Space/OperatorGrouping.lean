module

public import DLP.Space.Coefficient
public import GeneralPieces.Ring.OpFacts

@[expose] public section

namespace DLP.Space

open Finset MvPolynomial
open AppHalfPieces GeneralPieces GeneralPieces.Ring
open ClauseBound.Boson (win tup)

private theorem sum_by_selections {ι J : Type} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] (a : J → ι → ℤ) (f : (ι →₀ ℕ) → ℚ) :
    (∑ pick : J → ι, ((∏ j, a j (pick j) : ℤ) : ℚ) * f (selectedExponent pick)) =
      ∑ d ∈ univ.image (selectedExponent (ι := ι) (J := J)),
        (((∏ j, ∑ i, C (a j i) * X i : MvPolynomial ι ℤ).coeff d : ℤ) : ℚ) * f d := by
  classical
  simp_rw [coeff_linear_selections, Int.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun pick _ => ?_
  rw [sum_eq_single (selectedExponent pick)]
  · simp
  · intro d _ hd
    rw [ite_eq_right (Ne.symm hd)]
    simp
  · intro h
    exact (h (mem_image_of_mem _ (mem_univ _))).elim

/-- The possible signed modes in the finite version of (47). -/
abbrev Mode (M : ℕ) := ↥(win M)

private def tupleOf {M n : ℕ} (pick : Fin n → Mode M) : List ℤ :=
  List.ofFn fun i => (pick i).val

private theorem sum_tuples {M n : ℕ} (f : List ℤ → ℚ) :
    (∑ pick : Fin n → Mode M, f (tupleOf pick)) = ∑ ks ∈ tup M n, f ks := by
  classical
  refine sum_bij (fun pick _ => tupleOf pick) (fun pick _ => ?_) ?_ ?_ (fun _ _ => rfl)
  · apply ClauseBound.Boson.Text.mem_tup.mpr
    refine ⟨List.length_ofFn, fun k hk => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    exact ClauseBound.Boson.Text.mem_win.mp (pick i).property
  · intro x _ y _ h
    funext i
    apply Subtype.ext
    have he := congrArg (fun ks : List ℤ => ks.getD i.val 0) h
    have hi : i.val < (List.ofFn fun j => (x j : ℤ)).length := by simp
    have hj : i.val < (List.ofFn fun j => (y j : ℤ)).length := by simp
    simpa only [tupleOf, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
      List.getElem_ofFn] using he
  · intro ks hk
    obtain ⟨hl, hw⟩ := ClauseBound.Boson.Text.mem_tup.mp hk
    let pick (i : Fin n) : Mode M :=
      ⟨ks[i.val]'(by simp [hl]),
        ClauseBound.Boson.Text.mem_win.mpr (hw _ (List.getElem_mem _))⟩
    refine ⟨pick, mem_univ _, ?_⟩
    apply List.ext_getElem
    · simp [tupleOf, hl]
    · intro i hi hj
      simp [tupleOf, pick]

private theorem tuple_perm {M n : ℕ} (pick : Fin n → Mode M) (d : Mode M →₀ ℕ)
    (hd : selectedExponent pick = d) :
    (tupleOf pick).Perm ((d.toMultiset.map Subtype.val).sort) := by
  classical
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq]
  have haux (n : ℕ) (pick : Fin n → Mode M) :
      (List.ofFn pick : Multiset (Mode M)) = ∑ j, ({pick j} : Multiset (Mode M)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, Fin.sum_univ_succ, ← ih (fun i => pick i.succ)]
      rfl
  have hMS : (List.ofFn pick : Multiset (Mode M)).toFinsupp = selectedExponent pick := by
    rw [haux, map_sum]
    simp [selectedExponent]
  have h := congrArg Finsupp.toMultiset (hMS.trans hd)
  rw [Multiset.toFinsupp_toMultiset] at h
  have hm := congrArg (Multiset.map (Subtype.val : Mode M → ℤ)) h
  simpa only [Multiset.map_coe, List.map_ofFn, Function.comp_def, tupleOf] using hm

private theorem zipWith_ofFn_same {a b c : Type} (f : a → b → c) (n : ℕ)
    (x : Fin n → a) (y : Fin n → b) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.zipWith_cons_cons]
    rw [ih]

private theorem tuple_wt (μ : List ℕ+) {M : ℕ} (pick : Fin μ.length → Mode M) :
    wtQ μ (tupleOf pick) = ∏ j : Fin μ.length,
      Ring.choose (-(pick j).val - 1) ((μ[j.val] : ℕ) - 1) := by
  rw [GeneralPieces.Ring.wtQ_eq]
  unfold ClauseBound.Boson.wt tupleOf
  have hm : toL μ = List.ofFn (fun i : Fin μ.length => (μ[i.val] : ℕ)) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := μ)]
    simp [toL]
  rw [hm, zipWith_ofFn_same, List.prod_ofFn]

/-- The coefficients of the linear forms that encode signed assignments in display (47). -/
noncomputable def modePolynomial (μ : List ℕ+) (M : ℕ) : MvPolynomial (Mode M) ℤ :=
  ∏ j : Fin μ.length, ∑ k : Mode M,
    C (Ring.choose (-k.val - 1) ((μ[j.val] : ℕ) - 1)) * X k

/-- Evaluate a list of differentiations on a monomial. The accumulator contains
the scalar and the remaining partition. -/
def applyDerivatives (ks : List ℤ) (σ : Ptn) : ℤ × Ptn :=
  ks.foldr (fun k state => (state.1 * (k * state.2.count (pn k)), state.2.erase (pn k))) (1, σ)

private theorem fold_derivative (ks : List ℤ) (hks : ∀ k ∈ ks, 0 < k) (σ : Ptn) :
    ks.foldr nabla (tpow σ) = ((applyDerivatives ks σ).1 : ℚ) •
      tpow (applyDerivatives ks σ).2 := by
  induction ks with
  | nil => simp [applyDerivatives]
  | cons k ks ih =>
    simp only [List.foldr_cons, applyDerivatives] at *
    have hk := hks k (List.mem_cons_self ..)
    rw [ih (fun t ht => hks t (List.mem_cons_of_mem _ ht)), nabla_smul, nabla_pos_tpow hk, smul_smul]
    push_cast
    rfl

private theorem fold_creation (ks : List ℤ) (hks : ∀ k ∈ ks, k < 0) (σ : Ptn) :
    ks.foldr nabla (tpow σ) = tpow ((ks.map pn : Ptn) + σ) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldr_cons, nabla_neg (hks k (List.mem_cons_self ..)),
      ih (fun t ht => hks t (List.mem_cons_of_mem _ ht))]
    have he : ((k :: ks).map pn : Ptn) = {(pn k)} + (ks.map pn : Ptn) := rfl
    rw [he, add_assoc]
    unfold tpow
    rw [X, monomial_mul_monomial, one_mul]
    simp only [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

/-- Once a signed tuple has been specified, its normal action needs only one
partition and a scalar while the derivatives are applied. -/
def normalTupleCoefficient (π σ : Ptn) (ks : List ℤ) : ℤ :=
  let state := applyDerivatives (ks.filter (0 < ·)) σ
  if π = (List.map pn (ks.filter (· < 0)) : Ptn) + state.2 then state.1 else 0

theorem normalTupleCoefficient_eq (π σ : Ptn) (ks : List ℤ) :
    (normalTupleCoefficient π σ ks : ℚ) = AppHalfPieces.coef π (nordQ ks (tpow σ)) := by
  unfold nordQ
  rw [fold_derivative _ (fun k hk => by simpa using (List.mem_filter.mp hk).2),
    foldr_nabla_smul, fold_creation _ (fun k hk => by simpa using (List.mem_filter.mp hk).2),
    coef_smul, coef_tpow]
  unfold normalTupleCoefficient
  split <;> simp_all

private theorem derivative_residual (ks : List ℤ) (σ : Ptn)
    (h : (applyDerivatives ks σ).1 ≠ 0) :
    (ks.map pn : Ptn) + (applyDerivatives ks σ).2 = σ := by
  induction ks with
  | nil => simp [applyDerivatives]
  | cons k ks ih =>
    let s := applyDerivatives ks σ
    change s.1 * (k * s.2.count (pn k)) ≠ 0 at h
    have hs : s.1 ≠ 0 := (mul_ne_zero_iff.mp h).1
    have hk : pn k ∈ s.2 := by
      by_contra hk
      have he := Multiset.count_eq_zero_of_notMem hk
      simp [he] at h
    change ({pn k} + (ks.map pn : Ptn)) + s.2.erase (pn k) = σ
    calc
      _ = (ks.map pn : Ptn) + ({pn k} + s.2.erase (pn k)) := by ac_rfl
      _ = (ks.map pn : Ptn) + s.2 := by rw [Multiset.singleton_add, Multiset.cons_erase hk]
      _ = σ := ih hs

/-- A contributing tuple removes a subpartition of the source and creates a
subpartition of the target. The same partition remains after each removal. -/
theorem normalTuple_subpartitions {π σ : Ptn} {ks : List ℤ}
    (h : normalTupleCoefficient π σ ks ≠ 0) :
    ∃ residual : Ptn,
      ((ks.filter (0 < ·)).map pn : Ptn) + residual = σ ∧
      ((ks.filter (· < 0)).map pn : Ptn) + residual = π := by
  unfold normalTupleCoefficient at h
  dsimp only at h
  split at h
  · rename_i he
    exact ⟨_, derivative_residual _ _ h, he.symm⟩
  · exact False.elim (h rfl)

noncomputable def normalModeEntry {M : ℕ} (π σ : AppHalfPieces.Ptn)
    (r : ℤ) (d : Mode M →₀ ℕ) : ℚ :=
  let ks := (d.toMultiset.map Subtype.val).sort
  if ks.sum = -r then AppHalfPieces.coef π (nordQ ks (tpow σ)) else 0

/-- Display (47) grouped by signed mode multiplicities. Within each group the
normal-ordered factor is constant, and its signed weight is one linear-product coefficient. -/
theorem opMon_grouped (μ : List ℕ+) (r : ℤ) (π σ : AppHalfPieces.Ptn) (M : ℕ)
    (hM : (AppHalfPieces.wt σ : ℤ) + |r| ≤ M) :
    AppHalfPieces.coef π (opMon μ r (tpow σ)) =
      ∑ d ∈ univ.image (selectedExponent (ι := Mode M) (J := Fin μ.length)),
        (((modePolynomial μ M).coeff d : ℤ) : ℚ) * normalModeEntry π σ r d := by
  classical
  rw [GeneralPieces.Ring.opMon_eq_sum μ r σ M hM]
  unfold AppHalfPieces.coef at *
  rw [coeff_sum, sum_filter, ← sum_tuples]
  unfold modePolynomial
  rw [← sum_by_selections]
  refine sum_congr rfl fun pick _ => ?_
  have hp := tuple_perm pick _ rfl
  have hsum := hp.sum_eq
  unfold normalModeEntry
  dsimp only
  rw [← hsum]
  split_ifs with h
  · rw [GeneralPieces.Ring.term_eq, GeneralPieces.Ring.nordQ_perm hp, tuple_wt]
    simp [AppHalfPieces.coef]
  · simp

end DLP.Space
