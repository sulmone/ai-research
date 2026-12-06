module

public import DLP.Space.ModeEvaluator
public import PiecesCounted.PaddedData

@[expose] public section

set_option maxHeartbeats 1000000

namespace DLP.Space

open Finset MvPolynomial AppHalfPieces Groundwork Groundwork.Prog
open GeneralPieces (ptn toPNats)
open GeneralPieces.Ring ClauseBound.Inst.Half ClauseBound.Inst.Rec

theorem modeValue_mem {M : ℕ} (i : Fin (2 * M)) :
    modeAt M i.val ∈ ClauseBound.Boson.win M := by
  apply ClauseBound.Boson.Text.mem_win.mpr
  have hi := i.isLt
  unfold modeAt
  split <;> omega

/-- A fixed, explicit order on the variables of the signed-mode polynomial. -/
noncomputable def modeEquiv (M : ℕ) : Fin (2 * M) ≃ Mode M :=
  Equiv.ofBijective (fun i => ⟨modeAt M i.val, modeValue_mem i⟩) (by
    constructor
    · intro i j h
      have e := congrArg Subtype.val h
      change modeAt M i.val = modeAt M j.val at e
      apply Fin.ext
      unfold modeAt at e
      split_ifs at e <;> omega
    · intro k
      have hk := ClauseBound.Boson.Text.mem_win.mp k.property
      by_cases hkpos : 0 < k.val
      · refine ⟨⟨k.val.toNat - 1, by omega⟩, Subtype.ext ?_⟩
        change modeAt M (k.val.toNat - 1) = k.val
        rw [modeAt, ite_eq_left (by omega)]
        omega
      · refine ⟨⟨M + k.val.natAbs - 1, by omega⟩, Subtype.ext ?_⟩
        change modeAt M (M + k.val.natAbs - 1) = k.val
        rw [modeAt, ite_eq_right (by omega)]
        omega)

theorem modeEquiv_val (M : ℕ) (i : Fin (2 * M)) :
    (modeEquiv M i).val = modeAt M i.val := rfl

theorem modeBounds_length (a : ModeInput) : (modeBounds a).length = 2 * a.1.length := by
  simp [modeBounds, modeWindow]

private noncomputable def boundsEquiv (a : ModeInput) : Fin (modeBounds a).length ≃ Mode a.1.length :=
  (finCongr (modeBounds_length a)).trans (modeEquiv a.1.length)

private theorem modeBounds_getD (a : ModeInput) (i : Fin (modeBounds a).length)
    (hπ : ClauseBound.Boson.Pos a.2.2.2.1) (hσ : ClauseBound.Boson.Pos a.2.2.2.2) :
    (modeBounds a).getD i.val 0 =
      modeCap (ptn a.2.2.2.1) (ptn a.2.2.2.2) (boundsEquiv a i) := by
  have hi := i.isLt.trans_le (modeBounds_length a).le
  have hk := (ClauseBound.Boson.Text.mem_win.mp (boundsEquiv a i).property).1
  change modeAt a.1.length i.val ≠ 0 at hk
  let index := i.val
  change (modeBounds a).getD index 0 = if 0 < modeAt a.1.length index then
    (ptn a.2.2.2.2).count (pn (modeAt a.1.length index))
    else (ptn a.2.2.2.1).count (pn (modeAt a.1.length index))
  unfold modeBounds modeWindow
  rw [List.map_map, getD_map_range _ _ (show index < _ from hi)]
  rw [Function.comp_apply]
  split_ifs
  · rw [← count_toN, GeneralPieces.Half.toN_ptn hσ, pn_coe hk, Multiset.coe_count]
  · rw [← count_toN, GeneralPieces.Half.toN_ptn hπ, pn_coe hk, Multiset.coe_count]

/-- The actual mixed-radix loop length equals the bounded mode-grid size. -/
theorem modeRadix_eq (a : ModeInput) (hπ : ClauseBound.Boson.Pos a.2.2.2.1)
    (hσ : ClauseBound.Boson.Pos a.2.2.2.2) :
    gridRadix (modeBounds a) =
      (differenceGrid (modeCap (M := a.1.length) (ptn a.2.2.2.1) (ptn a.2.2.2.2))).card := by
  rw [gridRadix_eq, differenceGrid_card]
  exact Fintype.prod_equiv (boundsEquiv a) _ _ (fun i =>
    congrArg (· + 1) (modeBounds_getD a i hπ hσ))

/-- The executable outer counter has an absolute single-exponential bound
for the Appendix B source and target partitions. -/
theorem modeRadix_halfPieces_time :
    ∃ c, ∀ lam, 1 ≤ lam → ∀ a : ModeInput,
      ClauseBound.Boson.Pos a.2.2.2.1 → ClauseBound.Boson.Pos a.2.2.2.2 →
      a.2.2.2.1.sum ≤ 4 * hOf lam → a.2.2.2.2.sum ≤ 4 * hOf lam →
      gridRadix (modeBounds a) ≤ 2 ^ (c * lam) := by
  obtain ⟨c, hc⟩ := modeGrid_halfPieces_time
  refine ⟨c, fun lam hlam a hπ hσ hwπ hwσ => ?_⟩
  rw [modeRadix_eq a hπ hσ]
  exact hc lam a.1.length _ _ hlam
    ((GeneralPieces.Half.wt_ptn hπ).trans_le hwπ) ((GeneralPieces.Half.wt_ptn hσ).trans_le hwσ)

private theorem sum_selectedExponent {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]
    (pick : J → ι) : (∑ i, selectedExponent pick i) = Fintype.card J := by
  classical
  unfold selectedExponent
  simp_rw [Finsupp.finsetSum_apply]
  rw [sum_comm]
  simp [Finsupp.single_apply]

private theorem degree_of_formProduct (p : DifferenceInput)
    (hne : (∑ i, targetExponent p i) ≠ p.2.length) :
    (formProduct p).coeff (targetExponent p) = 0 := by
  classical
  unfold formProduct
  have H : ((coefficientRows p).map fun a => ∑ i, C (a i) * X i).prod =
      ∏ j : Fin p.2.length, ∑ i, C (p.2[j.val].getD i.val 0) * X i := by
    rw [← List.prod_ofFn]
    apply congrArg List.prod
    unfold coefficientRows
    rw [List.map_map]
    apply List.ext_getElem <;> simp
  rw [H, coeff_linear_selections]
  refine sum_eq_zero fun pick _ => ite_eq_right fun h => hne ?_
  rw [← h, sum_selectedExponent, Fintype.card_fin]

/-- The degree check is exact, and the two branches use polynomial room in
the explicit coefficient input. -/
theorem homogeneousCoefficient_runs :
    ∃ R, PB R ∧ Monotone R ∧ ∀ p : DifferenceInput,
      homogeneousCoefficient.Runs p (2 * gridCount (targetExponent p) + 2) (R (size p))
        ((formProduct p).coeff (targetExponent p)) := by
  obtain ⟨r, hr, hrun⟩ := coefficientMachine_runs
  obtain ⟨c, hc⟩ := hr
  let R n := c * (n + 1) ^ c + n + 3
  refine ⟨R, ((PB.mono_bound c).1.add PB.id').add (PB.const 3),
    fun _ _ h => Nat.add_le_add_right (Nat.add_le_add ((PB.mono_bound c).2 h) h) _, ?_⟩
  intro p
  let b (q : DifferenceInput) := decide ((q.1.map List.length).sum = q.2.length)
  let M := Stepped.const (α := DifferenceInput) (0 : ℤ)
  change (Stepped.ite b coefficientMachine M).Runs _ _ _ _
  have hs : (p.1.map List.length).sum = ∑ i, targetExponent p i := by
    have he := encodeCoefficient_degree (p.1.map List.length) p.2
    have hp : encodeCoefficient (p.1.map List.length) p.2 = p := by
      apply Prod.ext
      · simp only [encodeCoefficient, List.map_map, Function.comp_def, PiecesCounted.units_eq]
        exact List.map_id _
      · rfl
    rw [hp] at he
    exact he.symm
  by_cases h : (∑ i, targetExponent p i) = p.2.length
  · exact (Stepped.ite_runs_true (N := M) (show b p = true by simp [b, hs, h])
      (hrun p h.ge)).mono le_rfl (by
      change r (size p) + 1 ≤ c * (size p + 1) ^ c + size p + 3
      have := hc (size p)
      omega)
  · have hz := degree_of_formProduct p h
    rw [hz]
    exact (Stepped.ite_runs_false (M := coefficientMachine) (show b p = false by simp [b, hs, h])
      (Stepped.const_runs (0 : ℤ) p)).mono (by omega) (by
      change max (size p) 1 + 1 + 1 ≤ R (size p)
      dsimp [R]
      omega)

def modeCoefficientInput (a : ModeInput) (j : ℕ) : DifferenceInput :=
  encodeCoefficient (modePowers a j) (modeRows a)

private noncomputable def coefficientEquiv (a : ModeInput) (j : ℕ) :
    Fin (modeCoefficientInput a j).1.length ≃ Mode a.1.length :=
  (finCongr ((encodeCoefficient_width _ _).trans (gridDigits_length _ _))).trans (boundsEquiv a)

private noncomputable def modeExponent (a : ModeInput) (j : ℕ) : Mode a.1.length →₀ ℕ :=
  (targetExponent (modeCoefficientInput a j)).embDomain (coefficientEquiv a j).toEmbedding

private theorem coefficientEquiv_val (a : ModeInput) (j : ℕ)
    (i : Fin (modeCoefficientInput a j).1.length) :
    (coefficientEquiv a j i).val = modeAt a.1.length i.val := rfl

private theorem coeff_rename_mode (a : ModeInput) (j : ℕ)
    (hm : ∀ n ∈ a.2.1, 0 < n ∧ n ≤ a.1.length) :
    (formProduct (modeCoefficientInput a j)).coeff (targetExponent (modeCoefficientInput a j)) =
      (modePolynomial (toPNats a.2.1) a.1.length).coeff (modeExponent a j) := by
  classical
  let p := modeCoefficientInput a j
  let e := coefficientEquiv a j
  have hrow (n : ℕ) (hn : n ∈ a.2.1) :
      MvPolynomial.rename e (∑ i : Fin p.1.length,
        C (((modeWindow a.1.length).map fun k => chooseZ (-k - 1) (min n a.1.length - 1)).getD i.val 0) * X i) =
        ∑ k : Mode a.1.length, C (Ring.choose (-k.val - 1) ((n.toPNat' : ℕ) - 1)) * X k := by
    simp only [map_sum, map_mul, rename_C, rename_X]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hi : i.val < 2 * a.1.length := i.isLt.trans_le
      (((encodeCoefficient_width _ _).trans (gridDigits_length _ _)).trans (modeBounds_length a)).le
    unfold modeWindow
    rw [List.map_map, getD_map_range _ _ hi, Function.comp_apply, chooseZ_eq,
      min_eq_left (hm n hn).2, PNat.toPNat'_coe (hm n hn).1]
    rfl
  rw [← coeff_rename_embDomain e.toEmbedding]
  refine congrArg (fun q : MvPolynomial (Mode a.1.length) ℤ => q.coeff (modeExponent a j)) ?_
  unfold modePolynomial
  rw [← List.prod_ofFn]
  change MvPolynomial.rename e (formProduct p) =
    (List.ofFn fun k : Fin (toPNats a.2.1).length =>
      ∑ i : Mode a.1.length, C (Ring.choose (-i.val - 1) (((toPNats a.2.1)[k.val] : ℕ) - 1)) * X i).prod
  rw [show (List.ofFn fun k : Fin (toPNats a.2.1).length =>
      ∑ i : Mode a.1.length, C (Ring.choose (-i.val - 1) (((toPNats a.2.1)[k.val] : ℕ) - 1)) * X i) =
      (toPNats a.2.1).map (fun n : ℕ+ => ∑ i : Mode a.1.length, C (Ring.choose (-i.val - 1) ((n : ℕ) - 1)) * X i) by
        apply List.ext_getElem <;> simp]
  let row (n : ℕ) : MvPolynomial (Fin p.1.length) ℤ := ∑ i,
    C (((modeWindow a.1.length).map fun k => chooseZ (-k - 1) (min n a.1.length - 1)).getD i.val 0) * X i
  have hfp : formProduct p = (a.2.1.map row).prod := by
    simp only [formProduct, coefficientRows, p, modeCoefficientInput, encodeCoefficient,
      modeRows, List.map_map, Function.comp_def, row]
  rw [hfp, map_list_prod (MvPolynomial.rename (R := ℤ) e), List.map_map]
  simp only [toPNats, List.map_map, Function.comp_def]
  refine congrArg List.prod (List.map_congr_left fun n hn => ?_)
  exact hrow n hn

private theorem modePowers_count (a : ModeInput) (j : ℕ) (i : Fin (2 * a.1.length)) :
    (modePowers a j).getD i.val 0 = modeExponent a j (modeEquiv a.1.length i) := by
  have hw : (modeCoefficientInput a j).1.length = 2 * a.1.length :=
    ((encodeCoefficient_width _ _).trans (gridDigits_length _ _)).trans (modeBounds_length a)
  let i' := (finCongr hw).symm i
  have he : coefficientEquiv a j i' = modeEquiv a.1.length i := by
    apply Subtype.ext
    exact coefficientEquiv_val a j i'
  rw [← he, modeExponent]
  change _ = (_ : Mode a.1.length →₀ ℕ) ((coefficientEquiv a j).toEmbedding i')
  rw [Finsupp.embDomain_apply_self]
  exact (targetExponent_encode (modePowers a j) (modeRows a) i').symm

private theorem modeTuple_perm (a : ModeInput) (j : ℕ) :
    (modeTuple a j).Perm (((modeExponent a j).toMultiset.map Subtype.val).sort) := by
  classical
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq]
  ext k
  simp only [Multiset.coe_count, modeTuple, List.count_flatMap]
  rw [ClauseBound.Inst.Half.sum_map_range, ← Fin.sum_univ_eq_sum_range]
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
  by_cases hk : k ∈ ClauseBound.Boson.win a.1.length
  · let mode : Mode a.1.length := ⟨k, hk⟩
    let i := (modeEquiv a.1.length).symm mode
    have hEq : (modeEquiv a.1.length i).val = k :=
      congrArg Subtype.val ((modeEquiv a.1.length).apply_symm_apply mode)
    change (∑ x : Fin (2 * a.1.length),
        if modeAt a.1.length x.val = k then (modePowers a j).getD x.val 0 else 0) = _
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left (show modeAt a.1.length i.val = k from hEq), modePowers_count,
        (modeEquiv a.1.length).apply_symm_apply mode]
      rw [← Finsupp.count_toMultiset (modeExponent a j) mode]
      exact (Multiset.count_map_eq_count' Subtype.val _ Subtype.val_injective mode).symm
    · intro x _ hx
      apply ite_eq_right
      intro hx'
      exact hx ((modeEquiv a.1.length).injective (Subtype.ext (hx'.trans hEq.symm)))
    · simp
  · have h0 : ((modeExponent a j).toMultiset.map (Subtype.val : Mode a.1.length → ℤ)).count k = 0 := by
      apply Multiset.count_eq_zero_of_notMem
      intro h
      obtain ⟨m, _, hm⟩ := Multiset.mem_map.mp h
      exact hk (hm ▸ m.property)
    rw [h0]
    refine sum_eq_zero fun i _ => ite_eq_right ?_
    intro h
    exact hk (h ▸ modeValue_mem i)

private theorem modeAction_eq (a : ModeInput) (j : ℕ)
    (hπ : ClauseBound.Boson.Pos a.2.2.2.1) (hσ : ClauseBound.Boson.Pos a.2.2.2.2) :
    (modeAction a j : ℚ) =
      normalModeEntry (ptn a.2.2.2.1) (ptn a.2.2.2.2) a.2.2.1 (modeExponent a j) := by
  have hp := modeTuple_perm a j
  unfold modeAction normalModeEntry
  dsimp only
  rw [← hp.sum_eq]
  split_ifs
  · rw [normalList_eq _ _ hπ hσ, normalTupleCoefficient_eq, nordQ_perm hp]
  · norm_num

noncomputable def modeTermValue (a : ModeInput) (j : ℕ) : ℤ :=
  (formProduct (modeCoefficientInput a j)).coeff (targetExponent (modeCoefficientInput a j)) *
    modeAction a j

private theorem modeExponent_eq (a : ModeInput) (j : ℕ) (i : Fin (modeBounds a).length) :
    modeExponent a j (boundsEquiv a i) =
      gridPoint (fun k : Fin (modeBounds a).length => (modeBounds a).getD k.val 0) j i := by
  have h := modePowers_count a j (finCongr (modeBounds_length a) i)
  exact h.symm.trans (gridDigits_getD _ _ _)

theorem modeTermSum_eq (a : ModeInput)
    (hm : ∀ n ∈ a.2.1, 0 < n ∧ n ≤ a.1.length)
    (hπ : ClauseBound.Boson.Pos a.2.2.2.1) (hσ : ClauseBound.Boson.Pos a.2.2.2.2)
    (hM : (wt (ptn a.2.2.2.2) : ℤ) + |a.2.2.1| ≤ a.1.length) :
    ((∑ j ∈ range (gridRadix (modeBounds a)), modeTermValue a j : ℤ) : ℚ) =
      coef (ptn a.2.2.2.1) (opMon (toPNats a.2.1) a.2.2.1 (tpow (ptn a.2.2.2.2))) := by
  classical
  let π := ptn a.2.2.2.1
  let σ := ptn a.2.2.2.2
  let e := boundsEquiv a
  let cap (i : Fin (modeBounds a).length) := (modeBounds a).getD i.val 0
  let f (d : Mode a.1.length →₀ ℕ) : ℚ :=
    (((modePolynomial (toPNats a.2.1) a.1.length).coeff d : ℤ) : ℚ) *
    normalModeEntry π σ a.2.2.1 d
  let transport (x : Fin (modeBounds a).length → ℕ) : Mode a.1.length → ℕ := x ∘ e.symm
  have hcap (i : Fin (modeBounds a).length) : cap i = modeCap π σ (e i) :=
    modeBounds_getD a i hπ hσ
  have key (j : ℕ) :
      modeExponent a j = Finsupp.equivFunOnFinite.symm (transport (gridPoint cap j)) := by
    ext k
    change modeExponent a j k = gridPoint cap j (e.symm k)
    conv_lhs => rw [← e.apply_symm_apply k]
    exact modeExponent_eq a j (e.symm k)
  rw [opMon_modeGrid _ _ _ _ _ hM]
  push_cast
  simp_rw [modeTermValue, Int.cast_mul, coeff_rename_mode a _ hm, modeAction_eq a _ hπ hσ]
  change (∑ j ∈ range (gridRadix (modeBounds a)), f (modeExponent a j)) =
    ∑ x ∈ differenceGrid (modeCap π σ), f (Finsupp.equivFunOnFinite.symm x)
  simp_rw [key]
  rw [gridRadix_eq, sum_gridPoint cap (fun x => f (Finsupp.equivFunOnFinite.symm (transport x)))]
  have mem_grid {ι : Type} [Fintype ι] [DecidableEq ι] {x b : ι → ℕ} :
      x ∈ differenceGrid b ↔ ∀ i, x i ≤ b i := by simp [differenceGrid, Fintype.mem_piFinset]
  refine sum_bij (fun x _ => transport x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    apply mem_grid.mpr
    intro k
    simpa only [transport, Function.comp_apply, hcap, e.apply_symm_apply] using
      ((mem_grid.mp hx) (e.symm k))
  · intro x _ y _ he
    funext i
    simpa only [transport, Function.comp_apply, e.symm_apply_apply] using congrFun he (e i)
  · intro y hy
    refine ⟨y ∘ e, mem_grid.mpr fun i => ?_, by funext k; simp [transport]⟩
    rw [hcap]
    exact (mem_grid.mp hy) (e i)

end DLP.Space
