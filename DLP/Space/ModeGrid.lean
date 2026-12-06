module

public import DLP.Space.DifferenceMachine
public import DLP.Space.OperatorGrouping

@[expose] public section

namespace DLP.Space

open Finset MvPolynomial AppHalfPieces
open GeneralPieces (toN)
open GeneralPieces.Ring

/-- A positive mode uses a part from the source. A negative mode uses a
part from the target. -/
def modeCap {M : ℕ} (π σ : Ptn) (k : Mode M) : ℕ :=
  if 0 < k.val then σ.count (pn k.val) else π.count (pn k.val)

private theorem count_mode_le {M : ℕ} (d : Mode M →₀ ℕ) (k : Mode M)
    (keep : ℤ → Bool) (hk : keep k.val = true) :
    d k ≤ (((((d.toMultiset.map Subtype.val).sort.filter keep).map pn :
      List ℕ+) : Multiset ℕ+)).count (pn k.val) := by
  classical
  let ks := (d.toMultiset.map Subtype.val).sort
  have hkeep : (fun j => decide (keep j = true)) = keep := by funext j; simp
  have hfilter := Multiset.filter_coe (p := fun j => keep j = true) ks
  change Multiset.filter (fun j => keep j = true) (ks : Multiset ℤ) =
    (ks.filter (fun j => decide (keep j = true)) : Multiset ℤ) at hfilter
  rw [hkeep] at hfilter
  change _ ≤ ((ks.filter keep |>.map pn : List ℕ+) : Multiset ℕ+).count _
  rw [← Multiset.map_coe, ← hfilter, show (ks : Multiset ℤ) = _ from Multiset.sort_eq _ _]
  rw [Multiset.count_map, Multiset.filter_filter, Multiset.filter_map, Multiset.card_map,
    ← Finsupp.count_toMultiset d k, Multiset.count_eq_card_filter_eq]
  apply Multiset.card_le_card
  exact Multiset.monotone_filter_right _ (fun j hj => by subst j; simp [hk])

/-- Every signed exponent giving a nonzero matrix entry lies in the
multiplicity grid of the source and target. -/
theorem normalModeEntry_le_cap {M : ℕ} {π σ : Ptn} {r : ℤ} {d : Mode M →₀ ℕ}
    (h : normalModeEntry π σ r d ≠ 0) (k : Mode M) :
    d k ≤ modeCap π σ k := by
  unfold normalModeEntry at h
  dsimp only at h
  split at h
  · rw [← normalTupleCoefficient_eq, Int.cast_ne_zero] at h
    obtain ⟨residual, hs, hp⟩ := normalTuple_subpartitions h
    have hk := (ClauseBound.Boson.Text.mem_win.mp k.property).1
    unfold modeCap
    split_ifs with hkpos
    · exact (count_mode_le d k (fun j => decide (0 < j)) (by simp [hkpos])).trans
        (Multiset.count_le_of_le _ (hs ▸ Multiset.le_add_right _ _))
    · have hkneg : k.val < 0 := by omega
      exact (count_mode_le d k (fun j => decide (j < 0)) (by simp [hkneg])).trans
        (Multiset.count_le_of_le _ (hp ▸ Multiset.le_add_right _ _))
  · exact (h rfl).elim

/-- The monomial operator entry is a sum over bounded signed multiplicities,
including zero terms to make the summation domain a mixed-radix grid. -/
theorem opMon_modeGrid (μ : List ℕ+) (r : ℤ) (π σ : Ptn) (M : ℕ)
    (hM : (wt σ : ℤ) + |r| ≤ M) :
    coef π (opMon μ r (tpow σ)) =
      ∑ x ∈ differenceGrid (modeCap (M := M) π σ),
        let d := Finsupp.equivFunOnFinite.symm x
        (((modePolynomial μ M).coeff d : ℤ) : ℚ) * normalModeEntry π σ r d := by
  classical
  let e : (Mode M →₀ ℕ) ≃ (Mode M → ℕ) := Finsupp.equivFunOnFinite
  let S := univ.image (selectedExponent (ι := Mode M) (J := Fin μ.length))
  let T := differenceGrid (modeCap (M := M) π σ)
  let f (d : Mode M →₀ ℕ) : ℚ :=
    (((modePolynomial μ M).coeff d : ℤ) : ℚ) * normalModeEntry π σ r d
  rw [opMon_grouped μ r π σ M hM]
  change ∑ d ∈ S, f d = ∑ x ∈ T, f (e.symm.toEmbedding x)
  rw [← Finset.sum_map T e.symm.toEmbedding f]
  refine (sum_subset (subset_union_left (s₂ := T.map e.symm.toEmbedding)) ?_).trans
    (sum_subset (subset_union_right (s₁ := S)) ?_).symm
  · intro d _ hdt
    have hz : (modePolynomial μ M).coeff d = 0 := by
      unfold modePolynomial
      rw [coeff_linear_selections]
      exact sum_eq_zero fun pick _ => ite_eq_right (fun he =>
        hdt (mem_image.mpr ⟨pick, mem_univ _, he⟩))
    simp [f, hz]
  · intro d hd hdt
    have hz : normalModeEntry π σ r d = 0 := by
      by_contra hne
      apply hdt
      exact mem_map.mpr ⟨e d, Fintype.mem_piFinset.mpr fun k =>
        mem_range.mpr (Nat.lt_succ_of_le (normalModeEntry_le_cap hne k)), e.symm_apply_apply d⟩
    simp [f, hz]

private theorem mem_mode {M : ℕ} {k : ℤ} (h0 : k ≠ 0) (hM : k.natAbs ≤ M) :
    k ∈ ClauseBound.Boson.win M :=
  ClauseBound.Boson.Text.mem_win.mpr ⟨h0, by omega, by omega⟩

private def modeGridProjection {M : ℕ} (π σ : Ptn) (x : Mode M → ℕ) :
    ({j // j ∈ (toN σ).toFinset} ⊕ {j // j ∈ (toN π).toFinset}) → ℕ :=
  Sum.elim
    (fun j => if h : j.val ≤ M then x ⟨j.val,
      mem_mode (by have := zero_notMem_toN σ; simpa using
        (fun e : j.val = 0 => this (e ▸ Multiset.mem_toFinset.mp j.property))) (by simpa using h)⟩ else 0)
    (fun j => if h : j.val ≤ M then x ⟨-(j.val : ℤ),
      mem_mode (by have := zero_notMem_toN π; simpa using
        (fun e : j.val = 0 => this (e ▸ Multiset.mem_toFinset.mp j.property))) (by simpa using h)⟩ else 0)

/-- Embedding the signed-mode grid into the grids of the source and target
subpartitions gives the same absolute exponential point bound. -/
theorem modeGrid_halfPieces_time :
    ∃ c : ℕ, ∀ (lam M : ℕ) (π σ : Ptn), 1 ≤ lam →
      wt π ≤ 4 * hOf lam → wt σ ≤ 4 * hOf lam →
      (differenceGrid (modeCap (M := M) π σ)).card ≤ 2 ^ (c * lam) := by
  obtain ⟨c, hc⟩ := signedGrid_halfPieces_time
  refine ⟨c, fun lam M π σ hlam hπ hσ => le_trans ?_
    (hc lam hlam (toN σ) (toN π) (zero_notMem_toN _) (zero_notMem_toN _)
      hσ hπ (signedCaps (toN σ) (toN π)) (fun _ => le_rfl))⟩
  have hgrid {ι : Type} [Fintype ι] [DecidableEq ι] {x b : ι → ℕ} :
      x ∈ differenceGrid b ↔ ∀ i, x i ≤ b i := by simp [differenceGrid, Fintype.mem_piFinset]
  apply Finset.card_le_card_of_injOn (modeGridProjection π σ (M := M))
  · intro x hx
    apply hgrid.mpr
    rintro (j | j)
    · change _ ≤ (toN σ).count j.val
      unfold modeGridProjection
      simp only [Sum.elim_inl]
      split
      · rename_i hj
        have hn : j.val ≠ 0 := fun e =>
          zero_notMem_toN σ (e ▸ Multiset.mem_toFinset.mp j.property)
        have hi : (0 : ℤ) < j.val := by omega
        have h := (hgrid.mp hx) ⟨j.val, mem_mode (by omega) (by simpa using hj)⟩
        change _ ≤ (if (0 : ℤ) < j.val then σ.count (pn j.val) else π.count (pn j.val)) at h
        rw [ite_eq_left hi, ← count_toN] at h
        simpa [pn, PNat.toPNat'_coe (Nat.pos_of_ne_zero hn)] using h
      · exact Nat.zero_le _
    · change _ ≤ (toN π).count j.val
      unfold modeGridProjection
      simp only [Sum.elim_inr]
      split
      · rename_i hj
        have hn : j.val ≠ 0 := fun e =>
          zero_notMem_toN π (e ▸ Multiset.mem_toFinset.mp j.property)
        have hi : ¬ (0 : ℤ) < -(j.val : ℤ) := by omega
        have h := (hgrid.mp hx) ⟨-(j.val : ℤ), mem_mode (by omega) (by simpa using hj)⟩
        change _ ≤ (if (0 : ℤ) < -(j.val : ℤ) then σ.count (pn (-(j.val : ℤ)))
          else π.count (pn (-(j.val : ℤ)))) at h
        rw [ite_eq_right hi, ← count_toN] at h
        simpa [pn, PNat.toPNat'_coe (Nat.pos_of_ne_zero hn)] using h
      · exact Nat.zero_le _
  · intro x hx y hy he
    funext k
    have hi := ClauseBound.Boson.Text.mem_win.mp k.property
    have habs : k.val.natAbs ≤ M := by omega
    by_cases hk : 0 < k.val
    · by_cases hj : k.val.natAbs ∈ (toN σ).toFinset
      · have h := congrFun he (.inl ⟨k.val.natAbs, hj⟩)
        have e : (k.val.natAbs : ℤ) = k.val := by omega
        simpa [modeGridProjection, habs, e] using h
      · have h0 : σ.count (pn k.val) = 0 := by
          rw [← count_toN, pn_coe hi.1]
          exact Multiset.count_eq_zero_of_notMem (by simpa using hj)
        have hx' := (hgrid.mp hx) k
        have hy' := (hgrid.mp hy) k
        simp only [modeCap, ite_eq_left hk, h0, Nat.le_zero] at hx' hy'
        exact hx'.trans hy'.symm
    · by_cases hj : k.val.natAbs ∈ (toN π).toFinset
      · have h := congrFun he (.inr ⟨k.val.natAbs, hj⟩)
        have e : -(k.val.natAbs : ℤ) = k.val := by omega
        have e' : (⟨-(k.val.natAbs : ℤ), mem_mode (by omega) (by rw [e]; exact habs)⟩ : Mode M) = k :=
          Subtype.ext e
        change (if hh : k.val.natAbs ≤ M then x ⟨-(k.val.natAbs : ℤ), _⟩ else 0) =
          (if hh : k.val.natAbs ≤ M then y ⟨-(k.val.natAbs : ℤ), _⟩ else 0) at h
        rw [dite_eq_left habs, dite_eq_left habs, e'] at h
        exact h
      · have h0 : π.count (pn k.val) = 0 := by
          rw [← count_toN, pn_coe hi.1]
          exact Multiset.count_eq_zero_of_notMem (by simpa using hj)
        have hx' := (hgrid.mp hx) k
        have hy' := (hgrid.mp hy) k
        simp only [modeCap, ite_eq_right hk, h0, Nat.le_zero] at hx' hy'
        exact hx'.trans hy'.symm

end DLP.Space
