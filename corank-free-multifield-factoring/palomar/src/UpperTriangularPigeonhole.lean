module

public import Mathlib
public import NonMaximalSwitch

@[expose] public section

/-!
# Stage 4: Strictly Upper-Triangular Pivot Elimination & Corank-Free `𝔽₂` Pigeonhole

Formalizes the linear-algebraic elimination and CRT factor-splitting engine of the 4-stage
corank-free multi-field algorithm over `ZMod 2`:

1. **Exact Upper-Triangular High-Prime Span & Linear Independence
   (`upper_triangular_high_span`, `upper_triangular_lin_indep`)**:
   Given an ordered family of `H` Stage-2 / Stage-3 high rational primes (`Fin H`) and explicit
   valuation-1 pivot rows `P : Fin H → W_low × (Fin H → ZMod 2)` whose remaining high-prime
   support lies strictly below their diagonal index (`(P r).2 r = 1` and `r < q → (P r).2 q = 0`),
   every high-prime parity vector `y : Fin H → ZMod 2` has a unique representation
   `∑ r ∈ u_piv, (P r).2 = y`.
2. **Corank-Free Even-Private Pigeonhole (`corank_free_upper_triangular_dependency`)**:
   With **zero** bulk-matrix rank hypothesis, whenever `W_low` has dimension `≤ d_col` and there
   are `R ≥ d_col + 2` private rows `v : Fin R → W_low × (Fin H → ZMod 2)`, there **always**
   exist a nonempty even-cardinality private subset `S : Finset (Fin R)` and a pivot subset
   `u_piv : Finset (Fin H)` such that
   `(∑ i ∈ S, v i) + (∑ r ∈ u_piv, P r) = 0`.
3. **Brown `7/8` Feasible-Mark Lower Bound (`corank_free_seven_eighths_feasible_marks`)**:
   At most `d_col + 1` private indices `i₀ : Fin R` fail to belong to the active support `S` of
   an even-private-weight dependency; thus for `R ≥ 8 * (d_col + 1)`, at least `7 / 8` of all
   private slots are feasible Wiedemann marks.
4. **End-to-End Corank-Free Factor-Split Guarantee (`corank_free_half_coins_split`)**:
   Combining `corank_free_upper_triangular_dependency` with
   `NonMaximalSwitch.multi_slot_switch_at_least_half_split` guarantees that for any composite
   `N = u * v` (`gcd(u, v) = 1`, `gcd(2Y, N) = 1`), at least half (`≥ 2^(R - 1)`) of all `2^R`
   `U`-switch coin vectors produce a strict nontrivial factor `1 < gcd(root(c) - Y, N) < N`.
-/

namespace UpperTriangularPigeonhole

open scoped BigOperators
open NonMaximalSwitch

/-- Strict upper-triangularity of an ordered pivot table `P : Fin H → W_low × (Fin H → ZMod 2)`:
row `r` has valuation parity `1` at prime `r` and `0` at every strictly larger prime `q > r`. -/
def IsUpperTriangularPivots {W_low : Type*} {H : ℕ}
    (P : Fin H → W_low × (Fin H → ZMod 2)) : Prop :=
  ∀ r : Fin H, (P r).2 r = 1 ∧ ∀ q : Fin H, r < q → (P r).2 q = 0

lemma zmod2_self_add (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_zero_or_one x with rfl | rfl <;> decide

lemma zmod2_vec_self_add {H : ℕ} (y : Fin H → ZMod 2) : y + y = 0 := by
  ext q
  exact zmod2_self_add (y q)

lemma upper_triangular_clear_below {W_low : Type*} {H : ℕ}
    (P : Fin H → W_low × (Fin H → ZMod 2))
    (hP : IsUpperTriangularPivots P) :
    ∀ (k : ℕ) (_ : k ≤ H) (y : Fin H → ZMod 2),
      (∀ q : Fin H, k ≤ q.val → y q = 0) →
      ∃ u : Finset (Fin H), (∀ r ∈ u, r.val < k) ∧ (∑ r ∈ u, (P r).2) = y
  | 0, _, y, hy => by
      refine ⟨∅, by simp, ?_⟩
      ext q
      simp [hy q (Nat.zero_le q.val)]
  | m + 1, hm, y, hy => by
      let idx : Fin H := ⟨m, Nat.lt_of_succ_le hm⟩
      rcases zmod2_zero_or_one (y idx) with h0 | h1
      · have hy_m : ∀ q : Fin H, m ≤ q.val → y q = 0 := by
          intro q hqm
          rcases Nat.eq_or_lt_of_le hqm with heq | hlt
          · have hq_idx : q = idx := Fin.ext heq.symm
            rw [hq_idx]
            exact h0
          · exact hy q hlt
        obtain ⟨u, hu_lt, hu_sum⟩ :=
          upper_triangular_clear_below P hP m (Nat.le_of_succ_le hm) y hy_m
        exact ⟨u, fun r hr => Nat.lt_succ_of_lt (hu_lt r hr), hu_sum⟩
      · let y' : Fin H → ZMod 2 := y + (P idx).2
        have hy'_m : ∀ q : Fin H, m ≤ q.val → y' q = 0 := by
          intro q hqm
          rcases Nat.eq_or_lt_of_le hqm with heq | hlt
          · have hq_idx : q = idx := Fin.ext heq.symm
            change y q + (P idx).2 q = 0
            rw [hq_idx, h1, (hP idx).1]
            exact zmod2_self_add 1
          · have hidx_lt : idx < q := hlt
            change y q + (P idx).2 q = 0
            rw [hy q hlt, (hP idx).2 q hidx_lt, add_zero]
        obtain ⟨u', hu'_lt, hu'_sum⟩ :=
          upper_triangular_clear_below P hP m (Nat.le_of_succ_le hm) y' hy'_m
        have hnot_mem : idx ∉ u' := by
          intro hmem
          have := hu'_lt idx hmem
          exact Nat.lt_irrefl m this
        refine ⟨insert idx u', ?_, ?_⟩
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt (hu'_lt r hr')
        · rw [Finset.sum_insert hnot_mem, hu'_sum]
          ext q
          dsimp [y']
          rw [add_comm ((P idx).2 q), add_assoc, zmod2_self_add ((P idx).2 q), add_zero]

/-- Top-down upper-triangular pivot spanning: every high-prime parity vector `y : Fin H → ZMod 2`
is a finite sum of pivot high-prime rows `(P r).2`. -/
theorem upper_triangular_high_span {W_low : Type*} {H : ℕ}
    (P : Fin H → W_low × (Fin H → ZMod 2))
    (hP : IsUpperTriangularPivots P)
    (y : Fin H → ZMod 2) :
    ∃ u : Finset (Fin H), (∑ r ∈ u, (P r).2) = y := by
  obtain ⟨u, _, hu_sum⟩ :=
    upper_triangular_clear_below P hP H (le_refl H) y (fun q hq => absurd q.isLt (not_lt_of_ge hq))
  exact ⟨u, hu_sum⟩

/-- Linear independence of the upper-triangular pivot subsets over `ZMod 2`. -/
theorem upper_triangular_lin_indep {W_low : Type*} [AddCommGroup W_low] {H : ℕ}
    (P : Fin H → W_low × (Fin H → ZMod 2))
    (hP : IsUpperTriangularPivots P)
    (u : Finset (Fin H))
    (hsum : (∑ r ∈ u, (P r).2) = 0) :
    u = ∅ := by
  by_contra hne
  have hu_nonempty : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  let r_max : Fin H := u.max' hu_nonempty
  have hrmax_mem : r_max ∈ u := Finset.max'_mem u hu_nonempty
  have heval : (∑ r ∈ u, (P r).2) r_max = 0 := by rw [hsum]; rfl
  rw [Finset.sum_apply, Finset.sum_eq_single r_max] at heval
  · rw [(hP r_max).1] at heval
    exact one_ne_zero heval
  · intro r hr hne_max
    have hle : r ≤ r_max := Finset.le_max' u r hr
    have hlt : r < r_max := lt_of_le_of_ne hle hne_max
    exact (hP r_max |> fun _ => (hP r).2 r_max hlt)
  · intro hnot
    exact absurd hrmax_mem hnot

/-- Uniqueness of the upper-triangular pivot subset representing any `y : Fin H → ZMod 2`. -/
theorem upper_triangular_high_unique {W_low : Type*} [AddCommGroup W_low] {H : ℕ}
    (P : Fin H → W_low × (Fin H → ZMod 2))
    (hP : IsUpperTriangularPivots P)
    (u₁ u₂ : Finset (Fin H))
    (hsum : (∑ r ∈ u₁, (P r).2) = (∑ r ∈ u₂, (P r).2)) :
    u₁ = u₂ := by
  let d : Finset (Fin H) :=
    Finset.univ.filter (fun r =>
      (if r ∈ u₁ then (1 : ZMod 2) else 0) + (if r ∈ u₂ then (1 : ZMod 2) else 0) = 1)
  have hd_sum : (∑ r ∈ d, (P r).2) = 0 := by
    ext q
    have hq := congrFun hsum q
    simp only [Finset.sum_apply] at hq ⊢
    have h1 : (∑ r ∈ u₁, (P r).2 q) =
        ∑ r : Fin H, (if r ∈ u₁ then (1 : ZMod 2) else 0) * (P r).2 q := by
      have hfilt : u₁ = Finset.univ.filter (fun r => r ∈ u₁) := by ext r; simp
      conv_lhs => rw [hfilt]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : r ∈ u₁ <;> simp [hr]
    have h2 : (∑ r ∈ u₂, (P r).2 q) =
        ∑ r : Fin H, (if r ∈ u₂ then (1 : ZMod 2) else 0) * (P r).2 q := by
      have hfilt : u₂ = Finset.univ.filter (fun r => r ∈ u₂) := by ext r; simp
      conv_lhs => rw [hfilt]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : r ∈ u₂ <;> simp [hr]
    have hd_rw : (∑ r ∈ d, (P r).2 q) =
        ∑ r : Fin H,
          ((if r ∈ u₁ then (1 : ZMod 2) else 0) + (if r ∈ u₂ then (1 : ZMod 2) else 0)) *
            (P r).2 q := by
      dsimp [d]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rcases zmod2_zero_or_one
        ((if r ∈ u₁ then (1 : ZMod 2) else 0) + (if r ∈ u₂ then (1 : ZMod 2) else 0)) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hd_rw]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, ← h1, ← h2, hq]
    exact zmod2_self_add _
  have hd_empty : d = ∅ := upper_triangular_lin_indep P hP d hd_sum
  ext r
  have hnot : r ∉ d := by rw [hd_empty]; exact Finset.notMem_empty r
  dsimp [d] at hnot
  rw [Finset.mem_filter] at hnot
  by_cases hr1 : r ∈ u₁ <;> by_cases hr2 : r ∈ u₂
  · simp [hr1, hr2]
  · exfalso; apply hnot; simp [hr1, hr2]
  · exfalso; apply hnot; simp [hr1, hr2]
  · simp [hr1, hr2]

lemma zmod2_not_linIndep_nonempty_finset
    {α V : Type*} [Fintype α] [DecidableEq α] [AddCommGroup V] [Module (ZMod 2) V]
    {w : α → V} (hnot : ¬ LinearIndependent (ZMod 2) w) :
    ∃ S : Finset α, S.Nonempty ∧ (∑ i ∈ S, w i) = 0 := by
  rw [Fintype.linearIndependent_iff] at hnot
  by_contra hno
  apply hnot
  intro g hg i
  by_contra hgi
  have hgi1 : g i = 1 := (zmod2_zero_or_one (g i)).resolve_left hgi
  let S : Finset α := Finset.univ.filter (fun j => g j = 1)
  have hiS : i ∈ S := by
    dsimp [S]
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hgi1⟩
  have hsumS : (∑ j ∈ S, w j) = 0 := by
    have hrw : (∑ j ∈ S, w j) = ∑ j : α, g j • w j := by
      dsimp [S]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro j _
      rcases zmod2_zero_or_one (g j) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hrw, hg]
  exact hno ⟨S, ⟨i, hiS⟩, hsumS⟩

lemma even_card_of_zmod2_sum_ones {α : Type*} (S : Finset α)
    (h : (∑ _i ∈ S, (1 : ZMod 2)) = 0) : Even S.card := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hval : ((S.card : ZMod 2)).val = (0 : ZMod 2).val := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at hval
  exact Nat.even_iff.mpr hval

lemma toggle_pivot_sets_sum
    {α M : Type*} [DecidableEq α] [AddCommMonoid M] [Module (ZMod 2) M]
    {H : ℕ} (S : Finset α) (u : α → Finset (Fin H)) (f : Fin H → M) :
    let u_piv : Finset (Fin H) :=
      Finset.univ.filter (fun r => (∑ i ∈ S, if r ∈ u i then (1 : ZMod 2) else 0) = 1)
    (∑ i ∈ S, ∑ r ∈ u i, f r) = ∑ r ∈ u_piv, f r := by
  intro u_piv
  have h1 : ∀ i ∈ S, (∑ r ∈ u i, f r) =
      ∑ r : Fin H, (if r ∈ u i then (1 : ZMod 2) else 0) • f r := by
    intro i _
    have hrw : ∀ r : Fin H, (if r ∈ u i then (1 : ZMod 2) else 0) • f r =
        if r ∈ u i then f r else 0 := by
      intro r
      split_ifs <;> simp
    simp_rw [hrw, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun r => r ∈ u i) = u i := by
      ext r; simp
    rw [hfilt]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : (∑ x : Fin H, ∑ y ∈ S, (if x ∈ u y then (1 : ZMod 2) else 0) • f x) =
      ∑ x : Fin H, (∑ y ∈ S, if x ∈ u y then (1 : ZMod 2) else 0) • f x := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_smul]
  rw [h2]
  dsimp [u_piv]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rcases zmod2_zero_or_one (∑ y ∈ S, if r ∈ u y then (1 : ZMod 2) else 0) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Corank-Free Even-Private Pigeonhole Theorem**:
With **zero** public-matrix rank hypothesis, if `Module.finrank (ZMod 2) W_low ≤ d_col`,
`P : Fin H → W_low × (Fin H → ZMod 2)` is strictly upper-triangular, and `R ≥ d_col + 2`, then
**every** private family `v : Fin R → W_low × (Fin H → ZMod 2)` admits a nonempty even-weight
private subset `S` and pivot subset `u_piv` cancelling all low and high parity coordinates. -/
theorem corank_free_upper_triangular_dependency
    {W_low : Type*} [AddCommGroup W_low] [Module (ZMod 2) W_low]
    [FiniteDimensional (ZMod 2) W_low]
    {d_col H R : ℕ}
    (hd : Module.finrank (ZMod 2) W_low ≤ d_col)
    (P : Fin H → W_low × (Fin H → ZMod 2))
    (hP : IsUpperTriangularPivots P)
    (hR : d_col + 2 ≤ R)
    (v : Fin R → W_low × (Fin H → ZMod 2)) :
    ∃ (S : Finset (Fin R)) (u_piv : Finset (Fin H)),
      S.Nonempty ∧ Even S.card ∧
        (∑ i ∈ S, v i) + (∑ r ∈ u_piv, P r) = 0 := by
  choose u hu using fun i : Fin R => upper_triangular_high_span P hP (v i).2
  let w : Fin R → W_low × ZMod 2 :=
    fun i => ((v i).1 + ∑ r ∈ u i, (P r).1, (1 : ZMod 2))
  have hrank : Module.finrank (ZMod 2) (W_low × ZMod 2) < Fintype.card (Fin R) := by
    rw [Module.finrank_prod, Module.finrank_self, Fintype.card_fin]
    omega
  have hnot_indep : ¬ LinearIndependent (ZMod 2) w := by
    intro hindep
    have hle := hindep.fintype_card_le_finrank
    omega
  obtain ⟨S, hS_ne, hS_sum⟩ := zmod2_not_linIndep_nonempty_finset hnot_indep
  have hfst : (∑ i ∈ S, ((v i).1 + ∑ r ∈ u i, (P r).1)) = 0 := by
    have := congrArg Prod.fst hS_sum
    simpa [w, Prod.fst_sum] using this
  have hsnd : (∑ _i ∈ S, (1 : ZMod 2)) = 0 := by
    have := congrArg Prod.snd hS_sum
    simpa [w, Prod.snd_sum] using this
  have heven : Even S.card := even_card_of_zmod2_sum_ones S hsnd
  let u_piv : Finset (Fin H) :=
    Finset.univ.filter (fun r => (∑ i ∈ S, if r ∈ u i then (1 : ZMod 2) else 0) = 1)
  refine ⟨S, u_piv, hS_ne, heven, ?_⟩
  have htoggle := toggle_pivot_sets_sum S u P
  dsimp at htoggle
  ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero]
    have htoggle1 := congrArg Prod.fst htoggle
    simp only [Prod.fst_sum] at htoggle1
    rw [← htoggle1, ← Finset.sum_add_distrib]
    exact hfst
  · rename_i q
    have hsum_hi :
        ((∑ i ∈ S, v i) + (∑ r ∈ u_piv, P r)).2 = 0 := by
      simp only [Prod.snd_add, Prod.snd_sum]
      have htoggle2 := congrArg Prod.snd htoggle
      simp only [Prod.snd_sum] at htoggle2
      rw [← htoggle2, ← Finset.sum_add_distrib]
      have hzero_each : ∀ i ∈ S, (v i).2 + (∑ r ∈ u i, (P r).2) = 0 := by
        intro i _
        rw [hu i]
        exact zmod2_vec_self_add (v i).2
      rw [Finset.sum_congr rfl hzero_each, Finset.sum_const_zero]
    exact congrFun hsum_hi q

/-- Predicate that private slot `i₀ : Fin R` belongs to the active support `S` of an
even-private-weight dependency of `{v i} ∪ {P r}`. -/
def IsFeasibleMark {W_low : Type*} [AddCommGroup W_low] {H R : ℕ}
    (P : Fin H → W_low × (Fin H → ZMod 2))
    (v : Fin R → W_low × (Fin H → ZMod 2))
    (i₀ : Fin R) : Prop :=
  ∃ (S : Finset (Fin R)) (u_piv : Finset (Fin H)),
    i₀ ∈ S ∧ Even S.card ∧ (∑ i ∈ S, v i) + (∑ r ∈ u_piv, P r) = 0

/-- **Brown Section 4.3 `7/8` Feasible-Mark Guarantee (100% Corank-Free)**:
At most `d_col + 1` private rows fail to belong to an even-private-weight dependency; when
`8 * (d_col + 1) ≤ R`, at least `7 / 8` of all private rows are feasible Wiedemann marks. -/
theorem corank_free_seven_eighths_feasible_marks
    {W_low : Type*} [AddCommGroup W_low] [Module (ZMod 2) W_low]
    [FiniteDimensional (ZMod 2) W_low]
    {d_col H R : ℕ}
    (hd : Module.finrank (ZMod 2) W_low ≤ d_col)
    (P : Fin H → W_low × (Fin H → ZMod 2))
    (hP : IsUpperTriangularPivots P)
    (v : Fin R → W_low × (Fin H → ZMod 2)) [DecidablePred (IsFeasibleMark P v)] :
    (Finset.univ.filter (fun i : Fin R => ¬ IsFeasibleMark P v i)).card ≤ d_col + 1 ∧
      (8 * (d_col + 1) ≤ R →
        7 * R ≤ 8 * (Finset.univ.filter (fun i : Fin R => IsFeasibleMark P v i)).card) := by
  choose u hu using fun i : Fin R => upper_triangular_high_span P hP (v i).2
  let w : Fin R → W_low × ZMod 2 :=
    fun i => ((v i).1 + ∑ r ∈ u i, (P r).1, (1 : ZMod 2))
  let Bad : Finset (Fin R) := Finset.univ.filter (fun i : Fin R => ¬ IsFeasibleMark P v i)
  have hBad_indep : LinearIndependent (ZMod 2) (fun x : Bad => w x.1) := by
    by_contra hnot
    obtain ⟨T, hT_ne, hT_sum⟩ := zmod2_not_linIndep_nonempty_finset hnot
    let S : Finset (Fin R) := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_sum : (∑ i ∈ S, w i) = 0 := by
      dsimp [S]
      rw [Finset.sum_map]
      exact hT_sum
    have hfst : (∑ i ∈ S, ((v i).1 + ∑ r ∈ u i, (P r).1)) = 0 := by
      have := congrArg Prod.fst hS_sum
      simpa [w, Prod.fst_sum] using this
    have hsnd : (∑ _i ∈ S, (1 : ZMod 2)) = 0 := by
      have := congrArg Prod.snd hS_sum
      simpa [w, Prod.snd_sum] using this
    have heven : Even S.card := even_card_of_zmod2_sum_ones S hsnd
    let u_piv : Finset (Fin H) :=
      Finset.univ.filter (fun r => (∑ i ∈ S, if r ∈ u i then (1 : ZMod 2) else 0) = 1)
    have hdep : (∑ i ∈ S, v i) + (∑ r ∈ u_piv, P r) = 0 := by
      have htoggle := toggle_pivot_sets_sum S u P
      dsimp at htoggle
      ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.fst_zero]
        have htoggle1 := congrArg Prod.fst htoggle
        simp only [Prod.fst_sum] at htoggle1
        rw [← htoggle1, ← Finset.sum_add_distrib]
        exact hfst
      · rename_i q
        have hsum_hi : ((∑ i ∈ S, v i) + (∑ r ∈ u_piv, P r)).2 = 0 := by
          simp only [Prod.snd_add, Prod.snd_sum]
          have htoggle2 := congrArg Prod.snd htoggle
          simp only [Prod.snd_sum] at htoggle2
          rw [← htoggle2, ← Finset.sum_add_distrib]
          have hzero_each : ∀ i ∈ S, (v i).2 + (∑ r ∈ u i, (P r).2) = 0 := by
            intro i _
            rw [hu i]
            exact zmod2_vec_self_add (v i).2
          rw [Finset.sum_congr rfl hzero_each, Finset.sum_const_zero]
        exact congrFun hsum_hi q
    obtain ⟨x₀, hx₀T⟩ := hT_ne
    have hx₀S : x₀.1 ∈ S := Finset.mem_map.mpr ⟨x₀, hx₀T, rfl⟩
    have hfeas : IsFeasibleMark P v x₀.1 := ⟨S, u_piv, hx₀S, heven, hdep⟩
    have hx₀Bad := x₀.2
    dsimp [Bad] at hx₀Bad
    rw [Finset.mem_filter] at hx₀Bad
    exact hx₀Bad.2 hfeas
  have hcard_Bad : Bad.card ≤ d_col + 1 := by
    have h1 := hBad_indep.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_prod, Module.finrank_self] at h1
    omega
  refine ⟨hcard_Bad, fun h8 => ?_⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (fun i : Fin R => IsFeasibleMark P v i) (s := Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  change (Finset.univ.filter (fun i : Fin R => IsFeasibleMark P v i)).card + Bad.card = R at hpart
  omega

/-- **End-to-End Corank-Free Upper-Triangular Factor-Splitting Theorem**:
Combines `corank_free_upper_triangular_dependency` (zero public-rank assumption) with
`NonMaximalSwitch.multi_slot_switch_at_least_half_split` (`≥ 2^(R - 1)` splitting coin vectors). -/
theorem corank_free_half_coins_split
    {W_low : Type*} [AddCommGroup W_low] [Module (ZMod 2) W_low]
    [FiniteDimensional (ZMod 2) W_low]
    {d_col H R : ℕ}
    (hd : Module.finrank (ZMod 2) W_low ≤ d_col)
    (P : Fin H → W_low × (Fin H → ZMod 2))
    (hP : IsUpperTriangularPivots P)
    (hR : d_col + 2 ≤ R)
    (v : Fin R → W_low × (Fin H → ZMod 2))
    (u_fac v_fac : ℤ)
    (X X' : Finset (Fin R) → Finset (Fin H) → ℤ)
    (Y : Finset (Fin R) → Finset (Fin H) → ℤ)
    (hu : 1 < u_fac) (hv : 1 < v_fac) (huv : IsCoprime u_fac v_fac)
    (hcongr : ∀ (S : Finset (Fin R)) (u_piv : Finset (Fin H)),
      S.Nonempty → Even S.card → (∑ i ∈ S, v i) + (∑ r ∈ u_piv, P r) = 0 →
        IsCoprime (2 * Y S u_piv) (u_fac * v_fac) ∧
        (u_fac * v_fac) ∣ (X S u_piv) ^ 2 - (Y S u_piv) ^ 2 ∧
        ((u_fac ∣ X' S u_piv + X S u_piv ∧ v_fac ∣ X' S u_piv - X S u_piv) ∨
         (u_fac ∣ X' S u_piv - X S u_piv ∧ v_fac ∣ X' S u_piv + X S u_piv))) :
    ∃ (S : Finset (Fin R)) (u_piv : Finset (Fin H)),
      S.Nonempty ∧ Even S.card ∧
        (∑ i ∈ S, v i) + (∑ r ∈ u_piv, P r) = 0 ∧
        let root : (Fin R → ZMod 2) → ℤ :=
          fun c => if (∑ i ∈ S, c i) = 0 then X S u_piv else X' S u_piv
        2 ^ R ≤
          2 * (Finset.univ.filter (fun c : Fin R → ZMod 2 =>
            1 < (Int.gcd (root c - Y S u_piv) (u_fac * v_fac) : ℤ) ∧
              (Int.gcd (root c - Y S u_piv) (u_fac * v_fac) : ℤ) < u_fac * v_fac ∧
              (Int.gcd (root c - Y S u_piv) (u_fac * v_fac) : ℤ) ∣ u_fac * v_fac)).card := by
  obtain ⟨S, u_piv, hS_ne, heven, hdep⟩ :=
    corank_free_upper_triangular_dependency hd P hP hR v
  obtain ⟨hcop2Y, hsq, hflip⟩ := hcongr S u_piv hS_ne heven hdep
  have hsplit := multi_slot_switch_at_least_half_split
    S hS_ne u_fac v_fac (X S u_piv) (X' S u_piv) (Y S u_piv) hu hv huv hcop2Y hsq hflip
  rw [Fintype.card_fin] at hsplit
  exact ⟨S, u_piv, hS_ne, heven, hdep, hsplit⟩

end UpperTriangularPigeonhole

#print axioms UpperTriangularPigeonhole.upper_triangular_high_span
#print axioms UpperTriangularPigeonhole.upper_triangular_lin_indep
#print axioms UpperTriangularPigeonhole.upper_triangular_high_unique
#print axioms UpperTriangularPigeonhole.corank_free_upper_triangular_dependency
#print axioms UpperTriangularPigeonhole.corank_free_seven_eighths_feasible_marks
#print axioms UpperTriangularPigeonhole.corank_free_half_coins_split
