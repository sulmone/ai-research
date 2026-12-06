module

public import Mathlib

@[expose] public section

/-!
# Second-moment bound for pairwise-independent hashing

Finite, non-asymptotic version of the bound
`Pr[X = 1] ≥ E[X] - E[X(X-1)]`, with
`E[X] = sol R * θ^m` and `E[X(X-1)] ≤ L^m * ((L+1)^m - 1) / n^2`, `L = n θ`.
-/

open Finset

namespace Eprint3020.SecondMoment

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {S : Type*} [Fintype S]
variable {m : ℕ}

/-- `X R s`: number of ordered decompositions `a` of `R` with `a i ∈ F i (s i)`. -/
def X (F : Fin m → S → Finset G) (R : G) (s : Fin m → S) : ℕ :=
  #(univ.filter fun a : Fin m → G => (∀ i, a i ∈ F i (s i)) ∧ ∑ i, a i = R)

/-- The set of solutions `a ∈ Ω^m` with `∑ a = R`. -/
def Sol (Ω : Finset G) (m : ℕ) (R : G) : Finset (Fin m → G) :=
  (Fintype.piFinset fun _ : Fin m => Ω).filter fun a => ∑ i, a i = R

/-- `sol R = #{a ∈ Ω^m | ∑ a = R}`. -/
def sol (Ω : Finset G) (m : ℕ) (R : G) : ℕ := #(Sol Ω m R)

/-- Uniform probability over seed vectors `s : Fin m → S`. -/
noncomputable def prob (P : (Fin m → S) → Prop) [DecidablePred P] : ℝ :=
  (#(univ.filter P) : ℝ) / (Fintype.card S : ℝ) ^ m

/-! ## Counting lemmas -/

omit [Fintype G] [DecidableEq G] in
lemma card_piFinset_zero_at (T : Fin m → Finset G) (i1 : Fin m) :
    #(Fintype.piFinset fun i => if i = i1 then ({0} : Finset G) else T i)
      = ∏ i ∈ univ.erase i1, #(T i) := by
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i1)]
  simp only [↓reduceIte, card_singleton, one_mul]
  apply prod_congr rfl
  intro i hi
  rw [ite_eq_right (ne_of_mem_erase hi)]

omit [Fintype G] [DecidableEq G] in
lemma sum_eq_of_eq_off (a b : Fin m → G) (i1 : Fin m) (hab : ∀ i, i ≠ i1 → a i = b i)
    (hs : ∑ i, a i = ∑ i, b i) : a = b := by
  funext i
  by_cases h : i = i1
  · subst h
    rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ b (mem_univ i)] at hs
    have : ∑ x ∈ univ.erase i, a x = ∑ x ∈ univ.erase i, b x :=
      sum_congr rfl fun x hx => hab x (ne_of_mem_erase hx)
    rw [this] at hs
    exact add_right_cancel hs
  · exact hab i h

omit [Fintype G] in
/-- The target forces one coordinate. -/
lemma card_filter_sum_le (T : Fin m → Finset G) (i1 : Fin m) (R : G) :
    #((Fintype.piFinset T).filter fun b => ∑ i, b i = R) ≤ ∏ i ∈ univ.erase i1, #(T i) := by
  rw [← card_piFinset_zero_at T i1]
  apply card_le_card_of_injOn (fun b => Function.update b i1 0)
  · intro b hb
    simp only [coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq] at hb
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    by_cases h : i = i1
    · subst h; simp
    · simp [h, hb.1 i]
  · intro b hb c hc hbc
    simp only [coe_filter, Set.mem_ofPred_eq] at hb hc
    apply sum_eq_of_eq_off b c i1 _ (hb.2.trans hc.2.symm)
    intro i hi
    have := congrFun hbc i
    simpa [Function.update_of_ne hi] using this

omit [Fintype G] in
/-- Solutions that agree with `a` off a nonempty set `D`. -/
lemma card_agree_off_le (Ω : Finset G) (R : G) (a : Fin m → G) (D : Finset (Fin m))
    (hD : D.Nonempty) :
    #((Sol Ω m R).filter fun b => ∀ i, i ∉ D → b i = a i) ≤ Ω.card ^ (#D - 1) := by
  obtain ⟨i1, hi1⟩ := hD
  set T : Fin m → Finset G := fun i => if i ∈ D then Ω else {a i} with hT
  have hsub : ((Sol Ω m R).filter fun b => ∀ i, i ∉ D → b i = a i) ⊆
      (Fintype.piFinset T).filter fun b => ∑ i, b i = R := by
    intro b hb
    simp only [Sol, mem_filter, Fintype.mem_piFinset] at hb ⊢
    refine ⟨fun i => ?_, hb.1.2⟩
    by_cases h : i ∈ D
    · simp [hT, h, hb.1.1 i]
    · simp [hT, h, hb.2 i h]
  refine (card_le_card hsub).trans ((card_filter_sum_le T i1 R).trans (le_of_eq ?_))
  have : ∀ i, #(T i) = if i ∈ D then Ω.card else 1 := by
    intro i; by_cases h : i ∈ D <;> simp [hT, h]
  simp only [this]
  rw [prod_ite_mem, prod_const]
  congr 1
  have : univ.erase i1 ∩ D = D.erase i1 := by
    ext x; simp
  rw [this, card_erase_of_mem hi1]

omit [Fintype G] in
lemma sol_le (Ω : Finset G) (R : G) (hm : 1 ≤ m) : sol Ω m R ≤ Ω.card ^ (m - 1) := by
  have h := card_agree_off_le Ω R (fun _ => 0) (univ : Finset (Fin m))
    ⟨⟨0, hm⟩, mem_univ _⟩
  have e : (Sol Ω m R).filter (fun b => ∀ i, i ∉ (univ : Finset (Fin m)) → b i = (fun _ => (0 : G)) i)
      = Sol Ω m R := filter_true_of_mem (by simp)
  rw [e, card_univ, Fintype.card_fin] at h
  exact h

omit [Fintype G] in
/-- Sum over nonempty agreement complements: `∑_{b ≠ a} θ^{d(a,b)} ≤ ((nθ+1)^m - 1)/n`. -/
lemma sum_theta_pow_le (Ω : Finset G) (R : G) (θ : ℝ) (hθ : 0 ≤ θ) (hn : 1 ≤ Ω.card)
    (a : Fin m → G) (_ha : a ∈ Sol Ω m R) :
    ∑ b ∈ (Sol Ω m R).erase a, θ ^ #(univ.filter fun i => ¬ a i = b i)
      ≤ ((Ω.card * θ + 1) ^ m - 1) / Ω.card := by
  set n : ℝ := (Ω.card : ℝ) with hndef
  have hn' : (1 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set dset : (Fin m → G) → Finset (Fin m) := fun b => univ.filter fun i => ¬ a i = b i
  rw [← sum_fiberwise_of_maps_to (s := (Sol Ω m R).erase a) (t := (univ : Finset (Fin m)).powerset)
    (g := dset) (fun _ _ => mem_powerset.2 (subset_univ _))]
  have key : ∀ D ∈ (univ : Finset (Fin m)).powerset,
      ∑ b ∈ (Sol Ω m R).erase a with dset b = D, θ ^ #(dset b)
        ≤ ((n * θ) ^ #D - if D = ∅ then 1 else 0) / n := by
    intro D _
    have e : ∑ b ∈ (Sol Ω m R).erase a with dset b = D, θ ^ #(dset b)
        = ∑ b ∈ (Sol Ω m R).erase a with dset b = D, θ ^ #D :=
      sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2]
    rw [e, sum_const, nsmul_eq_mul]
    by_cases hD : D = ∅
    · subst hD
      have : ((Sol Ω m R).erase a).filter (fun b => dset b = ∅) = ∅ := by
        apply filter_eq_empty_iff.2
        intro b hb hdb
        apply (mem_erase.1 hb).1
        funext i
        by_contra hne
        have : i ∈ dset b := by simp [dset]; exact fun h => hne h.symm
        rw [hdb] at this
        simp at this
      rw [this]; simp
    · rw [ite_eq_right hD, sub_zero]
      have hDn : D.Nonempty := nonempty_iff_ne_empty.2 hD
      have hsub : ((Sol Ω m R).erase a).filter (fun b => dset b = D) ⊆
          (Sol Ω m R).filter fun b => ∀ i, i ∉ D → b i = a i := by
        intro b hb
        simp only [mem_filter, mem_erase] at hb
        refine mem_filter.2 ⟨hb.1.2, fun i hi => ?_⟩
        by_contra hne
        apply hi
        rw [← hb.2]
        simp [dset]; exact fun h => hne h.symm
      have hc := (card_le_card hsub).trans (card_agree_off_le Ω R a D hDn)
      have hc' : (#(((Sol Ω m R).erase a).filter (fun b => dset b = D)) : ℝ) ≤ n ^ (#D - 1) := by
        rw [hndef]; exact_mod_cast hc
      have hk : 1 ≤ #D := card_pos.2 hDn
      have hpow : (n * θ) ^ #D / n = θ ^ #D * n ^ (#D - 1) := by
        obtain ⟨k, hk'⟩ : ∃ k, #D = k + 1 := ⟨#D - 1, by omega⟩
        rw [hk', Nat.add_sub_cancel, mul_pow, pow_succ n]
        field_simp
      rw [hpow, mul_comm]
      exact mul_le_mul_of_nonneg_left hc' (pow_nonneg hθ _)
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [← sum_div, sum_sub_distrib, sum_ite_eq' _ (∅ : Finset (Fin m)), ite_eq_left (empty_mem_powerset _)]
  have := sum_pow_mul_eq_add_pow (n * θ) 1 (univ : Finset (Fin m))
  simp only [one_pow, mul_one, card_univ, Fintype.card_fin] at this
  rw [this]

/-! ## Expectations -/

/-- Slot indicator. -/
noncomputable def ind (F : Fin m → S → Finset G) (i : Fin m) (A : G) (t : S) : ℝ :=
  if A ∈ F i t then 1 else 0

omit [Fintype S] in
lemma X_eq (Ω : Finset G) (F : Fin m → S → Finset G) (hF : ∀ i s, F i s ⊆ Ω) (R : G)
    (s : Fin m → S) :
    (X F R s : ℝ) = ∑ a ∈ Sol Ω m R, ∏ i, ind F i (a i) (s i) := by
  have hset : (univ.filter fun a : Fin m → G => (∀ i, a i ∈ F i (s i)) ∧ ∑ i, a i = R)
      = (Sol Ω m R).filter fun a => ∀ i ∈ (univ : Finset (Fin m)), a i ∈ F i (s i) := by
    ext a
    simp only [Sol, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, forall_const]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun i => hF i _ (h1 i), h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  unfold X
  rw [hset, natCast_card_filter]
  apply sum_congr rfl
  intro a _
  simp only [ind]
  rw [prod_boole]
  congr

lemma sum_slot (f : Fin m → S → ℝ) :
    ∑ s : Fin m → S, ∏ i, f i (s i) = ∏ i, ∑ t, f i t :=
  (Fintype.prod_sum f).symm

lemma sum_X (Ω : Finset G) (F : Fin m → S → Finset G) (hF : ∀ i s, F i s ⊆ Ω) (θ : ℝ)
    (H1 : ∀ i, ∀ A ∈ Ω, ((univ.filter fun s => A ∈ F i s).card : ℝ) = θ * Fintype.card S)
    (R : G) :
    ∑ s : Fin m → S, (X F R s : ℝ) = sol Ω m R * (θ * Fintype.card S) ^ m := by
  simp only [X_eq Ω F hF R]
  rw [sum_comm]
  rw [sum_congr rfl fun a ha => (sum_slot fun i t => ind F i (a i) t)]
  have : ∀ a ∈ Sol Ω m R, ∏ i, ∑ t, ind F i (a i) t = (θ * Fintype.card S) ^ m := by
    intro a ha
    simp only [Sol, mem_filter, Fintype.mem_piFinset] at ha
    rw [prod_congr rfl (g := fun _ => θ * (Fintype.card S : ℝ)), prod_const, card_univ,
      Fintype.card_fin]
    intro i _
    simp only [ind]
    rw [sum_boole, H1 i (a i) (ha.1 i)]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  rfl

omit [Fintype S] in
lemma X_sq_sub (Ω : Finset G) (F : Fin m → S → Finset G) (hF : ∀ i s, F i s ⊆ Ω) (R : G)
    (s : Fin m → S) :
    (X F R s : ℝ) ^ 2 - X F R s = ∑ a ∈ Sol Ω m R, ∑ b ∈ (Sol Ω m R).erase a,
      ∏ i, ind F i (a i) (s i) * ind F i (b i) (s i) := by
  rw [X_eq Ω F hF R, sq, sum_mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← add_sum_erase _ _ ha]
  have : (∏ i, ind F i (a i) (s i)) * ∏ i, ind F i (a i) (s i) = ∏ i, ind F i (a i) (s i) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [ind]; split_ifs <;> simp
  rw [this, add_sub_cancel_left]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib]

lemma sum_X_sq_sub_le (Ω : Finset G) (F : Fin m → S → Finset G) (hF : ∀ i s, F i s ⊆ Ω)
    (θ : ℝ) (hθ : 0 ≤ θ) (hn : 1 ≤ Ω.card)
    (H1 : ∀ i, ∀ A ∈ Ω, ((univ.filter fun s => A ∈ F i s).card : ℝ) = θ * Fintype.card S)
    (H2 : ∀ i, ∀ A ∈ Ω, ∀ B ∈ Ω, A ≠ B →
      ((univ.filter fun s => A ∈ F i s ∧ B ∈ F i s).card : ℝ) ≤ θ ^ 2 * Fintype.card S)
    (R : G) :
    ∑ s : Fin m → S, ((X F R s : ℝ) ^ 2 - X F R s)
      ≤ sol Ω m R * (θ * Fintype.card S) ^ m * (((Ω.card * θ + 1) ^ m - 1) / Ω.card) := by
  set N : ℝ := (Fintype.card S : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  simp only [X_sq_sub Ω F hF R]
  rw [sum_comm]
  rw [sum_congr rfl fun a _ => sum_comm]
  have step : ∀ a ∈ Sol Ω m R, ∀ b ∈ (Sol Ω m R).erase a,
      ∑ s : Fin m → S, ∏ i, ind F i (a i) (s i) * ind F i (b i) (s i)
        ≤ (θ * N) ^ m * θ ^ #(univ.filter fun i => ¬ a i = b i) := by
    intro a ha b hb
    have ha' := (mem_filter.1 ha).1
    have hb' := (mem_filter.1 (mem_of_mem_erase hb)).1
    rw [Fintype.mem_piFinset] at ha' hb'
    rw [sum_slot fun i t => ind F i (a i) t * ind F i (b i) t]
    have : (θ * N) ^ m * θ ^ #(univ.filter fun i => ¬ a i = b i)
        = ∏ i, (θ * N) * (if a i = b i then 1 else θ) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite, prod_const_one,
        one_mul, prod_const]
    rw [this]
    apply prod_le_prod₀
    · intro i _
      apply sum_nonneg; intro t _; simp only [ind]; split_ifs <;> norm_num
    · intro i _
      simp only [ind, ite_zero_mul_ite_zero, mul_one]
      rw [sum_boole]
      by_cases h : a i = b i
      · rw [ite_eq_left h, mul_one, ← h, ← H1 i (a i) (ha' i)]
        simp
      · rw [ite_eq_right h]
        have := H2 i (a i) (ha' i) (b i) (hb' i) h
        calc _ ≤ θ ^ 2 * N := this
          _ = θ * N * θ := by ring
  calc ∑ a ∈ Sol Ω m R, ∑ b ∈ (Sol Ω m R).erase a,
        ∑ s : Fin m → S, ∏ i, ind F i (a i) (s i) * ind F i (b i) (s i)
      ≤ ∑ a ∈ Sol Ω m R, ∑ b ∈ (Sol Ω m R).erase a,
        (θ * N) ^ m * θ ^ #(univ.filter fun i => ¬ a i = b i) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => step a ha b hb
    _ ≤ ∑ a ∈ Sol Ω m R, (θ * N) ^ m * (((Ω.card * θ + 1) ^ m - 1) / Ω.card) := by
        apply sum_le_sum
        intro a ha
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_theta_pow_le Ω R θ hθ hn a ha)
          (pow_nonneg (mul_nonneg hθ hN) _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]; rfl

lemma indicator_ge (x : ℕ) : ((x : ℝ) - ((x : ℝ) ^ 2 - x)) ≤ if x = 1 then 1 else 0 := by
  rcases Nat.lt_or_ge x 2 with h | h
  · interval_cases x <;> norm_num
  · rw [ite_eq_right (by omega)]
    have : (2 : ℝ) ≤ x := by exact_mod_cast h
    nlinarith

/-! ## Main theorems -/

/-- Intermediate form: `Pr[X=1] ≥ sol·θ^m - sol·θ^m·((L+1)^m - 1)/n`. -/
theorem prob_X_eq_one_ge_sol (Ω : Finset G) (F : Fin m → S → Finset G)
    (hF : ∀ i s, F i s ⊆ Ω) [Nonempty S] (θ : ℝ) (hθ : 0 ≤ θ) (hn : 1 ≤ Ω.card)
    (H1 : ∀ i, ∀ A ∈ Ω, ((univ.filter fun s => A ∈ F i s).card : ℝ) = θ * Fintype.card S)
    (H2 : ∀ i, ∀ A ∈ Ω, ∀ B ∈ Ω, A ≠ B →
      ((univ.filter fun s => A ∈ F i s ∧ B ∈ F i s).card : ℝ) ≤ θ ^ 2 * Fintype.card S)
    (R : G) :
    sol Ω m R * θ ^ m - sol Ω m R * θ ^ m * (((Ω.card * θ + 1) ^ m - 1) / Ω.card)
      ≤ prob (fun s : Fin m → S => X F R s = 1) := by
  set N : ℝ := (Fintype.card S : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hNm : 0 < N ^ m := pow_pos hN m
  unfold prob
  rw [le_div_iff₀ hNm]
  have hcount : (#(univ.filter fun s : Fin m → S => X F R s = 1) : ℝ)
      = ∑ s : Fin m → S, if X F R s = 1 then (1 : ℝ) else 0 := by
    rw [sum_boole]
  rw [hcount]
  calc (sol Ω m R * θ ^ m - sol Ω m R * θ ^ m * (((Ω.card * θ + 1) ^ m - 1) / Ω.card)) * N ^ m
      = sol Ω m R * (θ * N) ^ m
        - sol Ω m R * (θ * N) ^ m * (((Ω.card * θ + 1) ^ m - 1) / Ω.card) := by ring
    _ ≤ ∑ s : Fin m → S, (X F R s : ℝ) - ∑ s : Fin m → S, ((X F R s : ℝ) ^ 2 - X F R s) := by
        rw [sum_X Ω F hF θ H1 R]
        linarith [sum_X_sq_sub_le Ω F hF θ hθ hn H1 H2 R]
    _ = ∑ s : Fin m → S, ((X F R s : ℝ) - ((X F R s : ℝ) ^ 2 - X F R s)) := by
        simp only [sum_sub_distrib]
    _ ≤ _ := sum_le_sum fun s _ => indicator_ge _

/-- **Main theorem A.** For any `Ω`, any target `R`, `m ≥ 1`, `n = #Ω ≥ 1`, `L = nθ`:
`Pr_s[X R s = 1] ≥ sol R · θ^m - L^m ((L+1)^m - 1) / n^2`. -/
theorem main_A (Ω : Finset G) (F : Fin m → S → Finset G)
    (hF : ∀ i s, F i s ⊆ Ω) [Nonempty S] (θ : ℝ) (hθ : 0 ≤ θ) (hm : 1 ≤ m)
    (hn : 1 ≤ Ω.card)
    (H1 : ∀ i, ∀ A ∈ Ω, ((univ.filter fun s => A ∈ F i s).card : ℝ) = θ * Fintype.card S)
    (H2 : ∀ i, ∀ A ∈ Ω, ∀ B ∈ Ω, A ≠ B →
      ((univ.filter fun s => A ∈ F i s ∧ B ∈ F i s).card : ℝ) ≤ θ ^ 2 * Fintype.card S)
    (R : G) :
    prob (fun s : Fin m → S => X F R s = 1)
      ≥ sol Ω m R * θ ^ m
        - ((Ω.card * θ) ^ m * ((Ω.card * θ + 1) ^ m - 1)) / (Ω.card : ℝ) ^ 2 := by
  have h := prob_X_eq_one_ge_sol Ω F hF θ hθ hn H1 H2 R
  set n : ℝ := (Ω.card : ℝ) with hndef
  have hn' : (1 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsol : (sol Ω m R : ℝ) ≤ n ^ (m - 1) := by
    rw [hndef]; exact_mod_cast sol_le Ω R hm
  have hL : 0 ≤ (n * θ + 1) ^ m - 1 := by
    have : 1 ≤ n * θ + 1 := by nlinarith
    linarith [one_le_pow₀ (n := m) this]
  have hq : 0 ≤ θ ^ m * (((n * θ + 1) ^ m - 1) / n) :=
    mul_nonneg (pow_nonneg hθ _) (div_nonneg hL hn0.le)
  have hnm : n ^ (m - 1) * θ ^ m * (((n * θ + 1) ^ m - 1) / n)
      = (n * θ) ^ m * ((n * θ + 1) ^ m - 1) / n ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_pow, pow_succ n k]
    field_simp
  have : (sol Ω m R : ℝ) * θ ^ m * (((n * θ + 1) ^ m - 1) / n)
      ≤ (n * θ) ^ m * ((n * θ + 1) ^ m - 1) / n ^ 2 := by
    rw [← hnm, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hsol hq
  linarith

/-- Solution count for `Ω = G ∖ {0}`: `sol R ≥ n^(m-1) - n^(m-2)` (`m ≥ 2`). -/
theorem sol_ge_nonzero (hm : 2 ≤ m) (R : G) :
    (((univ : Finset G).erase 0).card : ℝ) ^ (m - 1) - (((univ : Finset G).erase 0).card) ^ (m - 2)
      ≤ sol ((univ : Finset G).erase 0) m R := by
  set Ω : Finset G := (univ : Finset G).erase 0 with hΩ
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set T : Fin m → Finset G := fun i => if i = i0 then ({0} : Finset G) else Ω with hT
  set Q := Fintype.piFinset T
  have hQ : #Q = Ω.card ^ (m - 1) := by
    have := card_piFinset_zero_at (fun _ : Fin m => Ω) i0
    simp only [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    exact this
  -- solutions with `b i0 = 0` are few
  have hbad : #(Q.filter fun b => ∑ i, b i = R) ≤ Ω.card ^ (m - 2) := by
    refine (card_filter_sum_le T i1 R).trans (le_of_eq ?_)
    rw [← mul_prod_erase _ _ (mem_erase.2 ⟨h01, mem_univ i0⟩)]
    simp only [hT, ite_eq_left rfl, card_singleton, one_mul]
    rw [prod_congr rfl (g := fun _ => Ω.card) (fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]),
      prod_const, card_erase_of_mem (mem_erase.2 ⟨h01, mem_univ i0⟩),
      card_erase_of_mem (mem_univ i1), card_fin, show m - 1 - 1 = m - 2 by omega]
  -- the others inject into solutions
  have hgood : #(Q.filter fun b => ¬ ∑ i, b i = R) ≤ sol Ω m R := by
    apply card_le_card_of_injOn (fun a => a + Pi.single i0 (R - ∑ i, a i))
    · intro a ha
      simp only [coe_filter, Q, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha
      simp only [Sol, coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq]
      refine ⟨fun i => ?_, ?_⟩
      · by_cases h : i = i0
        · subst h
          have := ha.1 i0
          simp only [hT, ite_eq_left rfl, mem_singleton] at this
          simp only [Pi.add_apply, Pi.single_eq_same, this, zero_add, hΩ, mem_erase,
            mem_univ, and_true]
          intro h'; exact ha.2 (sub_eq_zero.1 h').symm
        · have := ha.1 i
          simp only [hT, ite_eq_right h] at this
          simpa [Pi.single_eq_of_ne h] using this
      · simp only [Pi.add_apply]
        rw [sum_add_distrib, sum_pi_single']
        simp
    · intro a ha b hb hab
      simp only [coe_filter, Q, Fintype.mem_piFinset, Set.mem_ofPred_eq] at ha hb
      funext i
      by_cases h : i = i0
      · subst h
        have h1 := ha.1 i0; have h2 := hb.1 i0
        simp only [hT, ite_eq_left rfl, mem_singleton] at h1 h2
        rw [h1, h2]
      · have := congrFun hab i
        simpa [Pi.single_eq_of_ne h] using this
  have hsplit := card_filter_add_card_filter_not (s := Q) (fun b => ∑ i, b i = R)
  have hnat : Ω.card ^ (m - 1) ≤ sol Ω m R + Ω.card ^ (m - 2) := by omega
  have : ((Ω.card ^ (m - 1) : ℕ) : ℝ) ≤ ((sol Ω m R + Ω.card ^ (m - 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at this
  linarith

/-- **Main theorem B.** `Ω = G ∖ {0}`, `m ≥ 2`, `n ≥ 1`, `L = nθ`:
`Pr_s[X R s = 1] ≥ (1 - 1/n)(L^m/n) - (L^m/n)((L+1)^m/n)`.

Asymptotic reading (prose only): if `L^m/n → 1/4` and `(L+1)^m/n → 1/4` as `n → ∞`, the
right-hand side tends to `1/4 - 1/16 = 3/16`, so `Pr[X = 1] ≥ 3/16 - o(1)` for each target. -/
theorem main_B (F : Fin m → S → Finset G)
    (hF : ∀ i s, F i s ⊆ (univ : Finset G).erase 0) [Nonempty S] (θ : ℝ) (hθ : 0 ≤ θ)
    (hm : 2 ≤ m) (hn : 1 ≤ ((univ : Finset G).erase 0).card)
    (H1 : ∀ i, ∀ A ∈ (univ : Finset G).erase 0,
      ((univ.filter fun s => A ∈ F i s).card : ℝ) = θ * Fintype.card S)
    (H2 : ∀ i, ∀ A ∈ (univ : Finset G).erase 0, ∀ B ∈ (univ : Finset G).erase 0, A ≠ B →
      ((univ.filter fun s => A ∈ F i s ∧ B ∈ F i s).card : ℝ) ≤ θ ^ 2 * Fintype.card S)
    (R : G) :
    prob (fun s : Fin m → S => X F R s = 1)
      ≥ (1 - 1 / (((univ : Finset G).erase 0).card : ℝ))
          * ((((univ : Finset G).erase 0).card * θ) ^ m / ((univ : Finset G).erase 0).card)
        - ((((univ : Finset G).erase 0).card * θ) ^ m / ((univ : Finset G).erase 0).card)
          * ((((univ : Finset G).erase 0).card * θ + 1) ^ m / ((univ : Finset G).erase 0).card) := by
  have hA := main_A _ F hF θ hθ (by omega) hn H1 H2 R
  have hS := sol_ge_nonzero hm R
  set n : ℝ := (((univ : Finset G).erase 0).card : ℝ) with hndef
  have hn' : (1 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (1 - 1 / n) * ((n * θ) ^ m / n) = (n ^ (m - 1) - n ^ (m - 2)) * θ ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, mul_pow, pow_succ n (k + 1),
      pow_succ n k]
    field_simp
  have h2 : (n * θ) ^ m * ((n * θ + 1) ^ m - 1) / n ^ 2
      ≤ (n * θ) ^ m / n * ((n * θ + 1) ^ m / n) := by
    rw [div_mul_div_comm, ← sq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg n)
    apply mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (mul_nonneg hn0.le hθ) _)
  have h3 : (n ^ (m - 1) - n ^ (m - 2)) * θ ^ m ≤ (sol _ m R : ℝ) * θ ^ m :=
    mul_le_mul_of_nonneg_right hS (pow_nonneg hθ _)
  rw [h1]
  linarith

/-- Clean corollary: if `(1 - 1/n) L^m/n ≥ a`, `L^m/n ≤ a'`, `(L+1)^m/n ≤ c`, then
`Pr[X = 1] ≥ a - a' c`. -/
theorem main_B_corollary (F : Fin m → S → Finset G)
    (hF : ∀ i s, F i s ⊆ (univ : Finset G).erase 0) [Nonempty S] (θ : ℝ) (hθ : 0 ≤ θ)
    (hm : 2 ≤ m) (hn : 1 ≤ ((univ : Finset G).erase 0).card)
    (H1 : ∀ i, ∀ A ∈ (univ : Finset G).erase 0,
      ((univ.filter fun s => A ∈ F i s).card : ℝ) = θ * Fintype.card S)
    (H2 : ∀ i, ∀ A ∈ (univ : Finset G).erase 0, ∀ B ∈ (univ : Finset G).erase 0, A ≠ B →
      ((univ.filter fun s => A ∈ F i s ∧ B ∈ F i s).card : ℝ) ≤ θ ^ 2 * Fintype.card S)
    (R : G) (a a' c : ℝ)
    (ha : a ≤ (1 - 1 / (((univ : Finset G).erase 0).card : ℝ))
          * ((((univ : Finset G).erase 0).card * θ) ^ m / ((univ : Finset G).erase 0).card))
    (ha' : (((univ : Finset G).erase 0).card * θ) ^ m / ((univ : Finset G).erase 0).card ≤ a')
    (hc : (((univ : Finset G).erase 0).card * θ + 1) ^ m / ((univ : Finset G).erase 0).card ≤ c) :
    prob (fun s : Fin m → S => X F R s = 1) ≥ a - a' * c := by
  have hB := main_B F hF θ hθ hm hn H1 H2 R
  set n : ℝ := (((univ : Finset G).erase 0).card : ℝ) with hndef
  have hn0 : (0 : ℝ) ≤ n := by rw [hndef]; exact Nat.cast_nonneg _
  have hx : 0 ≤ (n * θ) ^ m / n := div_nonneg (pow_nonneg (mul_nonneg hn0 hθ) _) hn0
  have hy : 0 ≤ (n * θ + 1) ^ m / n :=
    div_nonneg (pow_nonneg (by nlinarith) _) hn0
  have : (n * θ) ^ m / n * ((n * θ + 1) ^ m / n) ≤ a' * c :=
    mul_le_mul ha' hc hy (hx.trans ha')
  linarith

end Eprint3020.SecondMoment

