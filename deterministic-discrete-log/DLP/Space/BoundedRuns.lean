module

public import DLP.Space.StreamingBounds
public import ToTuring.Poly.Comb

@[expose] public section

namespace DLP.Space

open Groundwork Groundwork.Prog Finset

/-- A relation between inputs and outputs certified within an exponential
bound in λ and a polynomial bound in the explicit input size. -/
def BoundedRuns {α β : Type} [HasSize α] (M : Stepped α β) (spec : ℕ → α → β → Prop) : Prop :=
  ∃ c R, PB R ∧ Monotone R ∧
    ∀ lam, 1 ≤ lam → ∀ a b, spec lam a b → M.Runs a (2 ^ (c * lam)) (R (size a)) b

theorem BoundedRuns.mono {α β : Type} [HasSize α] {M : Stepped α β} {s t : ℕ → α → β → Prop}
    (hM : BoundedRuns M s) (h : ∀ l a b, t l a b → s l a b) : BoundedRuns M t := by
  obtain ⟨c, R, hR, hm, hr⟩ := hM
  exact ⟨c, R, hR, hm, fun lam hl a b hab => hr lam hl a b (h lam a b hab)⟩

theorem BoundedRuns.ofFun {α β : Type} [HasSize α] [HasSize β] [Enc α] [Enc β]
    [Carried α] [Carried β] [SizeLeLen β] {f : α → β} (hf : PolyT f) :
    BoundedRuns (Stepped.ofFun f) (fun _ a b => f a = b) := by
  obtain ⟨r, hr, hm, hle⟩ := poly_size_bound hf
  refine ⟨0, fun n => n + r n + 1, (PB.id'.add hr).add (PB.const 1),
    fun a b h => Nat.add_le_add_right (Nat.add_le_add h (hm h)) _, ?_⟩
  intro l hl a b hab
  subst b
  exact (Stepped.ofFun_runs f a).mono (by simp) (by
    have := hle a
    change max (size a) (size (f a)) + 1 ≤ size a + r (size a) + 1
    omega)

theorem BoundedRuns.mapIn {α β γ : Type} [HasSize α] [HasSize β] [Enc α] [Enc β]
    [Carried α] [SizeLeLen β] {M : Stepped β γ} {f : α → β} {s : ℕ → β → γ → Prop}
    (hM : BoundedRuns M s) (hf : PolyT f) :
    BoundedRuns (Stepped.mapIn f M) (fun l a c => s l (f a) c) := by
  obtain ⟨t, r, hr, hmr, hrun⟩ := hM
  obtain ⟨p, hp, hmp, hple⟩ := poly_size_bound hf
  exact ⟨t, fun n => r (p n), hr.comp hp, hmr.comp hmp, fun l hl a c hc =>
    Stepped.mapIn_runs ((hrun l hl (f a) c hc).mono le_rfl (hmr (hple a)))⟩

private theorem exp_add_add_one {l c d : ℕ} (hl : 1 ≤ l) :
    2 ^ (c * l) + 1 + 2 ^ (d * l) ≤ (2 : ℕ) ^ ((c + d + 2) * l) := by
  let A := 2 ^ (c * l)
  let B := 2 ^ (d * l)
  have hA : 1 ≤ A := Nat.one_le_two_pow
  have hB : 1 ≤ B := Nat.one_le_two_pow
  have ha : A ≤ A * B := Nat.le_mul_of_pos_right _ (by omega)
  have hb : B ≤ A * B := Nat.le_mul_of_pos_left _ (by omega)
  have hAB : 1 ≤ A * B := hA.trans ha
  have hf : 4 ≤ (2 : ℕ) ^ (2 * l) :=
    show 2 ^ 2 ≤ 2 ^ (2 * l) from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  calc
    _ = A + 1 + B := rfl
    _ ≤ (A * B) * 4 := by omega
    _ ≤ (A * B) * 2 ^ (2 * l) := Nat.mul_le_mul_left _ hf
    _ = _ := by dsimp [A, B]; simp only [← pow_add]; congr 1; ring

theorem BoundedRuns.bind {α β γ : Type} [HasSize α] [HasSize β] [Enc α] [Enc β]
    [SizeLeLen β] {M : Stepped α β} {N : Stepped (α × β) γ} [IsPolyT M]
    {s : ℕ → α → β → Prop} {t : ℕ → (α × β) → γ → Prop}
    (hM : BoundedRuns M s) (hN : BoundedRuns N t) :
    BoundedRuns (Stepped.bind M N) (fun l a c => ∃ b, s l a b ∧ t l (a, b) c) := by
  obtain ⟨c, r, hr, hmr, hrun⟩ := hM
  obtain ⟨d, p, hp, hmp, hpost⟩ := hN
  obtain ⟨o, ho, hmo, hOut⟩ := output_size_bound (M := M)
  let bnd n := n + o (r n)
  have hbnd : PB bnd := PB.id'.add (ho.comp hr)
  have hbndM : Monotone bnd := fun _ _ h => Nat.add_le_add h (hmo (hmr h))
  let R n := n + r n + p (bnd n) + 1
  refine ⟨c + d + 2, R, (((PB.id'.add hr).add (hp.comp hbnd)).add (PB.const 1)),
    fun _ _ h => Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h (hmr h)) (hmp (hbndM h))) _, ?_⟩
  rintro lam hlam a z ⟨b, hb, hz⟩
  have h1 := hrun lam hlam a b hb
  have h2 := hpost lam hlam (a, b) z hz
  have h3 : size (a, b) ≤ bnd (size a) :=
    Nat.add_le_add_left (hOut _ _ _ _ h1) _
  exact (Stepped.bind_runs h1 (h2.mono le_rfl (hmp h3))).mono (exp_add_add_one hlam)
    (by dsimp only [R]; omega)

theorem BoundedRuns.sumRange {α : Type} [HasSize α] [Enc α] [Carried α]
    {N : α → ℕ} {M : Stepped (α × ℕ) ℤ} [IsPolyT M] {s : ℕ → (α × ℕ) → ℤ → Prop}
    {valid : ℕ → α → Prop} (hM : BoundedRuns M s) (hn : PolyT N)
    (c : ℕ) (hc : ∀ l, 1 ≤ l → ∀ a, valid l a → N a ≤ 2 ^ (c * l)) :
    BoundedRuns (Stepped.sumRange N M) (fun l a z => valid l a ∧
      ∃ v : ℕ → ℤ, (∀ j < N a, s l (a, j) (v j)) ∧ z = ∑ j ∈ range (N a), v j) := by
  obtain ⟨d, r, hr, hmr, hrun⟩ := hM
  obtain ⟨b, hb, hmb, hB⟩ := poly_size_bound hn
  obtain ⟨o, ho, hmo, hOut⟩ := integer_output_size (M := M)
  let S n := r (n + b n)
  let R n := n + 2 * b n + S n + o (S n) + 1
  have hS : PB S := hr.comp (PB.id'.add hb)
  have hSM : Monotone S := fun _ _ h => hmr (Nat.add_le_add h (hmb h))
  refine ⟨c + d + 1, R, ((((PB.id'.add ((PB.const 2).mul hb)).add hS).add
    (ho.comp hS)).add (PB.const 1)), ?_, ?_⟩
  · intro m n h
    dsimp only [R]
    gcongr
    · exact hmb h
    · exact hSM h
    · exact hmo (hSM h)
  · rintro l hl a z ⟨ha, v, hv, rfl⟩
    have hI (j : ℕ) (hj : j < N a) : size (a, j) ≤ size a + b (size a) := by
      have h := (Nat.size_le_size hj.le)
      change size a + (j.size + 1) ≤ _
      have h' := hB a
      rw [size_nat] at h'
      omega
    have hterm (j : ℕ) (hj : j < N a) :
        M.Runs (a, j) (2 ^ (d * l)) (S (size a)) (v j) :=
      (hrun l hl _ _ (hv j hj)).mono le_rfl (hmr (hI _ hj))
    have h := sumRange_runs_bounded a v (2 ^ (d * l)) (S (size a)) (o (S (size a))) hterm
      (fun j hj => hOut _ _ _ _ (hterm j hj))
    refine h.mono ?_ (by dsimp only [R]; have := hB a; omega)
    have h' : (2 : ℕ) ^ (d * l) + 1 ≤ 2 ^ ((d + 1) * l) := by
      rw [Nat.add_mul, pow_add]
      have h2 : 2 ≤ (2 : ℕ) ^ (1 * l) :=
        show 2 ^ 1 ≤ 2 ^ (1 * l) from Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
      have h3 : 1 ≤ (2 : ℕ) ^ (d * l) := Nat.one_le_two_pow
      exact (show 2 ^ (d * l) + 1 ≤ 2 ^ (d * l) * 2 by omega).trans
        (Nat.mul_le_mul_left _ h2)
    exact (Nat.mul_le_mul (hc l hl a ha) h').trans_eq (by rw [← pow_add]; congr 1; ring)

theorem BoundedRuns.mul2 {α : Type} [HasSize α] [Enc α]
    {M N : Stepped α ℤ} [IsPolyT M] {s t : ℕ → α → ℤ → Prop}
    (hM : BoundedRuns M s) (hN : BoundedRuns N t) :
    BoundedRuns (Stepped.mul2 M N) (fun l a c => ∃ b d, s l a b ∧ t l a d ∧ c = b * d) := by
  obtain ⟨c, r, hr, hmr, hrun⟩ := hM
  obtain ⟨d, p, hp, hmp, hpost⟩ := hN
  obtain ⟨o, ho, hmo, hOut⟩ := integer_output_size (M := M)
  let R n := n + r n + o (r n) + p n + 1
  refine ⟨c + d + 2, R, ((((PB.id'.add hr).add (ho.comp hr)).add hp).add (PB.const 1)), ?_, ?_⟩
  · intro m n h
    dsimp only [R]
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h (hmr h)) (hmo (hmr h))) (hmp h)) _
  · rintro l hl a z ⟨b, e, hb, he, rfl⟩
    have h1 := hrun l hl a b hb
    have h2 := hpost l hl a e he
    have h3 := hOut _ _ _ _ h1
    exact (Stepped.mul2_runs h1 h2).mono (exp_add_add_one hl) (by dsimp only [R]; omega)

theorem BoundedRuns.mapOut {α β γ : Type} [HasSize α] {M : Stepped α β}
    {s : ℕ → α → β → Prop} (hM : BoundedRuns M s) (f : β → γ) :
    BoundedRuns (Stepped.mapOut M f) (fun l a c => ∃ b, s l a b ∧ f b = c) := by
  obtain ⟨c, R, hR, hm, hr⟩ := hM
  refine ⟨c, R, hR, hm, ?_⟩
  rintro l hl a _ ⟨b, hb, rfl⟩
  exact Stepped.mapOut_runs (hr l hl a b hb)

theorem BoundedRuns.branch {α α₁ α₂ β : Type} [HasSize α] [HasSize α₁] [HasSize α₂]
    [Enc α] [Enc α₁] [Enc α₂] [Carried α] [SizeLeLen α₁] [SizeLeLen α₂]
    {sel : α → α₁ ⊕ α₂} {M₁ : Stepped α₁ β} {M₂ : Stepped α₂ β}
    {s : ℕ → α₁ → β → Prop} {t : ℕ → α₂ → β → Prop}
    (h₁ : BoundedRuns M₁ s) (h₂ : BoundedRuns M₂ t) (hs : PolyT sel) :
    BoundedRuns (Stepped.branch sel M₁ M₂)
      (fun l a b => (sel a).elim (fun x => s l x b) (fun x => t l x b)) := by
  obtain ⟨c, R, hr, hm, hrun⟩ := h₁
  obtain ⟨d, S, hs', hms, hrun'⟩ := h₂
  obtain ⟨p, hp, hmp, hP⟩ := poly_size_bound hs
  let B n := R (p n) + S (p n) + 1
  refine ⟨max c d, B, (((hr.add hs').comp hp).add (PB.const 1)),
    fun _ _ hab => Nat.add_le_add_right (Nat.add_le_add (hm (hmp hab)) (hms (hmp hab))) _, ?_⟩
  intro l hl a z ha
  have hsz := hP a
  rcases e : sel a with x | y
  · rw [e] at ha hsz
    have hx : size x ≤ p (size a) := by rw [size_inl] at hsz; omega
    exact (Stepped.branch_runs_inl e (hrun l hl x z ha)).mono
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (by have := hm hx; change R (size x) + 1 ≤ B (size a); dsimp only [B]; omega)
  · rw [e] at ha hsz
    have hy : size y ≤ p (size a) := by rw [size_inr] at hsz; omega
    exact (Stepped.branch_runs_inr e (hrun' l hl y z ha)).mono
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right _ _)))
      (by have := hms hy; change S (size y) + 1 ≤ B (size a); dsimp only [B]; omega)

theorem BoundedRuns.optBind {α ι β : Type} [HasSize α] [HasSize ι] [HasSize β]
    [Enc α] [Enc ι] [Enc β] [Carried α] [Carried ι] [Carried β]
    [SizeLeLen α] [SizeLeLen ι] [SizeLeLen β]
    {M : Stepped α (Option ι)} {N : Stepped (α × ι) β} [IsPolyT M]
    {dflt : α → β} {s : ℕ → α → Option ι → Prop} {t : ℕ → (α × ι) → β → Prop}
    (hM : BoundedRuns M s) (hN : BoundedRuns N t) (hd : PolyT dflt) :
    BoundedRuns (Stepped.optBind M N dflt) (fun l a b =>
      ∃ o, s l a o ∧ o.elim (dflt a = b) (fun i => t l (a, i) b)) := by
  have h := hM.bind (hN.branch (BoundedRuns.ofFun hd) (IsPolyT.optSel_poly (α := α) (ι := ι)))
  apply h.mono
  rintro l a b ⟨o, h₁, h₂⟩
  exact ⟨o, h₁, by cases o <;> exact h₂⟩

end DLP.Space
