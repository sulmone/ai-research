module

public import ParsimoniousMultiplier

@[expose] public section

open scoped BigOperators

namespace DLP.Net

/-- A finite family of integer-valued tensors with ordered Boolean ports.
An edge label identifies a Boolean summation variable. An intermediate family
may use the same variable at several ports. -/
structure NetGraph (E : Type) where
  Vertex : Type
  [vertexFintype : Fintype Vertex]
  arity : Vertex → ℕ
  port : (v : Vertex) → Fin (arity v) → E
  tensor : (v : Vertex) → (Fin (arity v) → Bool) → ℤ

attribute [instance] NetGraph.vertexFintype

namespace NetGraph

variable {E F : Type}

def N [Fintype E] (_ : NetGraph E) : ℕ := Fintype.card E

def V (G : NetGraph E) : ℕ := Fintype.card G.Vertex

def Δ (G : NetGraph E) : ℕ := Finset.univ.sup G.arity

abbrev Port (G : NetGraph E) := Σ v : G.Vertex, Fin (G.arity v)

def label (G : NetGraph E) (p : G.Port) : E := G.port p.1 p.2

def incidence (G : NetGraph E) : ℕ := Fintype.card G.Port

theorem incidence_eq (G : NetGraph E) : G.incidence = ∑ v, G.arity v := by
  simp [incidence, Fintype.card_sigma]

def eval (G : NetGraph E) (x : E → Bool) : ℤ :=
  ∏ v, G.tensor v (fun i => x (G.port v i))

def val [Fintype E] [DecidableEq E] (G : NetGraph E) : ℤ := ∑ x : E → Bool, G.eval x

def rename (G : NetGraph E) (f : E → F) : NetGraph F where
  Vertex := G.Vertex
  arity := G.arity
  port v i := f (G.port v i)
  tensor := G.tensor

@[simp] theorem eval_rename (G : NetGraph E) (f : E → F) (x : F → Bool) :
    (G.rename f).eval x = G.eval (x ∘ f) := rfl

/-- Put two families of factors on the same variables. -/
def join (G H : NetGraph E) : NetGraph E where
  Vertex := G.Vertex ⊕ H.Vertex
  arity := Sum.elim G.arity H.arity
  port
    | .inl v, i => G.port v i
    | .inr v, i => H.port v i
  tensor
    | .inl v, x => G.tensor v x
    | .inr v, x => H.tensor v x

@[simp] theorem eval_join (G H : NetGraph E) (x : E → Bool) :
    (G.join H).eval x = G.eval x * H.eval x := by
  unfold eval
  change (∏ v : G.Vertex ⊕ H.Vertex, (G.join H).tensor v _) = _
  rw [Fintype.prod_sum_type]
  rfl

@[simp] theorem V_join (G H : NetGraph E) : (G.join H).V = G.V + H.V := by
  change Fintype.card (G.Vertex ⊕ H.Vertex) = _
  exact Fintype.card_sum

@[simp] theorem incidence_join (G H : NetGraph E) :
    (G.join H).incidence = G.incidence + H.incidence := by
  simp [incidence_eq, join, Fintype.sum_sum_type]

theorem arity_le_Δ (G : NetGraph E) (v : G.Vertex) : G.arity v ≤ G.Δ :=
  Finset.le_sup (Finset.mem_univ v)

theorem Δ_le (G : NetGraph E) {d : ℕ} (h : ∀ v, G.arity v ≤ d) : G.Δ ≤ d :=
  Finset.sup_le (fun v _ => h v)

theorem Δ_join_le (G H : NetGraph E) : (G.join H).Δ ≤ max G.Δ H.Δ := by
  apply Δ_le
  rintro (v | v)
  · exact (G.arity_le_Δ v).trans (le_max_left ..)
  · exact (H.arity_le_Δ v).trans (le_max_right ..)

def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

theorem prod_ind {I : Type} [Fintype I] (p : I → Prop)
    [∀ i, Decidable (p i)] [Decidable (∀ i, p i)] :
    (∏ i, ind (p i)) = ind (∀ i, p i) := by
  by_cases h : ∀ i, p i
  · simp [ind, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [ind, h]
    · simp [ind, hi]

/-- Reindex a sum by a bijection of the subsets that can contribute. -/
theorem sum_supported {A B : Type} [Fintype A] [Fintype B]
    (P : A → Prop) (Q : B → Prop) (f : A → ℤ) (g : B → ℤ) (r : A → B)
    (zeroA : ∀ a, ¬ P a → f a = 0) (zeroB : ∀ b, ¬ Q b → g b = 0)
    (maps : ∀ a, P a → Q (r a))
    (inj : ∀ a a', P a → P a' → r a = r a' → a = a')
    (surj : ∀ b, Q b → ∃ a, P a ∧ r a = b)
    (value : ∀ a, P a → f a = g (r a)) :
    (∑ a, f a) = ∑ b, g b := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ Q]
  have hA : ∑ a ∈ Finset.univ.filter (fun a => ¬ P a), f a = 0 :=
    Finset.sum_eq_zero (fun a ha => zeroA a (Finset.mem_filter.mp ha).2)
  have hB : ∑ b ∈ Finset.univ.filter (fun b => ¬ Q b), g b = 0 :=
    Finset.sum_eq_zero (fun b hb => zeroB b (Finset.mem_filter.mp hb).2)
  rw [hA, hB, add_zero, add_zero]
  apply Finset.sum_bij (fun a _ => r a)
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, maps a (Finset.mem_filter.mp ha).2⟩
  · intro a ha a' ha' h
    exact inj a a' (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha').2 h
  · intro b hb
    obtain ⟨a, ha, he⟩ := surj b (Finset.mem_filter.mp hb).2
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, he⟩
  · intro a ha
    exact value a (Finset.mem_filter.mp ha).2

end NetGraph

/-- Little-endian Boolean words in the natural order (0,\ldots,2^b-1). -/
def wordEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) :=
  (Equiv.piCongrRight (fun _ : Fin b => finTwoEquiv.symm)).trans finFunctionFinEquiv

@[simp] theorem wordEquiv_val {b : ℕ} (x : Fin b → Bool) :
    (wordEquiv b x).val = bitsOf x := by
  rw [wordEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply]
  unfold bitsOf
  apply Finset.sum_congr rfl
  intro i _
  cases h : x i <;> simp [h, Equiv.piCongrRight_apply, finTwoEquiv]

theorem bitsOf_lt {b : ℕ} (x : Fin b → Bool) : bitsOf x < 2 ^ b := by
  rw [← wordEquiv_val]
  exact (wordEquiv b x).isLt

theorem bitsOf_injective (b : ℕ) : Function.Injective (@bitsOf b) := by
  intro x y h
  apply (wordEquiv b).injective
  exact Fin.ext (by simpa using h)

theorem bitsOf_word {b : ℕ} (n : Fin (2 ^ b)) : bitsOf ((wordEquiv b).symm n) = n := by
  rw [← wordEquiv_val, Equiv.apply_symm_apply]

end DLP.Net
