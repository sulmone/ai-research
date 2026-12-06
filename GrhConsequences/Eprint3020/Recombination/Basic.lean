module

public import Mathlib

@[expose] public section

/-!
# Pointwise recombination behind Lemma 5.1(ii) of ePrint 2026/3020

Ring-generic formalization of the open-boundary version of identity (D.16) of
the OpenAI ETH paper, Appendix D.4.5-D.4.6, for one fixed boundary assignment `η`.
See `docs/recombination-identity.md` for the dictionary to the paper.
-/

open MvPolynomial Finset

namespace Eprint3020.Recombination

variable {R : Type*} [CommRing R]

/-! ## 1. The weighted `J`-adic filtration of mode polynomials -/

section Filtration

variable {𝓩 : Type*} (J : Ideal R) (wt : 𝓩 → ℕ)

/-- weighted degree `Σ_Z w_Z β_Z` of a mode monomial -/
noncomputable def wdeg (γ : 𝓩 →₀ ℕ) : ℕ := Finsupp.weight wt γ

lemma wdeg_add (a b : 𝓩 →₀ ℕ) : wdeg wt (a + b) = wdeg wt a + wdeg wt b := by
  simp [wdeg]

/-- The polynomials whose coefficient at every monomial `γ` lies in `J ^ wdeg γ`.
They form an `R`-subalgebra. -/
def filt : Subalgebra R (MvPolynomial 𝓩 R) where
  carrier := {p | ∀ γ, p.coeff γ ∈ J ^ wdeg wt γ}
  mul_mem' := by
    classical
    intro p q hp hq γ
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, wdeg_add, pow_add]
    exact Ideal.mul_mem_mul (hp _) (hq _)
  add_mem' := by
    intro p q hp hq γ
    rw [AddMonoidAlgebra.coeff_add]
    exact Ideal.add_mem _ (hp γ) (hq γ)
  algebraMap_mem' := by
    classical
    intro r γ
    rw [MvPolynomial.algebraMap_eq, coeff_C]
    split_ifs with h
    · subst h; simp [wdeg]
    · exact Ideal.zero_mem _

lemma C_mul_X_mem_filt [DecidableEq 𝓩] (c : R) (z : 𝓩) (hc : c ∈ J ^ wt z) :
    C c * X z ∈ filt J wt := by
  intro γ
  rw [coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h; simpa [wdeg, Finsupp.weight_single] using hc
  · simp

end Filtration

/-! ## 2. Row products: `l_y(u)` and the expanded row form -/

/-- `l_0(u) = 1 - u`, `l_1(u) = u` (paper: `(1-Y) + (2Y-1) u`). -/
def ell {A : Type*} [CommRing A] (y : Bool) (u : A) : A := if y then u else 1 - u

lemma ell_eq {A : Type*} [CommRing A] (y : Bool) (u : A) :
    ell y u = (if y then 0 else 1) + (if y then 1 else -1) * u := by
  cases y <;> simp [ell, sub_eq_add_neg]

lemma map_ell {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (y : Bool) (u : A) :
    f (ell y u) = ell y (f u) := by
  cases y <;> simp [ell]

/-- The expanded row form `loc + Σ_Z c_Z · Z` as a polynomial in the mode variables. -/
noncomputable def rowPoly {𝓩 : Type*} [Fintype 𝓩] (loc : R) (c : 𝓩 → R) : MvPolynomial 𝓩 R :=
  C loc + ∑ z, C (c z) * X z

lemma rowPoly_mem_filt {𝓩 : Type*} [Fintype 𝓩] [DecidableEq 𝓩] (J : Ideal R) (wt : 𝓩 → ℕ)
    (loc : R) (c : 𝓩 → R) (hc : ∀ z, c z ∈ J ^ wt z) : rowPoly loc c ∈ filt J wt :=
  add_mem (Subalgebra.algebraMap_mem _ loc)
    (sum_mem fun z _ => C_mul_X_mem_filt J wt (c z) z (hc z))

lemma ell_mem_filt {𝓩 : Type*} (J : Ideal R) (wt : 𝓩 → ℕ) (y : Bool) {u : MvPolynomial 𝓩 R}
    (hu : u ∈ filt J wt) : ell y u ∈ filt J wt := by
  cases y
  · exact sub_mem (one_mem _) hu
  · exact hu

/-! ## 3. Grouped network data at one interpolation node -/

/-- Data of one active node `(t, ζ)` of one call, after the grouping by the
`i`-th label coordinate.

* `G`      : the groups (`[64]` in the paper);
* `S g`    : Boolean assignments to all ports (row and column) of old vertices in group `g`;
* `Eb g`   : assignments to the open boundary edges hosted by vertices of group `g`;
* `w g e s`: product of the (lifted) old tensors of group `g` at ports `s`, boundary bits `e`;
* `Z`      : the mode variables; `tgt`, `src` their target and source groups;
* `Lsub Z g s` : the substitution `L_Z`, read at its source group `g = src Z`;
* `Rw g`   : the row ports of group `g`; `yb g x s` the bit `Y_x` read from `s`;
* `loc g x s` : the local part of the row form of `x`;
* `coef g x z`: the constant coefficient of mode `z` (targeted at `g`) in row `x`.
-/
structure NodeData (R : Type*) [CommRing R] where
  G : Type*
  [fG : Fintype G]
  [dG : DecidableEq G]
  S : G → Type*
  [fS : ∀ g, Fintype (S g)]
  [dS : ∀ g, DecidableEq (S g)]
  Eb : G → Type*
  w : (g : G) → Eb g → S g → R
  Z : Type*
  [fZ : Fintype Z]
  [dZ : DecidableEq Z]
  tgt : Z → G
  src : Z → G
  Lsub : Z → (g : G) → S g → R
  Rw : G → Type*
  [fR : ∀ g, Fintype (Rw g)]
  yb : (g : G) → Rw g → S g → Bool
  loc : (g : G) → Rw g → S g → R
  coef : (g : G) → Rw g → {z : Z // tgt z = g} → R

attribute [instance] NodeData.fG NodeData.dG NodeData.fS NodeData.dS NodeData.fZ NodeData.dZ
  NodeData.fR

namespace NodeData

variable (N : NodeData R)

/-- modes targeted at group `g` -/
abbrev Tg (g : N.G) := {z : N.Z // N.tgt z = g}

/-- the per-group mode polynomial `Q_g(s) = Π_{rows x of g} l_{Y_x}(loc_x + Σ_Z c_{x,Z} Z)`. -/
noncomputable def Q (g : N.G) (s : N.S g) : MvPolynomial (N.Tg g) R :=
  ∏ x : N.Rw g, ell (N.yb g x s) (rowPoly (N.loc g x s) (N.coef g x))

/-- values of the substitutions `L_Z` under a global assignment `σ`, for modes targeted at `g` -/
def Lval (σ : (g : N.G) → N.S g) (g : N.G) (z : N.Tg g) : R :=
  N.Lsub z.1 (N.src z.1) (σ (N.src z.1))

/-- The node value after the mode expansion (D.12) and before any regrouping:
`Σ_σ (Π_g w_g(η_g, σ_g)) · Π_g Π_{x ∈ g} l_{Y_x}(loc_x + Σ_Z c_{x,Z} L_Z(σ_{src Z}))`. -/
noncomputable def Fexp (η : (g : N.G) → N.Eb g) : R :=
  ∑ σ : ((g : N.G) → N.S g),
    (∏ g, N.w g (η g) (σ g)) * ∏ g, MvPolynomial.eval (N.Lval σ g) (N.Q g (σ g))

/-- a finite set containing every mode monomial that occurs in group `g` -/
noncomputable def Bset (g : N.G) : Finset (N.Tg g →₀ ℕ) :=
  Finset.univ.biUnion fun s => (N.Q g s).support

/-- A mode vector `β`, split by target group: `β g` is the exponent vector of the modes
targeted at `g`. `expo β Z` is the exponent of the mode `Z`. -/
def expo (β : (g : N.G) → (N.Tg g →₀ ℕ)) (z : N.Z) : ℕ := β (N.tgt z) ⟨z, rfl⟩

/-- The child contraction `Z_{g,β}(e)`: sum over the bits `s` of group `g` of
old tensors × extracted coefficient × substitutions of the modes sourced at `g`. -/
noncomputable def child (g : N.G) (β : (g : N.G) → (N.Tg g →₀ ℕ)) (e : N.Eb g) : R :=
  ∑ s : N.S g, N.w g e s * (N.Q g s).coeff (β g) *
    ∏ z ∈ Finset.univ.filter (fun z => N.src z = g), N.Lsub z g s ^ N.expo β z

/-! ### Regrouping the substitutions from target groups to source groups -/

lemma regroup (σ : (g : N.G) → N.S g) (β : (g : N.G) → (N.Tg g →₀ ℕ)) :
    ∏ g, ∏ z : N.Tg g, N.Lval σ g z ^ (β g z) =
      ∏ g, ∏ z ∈ Finset.univ.filter (fun z => N.src z = g), N.Lsub z g (σ g) ^ N.expo β z := by
  classical
  set h : N.Z → R := fun z => N.Lsub z (N.src z) (σ (N.src z)) ^ N.expo β z with hh
  have lhs : ∀ g, ∏ z : N.Tg g, N.Lval σ g z ^ (β g z) =
      ∏ z ∈ Finset.univ.filter (fun z => N.tgt z = g), h z := by
    intro g
    rw [← Finset.prod_subtype_eq_prod_filter]
    refine (Finset.prod_bij (fun z _ => ⟨z.1, by simpa using z.2⟩) (by simp) ?_ ?_ ?_)
    · intro a _ b _ hab
      exact Subtype.ext (by simpa using congrArg Subtype.val hab)
    · intro b _
      exact ⟨⟨b.1, by simpa using b.2⟩, Finset.mem_univ _, by ext; rfl⟩
    · rintro ⟨z, hz⟩ _
      subst hz
      rfl
  have rhs : ∀ g, ∏ z ∈ Finset.univ.filter (fun z => N.src z = g), N.Lsub z g (σ g) ^ N.expo β z =
      ∏ z ∈ Finset.univ.filter (fun z => N.src z = g), h z := by
    intro g
    refine Finset.prod_congr rfl fun z hz => ?_
    have : N.src z = g := (Finset.mem_filter.1 hz).2
    subst this
    rfl
  simp_rw [lhs, rhs]
  rw [Finset.prod_fiberwise, Finset.prod_fiberwise]

/-! ## 4. The exact pointwise recombination -/

/-- **Pointwise recombination (exact form).** For every boundary assignment `η`,
the expanded node value is the sum over mode vectors `β` of the product over groups
of the child contractions, and the child of group `g` reads only `η g`. -/
theorem recombination (η : (g : N.G) → N.Eb g) :
    N.Fexp η = ∑ β ∈ Fintype.piFinset N.Bset, ∏ g, N.child g β (η g) := by
  classical
  -- step 1: expand each evaluation over the fixed monomial set `Bset g`
  have hev : ∀ (σ : (g : N.G) → N.S g) (g : N.G),
      MvPolynomial.eval (N.Lval σ g) (N.Q g (σ g)) =
        ∑ γ ∈ N.Bset g, (N.Q g (σ g)).coeff γ * ∏ z, N.Lval σ g z ^ γ z := by
    intro σ g
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset ?_ ?_
    · intro γ hγ
      exact Finset.mem_biUnion.2 ⟨σ g, Finset.mem_univ _, hγ⟩
    · intro γ _ hγ
      rw [MvPolynomial.notMem_support_iff.1 hγ, zero_mul]
  -- step 2: distribute
  have hdist : ∀ σ : (g : N.G) → N.S g,
      (∏ g, N.w g (η g) (σ g)) * ∏ g, MvPolynomial.eval (N.Lval σ g) (N.Q g (σ g)) =
        ∑ β ∈ Fintype.piFinset N.Bset, ∏ g, (N.w g (η g) (σ g) * (N.Q g (σ g)).coeff (β g) *
          ∏ z ∈ Finset.univ.filter (fun z => N.src z = g), N.Lsub z g (σ g) ^ N.expo β z) := by
    intro σ
    rw [← Finset.prod_mul_distrib]
    simp_rw [hev, Finset.mul_sum]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := N.regroup σ β
    calc ∏ g, N.w g (η g) (σ g) * ((N.Q g (σ g)).coeff (β g) * ∏ z, N.Lval σ g z ^ (β g) z)
        = (∏ g, N.w g (η g) (σ g) * (N.Q g (σ g)).coeff (β g)) *
            ∏ g, ∏ z, N.Lval σ g z ^ (β g) z := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun g _ => by ring
      _ = (∏ g, N.w g (η g) (σ g) * (N.Q g (σ g)).coeff (β g)) *
            ∏ g, ∏ z ∈ Finset.univ.filter (fun z => N.src z = g),
              N.Lsub z g (σ g) ^ N.expo β z := by rw [this]
      _ = _ := by rw [← Finset.prod_mul_distrib]
  -- step 3: swap the sums and factor the sum over independent group bits
  unfold Fexp
  simp_rw [hdist]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold child
  rw [Fintype.prod_sum]

/-- A child vanishes when its target block of `β` lies outside every support. -/
lemma child_eq_zero_of_not_mem (g : N.G) (β : (g : N.G) → (N.Tg g →₀ ℕ)) (e : N.Eb g)
    (h : β g ∉ N.Bset g) : N.child g β e = 0 := by
  classical
  unfold child
  refine Finset.sum_eq_zero fun s _ => ?_
  have : (N.Q g s).coeff (β g) = 0 := by
    by_contra hne
    exact h (Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, MvPolynomial.mem_support_iff.2 hne⟩)
  rw [this, mul_zero, zero_mul]

/-- **The exact sum range does not matter.** Any finite set `B` of mode vectors that contains
the whole unfiltered `piFinset Bset` gives the same exact sum: the extra terms are zero.
Note: the (D.14) tuple set (`Σ w_Z β_Z < p`) need not contain `piFinset Bset`; for that set
use `lemma51_ii_superset`, which extends the *filtered* sum. -/
theorem recombination_superset (η : (g : N.G) → N.Eb g)
    (B : Finset ((g : N.G) → (N.Tg g →₀ ℕ))) (hB : Fintype.piFinset N.Bset ⊆ B) :
    N.Fexp η = ∑ β ∈ B, ∏ g, N.child g β (η g) := by
  classical
  rw [N.recombination η]
  refine Finset.sum_subset hB fun β _ hβ => ?_
  rw [Fintype.mem_piFinset] at hβ
  push Not at hβ
  obtain ⟨g, hg⟩ := hβ
  exact Finset.prod_eq_zero (Finset.mem_univ g) (N.child_eq_zero_of_not_mem g β (η g) hg)

/-! ## 5. Truncation modulo `I` (the `Σ w_Z β_Z < p_t` cut of (D.14)) -/

/-- total weighted degree of a split mode vector -/
noncomputable def wtot (wt : N.Z → ℕ) (β : (g : N.G) → (N.Tg g →₀ ℕ)) : ℕ :=
  ∑ g, wdeg (fun z : N.Tg g => wt z.1) (β g)

lemma child_mem (J : Ideal R) (wt : N.Z → ℕ)
    (hQ : ∀ g s, N.Q g s ∈ filt J (fun z : N.Tg g => wt z.1))
    (g : N.G) (β : (g : N.G) → (N.Tg g →₀ ℕ)) (e : N.Eb g) :
    N.child g β e ∈ J ^ wdeg (fun z : N.Tg g => wt z.1) (β g) := by
  unfold child
  refine Ideal.sum_mem _ fun s _ => ?_
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hQ g s (β g)))

/-- **Pointwise recombination with truncation.** If every mode coefficient carries
`J ^ w_Z` (so each mode polynomial is in the weighted filtration) and `J ^ p ≤ I`,
then for every `η`, modulo `I`, only mode vectors of total weight `< p` contribute. -/
theorem recombination_trunc (J I : Ideal R) (wt : N.Z → ℕ) (p : ℕ) (hJI : J ^ p ≤ I)
    (hQ : ∀ g s, N.Q g s ∈ filt J (fun z : N.Tg g => wt z.1)) (η : (g : N.G) → N.Eb g) :
    N.Fexp η - ∑ β ∈ (Fintype.piFinset N.Bset).filter (fun β => N.wtot wt β < p),
        ∏ g, N.child g β (η g) ∈ I := by
  classical
  rw [N.recombination η, ← Finset.sum_filter_add_sum_filter_not _ (fun β => N.wtot wt β < p),
    add_sub_cancel_left]
  refine Ideal.sum_mem _ fun β hβ => ?_
  have hp : p ≤ N.wtot wt β := le_of_not_gt (Finset.mem_filter.1 hβ).2
  apply hJI
  apply Ideal.pow_le_pow_right hp
  have : ∏ g, N.child g β (η g) ∈ ∏ g, J ^ wdeg (fun z : N.Tg g => wt z.1) (β g) :=
    Ideal.prod_mem_prod fun g _ => N.child_mem J wt hQ g β (η g)
  rwa [Finset.prod_pow_eq_pow_sum] at this

/-- The mode polynomials are in the filtration as soon as every coefficient
`c_{x,Z}` is in `J ^ w_Z` (the divisibility `2^{w_Z} | c_{x,Z}` of (D.12)). -/
lemma Q_mem_filt (J : Ideal R) (wt : N.Z → ℕ)
    (hc : ∀ g x z, N.coef g x z ∈ J ^ wt z.1) (g : N.G) (s : N.S g) :
    N.Q g s ∈ filt J (fun z : N.Tg g => wt z.1) :=
  Subalgebra.prod_mem _ fun x _ =>
    ell_mem_filt J _ _ (rowPoly_mem_filt J _ _ _ (hc g x))

/-! ## 6. From the true row forms (D.12 as a hypothesis) to the recombination -/

/-- The node value with the true row forms `rf σ g x = (W(T)X)_x`:
`F_η(T) = Σ_σ (Π_g w_g(η_g, σ_g)) Π_g Π_{x ∈ g} l_{Y_x}(rf σ g x)`. -/
noncomputable def Fnode (rf : ((g : N.G) → N.S g) → (g : N.G) → N.Rw g → R)
    (η : (g : N.G) → N.Eb g) : R :=
  ∑ σ : ((g : N.G) → N.S g),
    (∏ g, N.w g (η g) (σ g)) * ∏ g, ∏ x, ell (N.yb g x (σ g)) (rf σ g x)

lemma eval_Q (σ : (g : N.G) → N.S g) (g : N.G) :
    MvPolynomial.eval (N.Lval σ g) (N.Q g (σ g)) =
      ∏ x, ell (N.yb g x (σ g))
        (N.loc g x (σ g) + ∑ z, N.coef g x z * N.Lval σ g z) := by
  simp [Q, rowPoly, map_prod, map_ell]

/-- **Main theorem (Lemma 5.1(ii), pointwise in η, ring-generic).**
Hypotheses: (D.12) every true row form agrees modulo `I` with its mode expansion;
every mode coefficient lies in `J ^ w_Z`; `J ^ p ≤ I`. Conclusion, for every `η`:
`F_η(T) ≡ Σ_{β : Σ w_Z β_Z < p} Π_g Z_{g,β}(η_g) (mod I)`. -/
theorem lemma51_ii (J I : Ideal R) (wt : N.Z → ℕ) (p : ℕ) (hJI : J ^ p ≤ I)
    (hc : ∀ g x z, N.coef g x z ∈ J ^ wt z.1)
    (rf : ((g : N.G) → N.S g) → (g : N.G) → N.Rw g → R)
    (hrf : ∀ σ g x, rf σ g x - (N.loc g x (σ g) + ∑ z, N.coef g x z * N.Lval σ g z) ∈ I)
    (η : (g : N.G) → N.Eb g) :
    N.Fnode rf η - ∑ β ∈ (Fintype.piFinset N.Bset).filter (fun β => N.wtot wt β < p),
        ∏ g, N.child g β (η g) ∈ I := by
  have h1 := N.recombination_trunc J I wt p hJI (N.Q_mem_filt J wt hc) η
  have h2 : N.Fnode rf η - N.Fexp η ∈ I := by
    rw [← Ideal.Quotient.eq]
    unfold Fnode Fexp
    simp only [map_sum, map_mul, map_prod, eval_Q, map_ell]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun x _ => ?_
    congr 1
    exact Ideal.Quotient.eq.2 (hrf σ g x)
  have := Ideal.add_mem I h2 h1
  rwa [sub_add_sub_cancel] at this

/-! ## 7. Any truncated tuple range, e.g. the full (D.14) set

Added after review: `recombination_superset` needs a superset of the *unfiltered* support,
which the (D.14) set need not be. Here we extend the *filtered* sum instead. -/

/-- Extending the filtered sum: any finite `B` on which every `β` has `Σ w_Z β_Z < p`, and
which contains every such `β` of `piFinset Bset`, gives the same sum, because a child whose
block lies outside every support vanishes (`child_eq_zero_of_not_mem`). -/
theorem sum_filter_eq_sum_superset (wt : N.Z → ℕ) (p : ℕ) (η : (g : N.G) → N.Eb g)
    (B : Finset ((g : N.G) → (N.Tg g →₀ ℕ)))
    (hB : (Fintype.piFinset N.Bset).filter (fun β => N.wtot wt β < p) ⊆ B)
    (hBp : ∀ β ∈ B, N.wtot wt β < p) :
    ∑ β ∈ (Fintype.piFinset N.Bset).filter (fun β => N.wtot wt β < p),
        ∏ g, N.child g β (η g) = ∑ β ∈ B, ∏ g, N.child g β (η g) := by
  classical
  refine Finset.sum_subset hB fun β hβB hβ => ?_
  have hnot : β ∉ Fintype.piFinset N.Bset := fun h => hβ (Finset.mem_filter.2 ⟨h, hBp β hβB⟩)
  rw [Fintype.mem_piFinset] at hnot
  push Not at hnot
  obtain ⟨g, hg⟩ := hnot
  exact Finset.prod_eq_zero (Finset.mem_univ g) (N.child_eq_zero_of_not_mem g β (η g) hg)

/-- **Lemma 5.1(ii), pointwise in η, summed over any truncated tuple range `B`**, for
instance the full (D.14) tuple set: same hypotheses as `lemma51_ii`, plus `B` contains the
filtered support and lies below the cut `Σ w_Z β_Z < p`. -/
theorem lemma51_ii_superset (J I : Ideal R) (wt : N.Z → ℕ) (p : ℕ) (hJI : J ^ p ≤ I)
    (hc : ∀ g x z, N.coef g x z ∈ J ^ wt z.1)
    (rf : ((g : N.G) → N.S g) → (g : N.G) → N.Rw g → R)
    (hrf : ∀ σ g x, rf σ g x - (N.loc g x (σ g) + ∑ z, N.coef g x z * N.Lval σ g z) ∈ I)
    (η : (g : N.G) → N.Eb g) (B : Finset ((g : N.G) → (N.Tg g →₀ ℕ)))
    (hB : (Fintype.piFinset N.Bset).filter (fun β => N.wtot wt β < p) ⊆ B)
    (hBp : ∀ β ∈ B, N.wtot wt β < p) :
    N.Fnode rf η - ∑ β ∈ B, ∏ g, N.child g β (η g) ∈ I := by
  rw [← N.sum_filter_eq_sum_superset wt p η B hB hBp]
  exact N.lemma51_ii J I wt p hJI hc rf hrf η

end NodeData

end Eprint3020.Recombination
