module

public import GrhConsequences.Eprint3020.Recombination.Basic

@[expose] public section

/-!
# Recombination, part 2: a Boolean tensor network with open terminals

We define a finite Boolean tensor network with open boundary edges, its
contraction `Z(η)`, the doubled ("deformed") value `F_η` for a wire matrix `W`
(the paper's `F_η(T)` at a fixed node), and prove

* `Fdef_one`: with `W = 1` (the paper's `W(0) = I`), `F_η = Z(η)`;
* `btn_lemma51_ii`: for any grouping of the vertices and any mode data obeying
  the (D.12) hypothesis, for every `η`,
  `F_η ≡ Σ_{β : Σ w_Z β_Z < p} Π_g Z_{g,β}(η_g) (mod I)`,
  where `Z_{g,β}` reads only the boundary bits hosted by group `g`.

Bipartiteness is not needed for the algebra; it is only used by the packet
construction, which is outside this file.
-/

open MvPolynomial Finset

namespace Eprint3020.Recombination

variable {R : Type*} [CommRing R]

/-- A finite Boolean tensor network with open boundary edges. Internal edge `e` joins
its row end `rowv e` to its column end `colv e`; boundary edge `b` hangs at `hb b`.
`T v x η` is the entry of vertex `v` at internal bits `x` and boundary bits `η`; it may
read only the edges at `v`. -/
structure BTN (R : Type*) [CommRing R] where
  V : Type*
  [fV : Fintype V]
  [dV : DecidableEq V]
  E : Type*
  [fE : Fintype E]
  [dE : DecidableEq E]
  Bd : Type*
  [fB : Fintype Bd]
  [dB : DecidableEq Bd]
  rowv : E → V
  colv : E → V
  hb : Bd → V
  T : V → (E → Bool) → (Bd → Bool) → R
  loc_T : ∀ v x x' η η', (∀ e, (rowv e = v ∨ colv e = v) → x e = x' e) →
    (∀ b, hb b = v → η b = η' b) → T v x η = T v x' η'

attribute [instance] BTN.fV BTN.dV BTN.fE BTN.dE BTN.fB BTN.dB

/-- `bit b = 1` if `b`, else `0`. -/
def bit (b : Bool) : R := if b then 1 else 0

lemma ell_bit (y x : Bool) : ell y (bit x : R) = if y = x then 1 else 0 := by
  cases y <;> cases x <;> simp [ell, bit]

namespace BTN

variable (N : BTN R)

/-- The contraction with open boundary edges fixed to `η`. -/
noncomputable def contr (η : N.Bd → Bool) : R := ∑ x : N.E → Bool, ∏ v, N.T v x η

/-- Ports: `inl e` is the row port of edge `e`, `inr e` its column port. -/
abbrev Pt := N.E ⊕ N.E

/-- owner vertex of a port -/
def owner : N.Pt → N.V
  | Sum.inl e => N.rowv e
  | Sum.inr e => N.colv e

/-- vertex tensor read on independent port bits (row ports `Y`, column ports `X`) -/
def Tp (v : N.V) (σ : N.Pt → Bool) (η : N.Bd → Bool) : R :=
  N.T v (fun e => if N.rowv e = v then σ (Sum.inl e) else σ (Sum.inr e)) η

lemma Tp_local (v : N.V) (σ σ' : N.Pt → Bool) (η η' : N.Bd → Bool)
    (hσ : ∀ p, N.owner p = v → σ p = σ' p) (hη : ∀ b, N.hb b = v → η b = η' b) :
    N.Tp v σ η = N.Tp v σ' η' := by
  unfold Tp
  refine N.loc_T v _ _ η η' (fun e he => ?_) hη
  by_cases hr : N.rowv e = v
  · simp only [hr, ite_true]; exact hσ (Sum.inl e) hr
  · have hc : N.colv e = v := he.resolve_left hr
    simp only [hr, ite_false]; exact hσ (Sum.inr e) hc

/-- The doubled value at a wire matrix `W` (paper (D.8) at a fixed node `T`):
`F_η = Σ_{X,Y} A(Y;η) B(X;η) Π_x l_{Y_x}((W X)_x)`. -/
noncomputable def Fdef (W : N.E → N.E → R) (η : N.Bd → Bool) : R :=
  ∑ σ : N.Pt → Bool, (∏ v, N.Tp v σ η) *
    ∏ x, ell (σ (Sum.inl x)) (∑ y, W x y * bit (σ (Sum.inr y)))

/-- `W(0) = I`: the doubled value at the identity matrix is the contraction. -/
theorem Fdef_one (η : N.Bd → Bool) :
    N.Fdef (fun x y => if x = y then 1 else 0) η = N.contr η := by
  classical
  unfold Fdef contr
  rw [← (Equiv.sumArrowEquivProdArrow N.E N.E Bool).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hrow : ∀ Y : N.E → Bool,
      ∏ x, ell (((Equiv.sumArrowEquivProdArrow N.E N.E Bool).symm (Y, X)) (Sum.inl x))
        (∑ y, (if x = y then (1 : R) else 0) *
          bit (((Equiv.sumArrowEquivProdArrow N.E N.E Bool).symm (Y, X)) (Sum.inr y))) =
      if Y = X then 1 else 0 := by
    intro Y
    simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ell_bit]
    rw [Finset.prod_boole]
    simp [_root_.funext_iff]
  simp_rw [hrow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold Tp
  congr 1
  funext e
  simp

/-! ## Grouping by a label coordinate and the induced node data -/

variable {G : Type*} [Fintype G] [DecidableEq G] (grp : N.V → G)

/-- group of a port -/
def gp (p : N.Pt) : G := grp (N.owner p)

/-- extend group-`g` port bits by `false` -/
def extS (g : G) (s : {p : N.Pt // N.gp grp p = g} → Bool) (p : N.Pt) : Bool :=
  if h : N.gp grp p = g then s ⟨p, h⟩ else false

/-- extend group-`g` boundary bits by `false` -/
def extB (g : G) (e : {b : N.Bd // grp (N.hb b) = g} → Bool) (b : N.Bd) : Bool :=
  if h : grp (N.hb b) = g then e ⟨b, h⟩ else false

/-- Mode data for one node: modes with target and source groups, their linear
substitutions `L_Z(X) = Σ_y Lc Z y X_y`, the row coefficients `c_{x,Z}`. -/
structure Modes (N : BTN R) (G : Type*) where
  Z : Type*
  [fZ : Fintype Z]
  [dZ : DecidableEq Z]
  tgt : Z → G
  src : Z → G
  Lc : Z → N.E → R
  coefB : N.E → Z → R

attribute [instance] Modes.fZ Modes.dZ

variable (W : N.E → N.E → R) (Md : Modes N G)

/-- The grouped node data induced by the network, the grouping, the wire matrix
and the modes. Group `g` carries all port bits and boundary bits of its vertices. -/
@[reducible] noncomputable def toNode : NodeData R where
  G := G
  S g := {p : N.Pt // N.gp grp p = g} → Bool
  Eb g := {b : N.Bd // grp (N.hb b) = g} → Bool
  w g e s := ∏ v ∈ Finset.univ.filter (fun v => grp v = g), N.Tp v (N.extS grp g s) (N.extB grp g e)
  Z := Md.Z
  tgt := Md.tgt
  src := Md.src
  Lsub z g s := ∑ y, Md.Lc z y * bit (N.extS grp g s (Sum.inr y))
  Rw g := {x : N.E // grp (N.rowv x) = g}
  yb _g x s := s ⟨Sum.inl x.1, x.2⟩
  loc g x s := ∑ y, W x.1 y * bit (N.extS grp g s (Sum.inr y))
  coef _g x z := Md.coefB x.1 z.1

/-- global port bits from group port bits -/
def ofGroups (τ : (g : G) → ({p : N.Pt // N.gp grp p = g} → Bool)) (p : N.Pt) : Bool :=
  τ (N.gp grp p) ⟨p, rfl⟩

/-- the reindexing of port assignments by groups -/
def groupEquiv : (N.Pt → Bool) ≃ ((g : G) → ({p : N.Pt // N.gp grp p = g} → Bool)) where
  toFun σ g p := σ p.1
  invFun τ := N.ofGroups grp τ
  left_inv σ := rfl
  right_inv τ := by
    funext g p
    obtain ⟨p, hp⟩ := p
    subst hp
    rfl

omit [Fintype G] in
lemma extS_ofGroups (τ : (g : G) → ({p : N.Pt // N.gp grp p = g} → Bool)) (g : G) (p : N.Pt) :
    N.extS grp g (τ g) p = if N.gp grp p = g then N.ofGroups grp τ p else false := by
  unfold extS ofGroups
  split_ifs with h
  · subst h; rfl
  · rfl

omit [Fintype G] in
lemma bit_extS (τ : (g : G) → ({p : N.Pt // N.gp grp p = g} → Bool)) (g : G) (p : N.Pt) :
    (bit (N.extS grp g (τ g) p) : R) =
      if N.gp grp p = g then bit (N.ofGroups grp τ p) else 0 := by
  rw [extS_ofGroups]; split_ifs <;> simp [bit]

/-- the weights of the grouped data multiply to the product of all vertex tensors -/
lemma prod_w (σ : N.Pt → Bool) (η : N.Bd → Bool) :
    ∏ v, N.Tp v σ η =
      ∏ g, (N.toNode grp W Md).w g (fun b => η b.1) (N.groupEquiv grp σ g) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ grp]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun v hv => ?_
  have hvg : grp v = g := (Finset.mem_filter.1 hv).2
  refine N.Tp_local v _ _ _ _ (fun p hp => ?_) (fun b hb' => ?_)
  · have : N.gp grp p = g := by simp [gp, hp, hvg]
    unfold extS
    rw [dite_eq_left this]
    rfl
  · have : grp (N.hb b) = g := by rw [hb', hvg]
    simp [extB, this]

/-- the row factors regroup by the group of the row vertex -/
lemma prod_rows (f : N.E → R) :
    ∏ x, f x = ∏ g, ∏ x : {x : N.E // grp (N.rowv x) = g}, f x.1 := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun x => grp (N.rowv x))]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [← Finset.prod_subtype_eq_prod_filter]
  refine Finset.prod_bij (fun x _ => ⟨x.1, by simpa using x.2⟩) (by simp) ?_ ?_ ?_
  · intro a _ b _ hab
    exact Subtype.ext (by simpa using congrArg Subtype.val hab)
  · intro b _
    exact ⟨⟨b.1, by simpa using b.2⟩, by simp, rfl⟩
  · intro x _; rfl

/-- The true row forms in grouped variables. -/
noncomputable def rfG (τ : (g : G) → ({p : N.Pt // N.gp grp p = g} → Bool)) (g : G)
    (x : {x : N.E // grp (N.rowv x) = g}) : R :=
  ∑ y, W x.1 y * bit (N.ofGroups grp τ (Sum.inr y))

lemma Fdef_eq_Fnode (η : N.Bd → Bool) :
    N.Fdef W η = (N.toNode grp W Md).Fnode (N.rfG grp W) (fun _g b => η b.1) := by
  classical
  unfold Fdef NodeData.Fnode
  refine Fintype.sum_equiv (N.groupEquiv grp) _ _ fun σ => ?_
  rw [N.prod_w grp W Md σ η, N.prod_rows grp]
  rfl

/-- **(D.12) as a hypothesis, at network level.** For every row port `x` and every
column assignment, the cross-group part of the row form is, modulo `I`, the
mode combination `Σ_{Z targeted at x's group} c_{x,Z} L_Z(X)`, where `L_Z` reads
only columns of its source group. -/
def D12 (I : Ideal R) : Prop :=
  ∀ (σ : N.Pt → Bool) (x : N.E),
    (∑ y ∈ Finset.univ.filter (fun y => grp (N.colv y) ≠ grp (N.rowv x)),
        W x y * bit (σ (Sum.inr y))) -
      ∑ z ∈ Finset.univ.filter (fun z => Md.tgt z = grp (N.rowv x)),
        Md.coefB x z * ∑ y ∈ Finset.univ.filter (fun y => grp (N.colv y) = Md.src z),
          Md.Lc z y * bit (σ (Sum.inr y)) ∈ I

omit [Fintype G] in
lemma split_rowform (σ : N.Pt → Bool) (x : N.E) :
    ∑ y, W x y * bit (σ (Sum.inr y)) =
      ∑ y ∈ Finset.univ.filter (fun y => grp (N.colv y) = grp (N.rowv x)),
          W x y * bit (σ (Sum.inr y)) +
      ∑ y ∈ Finset.univ.filter (fun y => grp (N.colv y) ≠ grp (N.rowv x)),
          W x y * bit (σ (Sum.inr y)) :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- **Lemma 5.1(ii), pointwise in `η`, for a Boolean tensor network with open
boundary edges.** Hypotheses: the (D.12) expansion modulo `I`; every row coefficient
`c_{x,Z}` in `J ^ w_Z`; `J ^ p ≤ I`. Conclusion: for every `η`,
`F_η ≡ Σ_{β : Σ w_Z β_Z < p} Π_g Z_{g,β}(η_g)  (mod I)`, and the child of group `g`
is applied to `η_g`, the boundary bits hosted by group `g` only. -/
theorem btn_lemma51_ii (J I : Ideal R) (wt : Md.Z → ℕ) (p : ℕ) (hJI : J ^ p ≤ I)
    (hc : ∀ x z, Md.coefB x z ∈ J ^ wt z) (hD : N.D12 grp W Md I) (η : N.Bd → Bool) :
    N.Fdef W η - ∑ β ∈ (Fintype.piFinset (N.toNode grp W Md).Bset).filter
        (fun β => (N.toNode grp W Md).wtot wt β < p),
        ∏ g, (N.toNode grp W Md).child g β (fun b => η b.1) ∈ I := by
  classical
  rw [N.Fdef_eq_Fnode grp W Md η]
  refine (N.toNode grp W Md).lemma51_ii J I wt p hJI (fun g x z => hc x.1 z.1) _ ?_ _
  intro τ g x
  -- translate the grouped local part and substitutions back to global bits
  set σ := N.ofGroups grp τ with hσ
  have hx : grp (N.rowv x.1) = g := x.2
  have hloc : (N.toNode grp W Md).loc g x (τ g) =
      ∑ y ∈ Finset.univ.filter (fun y => grp (N.colv y) = grp (N.rowv x.1)),
        W x.1 y * bit (σ (Sum.inr y)) := by
    show ∑ y, W x.1 y * bit (N.extS grp g (τ g) (Sum.inr y)) = _
    rw [Finset.sum_filter, hx]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [N.bit_extS grp τ g (Sum.inr y)]
    by_cases h : grp (N.colv y) = g
    · have h' : N.gp grp (Sum.inr y) = g := h
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ N.gp grp (Sum.inr y) = g := h
      rw [ite_eq_right h, ite_eq_right h', mul_zero]
  have hL : ∀ z : (N.toNode grp W Md).Tg g, (N.toNode grp W Md).Lval τ g z =
      ∑ y ∈ Finset.univ.filter (fun y => grp (N.colv y) = Md.src z.1),
        Md.Lc z.1 y * bit (σ (Sum.inr y)) := by
    intro z
    show ∑ y, Md.Lc z.1 y * bit (N.extS grp (Md.src z.1) (τ (Md.src z.1)) (Sum.inr y)) = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [N.bit_extS grp τ (Md.src z.1) (Sum.inr y)]
    by_cases h : grp (N.colv y) = (Md.src z.1)
    · have h' : N.gp grp (Sum.inr y) = (Md.src z.1) := h
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ N.gp grp (Sum.inr y) = (Md.src z.1) := h
      rw [ite_eq_right h, ite_eq_right h', mul_zero]
  have hmodes : ∑ z : (N.toNode grp W Md).Tg g,
      (N.toNode grp W Md).coef g x z * (N.toNode grp W Md).Lval τ g z =
      ∑ z ∈ Finset.univ.filter (fun z => Md.tgt z = grp (N.rowv x.1)),
        Md.coefB x.1 z * ∑ y ∈ Finset.univ.filter (fun y => grp (N.colv y) = Md.src z),
          Md.Lc z y * bit (σ (Sum.inr y)) := by
    simp_rw [hL]
    rw [hx]
    exact (Finset.sum_subtype _ (fun z => by simp) (fun z => Md.coefB x.1 z *
      ∑ y ∈ Finset.univ.filter (fun y => grp (N.colv y) = Md.src z),
        Md.Lc z y * bit (σ (Sum.inr y)))).symm
  have key := hD σ x.1
  show (∑ y, W x.1 y * bit (σ (Sum.inr y))) - _ ∈ I
  rw [N.split_rowform grp W σ x.1, hloc, hmodes]
  have : ∀ a b c : R, a + b - (a + c) = b - c := fun a b c => by ring
  rw [this]
  exact key

end BTN

/-! ## The 2-adic instance: `J = (2)`, `I = (2^p)` -/

/-- With `J = (2)` and `I = (2^p)`, `J ^ p ≤ I`. -/
lemma two_pow_le (p : ℕ) :
    (Ideal.span {(2 : R)}) ^ p ≤ Ideal.span {(2 : R) ^ p} := by
  rw [Ideal.span_singleton_pow]

/-- Lemma 5.1(ii) in its 2-adic form over any commutative ring (for instance
`A = O[z]/(z^ℓ)`, `A / 2^ϖ`, or `(ZMod (2^P))[X]/(X^ℓ)`): if `2^{w_Z} | c_{x,Z}` and
(D.12) holds modulo `2^{p_t}`, then for every `η`,
`F_η ≡ Σ_{β : Σ w_Z β_Z < p_t} Π_g Z_{g,β}(η_g)  (mod 2^{p_t})`. -/
theorem btn_lemma51_ii_two_adic (N : BTN R) {G : Type*} [Fintype G] [DecidableEq G]
    (grp : N.V → G) (W : N.E → N.E → R) (Md : BTN.Modes N G) (wt : Md.Z → ℕ) (pt : ℕ)
    (hc : ∀ x z, Md.coefB x z ∈ Ideal.span {(2 : R) ^ wt z})
    (hD : N.D12 grp W Md (Ideal.span {(2 : R) ^ pt})) (η : N.Bd → Bool) :
    N.Fdef W η - ∑ β ∈ (Fintype.piFinset (N.toNode grp W Md).Bset).filter
        (fun β => (N.toNode grp W Md).wtot wt β < pt),
        ∏ g, (N.toNode grp W Md).child g β (fun b => η b.1) ∈ Ideal.span {(2 : R) ^ pt} :=
  N.btn_lemma51_ii grp W Md (Ideal.span {(2 : R)}) _ wt pt (two_pow_le pt)
    (fun x z => by rw [Ideal.span_singleton_pow]; exact hc x z) hD η

/-- the ring `(ZMod (2^P))[X]/(X^ℓ)` of ePrint 2026/3020, §5.1 -/
abbrev Aring (P ℓ : ℕ) : Type :=
  Polynomial (ZMod (2 ^ P)) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod (2 ^ P))) ^ ℓ}

/-- Lemma 5.1(ii), pointwise in `η`, instantiated at `(ZMod (2^P))[X]/(X^ℓ)`. -/
theorem btn_lemma51_ii_ZMod (P ℓ : ℕ) (N : BTN (Aring P ℓ)) {G : Type*} [Fintype G]
    [DecidableEq G] (grp : N.V → G) (W : N.E → N.E → Aring P ℓ) (Md : BTN.Modes N G)
    (wt : Md.Z → ℕ) (pt : ℕ)
    (hc : ∀ x z, Md.coefB x z ∈ Ideal.span {(2 : Aring P ℓ) ^ wt z})
    (hD : N.D12 grp W Md (Ideal.span {(2 : Aring P ℓ) ^ pt})) (η : N.Bd → Bool) :
    N.Fdef W η - ∑ β ∈ (Fintype.piFinset (N.toNode grp W Md).Bset).filter
        (fun β => (N.toNode grp W Md).wtot wt β < pt),
        ∏ g, (N.toNode grp W Md).child g β (fun b => η b.1) ∈
      Ideal.span {(2 : Aring P ℓ) ^ pt} :=
  btn_lemma51_ii_two_adic N grp W Md wt pt hc hD η

end Eprint3020.Recombination
