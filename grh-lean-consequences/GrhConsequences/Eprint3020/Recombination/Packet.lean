module

public import GrhConsequences.Eprint3020.Recombination.Basic

@[expose] public section

/-!
# Recombination, part 3: the child factors over packets ((D.16) ingredient I4)

Each mode lives in one packet, and a row's mode coefficients are nonzero only for
modes of its own packet. Then coefficient extraction factors over packets, and the
child `Z_{g,β}` is `Σ_s w_g(e, s) Π_k P_{g,β,k}(s)`: old-vertex tensors times one
packet tensor per packet, as in [12, D.4.6].
-/

open MvPolynomial Finset

namespace Eprint3020.Recombination

variable {R : Type*} [CommRing R]

section Supp

variable {𝓩 : Type*} [DecidableEq 𝓩]

/-- Polynomials whose monomials only use variables satisfying `A`. A subalgebra. -/
def suppIn (A : 𝓩 → Prop) : Subalgebra R (MvPolynomial 𝓩 R) where
  carrier := {p | ∀ d, p.coeff d ≠ 0 → ∀ z, d z ≠ 0 → A z}
  mul_mem' := by
    intro p q hp hq d hd z hz
    rw [coeff_mul] at hd
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    subst hx
    rw [Finsupp.add_apply] at hz
    by_cases h1 : x.1 z = 0
    · rw [h1, zero_add] at hz
      exact hq _ (right_ne_zero_of_mul hne) z hz
    · exact hp _ (left_ne_zero_of_mul hne) z h1
  add_mem' := by
    intro p q hp hq d hd z hz
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
    by_cases h : p.coeff d = 0
    · rw [h, zero_add] at hd; exact hq d hd z hz
    · exact hp d h z hz
  algebraMap_mem' := by
    intro r d hd z hz
    rw [MvPolynomial.algebraMap_eq, coeff_C] at hd
    split_ifs at hd with h
    · subst h; exact absurd rfl hz
    · exact absurd rfl hd

lemma C_mul_X_mem_suppIn (A : 𝓩 → Prop) (c : R) (z : 𝓩) (h : c ≠ 0 → A z) :
    C c * X z ∈ suppIn (R := R) A := by
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul]; exact zero_mem _
  intro d hd z' hz'
  rw [coeff_C_mul, MvPolynomial.coeff_X] at hd
  split_ifs at hd with hdz
  · subst hdz
    have : z' = z := by
      by_contra hne
      exact hz' (Finsupp.single_eq_of_ne (fun h => hne h))
    subst this; exact h hc
  · simp at hd

/-- coefficient extraction splits along a partition of the variables -/
lemma coeff_mul_split (A : 𝓩 → Prop) [DecidablePred A] {p q : MvPolynomial 𝓩 R}
    (hp : p ∈ suppIn A) (hq : q ∈ suppIn (fun z => ¬ A z)) (γ : 𝓩 →₀ ℕ) :
    (p * q).coeff γ = p.coeff (γ.filter A) * q.coeff (γ.filter (fun z => ¬ A z)) := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (γ.filter A, γ.filter (fun z => ¬ A z))]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_contra hnz
    have h1 := hp _ (left_ne_zero_of_mul hnz)
    have h2 := hq _ (right_ne_zero_of_mul hnz)
    apply hne
    subst hx
    refine Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_)
    · rw [Finsupp.filter_apply, Finsupp.add_apply]
      by_cases hA : A z
      · have : x.2 z = 0 := by by_contra h; exact h2 z h hA
        rw [ite_eq_left hA, this, add_zero]
      · have : x.1 z = 0 := by by_contra h; exact hA (h1 z h)
        rw [ite_eq_right hA, this]
    · rw [Finsupp.filter_apply, Finsupp.add_apply]
      by_cases hA : A z
      · have : x.2 z = 0 := by by_contra h; exact h2 z h hA
        rw [ite_eq_right (not_not.2 hA), this]
      · have : x.1 z = 0 := by by_contra h; exact hA (h1 z h)
        rw [ite_eq_left hA, this, zero_add]
  · intro h
    exfalso; apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact Finsupp.filter_add_filter_not γ A

variable {K : Type*} [DecidableEq K] (mk : 𝓩 → K)

omit [DecidableEq K] in
lemma prod_mem_suppIn (pk : K → MvPolynomial 𝓩 R)
    (hpk : ∀ k, pk k ∈ suppIn (fun z => mk z = k)) (s : Finset K) :
    ∏ k ∈ s, pk k ∈ suppIn (fun z => mk z ∈ s) := by
  refine Subalgebra.prod_mem _ fun k hk => ?_
  intro d hd z hz
  have := hpk k d hd z hz
  show mk z ∈ s
  rw [this]; exact hk

/-- coefficient extraction factors over a product of polynomials in disjoint variable blocks -/
lemma coeff_prod_split (pk : K → MvPolynomial 𝓩 R)
    (hpk : ∀ k, pk k ∈ suppIn (fun z => mk z = k)) (s : Finset K) (γ : 𝓩 →₀ ℕ) :
    (∏ k ∈ s, pk k).coeff (γ.filter (fun z => mk z ∈ s)) =
      ∏ k ∈ s, (pk k).coeff (γ.filter (fun z => mk z = k)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : γ.filter (fun z => mk z ∈ (∅ : Finset K)) = 0 := by
      ext z; simp
    rw [this, Finset.prod_empty, Finset.prod_empty, coeff_one]
    simp
  | insert k0 s hk0 ih =>
    rw [Finset.prod_insert hk0, Finset.prod_insert hk0]
    have hq : ∏ k ∈ s, pk k ∈ suppIn (fun z => ¬ mk z = k0) := by
      intro d hd z hz h
      have : mk z ∈ s := prod_mem_suppIn mk pk hpk s d hd z hz
      rw [h] at this; exact hk0 this
    rw [coeff_mul_split (fun z => mk z = k0) (hpk k0) hq]
    congr 1
    · congr 1
      ext z
      simp only [Finsupp.filter_apply]
      split_ifs with h1 h2 <;> simp_all
    · rw [← ih]
      congr 1
      ext z
      simp only [Finsupp.filter_apply]
      split_ifs with h1 h2 h3 <;> simp_all

lemma coeff_prod_split_univ [Fintype K] (pk : K → MvPolynomial 𝓩 R)
    (hpk : ∀ k, pk k ∈ suppIn (fun z => mk z = k)) (γ : 𝓩 →₀ ℕ) :
    (∏ k, pk k).coeff γ = ∏ k, (pk k).coeff (γ.filter (fun z => mk z = k)) := by
  have h := coeff_prod_split mk pk hpk Finset.univ γ
  have hγ : γ.filter (fun z => mk z ∈ (Finset.univ : Finset K)) = γ := by
    ext z; simp
  rwa [hγ] at h

end Supp

namespace NodeData

variable (N : NodeData R)

/-- Packet structure of one node: rows and modes lie in packets; a row has nonzero
mode coefficients only for modes of its own packet. -/
structure Packets (N : NodeData R) where
  K : Type*
  [fK : Fintype K]
  [dK : DecidableEq K]
  rk : (g : N.G) → N.Rw g → K
  pkt : N.Z → K
  hcoef : ∀ g x z, N.coef g x z ≠ 0 → pkt z.1 = rk g x

attribute [instance] Packets.fK Packets.dK

variable (Pk : N.Packets)

/-- the row product of group `g` inside packet `k` -/
noncomputable def Qpk (g : N.G) (k : Pk.K) (s : N.S g) : MvPolynomial (N.Tg g) R :=
  ∏ x ∈ Finset.univ.filter (fun x => Pk.rk g x = k),
    ell (N.yb g x s) (rowPoly (N.loc g x s) (N.coef g x))

/-- the packet tensor of packet `k` in the child of group `g` for mode vector `β` ([12] D.4.6):
extracted coefficient times the substitutions of the modes of packet `k` sourced at `g`. -/
noncomputable def packetT (g : N.G) (β : (g : N.G) → (N.Tg g →₀ ℕ)) (k : Pk.K) (s : N.S g) : R :=
  (N.Qpk Pk g k s).coeff ((β g).filter (fun z => Pk.pkt z.1 = k)) *
    ∏ z ∈ Finset.univ.filter (fun z => N.src z = g ∧ Pk.pkt z = k), N.Lsub z g s ^ N.expo β z

lemma Qpk_mem (g : N.G) (k : Pk.K) (s : N.S g) :
    N.Qpk Pk g k s ∈ suppIn (fun z : N.Tg g => Pk.pkt z.1 = k) := by
  classical
  refine Subalgebra.prod_mem _ fun x hx => ?_
  have hxk : Pk.rk g x = k := (Finset.mem_filter.1 hx).2
  have hrow : rowPoly (N.loc g x s) (N.coef g x) ∈ suppIn (fun z : N.Tg g => Pk.pkt z.1 = k) :=
    add_mem (Subalgebra.algebraMap_mem _ _) (sum_mem fun z _ =>
      C_mul_X_mem_suppIn _ _ _ fun hc => (Pk.hcoef g x z hc).trans hxk)
  cases h : N.yb g x s
  · exact sub_mem (one_mem _) hrow
  · exact hrow

lemma Q_eq_prod_Qpk (g : N.G) (s : N.S g) : N.Q g s = ∏ k, N.Qpk Pk g k s := by
  classical
  unfold Q Qpk
  rw [Finset.prod_fiberwise]

/-- **The child value factors over packets** ((D.16), ingredient I4):
`Z_{g,β}(e) = Σ_s w_g(e, s) Π_k P_{g,β,k}(s)`. This factors a *value*: each packet function
`P_{g,β,k}` still receives the whole group assignment `s`. It does not construct a child
network, and it does not show that packet `k` reads only its own ports. -/
theorem child_eq_packets (g : N.G) (β : (g : N.G) → (N.Tg g →₀ ℕ)) (e : N.Eb g) :
    N.child g β e = ∑ s : N.S g, N.w g e s * ∏ k, N.packetT Pk g β k s := by
  classical
  unfold child
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc]
  congr 1
  unfold packetT
  rw [Finset.prod_mul_distrib, N.Q_eq_prod_Qpk Pk g s,
    coeff_prod_split_univ (fun z : N.Tg g => Pk.pkt z.1) _ (fun k => N.Qpk_mem Pk g k s)]
  congr 1
  rw [← Finset.prod_fiberwise (Finset.univ.filter (fun z => N.src z = g)) Pk.pkt]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.filter_filter]

end NodeData

end Eprint3020.Recombination
