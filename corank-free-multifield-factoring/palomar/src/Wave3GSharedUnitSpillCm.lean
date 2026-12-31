/- SPDX-License-Identifier: Apache-2.0 -/
module

public import KalaiOuterAcceptance
public import KalaiProposalNormalization
public import KalaiClassLaw
public import KalaiCompositeRow
public import MainPrivateGenusLimit
public import KalaiDyadicProposal
public import KalaiRootBound
public import LateInternalOverhead
public import PrivateVirtualUniform
public import CofinalIdealWinningFloorCm
public import IntegerInputScales
import all KalaiOuterAcceptance
import all KalaiProposalNormalization
import all KalaiClassLaw
import all KalaiCompositeRow
import all MainPrivateGenusLimit
import all KalaiDyadicProposal
import all KalaiRootBound
import all LateInternalOverhead
import all PrivateVirtualUniform
import all IntegerInputScales

@[expose] public section

noncomputable section
namespace Wave3GSharedUnitSpillCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000
set_option linter.style.haveILetI false

open Finset Filter Real IntegerInputScales
open KalaiClassLaw (Reduced disc cap)
open KalaiDyadicProposal (Proposal labels denominator indexed)
open KalaiProposalNormalization (Box Raw)
open KalaiOuterAcceptance (scale scale_covers)
open PrivateVirtualUniform (prob prob_mono prob_prod prob_equiv indicator)
open CofinalIdealWinningFloorCm (Seeded Experiment)
open FifthOwnRationalPopulation (workScale rootScale mainRanges workTop timeTop rootIdentity)
open scoped Classical BigOperators Topology

/-! ## Step 1: reduction from `Seeded` to `Reduced N` -/

private theorem prob_const {X : Type*} [Fintype X] [Nonempty X] (P : Prop) :
    prob (fun _ : X => P) = indicator P := by
  unfold prob
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact mul_div_cancel_left₀ (indicator P) hcard

theorem prob_nonunit_eq_reduced {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] {n fuel : ℕ} :
    prob (fun x : Seeded (KalaiCompositeRow.Classes u v) n fuel =>
      ¬ IsUnit ((KalaiCompositeRow.canonical x.1).norm : RamifiedTranslation.A u v)) =
    prob (fun x : Reduced (u * v) => ¬ IsUnit (x.a : ZMod (u * v))) := by
  let P : KalaiCompositeRow.Classes u v → Prop :=
    fun c => ¬ IsUnit ((KalaiCompositeRow.canonical c).norm : RamifiedTranslation.A u v)
  have hne : Nonempty (Experiment (KalaiCompositeRow.Classes u v) n fuel) :=
    ⟨((fun _ => KalaiCompositeRow.classEquiv (KalaiClassLaw.nonempty_reduced KalaiCompositeRow.positive).some),
      fun _ => false)⟩
  have hprod : prob (fun x : Seeded (KalaiCompositeRow.Classes u v) n fuel => P x.1) = prob P := by
    rw [prob_prod (fun (c : KalaiCompositeRow.Classes u v)
      (_ : Experiment (KalaiCompositeRow.Classes u v) n fuel) => P c)]
    unfold prob
    congr 1
    refine Finset.sum_congr rfl (fun c _ => ?_)
    exact @prob_const (Experiment (KalaiCompositeRow.Classes u v) n fuel) _ hne (P c)
  rw [hprod, ← prob_equiv KalaiCompositeRow.classEquiv P]
  apply congrArg prob
  funext x
  apply propext
  have hnorm : (KalaiCompositeRow.canonical (KalaiCompositeRow.classEquiv x)).norm = x.a := by
    rw [KalaiCompositeRow.canonical_norm, Equiv.symm_apply_apply]
  change ¬ IsUnit ((KalaiCompositeRow.canonical (KalaiCompositeRow.classEquiv x)).norm : ZMod (u * v)) ↔ _
  rw [hnorm]

/-! ## Step 2: union over prime divisors of `N` -/

theorem nonunit_iff_exists_prime_dvd {N : ℕ} (hN : 0 < N) (x : Reduced N) :
    ¬ IsUnit (x.a : ZMod N) ↔ ∃ p ∈ N.primeFactors, p ∣ x.a := by
  constructor
  · intro hnu
    have hnc : ¬ x.a.Coprime N := fun hc => hnu ((ZMod.isUnit_iff_coprime x.a N).mpr hc)
    obtain ⟨p, hp, hpa, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, hN.ne'⟩, hpa⟩
  · rintro ⟨p, hp, hpa⟩ hu
    obtain ⟨hp', hpN, _⟩ := Nat.mem_primeFactors.mp hp
    have hcop : x.a.Coprime N := (ZMod.isUnit_iff_coprime x.a N).mp hu
    exact hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpN)

/-! ## Step 3: dyadic box counting of proposals with `p ∣ a` -/

private theorem card_fin_add_dvd (M shift p : ℕ) (hp : 0 < p) (hPos : 0 < shift) :
    ((univ : Finset (Fin M)).filter (fun t => p ∣ t.val + shift)).card ≤ (M + shift) / p := by
  let S := (univ : Finset (Fin M)).filter (fun t => p ∣ t.val + shift)
  let f : Fin M → ℕ := fun t => (t.val + shift) / p
  have hmaps : ∀ t ∈ S, f t ∈ Finset.Icc 1 ((M + shift) / p) := by
    intro t ht
    have hdvd : p ∣ t.val + shift := (Finset.mem_filter.mp ht).2
    have h1 : 0 < (t.val + shift) / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp
    have h2 : (t.val + shift) / p ≤ (M + shift) / p :=
      Nat.div_le_div_right (by omega)
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hinj : Set.InjOn f (S : Set (Fin M)) := by
    intro x hx y hy hxy
    have hdx : p ∣ x.val + shift := (Finset.mem_filter.mp hx).2
    have hdy : p ∣ y.val + shift := (Finset.mem_filter.mp hy).2
    have eqx : p * f x = x.val + shift := Nat.mul_div_cancel' hdx
    have eqy : p * f y = y.val + shift := Nat.mul_div_cancel' hdy
    have hval : x.val + shift = y.val + shift := by rw [← eqx, ← eqy, hxy]
    exact Fin.ext (by omega)
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle

private theorem div_mul_le_mul_div (a b p : ℕ) : (a / p) * b ≤ (a * b) / p := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp
    apply (Nat.le_div_iff_mul_le hpos).mpr
    calc ((a / p) * b) * p = ((a / p) * p) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right b (Nat.div_mul_le_self a p)

private theorem box_dvd_card_le (K p : ℕ) (hp : 0 < p) (ij : labels K) :
    let i := ij.val.1
    let j := ij.val.2
    ((univ : Finset (Box K ij)).filter (fun z =>
      p ∣ (z.1.val + 2 ^ i) ∨ p ∣ (z.2.1.val + 2 ^ j) ∨ p ∣ (z.2.2.1.val + 1))).card ≤
      (5 * 2 ^ (K + 1)) / p := by
  intro i j
  have hbud : 2 * i + j ≤ K := KalaiDyadicProposal.mem_labels.mp ij.property
  have hexp : i + (j + (K - 2 * i - j + (i + 1))) = K + 1 := by omega
  let A1 := (univ : Finset (Fin (2 ^ i))).filter (fun t => p ∣ t.val + 2 ^ i)
  let A2 := (univ : Finset (Fin (2 ^ j))).filter (fun t => p ∣ t.val + 2 ^ j)
  let A3 := (univ : Finset (Fin (2 ^ (K - 2 * i - j)))).filter (fun t => p ∣ t.val + 1)
  let S1 := (univ : Finset (Box K ij)).filter (fun z => p ∣ z.1.val + 2 ^ i)
  let S2 := (univ : Finset (Box K ij)).filter (fun z => p ∣ z.2.1.val + 2 ^ j)
  let S3 := (univ : Finset (Box K ij)).filter (fun z => p ∣ z.2.2.1.val + 1)
  have hsub : (univ : Finset (Box K ij)).filter (fun z =>
      p ∣ (z.1.val + 2 ^ i) ∨ p ∣ (z.2.1.val + 2 ^ j) ∨ p ∣ (z.2.2.1.val + 1)) ⊆
      S1 ∪ (S2 ∪ S3) := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
  have hc1 : S1.card ≤ (2 * 2 ^ (K + 1)) / p := by
    let e1 : Box K ij ≃ Fin (2 ^ i) × (Fin (2 ^ j) × Fin (2 ^ (K - 2 * i - j)) × Fin (2 ^ (i + 1))) :=
      { toFun := fun z => (z.1, z.2)
        invFun := fun w => (w.1, w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : S1.card = (A1 ×ˢ (univ : Finset (Fin (2 ^ j) × Fin (2 ^ (K - 2 * i - j)) × Fin (2 ^ (i + 1))))).card := by
      apply Finset.card_bij (fun z _ => e1 z)
      · intro z hz
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _⟩
      · intro x _ y _ hxy; exact e1.injective hxy
      · intro w hw
        exact ⟨e1.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hw).1).2⟩, e1.apply_symm_apply w⟩
    rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hd := card_fin_add_dvd (2 ^ i) (2 ^ i) p hp (by positivity)
    have h2i : 2 ^ i + 2 ^ i = 2 * 2 ^ i := by ring
    rw [h2i] at hd
    have hmul := Nat.mul_le_mul_right (2 ^ j * (2 ^ (K - 2 * i - j) * 2 ^ (i + 1))) hd
    refine hmul.trans ((div_mul_le_mul_div _ _ p).trans_eq ?_)
    congr 1
    calc (2 * 2 ^ i) * (2 ^ j * (2 ^ (K - 2 * i - j) * 2 ^ (i + 1)))
        = 2 * (2 ^ i * (2 ^ j * (2 ^ (K - 2 * i - j) * 2 ^ (i + 1)))) := by ring
      _ = 2 * 2 ^ (K + 1) := by simp only [← pow_add, hexp]
  have hc2 : S2.card ≤ (2 * 2 ^ (K + 1)) / p := by
    let e2 : Box K ij ≃ Fin (2 ^ j) × (Fin (2 ^ i) × Fin (2 ^ (K - 2 * i - j)) × Fin (2 ^ (i + 1))) :=
      { toFun := fun z => (z.2.1, (z.1, z.2.2.1, z.2.2.2))
        invFun := fun w => (w.2.1, (w.1, w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : S2.card = (A2 ×ˢ (univ : Finset (Fin (2 ^ i) × Fin (2 ^ (K - 2 * i - j)) × Fin (2 ^ (i + 1))))).card := by
      apply Finset.card_bij (fun z _ => e2 z)
      · intro z hz
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _⟩
      · intro x _ y _ hxy; exact e2.injective hxy
      · intro w hw
        exact ⟨e2.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hw).1).2⟩, e2.apply_symm_apply w⟩
    rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hd := card_fin_add_dvd (2 ^ j) (2 ^ j) p hp (by positivity)
    have h2j : 2 ^ j + 2 ^ j = 2 * 2 ^ j := by ring
    rw [h2j] at hd
    have hmul := Nat.mul_le_mul_right (2 ^ i * (2 ^ (K - 2 * i - j) * 2 ^ (i + 1))) hd
    refine hmul.trans ((div_mul_le_mul_div _ _ p).trans_eq ?_)
    congr 1
    calc (2 * 2 ^ j) * (2 ^ i * (2 ^ (K - 2 * i - j) * 2 ^ (i + 1)))
        = 2 * (2 ^ i * (2 ^ j * (2 ^ (K - 2 * i - j) * 2 ^ (i + 1)))) := by ring
      _ = 2 * 2 ^ (K + 1) := by simp only [← pow_add, hexp]
  have hc3 : S3.card ≤ 2 ^ (K + 1) / p := by
    let e3 : Box K ij ≃ Fin (2 ^ (K - 2 * i - j)) × (Fin (2 ^ i) × Fin (2 ^ j) × Fin (2 ^ (i + 1))) :=
      { toFun := fun z => (z.2.2.1, (z.1, z.2.1, z.2.2.2))
        invFun := fun w => (w.2.1, (w.2.2.1, w.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : S3.card = (A3 ×ˢ (univ : Finset (Fin (2 ^ i) × Fin (2 ^ j) × Fin (2 ^ (i + 1))))).card := by
      apply Finset.card_bij (fun z _ => e3 z)
      · intro z hz
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _⟩
      · intro x _ y _ hxy; exact e3.injective hxy
      · intro w hw
        exact ⟨e3.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hw).1).2⟩, e3.apply_symm_apply w⟩
    rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hd := card_fin_add_dvd (2 ^ (K - 2 * i - j)) 1 p hp (by decide)
    have h1le : 2 ^ (K - 2 * i - j) + 1 ≤ 2 * 2 ^ (K - 2 * i - j) := by
      have : 1 ≤ 2 ^ (K - 2 * i - j) := Nat.one_le_pow _ _ (by decide)
      omega
    have hd' : A3.card ≤ (2 * 2 ^ (K - 2 * i - j)) / p := hd.trans (Nat.div_le_div_right h1le)
    -- Wait: `(2 * 2^(K-2i-j)) / p` gives `2 * 2^(K+1) / p`, making total `6` instead of `5`! Even simpler and still constant!
    -- Wait: let's check `(2 ^ (K - 2 * i - j))`: if `t.val + 1 ≤ 2 ^ (K - 2 * i - j)`, `f t ≤ 2 ^ (K - 2 * i - j) / p` directly!
    have hd_exact : A3.card ≤ 2 ^ (K - 2 * i - j) / p := by
      let f3 : Fin (2 ^ (K - 2 * i - j)) → ℕ := fun t => (t.val + 1) / p
      have hmaps3 : ∀ t ∈ A3, f3 t ∈ Finset.Icc 1 (2 ^ (K - 2 * i - j) / p) := by
        intro t ht
        have hdvd : p ∣ t.val + 1 := (Finset.mem_filter.mp ht).2
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp,
          Nat.div_le_div_right (by omega)⟩
      have hinj3 : Set.InjOn f3 (A3 : Set (Fin (2 ^ (K - 2 * i - j)))) := by
        intro x hx y hy hxy
        have eqx : p * f3 x = x.val + 1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2
        have eqy : p * f3 y = y.val + 1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2
        have hval : x.val + 1 = y.val + 1 := by rw [← eqx, ← eqy, hxy]
        exact Fin.ext (by omega)
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card_of_injOn f3 hmaps3 hinj3
    have hmul := Nat.mul_le_mul_right (2 ^ i * (2 ^ j * 2 ^ (i + 1))) hd_exact
    refine hmul.trans ((div_mul_le_mul_div _ _ p).trans_eq ?_)
    congr 1
    calc 2 ^ (K - 2 * i - j) * (2 ^ i * (2 ^ j * 2 ^ (i + 1)))
        = 2 ^ i * (2 ^ j * (2 ^ (K - 2 * i - j) * 2 ^ (i + 1))) := by ring
      _ = 2 ^ (K + 1) := by simp only [← pow_add, hexp]
  have hunion : (S1 ∪ (S2 ∪ S3)).card ≤ S1.card + S2.card + S3.card := by
    have u1 := Finset.card_union_le S1 (S2 ∪ S3)
    have u2 := Finset.card_union_le S2 S3
    omega
  have hsum_div : (2 * 2 ^ (K + 1)) / p + (2 * 2 ^ (K + 1)) / p + 2 ^ (K + 1) / p ≤
      (5 * 2 ^ (K + 1)) / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    have d1 := Nat.div_mul_le_self (2 * 2 ^ (K + 1)) p
    have d2 := Nat.div_mul_le_self (2 ^ (K + 1)) p
    linarith
  exact (Finset.card_le_card hsub).trans (hunion.trans ((by omega : S1.card + S2.card + S3.card ≤ _).trans hsum_div))

private def rawOfLocal {K a : ℕ} (x : Proposal K a) : Raw K := by
  have hd : x.d - 2 ^ x.i < 2 ^ x.i := by have := x.d_upper; rw [pow_succ] at this; omega
  have hu : x.u - 2 ^ x.j < 2 ^ x.j := by have := x.u_upper; rw [pow_succ] at this; omega
  have hv : x.v - 1 < 2 ^ (K - 2 * x.i - x.j) := by have := x.v_upper; have := x.hv; omega
  have hb : x.b - 1 < 2 ^ (x.i + 1) := by have := KalaiDyadicProposal.index_in_draw x; have := x.hb; omega
  exact ⟨⟨(x.i, x.j), KalaiDyadicProposal.mem_labels.mpr x.budget⟩,
    ⟨x.d - 2 ^ x.i, hd⟩, ⟨x.u - 2 ^ x.j, hu⟩, ⟨x.v - 1, hv⟩, ⟨x.b - 1, hb⟩⟩

private def rawFieldsLocal {K : ℕ} (x : Raw K) : List ℕ :=
  [x.1.val.1, x.1.val.2, x.2.1.val + 2 ^ x.1.val.1, x.2.2.1.val + 2 ^ x.1.val.2,
    x.2.2.2.1.val + 1, x.2.2.2.2.val + 1]

private theorem raw_roundtrip_local {K a : ℕ} (x : Proposal K a) :
    rawFieldsLocal (rawOfLocal x) = [x.i, x.j, x.d, x.u, x.v, x.b] := by
  simp only [rawFieldsLocal, rawOfLocal, Nat.sub_add_cancel x.d_lower,
    Nat.sub_add_cancel x.u_lower, Nat.sub_add_cancel x.hv, Nat.sub_add_cancel x.hb]

theorem card_filter_dvd_le {N K p : ℕ} (hK : cap N ≤ 2 ^ K) (hp : p.Prime) :
    (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) ≤
      20 * (denominator K : ℝ) / (p : ℝ) := by
  let S := (univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)
  let A := (Finset.Icc 1 (cap N)).filter (fun a => p ∣ a)
  have hsubA : ∀ x ∈ S, x.a ∈ A := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨x.positive,
      Nat.le_sqrt.mpr (by simpa only [pow_two] using x.leading_square_bound)⟩,
      (Finset.mem_filter.mp hx).2⟩
  have hfib : ∀ a ∈ A, (S.filter (fun x => x.a = a)).card ≤ 4 * KalaiDyadicProposal.multiplicity a := by
    intro a ha
    obtain ⟨haIcc, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp haIcc
    letI : NeZero a := ⟨Nat.ne_of_gt ha1⟩
    let S' : Finset (Reduced N) := S.filter (fun x => x.a = a)
    let toRoot : S' → KalaiRootCRT.CenteredRoot (disc N) a := fun x =>
      let z : Reduced N := x.1
      have hxa : z.a = a := (Finset.mem_filter.mp x.2).2
      ⟨z.r, by rw [← hxa]; exact z.lower, by rw [← hxa]; exact z.upper,
        by rw [← hxa]; exact z.divides⟩
    have hinj : Function.Injective toRoot := by
      intro x y hxy
      apply Subtype.ext
      have ha' : x.1.a = y.1.a :=
        (Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp y.2).2.symm
      have hr' : x.1.r = y.1.r := congrArg Subtype.val hxy
      have hc' : x.1.c = y.1.c := by
        apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr x.1.positive.ne')
        rw [x.1.equation, ha', hr', y.1.equation]
      exact KalaiAcceptedIdeal.Accepted.ext ha' hr' hc'
    let e := (KalaiRootCRT.centered_equiv (disc N) a).symm
    have hcard1 : Fintype.card S' ≤
        Fintype.card (KalaiRootCRT.ModularRoot (disc N) a) :=
      Fintype.card_le_of_injective (fun x => e (toRoot x)) (e.injective.comp hinj)
    have hroot : KalaiRootCRT.count (disc N) a ≤ 4 * KalaiDyadicProposal.multiplicity a :=
      KalaiRootBound.class_root_bound N a ha1 ha2
    rw [KalaiRootCRT.count, Nat.card_eq_fintype_card] at hroot
    change S'.card ≤ 4 * KalaiDyadicProposal.multiplicity a
    rw [← Fintype.card_coe]
    exact hcard1.trans hroot
  have hS_le : S.card ≤ 4 * ∑ a ∈ A, KalaiDyadicProposal.multiplicity a := by
    rw [Finset.card_eq_sum_card_fiberwise hsubA, Finset.mul_sum]
    exact Finset.sum_le_sum hfib
  -- Count `∑ a ∈ A, multiplicity a` via injection into filtered `Raw K`
  let decode (a : A) : indexed a.1 ≃ Proposal K a.1 :=
    ((KalaiDyadicProposal.proposed_decompositions K a.1
      (((Finset.mem_Icc.mp (Finset.mem_filter.mp a.2).1).2).trans hK)).trans
      (KalaiDyadicProposal.decomposition_indices a.1)).symm
  let BadBox (ij : labels K) : Finset (Box K ij) :=
    (univ : Finset (Box K ij)).filter (fun z =>
      p ∣ (z.1.val + 2 ^ ij.val.1) ∨ p ∣ (z.2.1.val + 2 ^ ij.val.2) ∨ p ∣ (z.2.2.1.val + 1))
  let BadRaw : Finset (Σ ij : labels K, Box K ij) :=
    (univ : Finset (labels K)).sigma BadBox
  let phi : (Σ a : A, indexed a.1) → (Σ ij : labels K, Box K ij) :=
    fun x => rawOfLocal (decode x.1 x.2)
  have hphi_inj : Function.Injective phi := by
    intro x y he
    obtain ⟨a, xa⟩ := x
    obtain ⟨b, yb⟩ := y
    let xx := decode a xa
    let yy := decode b yb
    have hr := congrArg rawFieldsLocal he
    change rawFieldsLocal (rawOfLocal xx) = rawFieldsLocal (rawOfLocal yy) at hr
    simp only [raw_roundtrip_local, List.cons.injEq, and_true] at hr
    obtain ⟨hi, hj, hd, hu, hv, hm⟩ := hr
    have hab_val : a.1 = b.1 := xx.product.symm.trans (by rw [hd, hu, hv]; exact yy.product)
    have hab : a = b := Subtype.ext hab_val
    subst hab
    have heq : xx = yy := by apply Proposal.ext <;> assumption
    have hxy : xa = yb := (decode a).injective heq
    subst hxy
    rfl
  have hphi_mem : ∀ x : Σ a : A, indexed a.1, phi x ∈ BadRaw := by
    intro x
    let xx := decode x.1 x.2
    have hpa : p ∣ x.1.1 := (Finset.mem_filter.mp x.1.2).2
    rw [← xx.product] at hpa
    have hdvd_or : p ∣ xx.d ∨ p ∣ xx.u ∨ p ∣ xx.v := by
      rcases hp.dvd_mul.mp hpa with hdu | hv
      · rcases hp.dvd_mul.mp hdu with hd2 | hu
        · exact Or.inl (hp.dvd_of_dvd_pow hd2)
        · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr hv)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change p ∣ (xx.d - 2 ^ xx.i + 2 ^ xx.i) ∨ p ∣ (xx.u - 2 ^ xx.j + 2 ^ xx.j) ∨ p ∣ (xx.v - 1 + 1)
    rw [Nat.sub_add_cancel xx.d_lower, Nat.sub_add_cancel xx.u_lower, Nat.sub_add_cancel xx.hv]
    exact hdvd_or
  have hsigma_card : (∑ a ∈ A, KalaiDyadicProposal.multiplicity a) ≤ BadRaw.card := by
    have heq_mult : ∑ a ∈ A, KalaiDyadicProposal.multiplicity a = Fintype.card (Σ a : A, indexed a.1) := by
      rw [Fintype.card_sigma, ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl (fun a _ => (KalaiDyadicProposal.multiplicity_eq_card a.1).symm)
    rw [heq_mult, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn phi
      (fun x _ => hphi_mem x) (fun x _ y _ h => hphi_inj h)
  have hBadRaw_le : (BadRaw.card : ℝ) ≤ 5 * (denominator K : ℝ) / (p : ℝ) := by
    have hsum_nat : BadRaw.card ≤ ∑ _ij ∈ (univ : Finset (labels K)), (5 * 2 ^ (K + 1)) / p := by
      dsimp only [BadRaw]
      rw [Finset.card_sigma]
      exact Finset.sum_le_sum (fun ij _ => box_dvd_card_le K p hp.pos ij)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum_nat
    have hcast : (BadRaw.card : ℝ) ≤ ((labels K).card : ℝ) * (((5 * 2 ^ (K + 1)) / p : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have hdiv_real : (((5 * 2 ^ (K + 1)) / p : ℕ) : ℝ) ≤ (5 * (2 : ℝ) ^ (K + 1)) / (p : ℝ) := by
      have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      apply (le_div_iff₀ hpR).mpr
      exact_mod_cast Nat.div_mul_le_self (5 * 2 ^ (K + 1)) p
    refine hcast.trans ((mul_le_mul_of_nonneg_left hdiv_real (Nat.cast_nonneg _)).trans_eq ?_)
    unfold denominator
    push_cast
    ring
  have hS_real : (S.card : ℝ) ≤ 4 * (BadRaw.card : ℝ) := by
    exact_mod_cast hS_le.trans (Nat.mul_le_mul_left 4 hsigma_card)
  calc (S.card : ℝ)
      ≤ 4 * (BadRaw.card : ℝ) := hS_real
    _ ≤ 4 * (5 * (denominator K : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_left hBadRaw_le (by norm_num)
    _ = 20 * (denominator K : ℝ) / (p : ℝ) := by ring

/-! ## Step 4: super-exponential dominance over `(3 / 50) * prob admit` -/

theorem shared_nonunit_spill (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {ζ : ℚ} (_zp : (0 : ℝ) < ζ) (zSmall : (ζ : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in Filter.atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ {n fuel : ℕ}
          (admit : Seeded (KalaiCompositeRow.Classes u v) n fuel → Prop),
          (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) ≤ prob admit →
          prob (fun x =>
            admit x ∧ ¬ IsUnit ((KalaiCompositeRow.canonical x.1).norm : RamifiedTranslation.A u v)) ≤
            (3 / 50 : ℝ) * prob admit := by
  filter_upwards [KalaiOuterAcceptance.eventually_acceptance_poly rh cg,
    mainRanges, IntegerInputScales.geometry,
    LateInternalOverhead.polynomial (1 / 10) (200000 * 2240) (by norm_num) (by norm_num) 4,
    timeTop.eventually_ge_atTop 0,
    eventually_ge_atTop (16 : ℕ)] with N accept main geo poly H0 N16
  intro odd rough u v hu hv hN n fuel admit hadmit
  subst hN
  let N := u * v
  have hNpos : 0 < N := by omega
  have step1 : prob (fun x : Seeded (KalaiCompositeRow.Classes u v) n fuel =>
      admit x ∧ ¬ IsUnit ((KalaiCompositeRow.canonical x.1).norm : RamifiedTranslation.A u v)) ≤
      prob (fun x : Reduced N => ¬ IsUnit (x.a : ZMod N)) := by
    have hm := prob_mono
      (p := fun x : Seeded (KalaiCompositeRow.Classes u v) n fuel =>
        admit x ∧ ¬ IsUnit ((KalaiCompositeRow.canonical x.1).norm : RamifiedTranslation.A u v))
      (q := fun x => ¬ IsUnit ((KalaiCompositeRow.canonical x.1).norm : RamifiedTranslation.A u v))
      (fun _ h => h.2)
    rwa [prob_nonunit_eq_reduced] at hm
  -- Bound `prob (fun x : Reduced N => ¬ IsUnit (x.a : ZMod N))`
  let K := scale N
  have hK : cap N ≤ 2 ^ K := scale_covers N
  have hR : KalaiClassLaw.RootBound N := KalaiRootBound.class_root_bound N
  have hacc : 1 / (448 * ((K : ℝ) + 1) ^ 3) ≤ KalaiClassLaw.proposalSuccess K hK := accept odd
  have hden_pos : (0 : ℝ) < denominator K := by
    unfold denominator
    exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (KalaiDyadicProposal.labels_nonempty K))) (by positivity)
  letI : Nonempty (Reduced N) := KalaiClassLaw.nonempty_reduced hNpos
  have hcard_eq : (Fintype.card (Reduced N) : ℝ) = 4 * denominator K * KalaiClassLaw.proposalSuccess K hK := by
    rw [KalaiClassLaw.proposal_success hK hR]
    field_simp [hden_pos.ne']
  have hcard_pos : (0 : ℝ) < Fintype.card (Reduced N) := Nat.cast_pos.mpr Fintype.card_pos
  -- Each prime `p ∈ N.primeFactors` satisfies `2 ^ topBits N < p`
  have hper_prime : ∀ p ∈ N.primeFactors,
      (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) /
        (Fintype.card (Reduced N) : ℝ) ≤
      2240 * ((K : ℝ) + 1) ^ 3 / ((2 : ℝ) ^ FifthWindowCase.topBits N) := by
    intro p hp
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_gt : (2 : ℝ) ^ FifthWindowCase.topBits N ≤ (p : ℝ) := by
      have : 2 ^ FifthWindowCase.topBits N < p := lt_of_not_ge (fun hle => rough p hp_prime hle hp_dvd)
      exact_mod_cast this.le
    have hnum := card_filter_dvd_le hK hp_prime
    have hcard_lo : 4 * denominator K / (448 * ((K : ℝ) + 1) ^ 3) ≤ (Fintype.card (Reduced N) : ℝ) := by
      rw [hcard_eq]
      have := mul_le_mul_of_nonneg_left hacc (by positivity : (0 : ℝ) ≤ 4 * denominator K)
      simpa only [mul_one_div] using this
    have h1 : (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) /
        (Fintype.card (Reduced N) : ℝ) ≤
        (20 * denominator K / (p : ℝ)) / (4 * denominator K / (448 * ((K : ℝ) + 1) ^ 3)) := by
      apply div_le_div₀ (by positivity) hnum (by positivity) hcard_lo
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hsimp : (20 * denominator K / (p : ℝ)) / (4 * denominator K / (448 * ((K : ℝ) + 1) ^ 3)) =
        2240 * ((K : ℝ) + 1) ^ 3 / (p : ℝ) := by
      field_simp [hden_pos.ne', hp_pos.ne']
      ring
    rw [hsimp] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hp_gt)
  -- Union over `p ∈ N.primeFactors`
  have hunion_prob : prob (fun x : Reduced N => ¬ IsUnit (x.a : ZMod N)) ≤
      (N.primeFactors.card : ℝ) * (2240 * ((K : ℝ) + 1) ^ 3 / ((2 : ℝ) ^ FifthWindowCase.topBits N)) := by
    unfold prob
    have hsub : (univ : Finset (Reduced N)).filter (fun x => ¬ IsUnit (x.a : ZMod N)) ⊆
        N.primeFactors.biUnion (fun p => (univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)) := by
      intro x hx
      obtain ⟨p, hp, hpa⟩ := (nonunit_iff_exists_prime_dvd hNpos x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩⟩
    have hsum_ind : (∑ x : Reduced N, indicator (¬ IsUnit (x.a : ZMod N))) =
        (((univ : Finset (Reduced N)).filter (fun x => ¬ IsUnit (x.a : ZMod N))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : IsUnit (x.a : ZMod N) <;> simp [indicator, h]
    rw [hsum_ind]
    have hcard_u : (((univ : Finset (Reduced N)).filter (fun x => ¬ IsUnit (x.a : ZMod N))).card : ℝ) ≤
        ∑ p ∈ N.primeFactors, (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (((univ : Finset (Reduced N)).filter (fun x => ¬ IsUnit (x.a : ZMod N))).card : ℝ) /
            (Fintype.card (Reduced N) : ℝ)
        ≤ (∑ p ∈ N.primeFactors, (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ)) /
            (Fintype.card (Reduced N) : ℝ) := div_le_div_of_nonneg_right hcard_u hcard_pos.le
      _ = ∑ p ∈ N.primeFactors,
            (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) /
              (Fintype.card (Reduced N) : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ _p ∈ N.primeFactors, (2240 * ((K : ℝ) + 1) ^ 3 / ((2 : ℝ) ^ FifthWindowCase.topBits N)) :=
          Finset.sum_le_sum hper_prime
      _ = (N.primeFactors.card : ℝ) * (2240 * ((K : ℝ) + 1) ^ 3 / ((2 : ℝ) ^ FifthWindowCase.topBits N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound `N.primeFactors.card ≤ N.size + 1` and `K + 1 ≤ N.size + 1`
  have hpf_le : (N.primeFactors.card : ℝ) ≤ (N.size : ℝ) + 1 := by
    have h1 : N.primeFactors.card ≤ N.primeFactorsList.length := by
      have hsub_pf : N.primeFactors ⊆ N.primeFactorsList.toFinset := by
        intro p hp
        obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact List.mem_toFinset.mpr ((Nat.mem_primeFactorsList hNpos.ne').mpr ⟨hpp, hpd⟩)
      exact (Finset.card_le_card hsub_pf).trans (List.toFinset_card_le N.primeFactorsList)
    have h2 : 2 ^ N.primeFactorsList.length ≤ N := by
      have hall : ∀ p ∈ N.primeFactorsList, 2 ≤ p := fun p hp =>
        ((Nat.mem_primeFactorsList hNpos.ne').mp hp).1.two_le
      have hprod : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          rw [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hl p List.mem_cons_self) (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))
      exact (hprod N.primeFactorsList hall).trans_eq (Nat.prod_primeFactorsList hNpos.ne')
    have h3 : N.primeFactorsList.length < N.size :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h2.trans_lt (Nat.lt_size_self N))
    exact_mod_cast (h1.trans h3.le).trans (Nat.le_succ _)
  -- Wait: let's prove `N.primeFactors.card ≤ N.primeFactorsList.length` cleanly without nodup:
  -- `N.primeFactors = N.primeFactorsList.toFinset` (`Nat.primeFactors_eq_toFinset` or `subset`!), let's double check below!
  -- Also bound `K + 1 ≤ N.size + 1`: `cap N = sqrt (4 * N) ≤ N` for `N ≥ 4`, and `clog 2 (cap N) ≤ N.size` since `cap N ≤ N ≤ 2 ^ N.size`!
  have hcap_le : cap N ≤ 2 ^ N.size := by
    have hN4 : 4 ≤ N := by change 4 ≤ u * v; omega
    have h4 : cap N ≤ N := (Nat.sqrt_le_sqrt (Nat.mul_le_mul_right N hN4)).trans_eq (Nat.sqrt_eq N)
    exact h4.trans (Nat.lt_size_self N).le
  have hK_le : K ≤ N.size := Nat.clog_le_of_le_pow hcap_le
  have hK1_le : (K : ℝ) + 1 ≤ (N.size : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hK_le 1
  -- Compare `workScale N` and `H N`
  have hH_le_W : H N ≤ workScale N := by
    have hD1 : 1 ≤ D N := geo.1
    have hDp : 0 < D N := zero_lt_one.trans_le hD1
    have hroot : rootScale N = (D N) ^ (1 / 3 : ℝ) := rfl
    have hroot_pos : 0 < rootScale N := Real.rpow_pos_of_pos hDp _
    have hid := rootIdentity geo.1 geo.2.1
    have hlog_eq : log (N : ℝ) = D N * lam N := by
      unfold D
      exact (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
    have hD_pow : (D N) ^ (1 / 3 : ℝ) * (D N) ^ (1 / 3 : ℝ) ≤ D N := by
      rw [← Real.rpow_add hDp]
      have hle := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1)
      rwa [Real.rpow_one] at hle
    have hmul : rootScale N * H N ≤ rootScale N * workScale N := by
      calc rootScale N * H N
          = ((D N) ^ (1 / 3 : ℝ) * (D N) ^ (1 / 3 : ℝ)) * lam N := by unfold H; rw [hroot]; ring
        _ ≤ D N * lam N := mul_le_mul_of_nonneg_right hD_pow (zero_le_one.trans geo.2.1)
        _ = rootScale N * workScale N := by rw [← hlog_eq, hid]
    exact le_of_mul_le_mul_left hmul hroot_pos
  -- Now `(2 : ℝ) ^ topBits N ≥ exp ((3 / 5) * workScale N) ≥ exp ((3 / 5) * H N)`
  have h2top : Real.exp ((3 / 5 : ℝ) * H N) ≤ (2 : ℝ) ^ FifthWindowCase.topBits N := by
    have ht : (3 / 5 : ℝ) * H N ≤ (FifthWindowCase.topBits N : ℝ) * Real.log 2 :=
      (mul_le_mul_of_nonneg_left hH_le_W (by norm_num)).trans main.1
    have hexp := Real.exp_le_exp.mpr ht
    have hpow : Real.exp ((FifthWindowCase.topBits N : ℝ) * Real.log 2) = (2 : ℝ) ^ FifthWindowCase.topBits N := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rwa [hpow] at hexp
  have hpoly_num : (N.primeFactors.card : ℝ) * (2240 * ((K : ℝ) + 1) ^ 3) ≤
      2240 * ((N.size : ℝ) + 1) ^ 4 := by
    have hp3 : ((K : ℝ) + 1) ^ 3 ≤ ((N.size : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hK1_le 3
    calc (N.primeFactors.card : ℝ) * (2240 * ((K : ℝ) + 1) ^ 3)
        ≤ ((N.size : ℝ) + 1) * (2240 * ((N.size : ℝ) + 1) ^ 3) :=
          mul_le_mul hpf_le (mul_le_mul_of_nonneg_left hp3 (by norm_num)) (by positivity) (by positivity)
      _ = 2240 * ((N.size : ℝ) + 1) ^ 4 := by ring
  -- `poly : 200000 * 2240 * (N.size + 1) ^ 4 ≤ exp ((1 / 10) * H N)`
  have hsmall_exp : 2240 * ((N.size : ℝ) + 1) ^ 4 / Real.exp ((3 / 5 : ℝ) * H N) ≤
      (3 / 200 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H N) := by
    have h1 : 2240 * ((N.size : ℝ) + 1) ^ 4 ≤ (1 / 200000 : ℝ) * Real.exp ((1 / 10 : ℝ) * H N) := by
      linarith only [poly]
    have h2 : 2240 * ((N.size : ℝ) + 1) ^ 4 / Real.exp ((3 / 5 : ℝ) * H N) ≤
        (1 / 200000 : ℝ) * (Real.exp ((1 / 10 : ℝ) * H N) / Real.exp ((3 / 5 : ℝ) * H N)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_sub] at h2
    have hexp_le : Real.exp ((1 / 10 : ℝ) * H N - (3 / 5 : ℝ) * H N) ≤
        Real.exp (-((ζ : ℝ) / 32) * H N) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [zSmall, H0]
    calc 2240 * ((N.size : ℝ) + 1) ^ 4 / Real.exp ((3 / 5 : ℝ) * H N)
        ≤ (1 / 200000 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H N) :=
          h2.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
      _ ≤ (3 / 200 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H N) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  have hfinal_num : prob (fun x : Reduced N => ¬ IsUnit (x.a : ZMod N)) ≤
      (3 / 200 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H N) := by
    refine hunion_prob.trans ?_
    rw [← mul_div_assoc]
    have hd : (N.primeFactors.card : ℝ) * (2240 * ((K : ℝ) + 1) ^ 3) / ((2 : ℝ) ^ FifthWindowCase.topBits N) ≤
        2240 * ((N.size : ℝ) + 1) ^ 4 / Real.exp ((3 / 5 : ℝ) * H N) :=
      div_le_div₀ (by positivity) hpoly_num (Real.exp_pos _) h2top
    exact hd.trans hsmall_exp
  calc prob (fun x : Seeded (KalaiCompositeRow.Classes u v) n fuel =>
          admit x ∧ ¬ IsUnit ((KalaiCompositeRow.canonical x.1).norm : RamifiedTranslation.A u v))
      ≤ prob (fun x : Reduced N => ¬ IsUnit (x.a : ZMod N)) := step1
    _ ≤ (3 / 200 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H N) := hfinal_num
    _ = (3 / 50 : ℝ) * ((1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H N)) := by ring
    _ ≤ (3 / 50 : ℝ) * prob admit := mul_le_mul_of_nonneg_left hadmit (by norm_num)

end Wave3GSharedUnitSpillCm

#print axioms Wave3GSharedUnitSpillCm.prob_nonunit_eq_reduced
#print axioms Wave3GSharedUnitSpillCm.card_filter_dvd_le
#print axioms Wave3GSharedUnitSpillCm.shared_nonunit_spill
