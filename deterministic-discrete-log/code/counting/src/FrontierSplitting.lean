/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- Port to Formalpedia for Lean 4.33.1. See the accompanying SOURCE-NOTES.md.
import FrontierModes
namespace Cslib.Circuits.Frontier

open Polynomial Finset
open scoped TensorNetwork


variable {R : Type*} [CommRing R]
namespace TensorNetwork

variable {V E G P : Type*}
section Modes

variable [Fintype E] [Fintype P] [DecidableEq G] [DecidableEq P] {N : TensorNetwork R Bool V E}
  {group : V → G} {packet : E → P} {slot : E → ℕ} {sym : P → G × G} {i : ℕ}

omit [CommRing R] [Fintype E] [Fintype P] [DecidableEq G] [DecidableEq P] in
private theorem group_src_eq
    (horient : ∀ e, (group (N.src e), group (N.tgt e)) =
      if (slot e).testBit i then (sym (packet e)).swap else sym (packet e)) (e : E) :
    group (N.src e) = if (slot e).testBit i then (sym (packet e)).2 else (sym (packet e)).1 := by
  have h := congrArg Prod.fst (horient e)
  split_ifs at h ⊢ <;> exact h

omit [CommRing R] [Fintype E] [Fintype P] [DecidableEq G] [DecidableEq P] in
private theorem group_tgt_eq
    (horient : ∀ e, (group (N.src e), group (N.tgt e)) =
      if (slot e).testBit i then (sym (packet e)).swap else sym (packet e)) (e : E) :
    group (N.tgt e) = if (slot e).testBit i then (sym (packet e)).1 else (sym (packet e)).2 := by
  have h := congrArg Prod.snd (horient e)
  split_ifs at h ⊢ <;> exact h

/-- The coefficient of the mode `Z = (q, y₀, b)` in the row form of `e`: for a row of the packet
`q` whose two groups differ, with digit `i` of its slot `x` equal to that of `y₀`, it is
`W_{y₀ - x}(T) ρ ^ b`, the coefficient of `j ^ b` in (D.12); otherwise zero. -/
noncomputable def cauchyModeCoeff (κ : ℤ₍₂₎ →+* R) (ζ : R) (a i : ℕ) (t : ℤ)
    (packet : E → P) (slot : E → ℕ) (sym : P → G × G) {p : ℕ} (e : E)
    (Z : P × Fin (2 ^ (i + 1)) × Fin p) : R :=
  if packet e = Z.1 ∧ (sym Z.1).1 ≠ (sym Z.1).2 ∧ (slot e).testBit i = (Z.2.1 : ℕ).testBit i then
    kernelValue κ ζ a t ((Z.2.1 : ℤ) - slot e) *
      crossRatio a i t ((Z.2.1 : ℤ) - slot e) ζ ^ (Z.2.2 : ℕ)
  else 0

/-- The form of the mode `Z = (q, y₀, b)` at the column `e'`: for a column of the packet `q` whose
two groups differ, in slot `y = y₀ + 2 ^ (i + 1) j` of the tile `y₀`, it is `j ^ b`; otherwise
zero. -/
noncomputable def cauchyModeForm (R : Type*) [CommRing R] (i : ℕ) (packet : E → P)
    (slot : E → ℕ) (sym : P → G × G) {p : ℕ} (Z : P × Fin (2 ^ (i + 1)) × Fin p) (e' : E) : R :=
  if packet e' = Z.1 ∧ (sym Z.1).1 ≠ (sym Z.1).2 ∧ slot e' % 2 ^ (i + 1) = Z.2.1 then
    ((slot e' / 2 ^ (i + 1) : ℕ) : R) ^ (Z.2.2 : ℕ)
  else 0

omit [Fintype E] in
/-- The Cauchy matrix at `T` is its local part plus its modes: the geometric expansion (D.12) on
the crossing entries. -/
private theorem cauchyValueMatrix_eq_add_sum
    (horient : ∀ e, (group (N.src e), group (N.tgt e)) =
      if (slot e).testBit i then (sym (packet e)).swap else sym (packet e))
    {a : ℕ} (hslot : ∀ e, slot e < 2 ^ a) (hia : i < a) (κ : ℤ₍₂₎ →+* R) (ζ : R) {p : ℕ}
    (hp : (2 : R) ^ p = 0) {t : ℤ} (ht : t ∈ cauchyGrid (2 ^ a)) (hti : (2 : ℤ) ^ i ∣ t)
    (hti' : ¬ (2 : ℤ) ^ (i + 1) ∣ t) (e e' : E) :
    cauchyValueMatrix κ ζ a t packet slot e e' =
      (if group (N.tgt e') = group (N.src e) then cauchyValueMatrix κ ζ a t packet slot e e'
        else 0) +
        ∑ Z : P × Fin (2 ^ (i + 1)) × Fin p,
          cauchyModeCoeff κ ζ a i t packet slot sym e Z *
            cauchyModeForm R i packet slot sym Z e' := by
  have hsrc := group_src_eq horient e
  have htgt := group_tgt_eq horient e'
  -- A mode term is nonzero only at the packet of both edges, when its groups differ, at the digit
  -- of `e` and the tile of `e'`.
  have hterm : ∀ Z : P × Fin (2 ^ (i + 1)) × Fin p,
      cauchyModeCoeff κ ζ a i t packet slot sym e Z * cauchyModeForm R i packet slot sym Z e' ≠ 0 →
        packet e = Z.1 ∧ packet e' = Z.1 ∧ (sym Z.1).1 ≠ (sym Z.1).2 ∧
          (slot e).testBit i = (Z.2.1 : ℕ).testBit i ∧ slot e' % 2 ^ (i + 1) = Z.2.1 := by
    intro Z hZ
    unfold cauchyModeCoeff cauchyModeForm at hZ
    split_ifs at hZ with h1 h2
    · exact ⟨h1.1, h2.1, h1.2.1, h1.2.2, h2.2.2⟩
    all_goals simp at hZ
  have hbit' {y₀ : ℕ} (hy : slot e' % 2 ^ (i + 1) = y₀) :
      (slot e').testBit i = y₀.testBit i := by simp [← hy, Nat.testBit_mod_two_pow]
  by_cases hloc : group (N.tgt e') = group (N.src e)
  · -- Local entries: no mode term survives.
    rw [if_pos hloc, left_eq_add]
    refine sum_eq_zero fun Z _ => by_contra fun hZ => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := hterm Z hZ
    have hb : (slot e').testBit i = (slot e).testBit i := (hbit' h5).trans h4.symm
    rw [htgt, hsrc, hb, h2, h1] at hloc
    split_ifs at hloc
    exacts [h3 hloc, h3 hloc.symm]
  rw [if_neg hloc, zero_add]
  by_cases hq : packet e = packet e'
  · -- Crossing entries of one packet: the geometric expansion.
    have hσ : (sym (packet e)).1 ≠ (sym (packet e)).2 := fun hσ => hloc <| by
      rw [htgt, hsrc, ← hq]
      split_ifs <;> simp only [hσ]
    have hb : (slot e).testBit i = (slot e').testBit i := by
      rw [htgt, hsrc, ← hq] at hloc
      cases h1 : (slot e).testBit i <;> cases h2 : (slot e').testBit i <;> simp [h1, h2] at hloc ⊢
    have h2a : 2 ^ (i + 1) ≤ 2 ^ a := Nat.pow_le_pow_right two_pos hia
    let y₀ : Fin (2 ^ (i + 1)) := ⟨slot e' % 2 ^ (i + 1), Nat.mod_lt _ (by positivity)⟩
    rw [Fintype.sum_prod_type, sum_eq_single (packet e), Fintype.sum_prod_type,
      sum_eq_single y₀]
    · have hcoef (b : Fin p) :
          cauchyModeCoeff κ ζ a i t packet slot sym e (packet e, y₀, b) *
              cauchyModeForm R i packet slot sym (packet e, y₀, b) e' =
            kernelValue κ ζ a t ((y₀ : ℕ) - slot e) *
                crossRatio a i t ((y₀ : ℕ) - slot e) ζ ^ (b : ℕ) *
              (((slot e' / 2 ^ (i + 1) : ℕ) : ℤ) : R) ^ (b : ℕ) := by
        unfold cauchyModeCoeff cauchyModeForm
        rw [if_pos ⟨rfl, hσ, hb.trans (hbit' rfl)⟩,
          if_pos ⟨hq.symm, hσ, rfl⟩, Int.cast_natCast]
      simp only [hcoef]
      rw [Fin.sum_univ_eq_sum_range (fun b => kernelValue κ ζ a t ((y₀ : ℕ) - slot e) *
          crossRatio a i t ((y₀ : ℕ) - slot e) ζ ^ b *
            (((slot e' / 2 ^ (i + 1) : ℕ) : ℤ) : R) ^ b) p,
        cauchyValueMatrix, if_pos hq]
      have hdiv := Nat.mod_add_div (slot e') (2 ^ (i + 1))
      refine kernelValue_eq_sum κ ζ hp ht (sub_mem_cauchyGrid (hslot e)
          (lt_of_lt_of_le y₀.isLt h2a)) (sub_mem_cauchyGrid (hslot e) (hslot e')) ?_
        (not_dvd_sub_sub_of_testBit_eq hti hti' y₀.isLt (hb.trans (hbit' rfl))) hia.le
      · have hslot_eq : ((slot e' : ℕ) : ℤ) =
            (y₀ : ℕ) + 2 ^ (i + 1) * (slot e' / 2 ^ (i + 1) : ℕ) := mod_cast hdiv.symm
        linear_combination hslot_eq
    · exact fun y₀' _ hne => sum_eq_zero fun b _ => by_contra fun hZ =>
        hne (Fin.ext (hterm _ hZ).2.2.2.2.symm)
    · exact fun h => absurd (mem_univ _) h
    · exact fun q' _ hne => sum_eq_zero fun Z _ => by_contra fun hZ => hne (hterm _ hZ).1.symm
    · exact fun h => absurd (mem_univ _) h
  · -- Different packets: the entry and every mode term vanish.
    rw [cauchyValueMatrix, if_neg hq]
    exact (sum_eq_zero fun Z _ => by_contra fun hZ =>
      hq ((hterm Z hZ).1.trans (hterm Z hZ).2.1.symm)).symm

/-- **The modes of the Cauchy matrix (§D.4.5).** Let the edges of `N` be packed into packets of
`2 ^ a` slots, with an orientation in coordinate `i < a`: each packet `q` has a pair of groups
`sym q`, and an edge in slot `x` of `q` runs from group `(sym q).1` to group `(sym q).2` when digit
`i` of `x` is `0`, and the other way when it is `1`. Let `t` be a grid point of valuation `i` and
`2 ^ p = 0` in `R`. Then the Cauchy matrix at `T = t + α ζ` has a mode splitting: entries between
the same group are local, and for each packet `q` whose two groups differ, each *tile* `y₀` of the
column slots `y ≡ y₀ (mod 2 ^ (i + 1))` and each `b < p` there is a mode with coefficient
`W_{y₀ - x}(T) ρ ^ b` in the row form of slot `x` (`cauchyModeCoeff`) and form `∑ j ^ b X_y` over
the columns `y = y₀ + 2 ^ (i + 1) j` of the tile (`cauchyModeForm`): the manuscript's (D.12). -/
noncomputable def cauchyModeSplitting (side : V → Bool) (hsrc : ∀ e, side (N.src e) = true)
    (htgt : ∀ e, side (N.tgt e) = false)
    (horient : ∀ e, (group (N.src e), group (N.tgt e)) =
      if (slot e).testBit i then (sym (packet e)).swap else sym (packet e))
    {a : ℕ} (hslot : ∀ e, slot e < 2 ^ a) (hia : i < a) (κ : ℤ₍₂₎ →+* R) (ζ : R) {p : ℕ}
    (hp : (2 : R) ^ p = 0) {t : ℤ} (ht : t ∈ cauchyGrid (2 ^ a)) (hti : (2 : ℤ) ^ i ∣ t)
    (hti' : ¬ (2 : ℤ) ^ (i + 1) ∣ t) :
    N.ModeSplitting (cauchyValueMatrix κ ζ a t packet slot) G P
      (P × Fin (2 ^ (i + 1)) × Fin p) where
  side := side
  group := group
  packet := packet
  localPart e e' :=
    if group (N.tgt e') = group (N.src e) then cauchyValueMatrix κ ζ a t packet slot e e' else 0
  modePacket Z := Z.1
  source Z := if (Z.2.1 : ℕ).testBit i then (sym Z.1).1 else (sym Z.1).2
  target Z := if (Z.2.1 : ℕ).testBit i then (sym Z.1).2 else (sym Z.1).1
  coeff := cauchyModeCoeff κ ζ a i t packet slot sym
  form := cauchyModeForm R i packet slot sym
  side_src := hsrc
  side_tgt := htgt
  apply_eq := cauchyValueMatrix_eq_add_sum horient hslot hia κ ζ hp ht hti hti'
  localPart_ne_zero e e' h := by
    simp only [ne_eq, ite_eq_right_iff, not_forall, cauchyValueMatrix] at h
    obtain ⟨hg, hq, -⟩ := h
    exact ⟨hq.symm, hg⟩
  coeff_ne_zero e Z h := by
    unfold cauchyModeCoeff at h
    obtain ⟨hq, -, hb⟩ := not_not.mp fun hc => h (if_neg hc)
    refine ⟨hq.symm, ?_⟩
    rw [group_src_eq horient e, hb, hq]
  form_ne_zero Z e h := by
    unfold cauchyModeForm at h
    obtain ⟨hq, -, hy⟩ := not_not.mp fun hc => h (if_neg hc)
    refine ⟨hq.symm, ?_⟩
    have hb : (slot e).testBit i = (Z.2.1 : ℕ).testBit i := by
      rw [← hy, Nat.testBit_mod_two_pow]
      simp
    rw [group_tgt_eq horient e, hb, hq]

section Fields

variable (side : V → Bool) (hsrc : ∀ e, side (N.src e) = true)
  (htgt : ∀ e, side (N.tgt e) = false)
  (horient : ∀ e, (group (N.src e), group (N.tgt e)) =
    if (slot e).testBit i then (sym (packet e)).swap else sym (packet e))
  {a : ℕ} (hslot : ∀ e, slot e < 2 ^ a) (hia : i < a) (κ : ℤ₍₂₎ →+* R) (ζ : R) {p : ℕ}
  (hp : (2 : R) ^ p = 0) {t : ℤ} (ht : t ∈ cauchyGrid (2 ^ a)) (hti : (2 : ℤ) ^ i ∣ t)
  (hti' : ¬ (2 : ℤ) ^ (i + 1) ∣ t)

omit [Fintype E] in
@[simp] theorem cauchyModeSplitting_side :
    (cauchyModeSplitting side hsrc htgt horient hslot hia κ ζ hp ht hti hti').side = side := by
  unfold cauchyModeSplitting; rfl

omit [Fintype E] in
@[simp] theorem cauchyModeSplitting_group :
    (cauchyModeSplitting side hsrc htgt horient hslot hia κ ζ hp ht hti hti').group = group := by
  unfold cauchyModeSplitting; rfl

omit [Fintype E] in
@[simp] theorem cauchyModeSplitting_packet :
    (cauchyModeSplitting side hsrc htgt horient hslot hia κ ζ hp ht hti hti').packet = packet := by
  unfold cauchyModeSplitting; rfl

end Fields

omit [Fintype E] [Fintype P] in
/-- **The modes have weight `b + 1`:** the coefficient of the mode `(q, y₀, b)` is divisible by
`2 ^ (b + 1)`, so the child identity (D.16) applies with these weights. -/
theorem two_pow_dvd_cauchyModeCoeff {a : ℕ} (hslot : ∀ e, slot e < 2 ^ a) (hia : i < a)
    (κ : ℤ₍₂₎ →+* R) (ζ : R) {p : ℕ} {t : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hti : (2 : ℤ) ^ i ∣ t) (hti' : ¬ (2 : ℤ) ^ (i + 1) ∣ t) (e : E)
    (Z : P × Fin (2 ^ (i + 1)) × Fin p) :
    (2 : R) ^ ((Z.2.2 : ℕ) + 1) ∣ cauchyModeCoeff κ ζ a i t packet slot sym e Z := by
  unfold cauchyModeCoeff
  split_ifs with h
  · have h2a : 2 ^ (i + 1) ≤ 2 ^ a := Nat.pow_le_pow_right two_pos hia
    exact two_pow_dvd_kernelValue_mul_crossRatio_pow κ ζ ht
      (sub_mem_cauchyGrid (hslot e) (lt_of_lt_of_le Z.2.1.isLt h2a))
      (not_dvd_sub_sub_of_testBit_eq hti hti' Z.2.1.isLt h.2.2) _
  · exact dvd_zero _

/-- **The child identity for the Cauchy matrix** ((D.16) of [OpenAI2026ETH] at an interpolation
value). With `2 ^ p = 0` in `R`, the deformed contraction along the Cauchy matrix of a packing at
`T = t + α ζ`, for a grid point `t` of valuation `i`, is the sum over the exponent tuples of total
weight `∑ (b + 1) β_{(q, y₀, b)} < p` of the products over the groups of the contractions of the
children of `cauchyModeSplitting`. -/
theorem deformedContraction_cauchyValueMatrix_eq_sum [Fintype V] [DecidableEq V] [Fintype G]
    [DecidableEq E] (side : V → Bool) (hsrc : ∀ e, side (N.src e) = true)
    (htgt : ∀ e, side (N.tgt e) = false)
    (horient : ∀ e, (group (N.src e), group (N.tgt e)) =
      if (slot e).testBit i then (sym (packet e)).swap else sym (packet e))
    {a : ℕ} (hslot : ∀ e, slot e < 2 ^ a) (hia : i < a) (κ : ℤ₍₂₎ →+* R) (ζ : R) {p : ℕ}
    (hp : (2 : R) ^ p = 0) {t : ℤ} (ht : t ∈ cauchyGrid (2 ^ a)) (hti : (2 : ℤ) ^ i ∣ t)
    (hti' : ¬ (2 : ℤ) ^ (i + 1) ∣ t) :
    N.deformedContraction side (cauchyValueMatrix κ ζ a t packet slot) =
      ∑ β ∈ modeBudget (fun Z : P × Fin (2 ^ (i + 1)) × Fin p => (Z.2.2 : ℕ) + 1) p,
        ∏ g, ((cauchyModeSplitting side hsrc htgt horient hslot hia κ ζ hp ht hti hti').child β
          g).contraction :=
  (cauchyModeSplitting side hsrc htgt horient hslot hia κ ζ hp ht hti
    hti').deformedContraction_eq_sum_prod_contraction_child _ (fun _ => Nat.succ_pos _) hp
    fun e Z => two_pow_dvd_cauchyModeCoeff hslot hia κ ζ ht hti hti' e Z

end Modes

end TensorNetwork

end Cslib.Circuits.Frontier
