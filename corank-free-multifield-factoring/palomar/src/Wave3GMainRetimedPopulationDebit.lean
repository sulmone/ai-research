/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedLoadDebit

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedPopulationDebit

open Filter Real Finset FifthIncoming IntegerInputScales
open Wave3GMainRetimedIncidence (ordinaryPoints lostPoints rawLoss)
open Wave3GPrivateTenMainInputs (law fieldHeight degree sigma sigma_pos)
open FiniteExpectation
open scoped Classical Topology BigOperators

set_option maxRecDepth 17000
set_option maxHeartbeats 4900000

/-- The exact stock-style retimed local erasure test. Both the ordinary
sample and the descendant mask see this same resident coefficient word. -/
def erased {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (n y b M V p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (own : List (Option ℤ)→Prop) (μ : ℝ) (xs : List (Option ℤ)) : Prop :=
  own xs ∨
    (((sdiff (ordinaryPoints n y b M V p Q r f xs) (lostPoints q bad n y b M V p Q r f xs)).card:ℝ) < μ/4)

private theorem point_price {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (n y b M V p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (own : List (Option ℤ)→Prop) (μ τ C : ℝ) (xs : List (Option ℤ))
    (τp : 0 < τ) (C0 : 0 ≤ C)
    (lower : ¬own xs → μ/2 ≤ ((ordinaryPoints n y b M V p Q r f xs).card:ℝ))
    (ref : ¬own xs → τ ≤ C*μ) :
    (if erased q bad n y b M V p Q r f own μ xs then (1:ℝ) else 0) ≤ 
      (if own xs then 1 else 0)+4*C*((lostPoints q bad n y b M V p Q r f xs).card:ℝ)/τ := by
  let S := ordinaryPoints n y b M V p Q r f xs
  let T := lostPoints q bad n y b M V p Q r f xs
  have sub : T⊆S := filter_subset _ _
  have eq : ((sdiff S T).card:ℝ)+T.card=S.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
  have non : 0 ≤ 4*C*(T.card:ℝ)/τ := by positivity
  by_cases before : own xs
  · rw [ite_eq_left before]
    have h : erased q bad n y b M V p Q r f own μ xs := Or.inl before
    rw [ite_eq_left h]
    exact le_add_of_nonneg_right non
  · rw [ite_eq_right before,zero_add]
    by_cases erase : erased q bad n y b M V p Q r f own μ xs
    · rw [ite_eq_left erase]
      have e : ((sdiff S T).card:ℝ) < μ/4 := erase.resolve_left before
      have t : μ/4 ≤ (T.card:ℝ) := by linarith only [eq,e,lower before]
      have ht := mul_le_mul_of_nonneg_left t (show 0 ≤ 4*C by positivity)
      apply (le_div_iff₀ τp).mpr
      nlinarith only [ht,ref before]
    · rw [ite_eq_right erase]
      exact non

/-- On the exact retimed field law, an entire dyadic band's failure
fraction is paid by its own-count tail and its original weighted
child loss. The own-count and mean comparison each refer to the
realized Main field, prior to any descendant retry. -/
theorem band_price {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    {N n y b V P : ℕ} {B : ℚ} (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (large : 64 ≤ N.size) (env : 0 < envSize (fieldHeight N)) (τ : ℕ→ℝ)
    (own : ℕ→ℕ→ℕ→List (Option ℤ)→Prop) (mu : ℕ→ℕ→ℕ→ℝ) (C e : ℝ)
    (C0 : 0 ≤ C) (e0 : 0 ≤ e) (pos : ∀ p ∈ sourcePrimes P,0 < τ p)
    (lower : ∀ z ∈ (law N B large env).support,∀ p ∈ sourcePrimes P,¬own p z.1.1 z.1.2 z.2 →
      mu p z.1.1 z.1.2/2 ≤ 
        (ordinaryPoints n y b (fieldHeight N) V p z.1.1 z.1.2 (f z.1.1 z.1.2) z.2).card)
    (ref : ∀ z ∈ (law N B large env).support,∀ p ∈ sourcePrimes P,¬own p z.1.1 z.1.2 z.2 →
      τ p ≤ C*mu p z.1.1 z.1.2)
    (rare : ∀ p ∈ sourcePrimes P,(law N B large env).prob (fun z=>own p z.1.1 z.1.2 z.2) ≤ e) :
    let L := law N B large env
    let E := fun z p => erased q bad n y b (fieldHeight N) V p z.1.1 z.1.2
      (f z.1.1 z.1.2) (own p z.1.1 z.1.2) (mu p z.1.1 z.1.2) z.2
    L.prob (fun z => ((sourcePrimes P).card:ℝ)/4 < ((sourcePrimes P).filter (E z)).card) ≤ 
      4*e+16*C*L.mean (fun z => rawLoss q bad n y b (fieldHeight N) V P z.1.1 z.1.2 τ (f z.1.1 z.1.2) z.2) := by
  intro L E
  let S := sourcePrimes P
  let count := fun z => ((S.filter (E z)).card:ℝ)
  let fraction := fun z=>count z/S.card
  let loss := fun (z : PhysicalRootedLaw.Tape)=>rawLoss q bad n y b (fieldHeight N) V P z.1.1 z.1.2 τ (f z.1.1 z.1.2) z.2
  have non (z : PhysicalRootedLaw.Tape) : 0 ≤ loss z := by
    unfold loss rawLoss
    exact sum_nonneg (fun p hp => div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pos p hp).le))
  by_cases empty : S.card=0
  · have no : S=∅ := card_eq_zero.mp empty
    have event : (fun z => ((sourcePrimes P).card:ℝ)/4 < ((sourcePrimes P).filter (E z)).card)=
        (fun _=>False) := by
      funext z
      change ((S.card:ℝ)/4 < count z) = False
      simp [count,no]
    rw [event,Law.prob]
    simp only [ite_false,L.mean_const]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (L.mean_nonneg (fun z _=>non z)))
  have Spos : (0:ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
  have mean : L.mean fraction ≤ e+4*C*L.mean loss := by
    let rareCount := fun (z : PhysicalRootedLaw.Tape) => (1/(S.card:ℝ))*∑p ∈ S,if own p z.1.1 z.1.2 z.2 then (1:ℝ) else 0
    have debited (z : PhysicalRootedLaw.Tape) (hz : z ∈ L.support) :
        fraction z ≤ rareCount z+4*C*loss z := by
      have h (p : ℕ) (hp : p ∈ S) := point_price q bad n y b (fieldHeight N) V p z.1.1 z.1.2
        (f z.1.1 z.1.2) (own p z.1.1 z.1.2) (mu p z.1.1 z.1.2) (τ p) C z.2
        (pos p hp) C0 (lower z hz p hp) (ref z hz p hp)
      have sum := mul_le_mul_of_nonneg_left (sum_le_sum h) (one_div_nonneg.mpr Spos.le)
      have splitA : fraction z=(1/(S.card:ℝ))*∑p ∈ S,if E z p then (1:ℝ) else 0 := by
        unfold fraction count
        rw [←sum_filter]
        simp only [sum_const,nsmul_eq_mul,mul_one]
        ring
      rw [splitA]
      apply sum.trans_eq
      unfold loss rawLoss rareCount
      rw [sum_add_distrib,mul_add]
      congr 1
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro p _
      dsimp only [S] at *
      field_simp [Spos.ne',(pos p ‹p ∈ sourcePrimes P›).ne']
    have expect := L.mono debited
    rw [L.mean_add,L.mean_scale,L.mean_scale,L.mean_sum] at expect
    have q := mul_le_mul_of_nonneg_left (sum_le_sum fun p hp=>rare p hp) (one_div_nonneg.mpr Spos.le)
    simp only [sum_const,nsmul_eq_mul] at q
    have bound : (1/(S.card:ℝ))*(∑ p∈S,L.prob (fun z => own p z.1.1 z.1.2 z.2))≤e := by
      apply q.trans_eq
      change 1/(S.card:ℝ)*((S.card:ℝ)*e)=e
      field_simp [Spos.ne']
    exact expect.trans (add_le_add bound le_rfl)
  have event : (fun z => ((sourcePrimes P).card:ℝ)/4 < ((sourcePrimes P).filter (E z)).card)=
      (fun z => 1/4 < fraction z) := by
    funext z
    change ((S.card:ℝ)/4 < count z)=(1/4 < count z/S.card)
    exact propext (by rw [lt_div_iff₀ Spos]; ring_nf)
  rw [event]
  have m := L.markov fraction (by norm_num : (0:ℝ) < 1/4) 1
  have nonf (z : PhysicalRootedLaw.Tape) : 0 ≤ fraction z := div_nonneg (Nat.cast_nonneg _) Spos.le
  simp only [pow_one,abs_of_nonneg (nonf _)] at m
  apply m.trans
  change L.mean fraction/(1/4)≤4*e+16*C*L.mean loss
  linarith only [mean]

end Wave3GMainRetimedPopulationDebit

#print axioms Wave3GMainRetimedPopulationDebit.band_price
