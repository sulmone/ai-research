/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenElliptic

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenReachedErasure

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenBoxes (Bin cutoffs)
open Wave3GPrivateTenCost (sizes)
open Wave3GPrivateTenCutoffs (bits)
open MainRoutedRational (lowEdge)
open FiniteExpectation
open scoped Classical Topology BigOperators

set_option maxHeartbeats 4600000
set_option maxRecDepth 17000

abbrev band {N : ℕ} (i : Bin N) := sourcePrimes (lowEdge i.2.val)

def scarce {N : ℕ} (mask : Mask N) : Prop :=
  ∃ i : Bin N, ((band i).card:ℝ)/4<((band i).filter (mask i)).card

def harmonicLoss {N : ℕ} (mask : Mask N) : ℝ :=
  ∑ i : Bin N,∑ p∈band i,if mask i p then (1:ℝ)/p else 0

/-- The single reached-field quantity needed for the ten-band transfer.
The probability is taken under the caller's actual shared field law. -/
def harmonicBudget {N : ℕ} {Ω : Type*} (P : Law Ω) (mask : Ω→Mask N) : ℝ :=
  ∑ i : Bin N,∑ p∈band i,P.prob (fun z => mask z i p)/(p:ℝ)

theorem budget_identity {N : ℕ} {Ω : Type*} (P : Law Ω) (mask : Ω→Mask N) :
    P.mean (fun z => harmonicLoss (mask z))=harmonicBudget P mask := by
  unfold harmonicLoss harmonicBudget
  rw [P.mean_sum]
  apply sum_congr rfl
  intro i _
  rw [P.mean_sum]
  apply sum_congr rfl
  intro p _
  have eq : (fun z => if mask z i p then (1:ℝ)/p else 0)=
      (fun z => (1/(p:ℝ))*(if mask z i p then 1 else 0)) := by
    funext z
    by_cases hit : mask z i p <;> simp [hit]
  rw [eq,P.mean_scale,Law.prob]
  ring

theorem scarce_budget (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Odd N → ∀ (Ω : Type*) (P : Law Ω) (mask : Ω→Mask N),
      P.prob (fun z => scarce (mask z))≤128*(N.size:ℝ)*harmonicBudget P mask := by
  filter_upwards [cutoffs,sizes,Wave3GPrivateTenSplit.supply rh grh]
    with N ⟨_,cut,_⟩ ⟨_,size⟩ split
  intro odd Ω P mask
  let h := fun z => harmonicLoss (mask z)
  have nonneg (z : Ω) : 0≤h z := sum_nonneg (fun i _=>sum_nonneg (fun p _=>by split <;> positivity))
  have pay (z : Ω) (i : Bin N) (hp : ((band i).card:ℝ)/4<((band i).filter (mask z i)).card) :
      1≤128*(N.size:ℝ)*h z := by
    let a : ℝ := lowEdge i.2.val
    let l := log (2*a)
    let S := band i
    let X := S.filter (mask z i)
    have ap : 0<a := by dsimp [a,lowEdge]; positivity
    have a1 : (1:ℝ)≤a := by dsimp [a, lowEdge]; exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 2)
    have lp : 0<l := log_pos (by linarith only [a1])
    have s1 : 1 ≤ i.2.val := (by decide : 1≤4).trans (cut i).1
    have Dyadic : (2:ℝ)*a=2^i.2.val := by
      dsimp only [a,lowEdge]
      rw [Nat.cast_pow,Nat.cast_ofNat,←pow_succ']
      congr 2
      omega
    have height : l≤N.size := by
      unfold l
      rw [Dyadic,log_pow]
      have nlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      have top := (cut i).2.trans (size i.1).2.2.2.2
      calc
        _ ≤ (i.2.val:ℝ)*1 := mul_le_mul_of_nonneg_left (by linarith only [nlog]) (Nat.cast_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using (Nat.cast_le.mpr top : (i.2.val:ℝ)≤N.size)
    let none : Mask N := fun _ _ => False
    have minSupply : a/(16*l)≤(Wave3GPrivateTenMask.usable none i).card :=
      split odd none (fun j => by simp [none]; positivity) i
    have sub : Wave3GPrivateTenMask.usable none i⊆S := by
      intro p hp
      unfold Wave3GPrivateTenMask.usable UsableSplitSourceBand.usable at hp
      rw [Finset.filter_congr_decidable] at hp
      exact (mem_filter.mp hp).1
    have low := minSupply.trans (Nat.cast_le.mpr (card_le_card sub))
    have each (p : ℕ) (hp : p∈X) : (1:ℝ)/(2*a)≤1/(p:ℝ) := by
      have pd := sourcePrimeData (mem_filter.mp hp).1
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr pd.1.pos)
        (by dsimp only [a]; exact_mod_cast pd.2.2)
    have window : (X.card:ℝ)/(2*a)≤∑ p∈X,1/(p:ℝ) := by
      simpa only [sum_const,nsmul_eq_mul,mul_one_div] using sum_le_sum each
    have compare : (∑ p∈X,1/(p:ℝ))≤h z := by
      unfold h harmonicLoss
      rw [sum_filter]
      let term (j : Bin N) := ∑ p∈band j,if mask z j p then (1:ℝ)/p else 0
      change term i≤∑ j : Bin N,term j
      have term0 (j : Bin N) : 0≤term j := by
        unfold term
        exact sum_nonneg (fun p _ => by split <;> positivity)
      exact single_le_sum (fun j _ => term0 j) (mem_univ i)
    have hold : (a:ℝ)≤(S.card:ℝ)*(16*l) := (div_le_iff₀ (mul_pos (by norm_num) lp)).mp low
    have erased : (S.card:ℝ)<4*(X.card:ℝ) := by change (S.card:ℝ)/4<(X.card:ℝ) at hp; linarith only [hp]
    have q := (div_le_iff₀ (mul_pos (by norm_num) ap)).mp (window.trans compare)
    have input : a≤128*(N.size:ℝ)*h z*a := by
      calc
        _ ≤ (S.card:ℝ)*(16*l) := hold
        _ ≤ (4*(X.card:ℝ))*(16*l) := mul_le_mul_of_nonneg_right erased.le (by positivity)
        _ = (64*l)*(X.card:ℝ) := by ring
        _ ≤ (64*l)*(h z*(2*a)) := mul_le_mul_of_nonneg_left q (by positivity)
        _ ≤ (64*(N.size:ℝ))*(h z*(2*a)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left height (by norm_num))
            (mul_nonneg (nonneg z) (by positivity))
        _ = 128*(N.size:ℝ)*h z*a := by ring
    exact ((mul_le_mul_iff_of_pos_right ap).mp (by simpa only [one_mul] using input))
  rw [←budget_identity,←P.mean_scale]
  apply P.mono
  intro z _
  split
  · rename_i bad
    obtain ⟨i,e⟩ := bad
    exact pay z i e
  · exact mul_nonneg (by positivity) (nonneg z)

theorem reached_rate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Odd N → ∀ (Ω : Type*) (P : Law Ω) (mask : Ω→Mask N),
      harmonicBudget P mask≤exp (-(ε*H N)) →
      P.prob (fun z => scarce (mask z))≤exp (-((ε/2)*H N)) := by
  filter_upwards [scarce_budget rh grh,
    LateInternalOverhead.polynomial (ε/2) 128 (half_pos ep) (by positivity) 1] with N all poly
  intro odd Ω P mask h
  have scale : (128:ℝ)*(N.size:ℝ)≤exp ((ε/2)*H N) := by
    rw [pow_one] at poly
    linarith only [poly]
  apply (all odd Ω P mask).trans
  refine (mul_le_mul scale h ?_ (exp_pos _).le).trans_eq ?_
  · unfold harmonicBudget
    exact sum_nonneg (fun i _=>sum_nonneg (fun p _=>div_nonneg
      (P.mean_nonneg (fun _ _=>by split <;> positivity)) (Nat.cast_nonneg p)))
  · rw [←exp_add]; congr 1; ring


theorem conditioning {N : ℕ} {Ω : Type*} (P : Law Ω) (A : Ω→Prop) (mask : Ω→Mask N) :
    P.prob A*harmonicBudget (OriginalFieldLaw.conditioned P A) mask≤harmonicBudget P mask := by
  rw [←budget_identity,OriginalFieldLaw.conditionalIntegral,←budget_identity]
  apply P.mono
  intro z _
  by_cases w : A z
  · simp only [OriginalFieldLaw.keep,ite_eq_left w,le_refl]
  · simp only [OriginalFieldLaw.keep,ite_eq_right w]
    exact sum_nonneg (fun i _=>sum_nonneg (fun p _=>by split <;> positivity))

/-- The original and guard-retained laws may use the same harmonic
estimate. Only the actual acceptance probability affects transport. -/
theorem retained_rate (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,Odd N → ∀ (Ω : Type*) (P : Law Ω) (A : Ω→Prop) (mask : Ω→Mask N),
      1/2≤P.prob A → harmonicBudget P mask≤exp (-(ε*H N)) →
        P.prob (fun z => scarce (mask z))≤exp (-((ε/2)*H N)) ∧
        (OriginalFieldLaw.conditioned P A).prob (fun z => scarce (mask z))
          ≤2*exp (-((ε/2)*H N)) := by
  filter_upwards [reached_rate rh grh ep] with N rate
  intro odd Ω P A mask α h
  have raw := rate odd Ω P mask h
  refine ⟨raw,?_⟩
  have c := OriginalFieldLaw.conditionalIntegral P A (fun z => if scarce (mask z) then (1:ℝ) else 0)
  change P.prob A*(OriginalFieldLaw.conditioned P A).prob (fun z => scarce (mask z)) =
    P.mean (OriginalFieldLaw.keep A (fun z => if scarce (mask z) then (1:ℝ) else 0)) at c
  have d : P.mean (OriginalFieldLaw.keep A (fun z => if scarce (mask z) then (1:ℝ) else 0)) ≤
      P.prob (fun z => scarce (mask z)) := by
    apply P.mono
    intro z _
    by_cases e : A z
    · simp only [OriginalFieldLaw.keep,ite_eq_left e,le_refl]
    · simp only [OriginalFieldLaw.keep,ite_eq_right e]
      split <;> norm_num
  have pos : 0≤(OriginalFieldLaw.conditioned P A).prob (fun z => scarce (mask z)) :=
    (OriginalFieldLaw.conditioned P A).mean_nonneg (fun z _ => by split <;> norm_num)
  have r := mul_le_mul_of_nonneg_right α pos
  linarith only [r,c,d,raw]

end Wave3GPrivateTenReachedErasure

#print axioms Wave3GPrivateTenReachedErasure.reached_rate

#print axioms Wave3GPrivateTenReachedErasure.retained_rate
