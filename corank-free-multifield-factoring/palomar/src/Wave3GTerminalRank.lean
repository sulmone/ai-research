/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage2PhysicalCarrier
public import AuxiliaryRawRank
public import BitPrivateRankInput
import all AuxiliaryRawRank
import all BitPrivateRankInput

@[expose] public section

noncomputable section
namespace Wave3GTerminalRank

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryRationalReference FifthIncoming
open AuxiliaryTaggedPopulation (den)
open FifthChildRationalPopulation (rawBox rankSpace)
open FifthOwnRawSearch (ranks rankHit)
open scoped Classical Topology

/-- Averaging a point test over the literal padded rank word. -/
def rankMean (q M V Q r : ℕ) (s : ZMod q) (pay : Option (ℕ×ℕ) → ℝ) : ℝ :=
  (∑ i : Fin (rankSpace (rawBox q M V Q r s).card),
    pay (PhysicalStripRank.decode q M V Q r s.val i.val)) / rankSpace (rawBox q M V Q r s).card

theorem decoded_floor {q M V Q r : ℕ} (s : ZMod q) (qp : 0<q)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (fit : 16≤M*V)
    (A : Finset (ℕ×ℕ)) (sub : A⊆rawBox q M V Q r s)
    (a : ℝ) (pay : Option (ℕ×ℕ)→ℝ) (z : ∀ x, 0≤pay x)
    (good : ∀ x∈A, a≤pay (some x)) :
    a*((A.card:ℝ)/rankSpace (rawBox q M V Q r s).card)≤rankMean q M V Q r s pay := by
  let D := rawBox q M V Q r s
  obtain ⟨perm, same, _⟩ := PhysicalStripRankLaw.permutation s qp hQ hr
    (PhysicalStripRank.stripFits fit)
  have eq :
      (∑ i : Fin (rankSpace D.card), pay (PhysicalStripRank.decode q M V Q r s.val i.val)) =
      ∑ i : Fin (rankSpace D.card), pay (ranks D i) := by
    rw [←Equiv.sum_comp perm (fun i => pay (ranks D i))]
    exact sum_congr rfl fun i _ => congrArg pay (same i).symm
  unfold rankMean
  change _ ≤ (∑ i : Fin (rankSpace D.card), _) / _
  rw [eq]
  have bound := FifthOwnRawSearch.gatedRankLower sub (fun i => pay (ranks D i)) (a:=a) (by
    intro i hi
    obtain ⟨_, x, hx, decoded⟩ := mem_filter.mp hi
    rw [decoded]
    exact good x hx)
  apply bound.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => z _)

/-- The cofactor price relative to the padded physical strip scale.
The lower bound on the marked prime is independent of the rational
cofactor cutoff. -/
theorem relative_reference (rh : RiemannHypothesis) {d W A Q ε : ℝ}
    (hd : 0<d) (hw : 0<W) (ha : 0<A) (hq : 0<Q) (eps : 0<ε)
    (room : 1/d/(3*A)<Q) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q.Prime → alphabet d Q N≤q →
    let M := height d N
    let V := alphabet d W N
    let y := alphabet d A N
    ((V:ℝ)^2/q)*exp (-((1/d/(3*A)+ε)*H N))≤
      AuxiliaryTaggedPopulation.reference q 1 y M V := by
  let η := min (ε/2) ((Q-1/d/(3*A))/2)
  have ηp : 0<η := lt_min (half_pos eps) (half_pos (sub_pos.mpr room))
  have eQ : 1/d/(3*A)+η<Q := by
    have a := min_le_right (ε/2) ((Q-1/d/(3*A))/2)
    linarith only [a,room]
  have small : 2*η≤ε := by
    have h := min_le_left (ε/2) ((Q-1/d/(3*A))/2)
    linarith only [h]
  let V := alphabet d W
  have vTop := alphTop d W hd hw
  filter_upwards [
    Stage2RelaxedCarrier.tagged_numerator_floor rh hd hw hd ha hd hw hd hq ηp eQ,
    vTop.eventually (den rh),vTop.eventually_gt_atTop 1,
    (AuxiliaryFieldGeometry.heightTop d hd).eventually_gt_atTop 0,
    logDenCost d W η hd hw ηp,timeTop.eventually_ge_atTop 0]
    with N num den big heightPos logCost H0
  intro q prime floor M v y
  have one : 1≤alphabet d W N := Nat.pow_pos (by decide)
  obtain ⟨topPos, nums⟩ := num q 1 (by decide) one (Or.inr ⟨prime,floor⟩)
  let loss := 1/d/(3*A)+η
  have ref := finiteVolume prime.pos (by decide : 0<1) heightPos big (exp_pos (-(loss*H N))).le topPos
    nums (den q 1)
  change _ ≤ AuxiliaryTaggedPopulation.reference q 1 y M v
  apply le_trans _ ref
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr prime.pos
  have logPos : 0<log (v:ℝ) := log_pos (Nat.one_lt_cast.mpr big)
  have price : 8192*log (v:ℝ)≤exp (η*H N) := (log_le_iff_le_exp (by positivity)).mp logCost
  have spend : exp (-(η*H N))≤1/(8192*log (v:ℝ)) := by
    rw [exp_neg, ←one_div]
    exact one_div_le_one_div_of_le (by positivity) price
  change _ ≤ (v:ℝ)^2*exp (-(loss*H N))/(8192*((1:ℕ):ℝ)*(q:ℝ)*log (v:ℝ))
  rw [Nat.cast_one]
  calc
    _ ≤ ((v:ℝ)^2/q)*exp (-((loss+η)*H N)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      apply neg_le_neg
      exact mul_le_mul_of_nonneg_right (by dsimp [loss]; linarith only [small]) H0
    _ = ((v:ℝ)^2/q)*exp (-(loss*H N))*exp (-(η*H N)) := by
      rw [show -((loss+η)*H N)=-(loss*H N)+-(η*H N) by ring, exp_add, mul_assoc]
    _ ≤ ((v:ℝ)^2/q)*exp (-(loss*H N))*(1/(8192*log (v:ℝ))) :=
      mul_le_mul_of_nonneg_left spend (by positivity)
    _ = _ := by ring

end Wave3GTerminalRank

#print axioms Wave3GTerminalRank.decoded_floor
#print axioms Wave3GTerminalRank.relative_reference
