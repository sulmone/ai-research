/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPositivePairs
public import Wave3FFieldPools

@[expose] public section

namespace Wave3GAnchorRetention

open FiniteExpectation OriginalFieldLaw StrongConcentration Finset
open scoped Classical

private theorem fibre_support {F A : Type*} (p : Law F) (observe : F → A) (a : A)
    (positive : 0 < p.prob (fun f => observe f = a)) :
    ∀ f ∈ (conditioned p (fun f => observe f = a)).support, observe f = a := by
  intro f hf
  rw [conditioned, dite_eq_left positive] at hf
  exact (mem_filter.mp hf).2

/-- Only positive-mass ancestor observations require an anchor price.
Each price is on the original conditional field law. -/
theorem missed_source {F A : Type*} (p : Law F) (observe : F → A) (source : A → Prop)
    (missing : A → F → Prop) (debit : ℝ)
    (per : ∀ a ∈ p.support.image observe, 0 < p.prob (fun f => observe f = a) → source a →
      (conditioned p (fun f => observe f = a)).prob (missing a) ≤ debit) :
    p.prob (fun f => source (observe f) ∧ missing (observe f) f) ≤
      debit * p.prob (fun f => source (observe f)) := by
  let fibre (a : A) := fun f => observe f = a
  let price := fun a : A => p.prob (fibre a)
  let bad (f : F) : ℝ := if source (observe f) ∧ missing (observe f) f then 1 else 0
  let raw (f : F) : ℝ := if source (observe f) then 1 else 0
  have eq : p.prob (fun f => source (observe f) ∧ missing (observe f) f) = p.mean bad := by
    apply p.congr
    intro f _
    by_cases h : source (observe f) ∧ missing (observe f) f <;> simp [bad, h]
  have eq' : p.prob (fun f => source (observe f)) = p.mean raw := by
    apply p.congr
    intro f _
    by_cases h : source (observe f) <;> simp [raw, h]
  rw [eq, eq', Link23SignedPairs.finite_coordinate_disintegration p observe bad,
    Link23SignedPairs.finite_coordinate_disintegration p observe raw, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  change price a * (conditioned p (fibre a)).mean bad ≤
    debit * (price a * (conditioned p (fibre a)).mean raw)
  have p0 : 0 ≤ price a := p.mean_nonneg (fun _ _ => by split <;> norm_num)
  rcases p0.eq_or_lt with zero | positive
  · simp only [←zero, zero_mul, mul_zero, le_refl]
  · let q := conditioned p (fibre a)
    have obs := fibre_support p observe a positive
    change price a * q.mean bad ≤ debit * (price a * q.mean raw)
    have rawEq : q.mean raw = if source a then 1 else 0 := by
      calc
        _ = q.mean (fun _ => if source a then 1 else 0) := by
          apply q.congr
          intro f hf
          simp [raw, obs f hf]
        _ = _ := q.mean_const _
    rw [rawEq]
    by_cases active : source a
    · have badEq : q.mean bad = q.prob (missing a) := by
        apply q.congr
        intro f hf
        by_cases m : missing a f <;> simp [bad, obs f hf, active, m]
      rw [badEq, ite_eq_left active, mul_one, mul_comm debit]
      exact mul_le_mul_of_nonneg_left (per a ha positive active) p0
    · have badEq : q.mean bad = 0 := by
        rw [←q.mean_const 0]
        apply q.congr
        intro f hf
        simp [bad, obs f hf, active]
      simp only [badEq, active, ite_false, mul_zero, le_refl]

noncomputable def rawBit {I F A : Type*} (observe : I → F → A) (source : I → A → Prop)
    (i : I) (f : F) : ℝ := if source i (observe i f) then 1 else 0

noncomputable def cleanBit {I F A J : Type*} (observe : I → F → A) (source : I → A → Prop)
    (tags : I → A → Finset J) (miss : I → J → F → Prop) (i : I) (f : F) : ℝ :=
  if source i (observe i f) ∧ ¬ (∃ j ∈ tags i (observe i f), miss i j f) then 1 else 0

/-- Use only the anchors emitted by the selected source on each
positive-mass fibre. No independence between those anchors is needed. -/
theorem clean_half {I F A J : Type*} (p : Law F) (points : Finset I)
    (observe : I → F → A) (source : I → A → Prop)
    (tags : I → A → Finset J) (miss : I → J → F → Prop) (ε : ℝ)
    (cap : ∀ i ∈ points, ∀ a ∈ p.support.image (observe i), source i a →
      ((tags i a).card : ℝ)*ε ≤ 1/2)
    (tail : ∀ i ∈ points, ∀ a ∈ p.support.image (observe i),
      0 < p.prob (fun f => observe i f = a) → source i a →
      ∀ j ∈ tags i a, (conditioned p (fun f => observe i f = a)).prob (miss i j) ≤ ε) :
    let Z := total points (rawBit observe source)
    let C := total points (cleanBit observe source tags miss)
    (∀ f ∈ p.support, 0 ≤ C f ∧ C f ≤ Z f) ∧ p.mean (fun f => Z f - C f) ≤ p.mean Z/2 := by
  intro Z C
  have each (i : I) (f : F) : 0 ≤ cleanBit observe source tags miss i f ∧
      cleanBit observe source tags miss i f ≤ rawBit observe source i f := by
    by_cases s : source i (observe i f) <;>
      by_cases b : ∃ j ∈ tags i (observe i f), miss i j f <;>
      simp [cleanBit, rawBit, s, b]
  constructor
  · intro f _
    exact ⟨sum_nonneg (fun i _ => (each i f).1), sum_le_sum (fun i _ => (each i f).2)⟩
  have locally (i : I) (hi : i ∈ points) :
      p.mean (fun f => rawBit observe source i f - cleanBit observe source tags miss i f) ≤
        (1/2 : ℝ) * p.mean (rawBit observe source i) := by
    have price := missed_source p (observe i) (source i)
      (fun a f => ∃ j ∈ tags i a, miss i j f) (1/2) (fun a ha hp hs => by
        apply (Wave3DBatchLaws.finite_target_union (conditioned p (fun f => observe i f = a))
          (tags i a) (miss i)).trans
        apply (sum_le_sum (tail i hi a ha hp hs)).trans
        simpa only [sum_const, nsmul_eq_mul] using cap i hi a ha hs)
    have debitEq : p.mean (fun f => rawBit observe source i f - cleanBit observe source tags miss i f) =
        p.prob (fun f => source i (observe i f) ∧ ∃ j ∈ tags i (observe i f), miss i j f) := by
      apply p.congr
      intro f _
      by_cases s : source i (observe i f) <;>
        by_cases b : ∃ j ∈ tags i (observe i f), miss i j f <;>
        simp [rawBit, cleanBit, s, b]
    have rawEq : p.mean (rawBit observe source i) = p.prob (fun f => source i (observe i f)) := by
      apply p.congr
      intro f _
      by_cases s : source i (observe i f) <;> simp [rawBit, s]
    rwa [debitEq, rawEq]
  have eq : (fun f => Z f - C f) =
      fun f => ∑ i ∈ points, (rawBit observe source i f - cleanBit observe source tags miss i f) := by
    funext f
    simp only [Z, C, total, sum_sub_distrib]
  rw [eq, p.mean_sum, show p.mean Z = ∑ i ∈ points, p.mean (rawBit observe source i) from p.mean_sum _ _]
  apply (sum_le_sum locally).trans
  rw [← Finset.mul_sum]
  exact (by ring : (1/2 : ℝ)*(∑ i ∈ points, p.mean (rawBit observe source i)) =
    (∑ i ∈ points, p.mean (rawBit observe source i))/2).le

end Wave3GAnchorRetention

#print axioms Wave3GAnchorRetention.missed_source
#print axioms Wave3GAnchorRetention.clean_half
