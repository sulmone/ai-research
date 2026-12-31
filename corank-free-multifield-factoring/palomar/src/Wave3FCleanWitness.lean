/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link23SignedPairs
public import Wave3DBatchLaws
public import PaleyZygmundBoosting

@[expose] public section

namespace Wave3FCleanWitness

open FiniteExpectation OriginalFieldLaw Finset Filter Real
open scoped Classical Topology

private theorem prob_nonneg {F : Type*} (p : Law F) (event : F → Prop) :
    0 ≤ p.prob event :=
  p.mean_nonneg (fun _ _ => by split <;> norm_num)

/-- Pay for missing anchors only on fibres that satisfy the source
test. The observation may contain the exact source evaluation and the
physical guard result. -/
theorem lost_source_mass {F A : Type*} (p : Law F) (observe : F → A)
    (source : A → Prop) (missing : F → Prop) (δ : ℝ)
    (perFibre : ∀ a ∈ p.support.image observe, source a →
      (conditioned p (fun f => observe f = a)).prob missing ≤ δ) :
    p.prob (fun f => source (observe f) ∧ missing f) ≤ δ * p.prob (fun f => source (observe f)) := by
  classical
  let fibre (a : A) := fun f => observe f = a
  let test (f : F) : ℝ := if source (observe f) ∧ missing f then 1 else 0
  let raw (f : F) : ℝ := if source (observe f) then 1 else 0
  have testProb : p.prob (fun f => source (observe f) ∧ missing f) = p.mean test := by
    apply p.congr
    intro f _
    by_cases hit : source (observe f) ∧ missing f <;> simp [test, hit]
  have rawProb : p.prob (fun f => source (observe f)) = p.mean raw := by
    apply p.congr
    intro f _
    by_cases hit : source (observe f) <;> simp [raw, hit]
  rw [testProb, rawProb]
  rw [Link23SignedPairs.finite_coordinate_disintegration p observe test,
    Link23SignedPairs.finite_coordinate_disintegration p observe raw, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  change p.prob (fibre a) * (conditioned p (fibre a)).mean test ≤
    δ * (p.prob (fibre a) * (conditioned p (fibre a)).mean raw)
  by_cases selected : source a
  · have testEq : p.prob (fibre a) * (conditioned p (fibre a)).mean test =
        p.prob (fibre a) * (conditioned p (fibre a)).prob missing := by
      change p.prob (fibre a) * (conditioned p (fibre a)).mean test =
        p.prob (fibre a) * (conditioned p (fibre a)).mean (fun f => if missing f then 1 else 0)
      rw [conditionalIntegral, conditionalIntegral]
      apply p.congr
      intro f _
      by_cases h : observe f = a <;> simp [test, fibre, keep, h, selected]
    have rawEq : p.prob (fibre a) * (conditioned p (fibre a)).mean raw = p.prob (fibre a) := by
      rw [conditionalIntegral]
      apply p.congr
      intro f _
      by_cases h : observe f = a <;> simp [raw, fibre, keep, h, selected]
    rw [testEq, rawEq, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (perFibre a ha selected) (prob_nonneg p (fibre a))
  · rw [conditionalIntegral, conditionalIntegral]
    have rawZero : p.mean (keep (fibre a) raw) = 0 := by
      rw [←p.mean_const 0]
      apply p.congr
      intro f _
      by_cases h : observe f = a <;> simp [raw, fibre, keep, h, selected]
    have testZero : p.mean (keep (fibre a) test) = 0 := by
      rw [←p.mean_const 0]
      apply p.congr
      intro f _
      by_cases h : observe f = a <;> simp [test, fibre, keep, h, selected]
    rw [rawZero, testZero, mul_zero]

/-- Turn a relative loss bound and the raw second moment into a positive
probability of a clean witness on the same one-field law. -/
theorem clean_positive {F : Type*} (p : Law F) (raw clean : F → ℝ) (K : ℝ) (hK : 0 < K)
    (nonneg : ∀ f ∈ p.support, 0 ≤ clean f)
    (cleanup : ∀ f ∈ p.support, clean f ≤ raw f)
    (meanPos : 0 < p.mean raw)
    (loss : p.mean (fun f => raw f - clean f) ≤ p.mean raw / 2)
    (second : p.mean (fun f => (raw f)^2) ≤ K * (p.mean raw)^2) :
    1/(4*K) ≤ p.prob (fun f => 0 < clean f) := by
  classical
  have pz := PaleyZygmundBoosting.paley_zygmund_weighted p.support p.weight clean p.positive nonneg
  change (p.mean clean)^2 ≤
    (∑ f ∈ p.support.filter (fun f => 0 < clean f), p.weight f) *
      p.mean (fun f => (clean f)^2) at pz
  rw [←eventMass] at pz
  rw [p.mean_sub] at loss
  have retains : p.mean raw / 2 ≤ p.mean clean := by linarith only [loss]
  have power := pow_le_pow_left₀ (half_pos meanPos).le retains 2
  have cleanSecond : p.mean (fun f => (clean f)^2) ≤ K * (p.mean raw)^2 :=
    (p.mono (fun f hf => pow_le_pow_left₀ (nonneg f hf) (cleanup f hf) 2)).trans second
  let pr := p.prob (fun f => 0 < clean f)
  have upper : (p.mean raw/2)^2 ≤ pr * (K*(p.mean raw)^2) :=
    (power.trans pz).trans (mul_le_mul_of_nonneg_left cleanSecond (prob_nonneg p _))
  apply (div_le_iff₀ (by positivity : 0 < 4*K)).mpr
  have cancel : (1/4 : ℝ) ≤ pr*K := by
    apply (le_of_mul_le_mul_right _ (sq_pos_of_pos meanPos))
    calc
      _ = (p.mean raw/2)^2 := by ring
      _ ≤ pr * (K * (p.mean raw)^2) := upper
      _ = _ := by ring
  linarith only [cancel, show pr*(4*K) = 4*(pr*K) by ring]

end Wave3FCleanWitness

#print axioms Wave3FCleanWitness.lost_source_mass
#print axioms Wave3FCleanWitness.clean_positive
