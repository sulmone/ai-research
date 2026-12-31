/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link1SubpoolClosure
public import BitZFair
public import NativeLiteralPrimeTest
import all BitZFair
import all NativeLiteralPrimeTest

@[expose] public section

namespace Wave3DBatchLaws

open Filter Real FiniteExpectation MeasureTheory
open scoped Classical Topology

/-- A finite union bound on the actual finite sampling law. No
independence between different targets of a shared pool is needed. -/
theorem finite_target_union {I Ω : Type*} (p : Law Ω) (targets : Finset I)
    (failed : I → Ω → Prop) :
    p.prob (fun x => ∃ i ∈ targets, failed i x) ≤ ∑ i ∈ targets, p.prob (failed i) := by
  classical
  change p.mean _ ≤ ∑ i ∈ targets, p.mean (fun x => if failed i x then 1 else 0)
  rw [← p.mean_sum]
  apply p.mono
  intro x _
  by_cases h : ∃ i ∈ targets, failed i x
  · obtain ⟨i, hi, hf⟩ := h
    have one := Finset.single_le_sum
      (f := fun j => if failed j x then (1 : ℝ) else 0)
      (fun j _ => by split <;> norm_num) hi
    have accepted : ∃ j ∈ targets, failed j x := ⟨i, hi, hf⟩
    simpa only [accepted, hf, ite_true] using one
  · simp only [h, ite_false]
    exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

/-- One shared independent pool can serve all sampled targets. The
one-draw exponential estimate is applied separately at each target. -/
theorem any_target_without_good_subpool {I Ω : Type*} (p : Law Ω) (targets : Finset I)
    (bad : I → Ω → ℝ) (rate reserve H : ℝ) (draws : ℕ)
    (hNonneg : ∀ i ∈ targets, ∀ x ∈ p.support, 0 ≤ bad i x)
    (hMean : ∀ i ∈ targets, p.mean (bad i) ≤ exp (-(rate + reserve) * H)) :
    (Link1SubpoolClosure.independent p draws).prob (fun pool => ∃ i ∈ targets,
      Link1SubpoolClosure.allBad (fun x => exp (-rate * H) < bad i x) draws pool) ≤
      (targets.card : ℝ) * exp (-(draws : ℝ) * reserve * H) := by
  apply (finite_target_union _ targets _).trans
  apply le_trans (Finset.sum_le_sum (fun i hi =>
    Link1SubpoolClosure.all_subpools_bad p (bad i) (hNonneg i hi) rate reserve H draws (hMean i hi)))
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Charge every way the scheduler can terminate without a factor on
the same fair bit stream that is used by EngineCm.chance. -/
theorem fair_batch_probability_floor {I : Type*} (targets : Finset I)
    (failure : I → Set BitZFair.Bits) (success : Set BitZFair.Bits) (noise : ℝ)
    (measurable : MeasurableSet success)
    (covers : successᶜ ⊆ ⋃ i ∈ targets, failure i)
    (paid : (∑ i ∈ targets, BitZFair.law.real (failure i)) ≤ noise) :
    1 - noise ≤ BitZFair.law.real success := by
  have h := (measureReal_mono covers (measure_ne_top BitZFair.law _)).trans
    ((measureReal_biUnion_finset_le targets failure).trans paid)
  have total : BitZFair.law.real Set.univ = 1 := by simp [Measure.real]
  rw [measureReal_compl measurable, total] at h
  linarith only [h]

/-- This is the probabilistic part of Lane 4's BatchSuccess interface.
The actual fixed engine still has to provide coverage of its failures. -/
theorem fixed_batch_floor_of_event_coverage {I : Type*}
    (out : ℕ → ℕ → BitZFair.Bits → Option ℕ) (targets : ℕ → ℕ → Finset I)
    (failed : ℕ → ℕ → I → Set BitZFair.Bits)
    (hMeasurable : ∀ N k, MeasurableSet {x | (out N k x).isSome = true})
    (hSchedule : ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      NativeLiteralPrimeTest.test N = false →
      {x | (out N k x).isSome = true}ᶜ ⊆ ⋃ i ∈ targets N k, failed N k i ∧
      (∑ i ∈ targets N k, BitZFair.law.real (failed N k i)) ≤ 1 / 2) :
    ∃ᶠ k : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ w : ℝ, 0 < w ∧ ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
        w * exp (-η * IntegerInputScales.H N) ≤
          BitZFair.law.real {x | (out N k x).isSome = true} := by
  apply hSchedule.mono
  intro k schedule η hη
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [schedule, FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0]
    with N data H0
  intro hComposite
  have h := data hComposite
  have bound := fair_batch_probability_floor (targets N k) (failed N k) _ (1 / 2)
    (hMeasurable N k) h.1 h.2
  have cost : exp (-η * IntegerInputScales.H N) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) H0)
  linarith only [bound, mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ)≤1/2)]

end Wave3DBatchLaws

#print axioms Wave3DBatchLaws.finite_target_union
#print axioms Wave3DBatchLaws.any_target_without_good_subpool
#print axioms Wave3DBatchLaws.fair_batch_probability_floor
#print axioms Wave3DBatchLaws.fixed_batch_floor_of_event_coverage
