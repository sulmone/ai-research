/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GClosedAnalyticWitnessesCm
public import Wave3GAuxOneSlotAndProbeCm
public import Wave3GConcreteSetupReadersCm
public import RetimedWideGeometryCm
public import FifthOwnRationalPopulation
import all FifthOwnRationalPopulation

@[expose] public section

noncomputable section
namespace Wave3GConcreteSetupProbeAndSlotCm

open Filter
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open NativeProbeRejectionTable (Bad)
open PrivateVirtualUniform (indicator)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

/-! ### 1. Probe stage bound at price `1/64` -/

theorem probe_64_eventual (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ {k : ℕ} {n : NativeMixedLedger.FieldSlot k → ℕ}
        (P : (i : NativeMixedLedger.FieldSlot k) →
          NativeInitializedField.Proposal N (n i)),
        k ≤ N.size → (∀ i, 2 * (n i + 2) ≤ N.size) →
        (∀ i, Odd (n i + 2)) →
        (∀ i t, ((P i).form t).natAbs ≤ N) →
        (FreshProbeTapeCm.reader P
            (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).mean
          (fun out => PrivateVirtualUniform.indicator
            (NativeProbeRejectionTable.Bad
              (LateUniformProbeFamily.Good P) out)) ≤ (1 / 64 : ℝ) := by
  filter_upwards [Wave3GClosedAnalyticWitnessesCm.probe_loss_eventual] with N hN
  intro k n P slots degrees odd coefficients
  exact hN P (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)
    slots degrees odd coefficients

/-! ### 2. Grouped auxiliary pool bound at price `1/100` -/

theorem grouped_pool_100_eventual (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
        ∀ {n count groups : ℕ}, n + 2 ≤ N.size → 1 ≤ count → 1 ≤ groups →
          (FreshAuxPaidPoolCm.pool
              (GroupedAuxFairCm.group N
                (AuxiliaryPrintedScales.height Coppersmith.kappa_u N) n count)
              groups).mean
            (fun gs => PrivateVirtualUniform.indicator
              (¬ Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted N n gs)) ≤
            (1 / 100 : ℝ) := by
  have hmiss := Wave3GAuxOneSlotAndProbeCm.aux_one_slot_miss rh
    (Wave3GClosedAnalyticWitnessesCm.cg grh) Coppersmith.kappa_u_pos 1 zero_lt_one
  filter_upwards [hmiss,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (Real.log 500)] with N hN hlog
  intro _ hodd hrough n count groups hn hcount hgroups
  obtain ⟨_, hslot⟩ := hN
  have hslot' := hslot hodd hrough hn
  have hexp : Real.exp (-(1 * IntegerInputScales.H N)) ≤ (1 / 500 : ℝ) := by
    have h1 : Real.exp (-(1 * IntegerInputScales.H N)) ≤ Real.exp (-(Real.log 500)) := by
      apply Real.exp_le_exp.mpr
      rw [one_mul]
      linarith
    have h2 : Real.exp (-(Real.log 500)) = (1 / 500 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 500)]
      norm_num
    calc Real.exp (-(1 * IntegerInputScales.H N))
        ≤ Real.exp (-(Real.log 500)) := h1
      _ = 1 / 500 := h2
  have hbound : (5 : ℝ) * Real.exp (-(1 * IntegerInputScales.H N)) ≤ (1 / 100 : ℝ) := by
    have h5 : (5 : ℝ) * (1 / 500 : ℝ) = 1 / 100 := by norm_num
    calc (5 : ℝ) * Real.exp (-(1 * IntegerInputScales.H N))
        ≤ 5 * (1 / 500 : ℝ) := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 5)
      _ = 1 / 100 := h5
  exact Wave3GConcreteSetupReadersCm.grouped_pool_miss_mean_le_100
    hcount hgroups (le_trans hslot' hbound)

/-! ### 3. Wide auxiliary pool bound at price `1/100` -/

theorem wide_pool_100_eventual (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {Bcol : ℚ}
    (hBpos : (0 : ℝ) < Bcol) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
        ∀ {n : ℕ}, n + 2 ≤ N.size →
          (FreshAuxReachedLawCm.reader N
              (AuxiliaryPrintedScales.height
                (RetimedWideGeometryCm.degreeRate Bcol) N) n).mean
            (fun out => PrivateVirtualUniform.indicator
              (¬ Wave3GAuxOneSlotAndProbeCm.slotAccepted N n out)) ≤
            (1 / 100 : ℝ) := by
  have hdp : (0 : ℝ) < RetimedWideGeometryCm.degreeRate Bcol := by
    unfold RetimedWideGeometryCm.degreeRate
    positivity
  have hmiss := Wave3GAuxOneSlotAndProbeCm.aux_one_slot_miss rh
    (Wave3GClosedAnalyticWitnessesCm.cg grh) hdp 1 zero_lt_one
  filter_upwards [hmiss,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (Real.log 500)] with N hN hlog
  intro _ hodd hrough n hn
  obtain ⟨_, hslot⟩ := hN
  have hslot' := hslot hodd hrough hn
  have hexp : Real.exp (-(1 * IntegerInputScales.H N)) ≤ (1 / 500 : ℝ) := by
    have h1 : Real.exp (-(1 * IntegerInputScales.H N)) ≤ Real.exp (-(Real.log 500)) := by
      apply Real.exp_le_exp.mpr
      rw [one_mul]
      linarith
    have h2 : Real.exp (-(Real.log 500)) = (1 / 500 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 500)]
      norm_num
    calc Real.exp (-(1 * IntegerInputScales.H N))
        ≤ Real.exp (-(Real.log 500)) := h1
      _ = 1 / 500 := h2
  have hbound : (5 : ℝ) * Real.exp (-(1 * IntegerInputScales.H N)) ≤ (1 / 100 : ℝ) := by
    have h5 : (5 : ℝ) * (1 / 500 : ℝ) = 1 / 100 := by norm_num
    calc (5 : ℝ) * Real.exp (-(1 * IntegerInputScales.H N))
        ≤ 5 * (1 / 500 : ℝ) := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 5)
      _ = 1 / 100 := h5
  exact le_trans hslot' hbound

end Wave3GConcreteSetupProbeAndSlotCm

#print axioms Wave3GConcreteSetupProbeAndSlotCm.probe_64_eventual
#print axioms Wave3GConcreteSetupProbeAndSlotCm.grouped_pool_100_eventual
#print axioms Wave3GConcreteSetupProbeAndSlotCm.wide_pool_100_eventual
