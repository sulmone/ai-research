/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCompactProbeClock
public import ScheduledThresholdCm

@[expose] public section

/-! The 5/8 prefetch horizon dominates the reached compact probe cap
and fits into the same schedule clock. -/
noncomputable section
namespace FixedCompactProbeBudgetCm

open BitTape BitXCode BitYBackend Filter Real IntegerInputScales
open scoped Topology
open Wave3GCompactProbeMount (visit cap limitWidth program)

def fuel (N : ℕ) := ScheduledThresholdCm.cutoff N 5 8

private theorem fuel_pos (N : ℕ) : 0 < fuel N := Nat.pow_pos (by decide)

private theorem fuel_limit :
    Tendsto (fun N : ℕ => log (fuel N : ℝ) / H N) atTop (𝓝 (5/8 : ℝ)) := by
  have equal : (ScheduledThresholdCm.coefficient 5 8 : ℝ) = 5/8 := by
    norm_num [ScheduledThresholdCm.coefficient]
  rw [← equal]
  exact ScheduledThresholdCm.cutoff_rate (by decide) (by decide)

theorem fuel_rate {X : ℕ → Type} : Rate (X := X) (5/8) (fun N _ => fuel N) := by
  refine ⟨by norm_num, fun slack positive => ?_⟩
  filter_upwards [fuel_limit.eventually (gt_mem_nhds (show (5/8:ℝ) < 5/8+slack by linarith)),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N h scale
  intro _
  have a := (div_lt_iff₀ scale).mp h
  rw [← Real.exp_log (Nat.cast_pos.mpr (fuel_pos N))]
  exact exp_le_exp.mpr a.le

theorem enough {X : ℕ → Type} {m L B H' : Cost X}
    (charged : Rate (62/100) (fun N x => cap N (m N x) (L N x) (B N x) (H' N x))) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, cap N (m N x) (L N x) (B N x) (H' N x) ≤ fuel N := by
  filter_upwards [charged.bound (1/1000) (by norm_num),
    fuel_limit.eventually (lt_mem_nhds (show (621/1000 : ℝ) < 5/8 by norm_num)),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N fee room scale
  intro x
  have left := fee x
  rw [show (62/100:ℝ) + 1/1000 = 621/1000 by norm_num] at left
  have right := exp_le_exp.mpr ((lt_div_iff₀ scale).mp room).le
  rw [Real.exp_log (Nat.cast_pos.mpr (fuel_pos N))] at right
  exact_mod_cast left.trans right

theorem charged {X : ℕ → Type} {head : ∀ N, X N → T} {m L B H' : Cost X}
    (slots : Rate (13/100) m) (lookup : Rate (13/100) L) (callback : Rate (49/100) B)
    (source : Rate (49/100) H') (headerWidth : Rate (62/100) (fun N x => TreeIO.width (head N x))) :
    let c := fun N x => visit N (m N x) (L N x) (B N x) (H' N x)
    let w := fun N x => limitWidth N (m N x)
    Rate (15/8) (fun N x => Wave3GFixedPrefix.work program (head N x) (c N x) (fuel N) (w N x)) := by
  intro c w
  have base := Wave3GProbeVisitRate.full_price_rate slots (lookup.widen (by norm_num))
    callback source (by norm_num)
  rw [show (13/100:ℝ)+49/100=62/100 by norm_num] at base
  have cleanup := (Wave3GCompactProbeRate.collector_rate slots lookup).widen
    (show (13/100:ℝ)+13/100≤62/100 by norm_num)
  have cRate : Rate (62/100) c :=
    ((base.add ((Rate.c 110).widen (by norm_num))).add cleanup).add ((Rate.c 150).widen (by norm_num))
  have out : Rate (5/8) w := (Wave3GCompactProbeRate.packed_width_rate slots).widen (by norm_num)
  convert Wave3GFixedPrefix.work_rate program (headerWidth.widen (by norm_num))
    (cRate.widen (by norm_num)) fuel_rate out using 1; norm_num

end FixedCompactProbeBudgetCm

#print axioms FixedCompactProbeBudgetCm.enough
#print axioms FixedCompactProbeBudgetCm.charged
