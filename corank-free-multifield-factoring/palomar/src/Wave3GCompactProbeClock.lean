/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCompactProbePaid
public import Wave3GCompactProbeRate
public import Wave3GProbeVisitRate
public import BitYCutoffCm

@[expose] public section

noncomputable section

namespace Wave3GCompactProbeClock

open BitTape BitXCode BitYBackend Filter
open scoped Topology
open Wave3GCompactProbeMount

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- The compact reply cap grows only linearly in slot count. The decoder
and resident lookup caps leave the prefetched physical worker at rate
1.86, including the sanitizer. -/
theorem at_rate {X : ℕ → Type} {head : ∀ N, X N→T}
    {m L B H : Cost X} (slots : Rate (13/100) m)
    (lookup : Rate (13/100) L) (callback : Rate (49/100) B)
    (source : Rate (49/100) H)
    (headerWidth : Rate (62/100) (fun N x=>TreeIO.width (head N x))) :
    Rate (186/100) (fun N x=>Wave3GFixedPrefix.work program (head N x)
      (visit N (m N x) (L N x) (B N x) (H N x))
      (cap N (m N x) (L N x) (B N x) (H N x))
      (limitWidth N (m N x))) := by
  have base := Wave3GProbeVisitRate.full_price_rate slots (lookup.widen (by norm_num))
    callback source (by norm_num)
  rw [show (13/100:ℝ)+49/100=62/100 by norm_num] at base
  have cleanup := (Wave3GCompactProbeRate.collector_rate slots lookup).widen
    (show (13/100:ℝ)+13/100≤62/100 by norm_num)
  have c : Rate (62/100) (fun N x=>visit N (m N x) (L N x) (B N x) (H N x)) :=
    ((base.add ((Rate.c 110).widen (by norm_num))).add cleanup).add ((Rate.c 150).widen (by norm_num))
  have pref : Rate (62/100) (fun N x=>cap N (m N x) (L N x) (B N x) (H N x)) :=
    ((Rate.c 10).left c).add ((Rate.c 1).widen (by norm_num))
  have out : Rate (62/100) (fun N x=>limitWidth N (m N x)) :=
    (Wave3GCompactProbeRate.packed_width_rate slots).widen (by norm_num)
  have rate := Wave3GFixedPrefix.work_rate program headerWidth c pref out
  rw [show 3*(62/100:ℝ)=186/100 by norm_num] at rate
  exact rate

/-- A 1.86 rate fits every old-tail Coppersmith cutoff with a fixed
positive reserve. -/
theorem fits_cutoff {X : ℕ → Type} {f : Cost X} (r : Rate (186/100) f)
    (k : ℕ) : ∀ᶠ N in Filter.atTop, ∀ x : X N, f N x≤BitYCutoffCm.f k N := by
  have c : (188/100:ℝ)<Coppersmith.C_m := by
    have h:=Coppersmith.b_copp_bounds.1
    unfold Coppersmith.b_copp at h
    linarith only [h]
  have coef := (BitYCutoffCm.coefficient_bounds k).1
  have lower : (188/100:ℝ)<(BitYCutoffCm.coefficient k:ℝ) :=
    c.trans_le ((le_add_of_nonneg_right (by positivity)).trans coef)
  have cut := (tendsto_const_nhds (x:=(188/100:ℝ))).eventually_lt (BitYCutoffCm.f_limit k) lower
  filter_upwards [r.bound (2/100) (by norm_num),cut,
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N up down hpos
  intro x
  have left : (f N x:ℝ) ≤ Real.exp ((188/100:ℝ)*IntegerInputScales.H N) := by
    simpa only [show (186/100:ℝ)+2/100=188/100 by norm_num] using up x
  have right : Real.exp ((188/100:ℝ)*IntegerInputScales.H N) ≤ (BitYCutoffCm.f k N:ℝ) := by
    have ex := (Real.exp_le_exp.mpr ((le_div_iff₀ hpos).mp down.le))
    rwa [Real.exp_log (Nat.cast_pos.mpr (BitYCutoffCm.f_pos k N))] at ex
  exact_mod_cast (left.trans right)

end Wave3GCompactProbeClock

#print axioms Wave3GCompactProbeClock.at_rate

#print axioms Wave3GCompactProbeClock.fits_cutoff
