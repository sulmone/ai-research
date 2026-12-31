/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourcePrimeBudget

@[expose] public section

noncomputable section
namespace Wave3GBulkTags

open Filter Real Finset IntegerInputScales AuxiliaryPrintedScales FifthOwnRationalPopulation
open scoped Classical Topology

def upper (cut m : ℕ) : Finset ℕ := m.primeFactors.filter (fun p => cut<p)

/-- Use the actual prime factors of the reached source norm. The
physical cubic bound leaves a quadratic root-scale count. -/
theorem actual {κ a : ℝ} (κp : 0<κ) (ap : 0<a) :
    ∀ᶠ N : ℕ in atTop,∀m : ℕ,0 < m → m≤N^3 →
    let cut := alphabet κ a N
    let U := upper cut m
    (∀p : ℕ,p.Prime → cut<p → p∣m → p∈U) ∧
    (∀p∈U,cut≤p) ∧ (U.card:ℝ)≤(6/a)*(rootScale N)^2 := by
  filter_upwards [(alphabetScale κ a κp ap).eventually (lt_mem_nhds (half_lt_self ap)),
    geometry,timeTop.eventually_gt_atTop 0] with N price geo Hp
  intro m mp cap cut U
  have gp : 0<(cut:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have lower := (lt_div_iff₀ Hp).mp price
  have ex : exp ((a/2)*H N)≤cut := (exp_le_exp.mpr lower.le).trans_eq (exp_log gp)
  have logCap := log_le_log (Nat.cast_pos.mpr mp) (show (m:ℝ)≤(N:ℝ)^3 by exact_mod_cast cap)
  rw [log_pow,Nat.cast_ofNat,←rootIdentity geo.1 geo.2.1] at logCap
  have cap' : log (m:ℝ)≤(3*rootScale N)*workScale N := by
    linarith only [logCap]
  have pLarge (p : ℕ) (hp : p∈U) : cut<p := (mem_filter.mp hp).2
  have pMark (p : ℕ) (hp : p∈U) : p.Prime ∧ p∣m := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hp).1
    exact ⟨pr,dv⟩
  have num := Wave3GSourcePrimeBudget.count N m mp U (a/2) (3*rootScale N) (half_pos ap) Hp
    (fun p hp => ex.trans (Nat.cast_le.mpr (pLarge p hp).le)) pMark cap'
  refine ⟨fun p pr gt dvd => mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dvd,mp.ne'⟩,gt⟩,
    fun p hp => (pLarge p hp).le,?_⟩
  exact num.trans_eq (by ring)

end Wave3GBulkTags

#print axioms Wave3GBulkTags.actual
