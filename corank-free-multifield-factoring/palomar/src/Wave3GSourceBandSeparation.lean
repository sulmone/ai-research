/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryPrintedScales
import all AuxiliaryPrintedScales

@[expose] public section

noncomputable section
namespace Wave3GSourceBandSeparation

open Filter Real IntegerInputScales AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open scoped Topology

/-- A strict exponent gap pays a factor of two between the rounded
alphabet endpoints at the common auxiliary degree. -/
theorem actual {κ x y : ℝ} (κp : 0<κ) (xp : 0<x) (h : x<y) :
    ∀ᶠ N : ℕ in atTop,2*alphabet κ x N≤alphabet κ y N := by
  let ε := (y-x)/3
  have ep : 0<ε := div_pos (sub_pos.mpr h) (by norm_num)
  have yp := xp.trans h
  filter_upwards [(alphabetScale κ x κp xp).eventually (gt_mem_nhds (lt_add_of_pos_right x ep)),
    (alphabetScale κ y κp yp).eventually (lt_mem_nhds (sub_lt_self y ep)),
    timeTop.eventually_ge_atTop (log 2/ε),timeTop.eventually_gt_atTop 0] with N low high pay Hp
  have xP : 0<(alphabet κ x N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yP : 0<(alphabet κ y N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (log_le_log_iff (mul_pos (by norm_num) xP) yP).mp
  rw [log_mul (by norm_num) xP.ne']
  have l := (div_lt_iff₀ Hp).mp low
  have u := (lt_div_iff₀ Hp).mp high
  have p := (div_le_iff₀ ep).mp pay
  have eq : (x+2*ε)*H N=(y-ε)*H N := by dsimp only [ε];ring
  linarith only [l,u,p,eq]

end Wave3GSourceBandSeparation

#print axioms Wave3GSourceBandSeparation.actual
