/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceGuardPrice

@[expose] public section

noncomputable section
namespace Wave3GSourceMultiplicityRate

open Real Filter IntegerInputScales AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open scoped Topology

/-- Price the exact two-modulus source multiplicity at the printed
width and at the lower ends of both activated prime bands. -/
theorem actual {κ W pLo a ε : ℝ} (κp : 0<κ) (Wp : 0<W) (pp : 0<pLo) (ap : 0<a) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀p q : ℕ,
    alphabet κ pLo N≤p → alphabet κ a N≤q →
    let A := alphabet κ W N
    let D := ((3*(2*(A*A/(p*q))+1):ℕ):ℝ)
    D≤6*exp ((2*W-pLo-a+4*ε)*H N)+3 := by
  filter_upwards [(alphabetScale κ W κp Wp).eventually (gt_mem_nhds (lt_add_of_pos_right W ep)),
    (alphabetScale κ pLo κp pp).eventually (lt_mem_nhds (sub_lt_self pLo ep)),
    (alphabetScale κ a κp ap).eventually (lt_mem_nhds (sub_lt_self a ep)),
    timeTop.eventually_gt_atTop 0] with N aw pw qw Hp
  intro p q pl ql A D
  have Ap : 0<(A:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ppl : 0<(alphabet κ pLo N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qpl : 0<(alphabet κ a N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have pR := ppl.trans_le (Nat.cast_le.mpr pl)
  have qR := qpl.trans_le (Nat.cast_le.mpr ql)
  have ll := (log_le_log ppl (Nat.cast_le.mpr pl))
  have lh := (log_le_log qpl (Nat.cast_le.mpr ql))
  have aw' := (div_lt_iff₀ Hp).mp aw
  have pw' := (lt_div_iff₀ Hp).mp pw
  have qw' := (lt_div_iff₀ Hp).mp qw
  have rat : (A:ℝ)*(A:ℝ)/((p:ℝ)*q)≤exp ((2*W-pLo-a+4*ε)*H N) := by
    apply (log_le_iff_le_exp (div_pos (mul_pos Ap Ap) (mul_pos pR qR))).mp
    rw [log_div (mul_pos Ap Ap).ne' (mul_pos pR qR).ne',log_mul Ap.ne' Ap.ne',log_mul pR.ne' qR.ne']
    linarith only [aw',pw',qw',ll,lh]
  have d : ((A*A/(p*q):ℕ):ℝ)≤(A:ℝ)*A/((p:ℝ)*q) := by
    apply (le_div_iff₀ (mul_pos pR qR)).mpr
    exact_mod_cast Nat.div_mul_le_self (A*A) (p*q)
  have paid := d.trans rat
  dsimp only [D]
  push_cast
  linarith only [paid]

end Wave3GSourceMultiplicityRate

#print axioms Wave3GSourceMultiplicityRate.actual
