module

public import GeneralPieces.Main
public import DLP.Space.ModeGrid

@[expose] public section

namespace DLP.Space

open Finset MvPolynomial AppHalfPieces GeneralPieces.Ring
open GeneralPieces.ThmHalfPieces (fa fb)

/-- The first operator factor is a sum over individual partitions of
weight at most `h`. Each summand depends on one coefficient of `aFam`
and one monomial operator entry. -/
theorem coef_angle_op_eq_partition_sum (h i : ℕ) (r : ℤ) (ξ π σ : Ptn) :
    coef π (op (angle h i (aFam ξ)) r (tpow σ)) =
      ∑ w ∈ range (h + 1), ∑ ν ∈ ptns w,
        ((w + h).choose i : ℚ) * coef ν (aFam ξ) *
          coef π (opMon ν.toList r (tpow σ)) := by
  classical
  let S := (range (h + 1)).biUnion ptns
  let T := S.image Multiset.toFinsupp
  have hs (ν : Ptn) : ν ∈ S ↔ wt ν ≤ h := by
    simp only [S, mem_biUnion, mem_range, mem_ptns]
    exact ⟨fun ⟨w, hw, he⟩ => he.symm ▸ Nat.lt_succ_iff.mp hw,
      fun hw => ⟨wt ν, Nat.lt_succ_iff.mpr hw, rfl⟩⟩
  have hinj : Function.Injective (Multiset.toFinsupp : Ptn → ℕ+ →₀ ℕ) := by
    intro x y hxy
    have e := congrArg Finsupp.toMultiset hxy
    simpa only [Multiset.toFinsupp_toMultiset] using e
  have hsupport : (angle h i (aFam ξ)).support ⊆ T := by
    intro d hd
    refine mem_image.mpr ⟨d.toMultiset, (hs _).mpr ?_, Finsupp.toMultiset_toFinsupp _⟩
    rw [← weight_toFinsupp, Finsupp.toMultiset_toFinsupp]
    by_contra nh
    exact (mem_support_iff.mp hd) (by rw [GeneralPieces.Sizes.coeff_angle, ite_eq_right nh])
  unfold op
  rw [coef_sum]
  simp_rw [coef_smul]
  rw [sum_subset hsupport (fun d _ hd => by rw [notMem_support_iff.mp hd, zero_mul])]
  unfold T
  rw [sum_image hinj.injOn]
  have hterm (ν : Ptn) (hn : ν ∈ S) :
      (angle h i (aFam ξ)).coeff (Multiset.toFinsupp ν) *
          coef π (opMon (Finsupp.toMultiset (Multiset.toFinsupp ν)).toList r (tpow σ)) =
        ((wt ν + h).choose i : ℚ) * coef ν (aFam ξ) * coef π (opMon ν.toList r (tpow σ)) := by
    rw [GeneralPieces.Sizes.coeff_angle, weight_toFinsupp, ite_eq_left ((hs ν).mp hn),
      Multiset.toFinsupp_toMultiset, coef]
    rfl
  rw [sum_congr rfl hterm]
  unfold S
  rw [sum_biUnion]
  · exact sum_congr rfl fun w _ => sum_congr rfl fun ν hn => by
      rw [(mem_ptns _ _).mp hn]
  · intro a _ b _ hab
    exact disjoint_left.mpr fun ν ha hb => hab (((mem_ptns _ _).mp ha).symm.trans ((mem_ptns _ _).mp hb))

/-- An integer coefficient evaluator for the linear product `aFam`
and an integer evaluator for monomial modes suffice for the first factor. -/
theorem fa_eq_partition_sum (h i : ℕ) (r : ℤ) (ξ π σ : Ptn)
    (a m : Ptn → ℤ)
    (ha : ∀ ν, wt ν ≤ h → (a ν : ℚ) = coef ν (aFam ξ))
    (hm : ∀ ν, wt ν ≤ h → (m ν : ℚ) = coef π (opMon ν.toList r (tpow σ))) :
    fa h i r ξ π σ =
      (-1) ^ i * ∑ w ∈ range (h + 1), ∑ ν ∈ ptns w,
        ((w + h).choose i : ℤ) * a ν * m ν := by
  unfold fa
  congr 1
  have e : coef π (op (angle h i (aFam ξ)) r (tpow σ)) =
      ((∑ w ∈ range (h + 1), ∑ ν ∈ ptns w,
        ((w + h).choose i : ℤ) * a ν * m ν : ℤ) : ℚ) := by
    rw [coef_angle_op_eq_partition_sum]
    push_cast
    refine sum_congr rfl fun w hw => sum_congr rfl fun ν hn => ?_
    have hν : wt ν ≤ h := ((mem_ptns _ _).mp hn).trans_le
      (Nat.lt_succ_iff.mp (mem_range.mp hw))
    rw [ha ν hν, hm ν hν]
  rw [e, Rat.num_intCast]

/-- The second factor uses one monomial operator entry and the integer
scalar `wt(ν)! / z_ν`. -/
theorem fb_eq_monomial (r : ℤ) (ν π σ : Ptn) (m : ℤ)
    (hm : (m : ℚ) = coef π (opMon ν.toList r (tpow σ))) :
    fb r ν π σ = ((wt ν).factorial / zz ν : ℕ) * m := by
  have hcast : (((wt ν).factorial / zz ν : ℕ) : ℚ) =
      ((wt ν).factorial : ℚ) / (zz ν : ℚ) :=
    Nat.cast_div (AppHalfPieces.zDvd ν) (by exact_mod_cast (GeneralPieces.Sizes.zz_pos ν).ne')
  have hval : coef π (op (bFam ν) r (tpow σ)) =
      (((((wt ν).factorial / zz ν : ℕ) : ℤ) * m : ℤ) : ℚ) := by
    rw [bFam, op_smul_left, coef_smul]
    have hν : (ν.toList : Multiset ℕ+) = ν := Multiset.coe_toList _
    have hop := opFacts.mono ν.toList r (tpow σ)
    rw [hν] at hop
    rw [hop, Int.cast_mul, Int.cast_natCast, hcast, hm]
  unfold fb
  rw [hval, Rat.num_intCast]

end DLP.Space
