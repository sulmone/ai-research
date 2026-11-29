import Mathlib

open MeasureTheory Filter Set
open scoped ENNReal

namespace Six

/-- Chebyshev in log-centre followed by the Jacobian bound for x = 2 exp z.
The integral covers the full log line. The +1 covers the last unit interval. -/
theorem chebyshevLogCentre {X r : ℝ} (hX : 0 < X) (hr : 0 < r)
    {F : ℝ → ℂ} (hF : Measurable F) :
    volume {x : ℝ | x ∈ Icc X (2 * X + 1) ∧ r ≤ ‖F (Real.log (x / 2))‖} ≤
      ENNReal.ofReal (2 * X + 1) *
        ((∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2)) / ENNReal.ofReal (r ^ 2)) := by
  let V := {z : ℝ | r ≤ ‖F z‖}
  let U := V ∩ {z : ℝ | 2 * Real.exp z ≤ 2 * X + 1}
  have hU : MeasurableSet U := (measurableSet_le measurable_const hF.norm).inter
    (measurableSet_le (measurable_const.mul Real.continuous_exp.measurable) measurable_const)
  have deriv (z : ℝ) : HasDerivAt (fun u => 2 * Real.exp u) (2 * Real.exp z) z :=
    (Real.hasDerivAt_exp z).const_mul 2
  have inj : Function.Injective (fun u => 2 * Real.exp u) := fun a b h =>
    Real.exp_injective (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h)
  have imageVol : volume ((fun u => 2 * Real.exp u) '' U) =
      ∫⁻ z in U, ENNReal.ofReal (2 * Real.exp z) := by
    simpa [abs_mul, abs_of_pos (Real.exp_pos _)]
      using (lintegral_image_eq_lintegral_abs_deriv_mul hU
        (fun z _ => (deriv z).hasDerivWithinAt) inj.injOn (fun _ => 1))
  have hV : volume V ≤ (∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2)) / ENNReal.ofReal (r ^ 2) := by
    apply le_trans (measure_mono (t := {z : ℝ | ENNReal.ofReal (r ^ 2) ≤
      ENNReal.ofReal (‖F z‖ ^ 2)}) ?_)
    · apply meas_ge_le_lintegral_div
      · exact (ENNReal.measurable_ofReal.comp (hF.norm.pow_const 2)).aemeasurable
      · exact ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hr)
      · exact ENNReal.ofReal_ne_top
    · intro z hz
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hz 2)
  calc
    _ ≤ volume ((fun u => 2 * Real.exp u) '' U) := by
      apply measure_mono
      rintro x ⟨hx, hlarge⟩
      have hxpos : 0 < x / 2 := by linarith [hx.1]
      refine ⟨Real.log (x / 2), ⟨hlarge, ?_⟩, ?_⟩
      · change 2 * Real.exp (Real.log (x / 2)) ≤ _
        rw [Real.exp_log hxpos]
        linarith [hx.2]
      · change 2 * Real.exp (Real.log (x / 2)) = x
        rw [Real.exp_log hxpos]
        ring
    _ = _ := imageVol
    _ ≤ ∫⁻ _ in U, ENNReal.ofReal (2 * X + 1) := by
      apply setLIntegral_mono' hU
      exact fun z hz => ENNReal.ofReal_le_ofReal hz.2
    _ = ENNReal.ofReal (2 * X + 1) * volume U := by simp
    _ ≤ _ := mul_le_mul_right (measure_mono (show U ⊆ V from inter_subset_left) |>.trans hV) _

/-- Every exceptional integer whose whole unit interval is bad consumes one
unit of exceptional length. No measurability of the containing bad set is needed. -/
theorem badIntegerCount {B : Set ℝ} (s : Finset ℕ)
    (h : ∀ n ∈ s, Ico (n : ℝ) (n + 1) ⊆ B) : (s.card : ℝ≥0∞) ≤ volume B := by
  have hd : (s : Set ℕ).PairwiseDisjoint (fun n => Ico (n : ℝ) (n + 1)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    rintro x ⟨hi, hi'⟩ ⟨hj, hj'⟩
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji'
      linarith
  calc
    _ = volume (⋃ n ∈ s, Ico (n : ℝ) (n + 1)) := by
      rw [measure_biUnion_finset hd (fun _ _ => measurableSet_Ico)]
      simp [Real.volume_Ico]
    _ ≤ _ := measure_mono (iUnion₂_subset h)

end Six
