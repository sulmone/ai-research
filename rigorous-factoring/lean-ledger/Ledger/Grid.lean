import Ledger.Rows

namespace Ledger
open Finset

-- Sum over the *actual* remaining stages, with the endpoint included.
theorem tail_eq_sum (i : ℕ) (hi : i ≤ m) :
    tailMass i = ∑ j ∈ Icc i m, mass j := by
  rw [← Ico_insert_right hi, sum_insert (by simp)]
  have h : ∑ j ∈ Ico i m, mass j = ∑ _j ∈ Ico i m, interiorMass := by
    apply sum_congr rfl
    intro j hj
    simp [mass, (mem_Ico.mp hj).2.ne]
  rw [h]
  simp [tailMass, mass, add_comm]

-- Closed form proved by induction. The huge finite sums never have to reduce.
private theorem squares (n : ℕ) :
    (∑ j ∈ range n, ((j : ℚ)+1)^2) = (n : ℚ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem normalized :
    (∑ j ∈ range m, (3*w (j+1)^2/2)*mass (j+1)) = 1 := by
  let n := m-1
  have hn : m = n+1 := by decide +kernel
  rw [show range m = range (n+1) by rw [← hn], sum_range_succ]
  have h : ∑ j ∈ range n, 3*w (j+1)^2/2 * mass (j+1) =
      (3*step^2/2*interiorMass) * ∑ j ∈ range n, ((j : ℚ)+1)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hne : j+1 ≠ m := by omega
    simp only [mass, ite_eq_right hne, w, Nat.cast_add, Nat.cast_one]
    ring
  rw [h, squares, ← hn]
  decide +kernel

theorem screen_eq (i : ℕ) (hi : i ≤ m) : privateScreen i = budget := by
  have hm : Mq*step = T := by decide +kernel
  unfold privateScreen tailMass interiorMass lastMass w b
  rw [Nat.cast_sub hi]
  linear_combination τ * hm

theorem draw_gap : budget - shapeDraws = τ*step := by decide +kernel

theorem z_scale (i : ℕ) : z i = z 1 * (i : ℚ)^2 := by
  simp only [z, w, Nat.cast_one, one_mul]
  ring

-- Uniform band margins in log M units. j ranges from 0 to m-1.
structure BandGeometry (j : ℕ) : Prop where
  sibling : f*z 1 ≤ f*z (j+1) - z j
  upper : (1-f)*z 1 ≤ z (j+1) - f*z (j+1)
  parentWidth : (f-widthRatio)*z 1 ≤ f*z (j+1) - v (j+1)
  parentChild : (f-ratio*widthRatio)*z 1 ≤ f*z (j+1) - x (j+1)
  ownArea : (2*widthRatio-1)*z 1 ≤ 2*v (j+1) - z (j+1)
  incomingArea : (2-ratio)*widthRatio*z 1 ≤ 2*v (j+1) - x (j+1)
  widthChild : (1-ratio)*widthRatio*z 1 ≤ v (j+1) - x (j+1)
  parentCap : 1-z m ≤ 1-z (j+1)
  childCap : 1-x m ≤ 1-x (j+1)

theorem bandGeometry (j : ℕ) (hj : j < m) : BandGeometry j := by
  have hz : 0 ≤ z 1 := by decide +kernel
  have hj0 : 0 ≤ (j : ℚ) := Nat.cast_nonneg _
  have hjm : (j : ℚ)+1 ≤ Mq := by exact_mod_cast (Nat.succ_le_of_lt hj)
  have hlo : z 1 ≤ z (j+1) := by
    rw [z_scale (j+1), Nat.cast_add_one]
    exact le_mul_of_one_le_right hz (by nlinarith only [hj0, sq_nonneg (j : ℚ)])
  have hhi : z (j+1) ≤ z m := by
    rw [z_scale (j+1), z_scale m, Nat.cast_add_one]
    gcongr
  have scaled (a : ℚ) (ha : 0 ≤ a) : a*z 1 ≤ a*z (j+1) := by gcongr
  constructor
  · have hcoeff : 0 ≤ 2 + (f-1)*((j : ℚ)+2) := by
      have worst : 0 ≤ 2 + (f-1)*(Mq+1) := by decide +kernel
      have hf : f ≤ 1 := by decide +kernel
      nlinarith only [worst, mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hjm)]
    have hdiff := mul_nonneg hz (mul_nonneg hj0 hcoeff)
    rw [z_scale (j+1), z_scale j, Nat.cast_add_one]
    linarith only [show 0 ≤ z 1 * ((j : ℚ) * (2 + (f-1)*((j : ℚ)+2))) from hdiff]
  · linear_combination (norm := (ring_nf; norm_num)) scaled (1-f) (by decide +kernel)
  · unfold v
    linear_combination (norm := (ring_nf; norm_num)) scaled (f-widthRatio) (by decide +kernel)
  · unfold x v
    linear_combination (norm := (ring_nf; norm_num)) scaled (f-ratio*widthRatio) (by decide +kernel)
  · unfold v
    linear_combination (norm := (ring_nf; norm_num)) scaled (2*widthRatio-1) (by decide +kernel)
  · unfold x v
    linear_combination (norm := (ring_nf; norm_num)) scaled ((2-ratio)*widthRatio) (by decide +kernel)
  · unfold x v
    linear_combination (norm := (ring_nf; norm_num)) scaled ((1-ratio)*widthRatio) (by decide +kernel)
  · linarith only [hhi]
  · unfold x v
    have h := mul_le_mul_of_nonneg_left hhi
      (show 0 ≤ ratio*widthRatio by decide +kernel)
    linarith only [h]

-- The private screen's scale is exactly wᵢ, including at the first band.
theorem privateRadical (i : ℕ) : Real.sqrt (↑(2*z i/(3*κ)) : ℝ) = (w i : ℝ) := by
  have hid : 2*z i/(3*κ) = w i ^ 2 := by
    unfold z
    field_simp [show κ ≠ 0 by decide +kernel]
  have hw : 0 ≤ w i := mul_nonneg (Nat.cast_nonneg _) (by decide +kernel : 0 ≤ step)
  rw [hid, Rat.cast_pow, Real.sqrt_sq (by exact_mod_cast hw)]

theorem allocatedWeight (j : ℕ) (hj : j < m) : z (j+1)*α (j+1) ≤ 1 := by
  have hh : 3*w (j+1)^2/2 * mass (j+1) ≤
      ∑ i ∈ range m, 3*w (i+1)^2/2 * mass (i+1) := by
    apply single_le_sum (f := fun i => 3*w (i+1)^2/2 * mass (i+1))
    · intro i _
      have hm : 0 ≤ mass (i+1) := by
        unfold mass
        split <;> decide +kernel
      positivity
    · exact mem_range.mpr hj
  rw [normalized] at hh
  convert hh using 1
  unfold z α
  field_simp [show κ ≠ 0 by decide +kernel]

end Ledger
