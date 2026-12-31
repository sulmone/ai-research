module

public import BitYExact
public import CoppersmithConstants
import all BitYExact

@[expose] public section

/-! Compute an upper dyadic approximation to Coppersmith's coefficient
using one exact integer comparison at each precision. -/
namespace BitYCutoffCm

open Coppersmith Filter Real IntegerInputScales
open scoped Topology
set_option maxHeartbeats 3500000

def above (den candidate : ℕ) : Prop :=
  92 * den ^ 3 ≤ 27 * candidate ^ 3 ∧
    8788 * den ^ 6 ≤ (27 * candidate ^ 3 - 92 * den ^ 3) ^ 2

instance (den candidate : ℕ) : Decidable (above den candidate) := by
  unfold above
  infer_instance

def numerator : ℕ → ℕ
  | 0 => 2
  | n + 1 =>
    let candidate := 2 * numerator n - 1
    if above (2 ^ (n + 1)) candidate then candidate else candidate + 1

private theorem coefficient_test {x : ℝ} (nonnegative : 0 ≤ x) :
    (92 ≤ 27 * x ^ 3 ∧ 8788 ≤ (27 * x ^ 3 - 92) ^ 2) ↔ C_m ≤ x := by
  have rootNonnegative : 0 ≤ 26 * Real.sqrt 13 := by positivity
  have exactSquare : (26 * Real.sqrt 13) ^ 2 = (8788 : ℝ) := by
    nlinarith [sqrt13_sq]
  constructor
  · rintro ⟨linear, squared⟩
    have rootBound : 26 * Real.sqrt 13 ≤ 27 * x ^ 3 - 92 := by
      by_contra! h
      nlinarith [pow_lt_pow_left₀ h (sub_nonneg.mpr linear) (by decide : 2 ≠ 0)]
    by_contra! below
    have cubes := pow_lt_pow_left₀ below nonnegative (by decide : 3 ≠ 0)
    nlinarith [C_m_cubed]
  · intro bound
    have cube := pow_le_pow_left₀ C_m_pos.le bound 3
    have rootBound : 26 * Real.sqrt 13 ≤ 27 * x ^ 3 - 92 := by
      nlinarith [C_m_cubed]
    exact ⟨by linarith, exactSquare ▸ pow_le_pow_left₀ rootNonnegative rootBound 2⟩

theorem above_iff {den candidate : ℕ} (positive : 0 < den) :
    above den candidate ↔ C_m ≤ (candidate : ℝ) / den := by
  let x : ℝ := (candidate : ℝ) / den
  let d : ℝ := den
  have dpos : 0 < d := by dsimp [d]; exact_mod_cast positive
  have nonnegative : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) dpos.le
  change above den candidate ↔ C_m ≤ x
  rw [← coefficient_test nonnegative]
  have cubeScale : (27 * x ^ 3) * d ^ 3 = 27 * (candidate : ℝ) ^ 3 := by
    dsimp only [x, d]
    rw [div_pow]
    field_simp
  have linear : 92 * den ^ 3 ≤ 27 * candidate ^ 3 ↔ (92 : ℝ) ≤ 27 * x ^ 3 := by
    rw [← mul_le_mul_iff_left₀ (pow_pos dpos 3), cubeScale]
    dsimp [d]
    exact_mod_cast (Iff.rfl :
      92 * den ^ 3 ≤ 27 * candidate ^ 3 ↔ 92 * den ^ 3 ≤ 27 * candidate ^ 3)
  have scaled : (27 * x ^ 3 - 92) * d ^ 3 = 27 * (candidate : ℝ) ^ 3 - 92 * d ^ 3 := by
    rw [sub_mul, cubeScale]
  have squared (lower : 92 * den ^ 3 ≤ 27 * candidate ^ 3) :
      8788 * den ^ 6 ≤ (27 * candidate ^ 3 - 92 * den ^ 3) ^ 2 ↔
        (8788 : ℝ) ≤ (27 * x ^ 3 - 92) ^ 2 := by
    rw [← mul_le_mul_iff_left₀ (pow_pos dpos 6),
      show d ^ 6 = (d ^ 3) ^ 2 from (pow_mul d 3 2),
      ← mul_pow, scaled]
    rw [← show ((27 * candidate ^ 3 - 92 * den ^ 3 : ℕ) : ℝ) =
      27 * (candidate : ℝ) ^ 3 - 92 * d ^ 3 by
        dsimp only [d]
        rw [Nat.cast_sub lower]
        push_cast
        rfl]
    rw [← show ((8788 * den ^ 6 : ℕ) : ℝ) = 8788 * (d ^ 3) ^ 2 by
      dsimp only [d]
      push_cast
      ring]
    exact_mod_cast (Iff.rfl :
      8788 * den ^ 6 ≤ (27 * candidate ^ 3 - 92 * den ^ 3) ^ 2 ↔
        8788 * den ^ 6 ≤ (27 * candidate ^ 3 - 92 * den ^ 3) ^ 2)
  constructor
  · rintro ⟨lower, square⟩
    exact ⟨linear.mp lower, (squared lower).mp square⟩
  · rintro ⟨lower, square⟩
    exact ⟨linear.mpr lower, (squared (linear.mpr lower)).mpr square⟩

theorem numerator_bounds (n : ℕ) :
    C_m ≤ (numerator n : ℝ) / 2 ^ n ∧
      (numerator n : ℝ) / 2 ^ n < C_m + 1 / 2 ^ n := by
  induction n with
  | zero =>
    norm_num [numerator]
    constructor <;> linarith [C_m_bounds.1, C_m_bounds.2]
  | succ n ih =>
    let c := 2 * numerator n - 1
    have nonzero : numerator n ≠ 0 := by
      intro hn
      simp [hn, not_le_of_gt C_m_pos] at ih
    have exactDigit : (c : ℝ) = 2 * (numerator n : ℝ) - 1 := by
      unfold c
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have dpos : 0 < (2 : ℝ) ^ n := by positivity
    have refined : (c : ℝ) / 2 ^ (n + 1) =
        (numerator n : ℝ) / 2 ^ n - 1 / 2 ^ (n + 1) := by
      rw [exactDigit, pow_succ]
      field_simp
    have restored : (↑(c + 1) : ℝ) / 2 ^ (n + 1) = (numerator n : ℝ) / 2 ^ n := by
      rw [Nat.cast_add, exactDigit, pow_succ]
      push_cast
      field_simp
      ring
    have half : (1 : ℝ) / 2 ^ n = 2 * (1 / 2 ^ (n + 1)) := by
      rw [pow_succ]
      field_simp
    have compare : above (2 ^ (n + 1)) c ↔ C_m ≤ (c : ℝ) / 2 ^ (n + 1) := by
      rw [above_iff (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    change C_m ≤ (↑(if above (2 ^ (n + 1)) c then c else c + 1) : ℝ) / 2 ^ (n + 1) ∧ _
    change _ ∧ (↑(if above (2 ^ (n + 1)) c then c else c + 1) : ℝ) / 2 ^ (n + 1) <
      C_m + 1 / 2 ^ (n + 1)
    split
    · rename_i accepted
      refine ⟨compare.mp accepted, ?_⟩
      rw [refined]
      linarith [ih.2, half]
    · rename_i rejected
      refine ⟨restored.symm ▸ ih.1, ?_⟩
      have previous := not_le.mp (mt compare.mpr rejected)
      rw [restored, refined] at *
      linarith

theorem numerator_le (n : ℕ) : numerator n ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [numerator]
    rw [pow_succ (2 : ℕ) (n + 1)]
    have positive : 0 < (2 : ℕ) ^ (n + 1) := by positivity
    split <;> omega

def εQ (k : ℕ) : ℚ := 8 / (2 ^ (k + 10) : ℕ)
def pivotCmQ (k : ℕ) : ℚ := (numerator (k + 10) + 12 : ℕ) / (2 ^ (k + 10) : ℕ)
def coefficient (k : ℕ) : ℚ := pivotCmQ k + εQ k / 2

theorem coefficient_value (k : ℕ) :
    coefficient k = (numerator (k + 10) + 16 : ℕ) / (2 ^ (k + 10) : ℕ) := by
  unfold coefficient pivotCmQ εQ
  push_cast
  ring

theorem coefficient_bounds (k : ℕ) :
    C_m + 16 / 2 ^ (k + 10) ≤ (coefficient k : ℝ) ∧
      (coefficient k : ℝ) < C_m + 17 / 2 ^ (k + 10) := by
  rw [coefficient_value]
  push_cast
  rw [add_div]
  constructor
  · linarith [(numerator_bounds (k + 10)).1]
  · rw [show (17 : ℝ) / 2 ^ (k + 10) = 16 / 2 ^ (k + 10) + 1 / 2 ^ (k + 10) by
      rw [← add_div]; norm_num]
    linarith [(numerator_bounds (k + 10)).2]

theorem coefficient_strict_step (k : ℕ) :
    (coefficient (k + 1) : ℝ) < (coefficient k : ℝ) := by
  let n := k + 10
  have pos : 0 < numerator n := by
    apply Nat.pos_of_ne_zero
    intro zero
    have impossible := (numerator_bounds n).1
    rw [zero] at impossible
    simp at impossible
    exact C_m_pos.not_ge impossible
  have next : numerator (n + 1) ≤ 2 * numerator n := by
    rw [numerator.eq_2]
    split <;> omega
  have fewer : numerator (n + 1) + 16 < 2 * (numerator n + 16) := by omega
  have cmp : (↑(numerator (n + 1)) : ℝ) + 16 < 2 * ((↑(numerator n) : ℝ) + 16) := by
    exact_mod_cast fewer
  rw [coefficient_value, coefficient_value]
  push_cast
  change (↑(numerator (k + 1 + 10)) + 16 : ℝ) / 2 ^ (k + 1 + 10) <
      (↑(numerator n) + 16 : ℝ) / 2 ^ n
  rw [show k + 1 + 10 = n + 1 by unfold n; omega, pow_succ]
  have dpos : 0 < (2 : ℝ) ^ n := by positivity
  apply (div_lt_div_iff₀ (by positivity) dpos).2
  nlinarith [mul_lt_mul_of_pos_right cmp dpos]

theorem coefficient_positive (k : ℕ) : 0 < (coefficient k : ℝ) := by
  have bound := (coefficient_bounds k).1
  exact (lt_of_lt_of_le C_m_pos (le_add_of_nonneg_right (by positivity))).trans_le bound

theorem coefficient_eventually (δ : ℝ) (positive : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (coefficient k : ℝ) < Coppersmith.C_m + δ := by
  have decay : Tendsto (fun k : ℕ => (17 / (2 : ℝ)^10) * (1 / 2 : ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)) :
      Tendsto (fun k : ℕ => (17 / (2 : ℝ)^10) * (1 / 2 : ℝ)^k) atTop
        (𝓝 ((17 / (2 : ℝ)^10) * 0)))
  filter_upwards [decay.eventually (gt_mem_nhds positive)] with k small
  have upper := (coefficient_bounds k).2
  have same : (17 : ℝ) / 2 ^ (k + 10) = (17 / (2 : ℝ)^10) * (1 / 2 : ℝ)^k := by
    rw [pow_add, one_div_pow]
    field_simp
  rw [same] at upper
  linarith

theorem coefficient_tendsto :
    Tendsto (fun k => (coefficient k : ℝ)) atTop (𝓝 C_m) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro lower below
    refine Eventually.of_forall fun k => below.trans_le ?_
    exact (le_add_of_nonneg_right (by positivity)).trans (coefficient_bounds k).1
  · intro upper above
    filter_upwards [coefficient_eventually (upper - C_m) (sub_pos.mpr above)] with k close
    linarith

noncomputable def f (k N : ℕ) : ℕ := LatePrivateCutoffs.units (coefficient k) N

theorem f_pos (k N : ℕ) : 0 < f k N := by unfold f LatePrivateCutoffs.units; positivity

theorem f_limit (k : ℕ) :
    Tendsto (fun N => Real.log (f k N : ℝ) / H N) atTop (𝓝 (coefficient k : ℝ)) :=
  LatePrivateCutoffs.units_limit (coefficient_positive k)

end BitYCutoffCm

#print axioms BitYCutoffCm.above_iff
#print axioms BitYCutoffCm.numerator_bounds
#print axioms BitYCutoffCm.coefficient_bounds
#print axioms BitYCutoffCm.f_limit
#print axioms BitYCutoffCm.coefficient_strict_step
#print axioms BitYCutoffCm.coefficient_tendsto
