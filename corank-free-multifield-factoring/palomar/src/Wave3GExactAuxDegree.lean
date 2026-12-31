/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CoppersmithConstants
public import BitSeedSelection
public import Batteries.Tactic.OpenPrivate
import all BitSeedSelection

@[expose] public section

noncomputable section
namespace Wave3GExactAuxDegree

open Real Coppersmith
open BitSeedSelection.IntegerSchedule (firstTrue)
open private firstTrue_eq from BitSeedSelection

/-- Polynomial form of the exact universal degree coefficient. -/
theorem kappa_six : kappa_u^6 = (1076-128*sqrt 13)/81 := by
  have b3 : b_copp^3 ≠ 0 := pow_ne_zero _ b_copp_pos.ne'
  calc
    kappa_u^6 = ((1+x_c)/b_copp)^3 := by rw [show kappa_u^6=(kappa_u^2)^3 from (by simpa only [show 2*3=6 by decide] using (pow_mul kappa_u 2 3)),kappa_u_sq]
    _ = (1076-128*sqrt 13)/81 := by
      rw [div_pow,div_eq_iff b3,b_cubed_eq_linear]
      have rel : sqrt 13 = 3*x_c+1 := by unfold x_c; ring
      rw [rel]
      have factor : (1+x_c)^3 - (1076-128*(3*x_c+1))/81*((59+39*x_c)/108) =
          ((729*x_c+2949)/2187)*(3*x_c^2+2*x_c-4) := by ring
      rw [x_c_poly,mul_zero] at factor
      linarith only [factor]

/-- Use natural subtraction before squaring so that a nonpositive
left side of the square-root comparison is accepted immediately. -/
def enough (N j : ℕ) : Bool :=
  let a := N.size
  let b := (2*j+3)^3*N.size.size
  decide ((1076*a^2-81*b^2)^2 ≤ 13*(128*a^2)^2)

theorem enough_eq (N j : ℕ) : enough N j = true ↔
    kappa_u^3*(N.size : ℝ) ≤ ((2*j+3 : ℕ) : ℝ)^3*N.size.size := by
  let a := N.size
  let b := (2*j+3)^3*N.size.size
  let r : ℝ := 1076*(a : ℝ)^2-81*(b : ℝ)^2
  let s : ℝ := 128*(a : ℝ)^2*sqrt 13
  have s0 : 0 ≤ s := by dsimp only [s]; positivity
  have ka : 0 ≤ kappa_u^3*(a : ℝ) := mul_nonneg (pow_nonneg kappa_u_pos.le _) (Nat.cast_nonneg _)
  have b0 : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have realCast : (b : ℝ) = ((2*j+3 : ℕ) : ℝ)^3*N.size.size := by
    dsimp only [b]
    push_cast
    rfl
  rw [←realCast]
  change decide ((1076*a^2-81*b^2)^2 ≤ 13*(128*a^2)^2)=true ↔ _
  rw [decide_eq_true_eq]
  have right : s^2 = ((13*(128*a^2)^2 : ℕ) : ℝ) := by
    push_cast
    dsimp only [s]
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤13)]
    ring
  have left : ((1076*a^2-81*b^2 : ℕ) : ℝ) = max r 0 := by
    by_cases h : 81*b^2 ≤ 1076*a^2
    · rw [Nat.cast_sub h, max_eq_left]
      · dsimp only [r]; push_cast; rfl
      · dsimp only [r]; apply sub_nonneg.mpr; exact_mod_cast h
    · have hi := (not_le.mp h).le
      rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero,max_eq_right]
      dsimp only [r]; apply sub_nonpos.mpr; exact_mod_cast hi
  have squared : ((kappa_u^3*(a : ℝ))^2 ≤ (b : ℝ)^2) ↔ r ≤ s := by
    rw [mul_pow,←pow_mul,show 3*2=6 by decide,kappa_six]
    dsimp only [r,s]
    constructor <;> intro h
    · have paid := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤81)
      ring_nf at paid ⊢
      linarith only [paid]
    · apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ)<81)).mp
      ring_nf at h ⊢
      linarith only [h]
  have castPow : ((1076*a^2-81*b^2)^2 ≤ 13*(128*a^2)^2) ↔ (max r 0)^2 ≤ s^2 := by
    rw [right,←left,←Nat.cast_pow]
    exact Nat.cast_le.symm
  rw [castPow,sq_le_sq₀ (le_max_right _ _) s0,max_le_iff]
  exact ⟨fun h=> (sq_le_sq₀ ka b0).mp (squared.mpr h.1),
    fun h=> ⟨squared.mp ((sq_le_sq₀ ka b0).mpr h),s0⟩⟩

/-- Use the same binary threshold search as the rational schedule. -/
def degree (N : ℕ) : ℕ := 2*firstTrue N.size (enough N)+3

theorem exact (N : ℕ) (positive : 0 < N) :
    degree N = ActualFieldDegree.degree kappa_u N := by
  let d := ActualFieldDegree.degree kappa_u N
  obtain ⟨odd,d3,lower,least⟩ := ActualFieldDegree.specification kappa_u_pos.le positive
  obtain ⟨i,eq⟩ := odd
  let j := i-1
  have eqj : d=2*j+3 := by change d=2*i+1 at eq; dsimp only [j]; omega
  let top := 2*N.size+3
  have kp : kappa_u ≤ 2 := by linarith only [kappa_u_bounds.2]
  have Bpos : 0<N.size.size := Nat.size_pos.mpr (Nat.size_pos.mpr positive)
  have v : 8*N.size ≤ top^3*N.size.size := by
    have sq : 4≤top*top :=
      Nat.mul_le_mul (by dsimp only [top]; omega : 2≤top) (by dsimp only [top]; omega : 2≤top)
    have cb : 4*top≤top^3 := by
      simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul_right top sq
    exact (show 8*N.size≤4*top by dsimp only [top]; omega).trans
      (cb.trans (Nat.le_mul_of_pos_right _ Bpos))
  have vR : (2:ℝ)^3*(N.size:ℝ) ≤ (top:ℝ)^3*N.size.size := by
    rw [show (2:ℝ)^3=8 by norm_num]
    exact_mod_cast v
  have bound : d ≤ top :=
    least top ⟨N.size+1,by dsimp only [top]; omega⟩ (by dsimp only [top]; omega)
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kappa_u_pos.le kp 3) (Nat.cast_nonneg _)).trans vR)
  have room : j ≤ N.size := by dsimp only [top] at bound; omega
  have test (z : ℕ) : enough N z=true ↔ j≤z := by
    rw [enough_eq]
    constructor
    · intro h
      have le := least (2*z+3) ⟨z+1,by omega⟩ (by omega) h
      omega
    · intro h
      have le : d≤2*z+3 := by omega
      exact lower.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) 3) (Nat.cast_nonneg _))
  unfold degree
  rw [firstTrue_eq N.size j _ room test,←eqj]

end Wave3GExactAuxDegree

#print axioms Wave3GExactAuxDegree.kappa_six
#print axioms Wave3GExactAuxDegree.enough_eq
#print axioms Wave3GExactAuxDegree.exact
