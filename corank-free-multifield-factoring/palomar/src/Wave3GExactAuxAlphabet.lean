/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GExactAuxDegree
public import AuxiliaryPrintedScales
public import Batteries.Tactic.OpenPrivate
import all AuxiliaryPrintedScales
import all BitSeedSelection

@[expose] public section

noncomputable section
namespace Wave3GExactAuxAlphabet

open Real Coppersmith AuxiliaryPrintedScales
open BitSeedSelection.IntegerSchedule (firstTrue)
open private firstTrue_eq from BitSeedSelection

/-- Exact integer comparison for rounding a rational exponent on the
universal auxiliary field's time scale. -/
def enough (a b : ℕ) : Bool :=
  decide (81*a^6 ≤ 1076*b^6 ∧ 13*(128*b^6)^2 ≤ (1076*b^6-81*a^6)^2)

theorem enough_eq (a b : ℕ) : enough a b = true ↔ (a : ℝ) ≤ (b : ℝ)*kappa_u := by
  let r : ℝ := 1076*(b : ℝ)^6-81*(a : ℝ)^6
  let s : ℝ := 128*(b : ℝ)^6*sqrt 13
  have s0 : 0 ≤ s := by dsimp only [s]; positivity
  have a0 : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have b0 : 0 ≤ (b : ℝ)*kappa_u := mul_nonneg (Nat.cast_nonneg _) kappa_u_pos.le
  have right : s^2 = ((13*(128*b^6)^2 : ℕ) : ℝ) := by
    push_cast
    dsimp only [s]
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤13)]
    ring
  have power : ((a : ℝ)^6 ≤ ((b : ℝ)*kappa_u)^6) ↔ s ≤ r := by
    rw [mul_pow,Wave3GExactAuxDegree.kappa_six]
    dsimp only [r,s]
    constructor <;> intro h
    · have paid := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤81)
      ring_nf at paid ⊢
      linarith only [paid]
    · apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ)<81)).mp
      ring_nf at h ⊢
      linarith only [h]
  unfold enough
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨room,sq⟩
    have r0 : 0 ≤ r := by dsimp only [r]; apply sub_nonneg.mpr; exact_mod_cast room
    have cast : s^2 ≤ r^2 := by
      rw [right,←show ((1076*b^6-81*a^6 : ℕ) : ℝ) = r from
        (by rw [Nat.cast_sub room]; push_cast; rfl),←Nat.cast_pow]
      exact_mod_cast sq
    have enough := power.mpr ((sq_le_sq₀ s0 r0).mp cast)
    contrapose! enough
    exact pow_lt_pow_left₀ enough b0 (by decide)
  · intro h
    have le := power.mp (pow_le_pow_left₀ a0 h 6)
    have room : 81*a^6 ≤ 1076*b^6 := by
      have z : 0 ≤ r := s0.trans le
      have rPos := sub_nonneg.mp z
      exact_mod_cast rPos
    have cast := pow_le_pow_left₀ s0 le 2
    rw [right,←show ((1076*b^6-81*a^6 : ℕ) : ℝ) = r from
      (by rw [Nat.cast_sub room]; push_cast; rfl),←Nat.cast_pow] at cast
    exact ⟨room,by exact_mod_cast cast⟩

def times (N : ℕ) := Wave3GExactAuxDegree.degree N * N.size.size

def width (N a b : ℕ) := firstTrue (3*times N) (fun j => enough (a*times N) (b*j))

def alphabetWord (N a b : ℕ) := 2^width N a b

theorem width_eq (N a b : ℕ) (Npos : 0 < N) (bp : 0 < b) (bound : a≤3*b) :
    width N a b = bits kappa_u ((a : ℝ)/b) N := by
  have tm : times N = time kappa_u N := by rw [times,time,Wave3GExactAuxDegree.exact N Npos]
  let j := bits kappa_u ((a:ℝ)/b) N
  have bR : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have kr : 1≤kappa_u := by linarith only [kappa_u_bounds.1]
  have room : j≤3*times N := by
    change ⌈(a:ℝ)/b*(time kappa_u N:ℝ)/kappa_u⌉₊ ≤ _
    apply Nat.ceil_le.mpr
    rw [←tm,div_le_iff₀ kappa_u_pos,Nat.cast_mul,Nat.cast_ofNat]
    have rate : (a:ℝ)/b≤3 := (div_le_iff₀ bR).mpr (by exact_mod_cast bound)
    exact (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) kr)
  have each (k : ℕ) : enough (a*times N) (b*k)=true ↔ j≤k := by
    rw [enough_eq]
    change _ ↔ ⌈(a:ℝ)/b*(time kappa_u N:ℝ)/kappa_u⌉₊≤k
    rw [Nat.ceil_le,div_le_iff₀ kappa_u_pos,←tm,div_mul_eq_mul_div,div_le_iff₀ bR]
    push_cast
    ring_nf
  exact firstTrue_eq (3*times N) j _ room each

theorem exact (N a b : ℕ) (Npos : 0 < N) (bp : 0 < b) (bound : a≤3*b) :
    alphabetWord N a b = alphabet kappa_u ((a : ℝ)/b) N := by
  rw [alphabetWord,alphabet,width_eq N a b Npos bp bound]

end Wave3GExactAuxAlphabet

#print axioms Wave3GExactAuxAlphabet.enough_eq
#print axioms Wave3GExactAuxAlphabet.exact
