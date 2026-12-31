module

public import BitTapeClockCm
public import BitYDegrees
import all BitYDegrees

@[expose] public section

/-! Compute a tape-supplied rational smoothness cutoff with integer
arithmetic. No runtime real exponent or rounding choice is needed. -/
noncomputable section
namespace ScheduledThresholdCm

open BitXCode BitYFeasible
open FifthWindowCase (timeBits)
open Filter

def coefficient (a b : ℕ) : ℚ := a / b

def exponent (N a b : ℕ) := (100 * a * timeBits N + 83 * b - 1) / (83 * b)

def cutoff (N a b : ℕ) : ℕ := 2 ^ exponent N a b

theorem exponent_eq (N a b : ℕ) (positive : 0 < b) :
    exponent N a b = ⌈coefficient a b * (timeBits N : ℚ) / (83 / 100)⌉₊ := by
  unfold exponent
  rw [BitYParameters.rounded _ _ (by positivity)]
  congr 1
  unfold coefficient
  push_cast
  field_simp

theorem cutoff_eq (N a b : ℕ) (positive : 0 < b) :
    cutoff N a b = LatePrivateCutoffs.units (coefficient a b) N := by
  rw [cutoff, exponent_eq _ _ _ positive, LatePrivateCutoffs.units]

theorem exponent_le (N a b : ℕ) (positive : 0 < b) (bounded : a ≤ 3 * b) :
    exponent N a b ≤ 4 * timeBits N := by
  rw [exponent_eq _ _ _ positive, Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 83 / 100)]
  have cut : coefficient a b ≤ 3 := by
    apply (div_le_iff₀ (show (0 : ℚ) < b by exact_mod_cast positive)).mpr
    exact_mod_cast bounded
  push_cast
  have room := mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg (α := ℚ) (timeBits N))
  linarith [Nat.cast_nonneg (α := ℚ) (timeBits N)]

theorem fast {S : Type} {arena : S → T} {w N a b : S → ℕ}
    (Ncode : Num arena w N) (acode : Num arena w a) (bcode : Num arena w b)
    (input : ∀ s, 0 < N s) (positive : ∀ s, 0 < b s) (bound : ∀ s, a s ≤ 3 * b s) :
    Num arena w (fun s => cutoff (N s) (a s) (b s)) := by
  have time := BitYParameters.time_fast Ncode input
  have den := (Num.const 83).mul bcode
  have dividend := ((Num.const 100).mul acode).mul time
  have exp := ((dividend.add den).sub (.const 1)).div den
  have small := ((Small.const 4).mul (BitYParameters.time_small Ncode input)).mono
    (fun s => exponent_le (N s) (a s) (b s) (positive s) (bound s))
  exact (Num.const 2).pow exp small

theorem cutoff_rate {a b : ℕ} (posA : 0 < a) (posB : 0 < b) :
    Tendsto (fun N => Real.log (cutoff N a b : ℝ) / IntegerInputScales.H N) atTop
      (nhds (coefficient a b : ℝ)) := by
  have positive : 0 < (coefficient a b : ℝ) := by unfold coefficient; positivity
  simpa only [cutoff_eq _ _ _ posB] using LatePrivateCutoffs.units_limit positive

def degree (N a b : ℕ) := BitSeedSelection.IntegerSchedule.degree a b N
def height (N a b : ℕ) := BitSeedSelection.IntegerSchedule.height N (degree N a b)

theorem degree_eq (N a b : ℕ) (positive : 0 < b) (bound : a ≤ 2 * b) (input : 0 < N) :
    degree N a b = ActualFieldDegree.degree ((a : ℝ) / b) N :=
  BitSeedSelection.IntegerSchedule.degree_exact a b N positive bound input

theorem height_eq (N a b : ℕ) (positive : 0 < b) (bound : a ≤ 2 * b) (input : 0 < N) :
    height N a b = AuxiliaryPrintedScales.height ((a : ℝ) / b) N := by
  unfold height AuxiliaryPrintedScales.height
  have nonzero : 0 < degree N a b := by
    unfold degree BitSeedSelection.IntegerSchedule.degree
    omega
  rw [BitSeedSelection.IntegerSchedule.height_exact N _ input nonzero, degree_eq N a b positive bound input]

theorem degree_fast {S : Type} {arena : S → T} {w N a b : S → ℕ}
    (Ncode : Num arena w N) (acode : Num arena w a) (bcode : Num arena w b) :
    Num arena w (fun s => degree (N s) (a s) (b s)) :=
  BitYSeed.degrees acode bcode Ncode

theorem height_fast {S : Type} {arena : S → T} {w N a b : S → ℕ}
    (Ncode : Num arena w N) (acode : Num arena w a) (bcode : Num arena w b) :
    Num arena w (fun s => height (N s) (a s) (b s)) :=
  BitYSeed.heights Ncode (degree_fast Ncode acode bcode) (BitYSeed.degree_small Ncode a b)

end ScheduledThresholdCm

#print axioms ScheduledThresholdCm.fast
#print axioms ScheduledThresholdCm.cutoff_rate

#print axioms ScheduledThresholdCm.height_eq
#print axioms ScheduledThresholdCm.height_fast
