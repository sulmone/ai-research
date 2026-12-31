/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EnumeratedScheduleCm

@[expose] public section

/-! Separate the clock generation from the magnitude of a literal plan
index. The existing padding carries the generation through the index's
binary width, while the existing decoder reads the same plan. -/
noncomputable section
namespace GeneratedScheduleIndexCm

open BitTape BitXCode Filter IntegerInputScales
open scoped Topology

set_option maxRecDepth 26000
set_option maxHeartbeats 3700000

def generation (k : ℕ) : ℕ := k.size % (k.size.size+1)
def coefficient (k : ℕ) : ℚ := BitYCutoffCm.coefficient (generation k)
def fuel (k N : ℕ) : ℕ := BitYCutoffCm.f (generation k) N

theorem generation_le (k : ℕ) : generation k ≤ k :=
  (Nat.mod_le _ _).trans (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=k)))

theorem fuel_pos (k N : ℕ) : 0 < fuel k N := BitYCutoffCm.f_pos (generation k) N

theorem fuel_limit (k : ℕ) :
    Tendsto (fun N=> Real.log (fuel k N : ℝ)/H N) atTop (𝓝 (coefficient k : ℝ)) :=
  BitYCutoffCm.f_limit (generation k)

private def targetWidth (g m : ℕ) : ℕ := (2^m/(m+2)+1)*(m+2)+g

private theorem twice_width_le (m : ℕ) (large : 4 ≤ m) : 2*(m+2) ≤ 2^m := by
  have h (j : ℕ) : 2*(j+6) ≤ 2^(j+4) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+4=(j+4)+1 by omega,pow_succ]
      omega
  have top := h (m-4)
  rw [show m-4+4=m by omega] at top
  omega

private theorem width_range (g m : ℕ) (mLarge : 4 ≤ m) (genFits : g ≤ m) :
    2^m ≤ targetWidth g m ∧ targetWidth g m < 2^(m+1) := by
  have lower := Nat.lt_div_mul_add (a:=2^m) (b:=m+2) (by omega)
  have upper := Nat.div_mul_le_self (2^m) (m+2)
  have room := twice_width_le m mLarge
  unfold targetWidth
  rw [Nat.add_mul,one_mul,pow_succ]
  omega

private theorem width_size (g m : ℕ) (mLarge : 4 ≤ m) (genFits : g ≤ m) : (targetWidth g m).size=m+1 := by
  obtain ⟨below,above⟩ := width_range g m mLarge genFits
  have low := Nat.lt_size.mpr below
  have high := Nat.size_le.mpr above
  omega

private theorem width_mod (g m : ℕ) (genFits : g ≤ m) : targetWidth g m % (m+2)=g := by
  unfold targetWidth
  exact Nat.mul_add_mod_of_lt (by omega)

/-- Every generation has arbitrarily padded copies of every plan. The
width has exactly the chosen residue at its own width-dependent modulus. -/
theorem padding_atLeast (plan : T) (g low : ℕ) :
    ∃ padding,low ≤ padding ∧ generation (EnumeratedScheduleCm.index plan padding)=g := by
  let initial := 2*(TreeIO.token plan).size+2
  let m := max (max 4 g) (initial+low)
  let width := targetWidth g m
  have four : 4 ≤ m := (le_max_left 4 g).trans (le_max_left _ _)
  have genFits : g ≤ m := (le_max_right 4 g).trans (le_max_left _ _)
  have prefixFits : initial+low ≤ m := le_max_right _ _
  have wide : m < width := (Nat.lt_two_pow_self (n:=m)).trans_le (width_range g m four genFits).1
  let bits := width-initial-1
  let padding := 2^bits
  have atLeast : low ≤ padding := by
    have room : low ≤ bits := by dsimp only [bits]; omega
    exact (Nat.lt_two_pow_self (n:=low)).le.trans (Nat.pow_le_pow_right (by decide) room)
  have size : (EnumeratedScheduleCm.index plan padding).size=width := by
    have room : initial < width := (Nat.le_add_right initial low).trans_lt (prefixFits.trans_lt wide)
    rw [EnumeratedScheduleCm.index,BitYBatch.size_pack]
    dsimp only [padding,bits]
    rw [Nat.size_pow]
    dsimp only [initial] at room ⊢
    omega
  refine ⟨padding,atLeast,?_⟩
  rw [generation,size]
  change targetWidth g m % ((targetWidth g m).size+1)=g
  rw [width_size g m four genFits]
  exact width_mod g m genFits

theorem cofinal_fixed (plan : T) (g : ℕ) :
    ∃ᶠ k : ℕ in atTop,∃ padding,k=EnumeratedScheduleCm.index plan padding ∧ generation k=g := by
  rw [frequently_atTop]
  intro low
  obtain ⟨pad,large,generationAt⟩ := padding_atLeast plan g low
  exact ⟨_,large.trans (EnumeratedScheduleCm.padded plan pad),pad,rfl,generationAt⟩

/-- The old physical schedule reader accepts the new numerical clock
without any change to the plan packet on its output. -/
theorem decoded (N : ℕ) (plan : T) (padding : ℕ) :
    let k := EnumeratedScheduleCm.index plan padding
    let limit := fuel k N
    let j := BitYBatch.pack k limit
    ∃ work, EnumeratedScheduleCm.block.Exec (Compact.source N j limit)
      (FreshSetupBootCm.configured N j limit (EnumeratedScheduleCm.packet N plan)) work :=
  EnumeratedScheduleCm.exec N plan padding (fuel (EnumeratedScheduleCm.index plan padding) N)
    (fuel (EnumeratedScheduleCm.index plan padding) N)

end GeneratedScheduleIndexCm

#print axioms GeneratedScheduleIndexCm.padding_atLeast
#print axioms GeneratedScheduleIndexCm.cofinal_fixed
#print axioms GeneratedScheduleIndexCm.decoded
