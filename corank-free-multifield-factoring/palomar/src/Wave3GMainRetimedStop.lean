/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenMainInputs
public import MainInternalRequestLoop
import all MainInternalRequestLoop

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedStop

open Filter Finset Real IntegerInputScales FifthWindowCase
open Wave3GPrivateTenMainInputs (base width)
open MainInternalChildLoop MainInternalRequestLoop
open FifthPrintedGateWiring (accepts Report)
open scoped Classical Topology

set_option maxRecDepth 14500
set_option maxHeartbeats 3900000

/-- The retimed base bits encode exactly the requested physical base
cutoff, because the printed units are themselves a power of two. -/
theorem cutoff (N : ℕ) (B : ℚ) :
    2^base N B=LatePrivateCutoffs.units B N := by
  rw [base,LatePrivateCutoffs.units,Nat.size_pow,Nat.add_sub_cancel]

/-- The Brown child list is empty once the verified algebraic
report's cutoff reaches the retimed base. -/
theorem children_nil {base Y n : ℕ} {bad : ℤ} {fs : SmallPart.Factors}
    (atBase : Y≤base) (valid : accepts Y n fs) : ordered base bad fs=[] := by
  by_contra! nonempty
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨higher,_,k,entry⟩ := orderedEntry hq
  exact (not_lt_of_ge ((valid.2.1 (q,k) entry).2.1.trans atBase)) higher

/-- At the actual Main floor, the accepted local report commits
its row and the executable child loop reads no new root or coins. -/
theorem floor_commit {N p cofactor m : ℕ} (B : ℚ) {H Coins : Type*}
    (child : H → ℕ → Coins → H × Outcome N Word)
    (bad : ℤ) (coins : Tape Coins m) (state : H) (v : ℕ×ℕ)
    (rat alg : Report) (valid : accepts (LatePrivateCutoffs.units B N) cofactor alg.factors) :
    let result := run child m (ordered (2^base N B) bad alg.factors) coins state
    (result.1,commit N p v rat alg result.2)=
      (state,.row [⟨p,v,rat.factors,(p,1)::alg.factors⟩]) := by
  have noChildren := children_nil (base:=2^base N B) (bad:=bad)
    (by rw [cutoff]) valid
  simp [noChildren,run,commit]

/-- The last Main search box includes the printed base contribution.
The excess survives when the final report cutoff equals the base. -/
theorem width_floor (N : ℕ) (B : ℚ) (e : ℕ) :
    (5001/10000:ℝ)*((e:ℝ)*log 2)+(5099/10000:ℝ)*
      log (LatePrivateCutoffs.units B N:ℝ) ≤ log (width N B e:ℝ) := by
  have b : (5001:ℝ)*e+5099*(base N B)≤10000*(boxBits e (base N B):ℝ) := by
    exact_mod_cast (show 5001*e+5099*(base N B)≤10000*boxBits e (base N B) by unfold boxBits; omega)
  have l : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  rw [←cutoff,show log (width N B e:ℝ)=(boxBits e (base N B):ℝ)*log 2 by simp [width,log_pow]]
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  nlinarith only [mul_le_mul_of_nonneg_right b l]

/-- Every reached parent within the last box has geometric row
volume at least the retimed base plus its one-percent reserve. -/
theorem floor_volume (N : ℕ) (B : ℚ) (e q : ℕ) (q0 : 0<q)
    (qTop : q≤2^e) :
    (5099/5000:ℝ)*log (LatePrivateCutoffs.units B N:ℝ) ≤
      2*log (width N B e:ℝ)-log (q:ℝ) := by
  have b := width_floor N B e
  have qL := log_le_log (Nat.cast_pos.mpr q0) (Nat.cast_le.mpr qTop)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at qL
  have p : 0≤(e:ℝ)*log (2:ℝ) := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  linarith only [qL,b,p]

end Wave3GMainRetimedStop

#print axioms Wave3GMainRetimedStop.cutoff
#print axioms Wave3GMainRetimedStop.floor_commit
#print axioms Wave3GMainRetimedStop.floor_volume
