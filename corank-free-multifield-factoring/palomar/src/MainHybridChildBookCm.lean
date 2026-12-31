/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridFairReaderCm
public import WideReachedChildBookCm

public section

/-! Take a common finite tape for averaging the actual capped Main
child readers. Each run still draws only its own reached prefix. -/
noncomputable section
namespace MainHybridChildBookCm

open Finset
open FairStoppedSuffix (Reader)
open BitTape.Private.Entry (Setting)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open RetimedMainCallbackCm (Plan)
open MainHybridFairReaderCm (child)
open ReachedProductMeanDraft (avg)
open WideReachedChildBookCm (sample sample_mean)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2700000

variable {N k : ℕ}

private def maxSlope (c : Plan N) (a : Setting k N) (inside : Bool) (h j q : ℕ) : ℕ :=
  if positive : 0<q then
    letI : NeZero q := ⟨positive.ne'⟩
    univ.sup (fun s : ZMod q => (child c a inside h j q s).depth)
  else 0

def depth (c : Plan N) (a : Setting k N) (inside : Bool) (h j : ℕ) : ℕ :=
  (range (2^c.schedule.maxLabel+1)).sup (maxSlope c a inside h j)

theorem fits (c : Plan N) (a : Setting k N) (inside : Bool) (h j q : ℕ) (s : ZMod q) :
    (child c a inside h j q s).depth ≤ depth c a inside h j := by
  by_cases lo : q ≤ 2^c.schedule.terminal
  · rw [child,ite_eq_left lo]; cases inside <;> exact Nat.zero_le _
  · by_cases hi : q ≤ 2^c.schedule.maxLabel
    · have positive : 0<q := (Nat.zero_le _).trans_lt (lt_of_not_ge lo)
      have hq : q ∈ range (2^c.schedule.maxLabel+1) := mem_range.mpr (Nat.lt_succ_iff.mpr hi)
      apply le_trans _ (Finset.le_sup hq)
      unfold maxSlope
      rw [dite_eq_left positive]
      let nonzero : NeZero q := ⟨positive.ne'⟩
      exact Finset.le_sup (f := fun s : ZMod q => (child c a inside h j q s).depth) (Finset.mem_univ s)
    · rw [child,ite_eq_right lo,ite_eq_right hi]
      exact Nat.zero_le _

abbrev Book (c : Plan N) (a : Setting k N) (inside : Bool) (h j : ℕ) := Tape Bool (depth c a inside h j)

@[expose] def book (c : Plan N) (a : Setting k N) (inside : Bool) (h j q : ℕ) (s : ZMod q)
    (b : Book c a inside h j) : Outcome N Word := sample .failed (child c a inside h j q s) _ b

theorem law (c : Plan N) (a : Setting k N) (inside : Bool) (h j q : ℕ) (s : ZMod q)
    (pay : Outcome N Word → ℝ) : (child c a inside h j q s).mean pay =
    avg (fun t => pay (book c a inside h j q s t)) := by
  simpa only [book] using sample_mean (Outcome.failed : Outcome N Word) (child c a inside h j q s)
    (depth c a inside h j) (fits c a inside h j q s) pay

end MainHybridChildBookCm

#print axioms MainHybridChildBookCm.law
