/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScheduledThresholdCm
public import NarrowScheduledCapsCm
public import NarrowGroupFramesCm

public section

/-! Compute the scheduled source and bulk cap contexts from the actual input. -/
noncomputable section
namespace NarrowCensusCapsWireCm

open BitTape BitXCode BitYCost BitYFeasible
open NarrowScheduledCapsCm (sourceCap bulkCap)
open ScheduledThresholdCm (cutoff cutoff_eq)
open NarrowGroupFramesCm (context)

set_option maxRecDepth 34000
set_option maxHeartbeats 5200000

abbrev Input := {N : ℕ // 0<N}

@[expose] def input (N : Input) := num N.val
@[expose] def size (N : Input) := N.val.size
@[expose] def output (N : ℕ) := T.pair (context none (sourceCap N)) (context none (bulkCap N))

theorem source_eq (N : ℕ) : cutoff N 3 4=sourceCap N := by
  rw [cutoff_eq _ _ _ (by decide)]
  rfl

theorem bulk_eq (N : ℕ) : cutoff N 17 10=bulkCap N := by
  rw [cutoff_eq _ _ _ (by decide)]
  rfl

private theorem computed : Fast input size (fun N=>output N.val) := by
  have N : Num input size Subtype.val := ⟨Small.scale,Fast.input⟩
  have source := ScheduledThresholdCm.fast N (.const 3) (.const 4) Subtype.property
    (fun _=>by decide) (fun _=>by decide)
  have bulk := ScheduledThresholdCm.fast N (.const 17) (.const 10) Subtype.property
    (fun _=>by decide) (fun _=>by decide)
  have code := ((Fast.const T.nil).pair source.fast).pair ((Fast.const T.nil).pair bulk.fast)
  simpa only [source_eq,bulk_eq,context,Option.elim_none,output] using code

def program : T := .pair ((BitYSeed.body computed).mk (.literal (.bit true))) .nil
def block := TreeIO.body program
def visits (N : ℕ) := (N.size+2)^BitYSeed.exp computed+2
def price (N : ℕ) := TreeIO.bill program (num N) (output N) true (visits N)

theorem reached {N : ℕ} (pos : 0<N) :
    block.Exec (TreeIO.state (num N) true) (TreeIO.state (output N) true) (price N) :=
  TreeIO.one (Call.body ((BitYSeed.priced computed ⟨N,pos⟩ program).mk Within.literal))

end NarrowCensusCapsWireCm

#print axioms NarrowCensusCapsWireCm.reached
