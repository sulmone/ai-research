/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalClockedBoundedCm
public import CofinalGuardedCandidateCm
public import Batteries.Tactic.OpenPrivate
import all CofinalGuardedCandidateCm
public import CompactCheckedEpilogueCm
import all CompactCheckedEpilogueCm

public section

/-! A saved modulus and the verified epilogue establish soundness for
every packed index and budget supplied by the clock. -/
noncomputable section
namespace CofinalClockedGuardCm

open BitTape
open CofinalGuardedCandidateCm (beforeCheck input_format)
open CompactCheckedEpilogueCm (decoded)
open private cut deterministic publicStore from CofinalGuardedCandidateCm
open private decoded_output from CompactCheckedEpilogueCm

set_option maxRecDepth 39000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 155000

@[expose] def raw (P : Draw.Block Compact.Stack) :=
  (beforeCheck P).seq CompactFinalCheckCm.block.draw

private theorem digits_of_cells (cells : List Cell)
    (binary : ∀ c∈cells,∃ b,c=Cell.bit b) : ∃ digits : List Bool,cells=bits digits := by
  induction cells with
  | nil => exact ⟨[],rfl⟩
  | cons c rest ih =>
    obtain ⟨b,rfl⟩ := binary c List.mem_cons_self
    obtain ⟨digits,rfl⟩ := ih (fun value member=>binary value (List.mem_cons_of_mem _ member))
    exact ⟨b::digits,rfl⟩

theorem finalized (P : Draw.Block Compact.Stack) (N j budget : ℕ)
    {out : Store (BoundedBatchCm.Internal (raw P)) Cell} {coins : List Bool} {work : ℕ}
    (ran : Draw.Runs (raw P).rule (raw P).start (Block.fill (raw P).Aux (Compact.source N j budget))
      (raw P).done out coins work) :
    ∃ digits, ∀ i,out (.inl i)=Compact.output N (CompactFinalCheckCm.answer N digits) i := by
  obtain ⟨mid,_,_,_,_,first,last,_,_⟩ := cut (beforeCheck P) CompactFinalCheckCm.block.draw ran
  obtain ⟨original,binary⟩ := input_format P (Compact.source N j budget) first
  obtain ⟨digits,word⟩ := digits_of_cells (publicStore mid .d) binary
  have format : publicStore mid=Compact.setup (Compact.bin N) (publicStore mid .j)
      (publicStore mid .f) (publicStore mid .clock) (bits digits) (publicStore mid .flag) := by
    funext i
    cases i <;> first | rfl | exact original | exact word
  rw [format] at last
  obtain ⟨_,expected⟩ := CompactFinalCheckCm.reached N (publicStore mid .j) (publicStore mid .f)
    (publicStore mid .clock) (publicStore mid .flag) digits
  have ended := deterministic expected last
  exact ⟨digits,fun i=>congrArg (fun s=>s (.inl i)) ended⟩

def checked (P : Draw.Block Compact.Stack) : CofinalClockedBoundedCm.Checked where
  raw := raw P
  value := decoded
  canonical := by
    intro N j budget _ s coins work ran i
    obtain ⟨digits,shape⟩ := finalized P N j budget ran
    rw [decoded_output N _ s shape (fun _ someAnswer=>CompactFinalCheckCm.safe N digits someAnswer)]
    exact shape i
  sound := by
    intro N j budget _ s coins work ran d someAnswer
    obtain ⟨digits,shape⟩ := finalized P N j budget ran
    rw [decoded_output N _ s shape (fun _ h=>CompactFinalCheckCm.safe N digits h)] at someAnswer
    exact CompactFinalCheckCm.safe N digits someAnswer

end CofinalClockedGuardCm

#print axioms CofinalClockedGuardCm.checked
