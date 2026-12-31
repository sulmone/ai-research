/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactFinalCheckCm
public import DrawChainCutCm
public import ReachedPublicBlockReaderCm
public import BoundedBatchCm
public import Batteries.Tactic.OpenPrivate
import all ReachedPublicBlockReaderCm

public section

/-! Convert a completed candidate trace into the universal Checked contract. -/
noncomputable section
namespace CompactCheckedEpilogueCm

open BitTape
open BitXHeap (value encode)
open private follow terminal_read from ReachedPublicBlockReaderCm

set_option maxRecDepth 38000
set_option maxHeartbeats 7900000
set_option synthInstance.maxSize 155000

structure Candidate where
  raw : Draw.Block Compact.Stack
  written : ∀ N k, 0<N → ∀ s coins work,
    Draw.Runs raw.rule raw.start (Block.fill raw.Aux (BoundedBatchCm.input N k)) raw.done s coins work →
    ∃ j f clock stamp digits, ∀ i,
      s (.inl i)=Compact.setup (Compact.bin N) j f clock (bits digits) stamp i

@[expose] def raw (c : Candidate) := c.raw.seq CompactFinalCheckCm.block.draw

@[expose] def decoded {P : Draw.Block Compact.Stack} (s : Store (BoundedBatchCm.Internal P) Cell) : Option ℕ :=
  if (s (.inl .flag)).head? == some (.bit true) then
    some (value ((s (.inl .d)).map (fun e=>e == .bit true))) else none

private theorem decoded_output {P : Draw.Block Compact.Stack} (N : ℕ) (r : Option ℕ)
    (m : Store (BoundedBatchCm.Internal P) Cell) (seen : ∀ i,m (.inl i)=Compact.output N r i)
    (safe : ∀ d,r=some d → BitXHeap.Safe N d) : decoded m=r := by
  cases r with
  | none => simp [decoded,seen,Compact.output,Compact.setup]
  | some d =>
    have dlt : d<2^N.size := (safe d rfl).2.1.trans (Nat.lt_size_self N)
    have shape (word : List Bool) : (bits word).map (fun e=>e == .bit true)=word := by
      induction word with
      | nil => rfl
      | cons b w ih =>
        change (Cell.bit b==Cell.bit true)::(bits w).map (fun e=>e == .bit true)=b::w
        rw [ih]
        cases b <;> rfl
    simp [decoded,seen,Compact.output,Compact.setup,Arena.payload,shape,BitXHeap.value_encode dlt]

private theorem no_coins {I Γ Q : Type} {D : BitTape.Rule I Γ Q} {a b : Q} {m s : Store I Γ}
    {u : List Bool} {n : ℕ} (ran : Draw.Runs (Draw.embed D) a m b s u n) : u=[] := by
  induction ran with
  | refl => rfl
  | @single a m b s u coin tick =>
    have h := congrArg (fun o : Q×Store I Γ×List Bool=>o.2.2) tick
    simpa only [Draw.step,Draw.embed,Bool.false_eq_true,ite_false] using h.symm
  | trans _ _ a b => rw [a,b,List.nil_append]
  | mono _ _ h => exact h

private theorem same_finish {I Γ Q : Type} [DecidableEq Q] (P : Draw.Rule I Γ Q) (done : Q)
    (stop : Draw.Stopped P done) {start : Q} {m a b : Store I Γ} {x y : ℕ}
    (left : Draw.Runs P start m done a [] x) (right : Draw.Runs P start m done b [] y) : a=b := by
  obtain ⟨u,hu,runA⟩ := follow P done stop left
  obtain ⟨v,hv,runB⟩ := follow P done stop right
  have one := runA (max x y-u) []
  have two := runB (max x y-v) []
  have ut : u+(max x y-u)=max x y := Nat.add_sub_of_le (hu.trans (le_max_left _ _))
  have vt : v+(max x y-v)=max x y := Nat.add_sub_of_le (hv.trans (le_max_right _ _))
  rw [ut,List.nil_append,terminal_read] at one
  rw [vt,List.nil_append,terminal_read] at two
  have pairs := Option.some.inj (one.symm.trans two)
  exact Option.some.inj (congrArg Prod.fst pairs)

theorem finalized (c : Candidate) (N k : ℕ) (pos : 0<N)
    {out : Store (BoundedBatchCm.Internal (raw c)) Cell} {coins : List Bool} {work : ℕ}
    (ran : Draw.Runs (raw c).rule (raw c).start (Block.fill (raw c).Aux (BoundedBatchCm.input N k))
      (raw c).done out coins work) :
    ∃ digits, ∀ i,out (.inl i)=Compact.output N (CompactFinalCheckCm.answer N digits) i := by
  let check := CompactFinalCheckCm.block.draw
  let leftPort : Ports (Compact.Stack ⊕ c.raw.Aux) (BoundedBatchCm.Internal (raw c)) := Block.left
  let rightPort : Ports (Compact.Stack ⊕ check.Aux) (BoundedBatchCm.Internal (raw c)) := Block.right
  let input := Block.fill (raw c).Aux (BoundedBatchCm.input N k)
  have all : Draw.Runs (Draw.chain (Draw.wire leftPort c.raw.rule) c.raw.done
        (Draw.wire rightPort check.rule) check.start) (.inl c.raw.start) input (.inr check.done) out coins work := ran
  obtain ⟨mid,used,last,frontWork,endWork,startRun,endRun,_,_⟩ := DrawChainCutCm.completed all
  have entry : DrawChainCutCm.read leftPort input=Block.fill c.raw.Aux (BoundedBatchCm.input N k) := by
    funext i
    cases i <;> rfl
  have front := DrawChainCutCm.projected leftPort startRun
  rw [entry] at front
  obtain ⟨j,f,clock,stamp,digits,format⟩ := c.written N k pos _ _ _ front
  let checkInput := Compact.setup (Compact.bin N) j f clock (bits digits) stamp
  have startCheck : DrawChainCutCm.read rightPort mid=Block.fill check.Aux checkInput := by
    funext i
    rcases i with i|i
    · exact format i
    · exact DrawChainCutCm.untouched leftPort startRun (.inr (.inr i)) rfl
  have tail := DrawChainCutCm.projected rightPort endRun
  rw [startCheck] at tail
  have none : last=[] := no_coins tail
  rw [none] at tail
  obtain ⟨_,expected⟩ := CompactFinalCheckCm.reached N j f clock stamp digits
  have exactEnd := same_finish check.rule check.done check.stopped tail expected.draw
  refine ⟨digits,fun i=>?_⟩
  exact congrArg (fun m=>m (.inl i)) exactEnd

def checked (c : Candidate) : BoundedBatchCm.Checked where
  raw := raw c
  value := decoded
  canonical := by
    intro N k pos s coins work ran i
    obtain ⟨digits,shape⟩ := finalized c N k pos ran
    rw [decoded_output N _ s shape (fun _ h=>CompactFinalCheckCm.safe N digits h)]
    exact shape i
  sound := by
    intro N k pos s coins work ran d present
    obtain ⟨digits,shape⟩ := finalized c N k pos ran
    rw [decoded_output N _ s shape (fun _ h=>CompactFinalCheckCm.safe N digits h)] at present
    exact CompactFinalCheckCm.safe N digits present

end CompactCheckedEpilogueCm

#print axioms CompactCheckedEpilogueCm.finalized
