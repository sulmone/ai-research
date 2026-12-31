/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeDrawBlock
public import FairStoppedSuffix
import all BitTapeDrawBlock
import all FairStoppedSuffix

public section

/-! Read the exact fair prefix of a paid public block. Bounded reader
leaves return the projected public store and preserve the unread bits. -/
noncomputable section
namespace ReachedPublicBlockReaderCm

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader

set_option maxRecDepth 35500
set_option maxHeartbeats 6500000

variable {I Γ Q : Type} [DecidableEq Q]

private def next (P : Draw.Rule I Γ Q) (q : Q) (m : Store I Γ) (b : Bool) :
    Q × Store I Γ :=
  ((Draw.step P q m b).1,(Draw.step P q m b).2.1)

def instruction (P : Draw.Rule I Γ Q) (done : Q) (s : Q × Store I Γ) :
    Instruction (Q × Store I Γ) (Store I Γ) :=
  if s.1=done then .returnValue s.2
  else if (P s.1 (peek s.2)).1 then
    .toss (next P s.1 s.2 false) (next P s.1 s.2 true)
  else .advance (next P s.1 s.2 false)

private theorem terminal_read (P : Draw.Rule I Γ Q) (done : Q)
    (m : Store I Γ) (n : ℕ) (bits : List Bool) :
    (bounded (instruction P done) n (done,m)).read bits=some (some m,bits) := by
  cases n <;> simp [bounded,instruction,Reader.read]

omit [DecidableEq Q] in
private theorem stopped_step (P : Draw.Rule I Γ Q) (done : Q) (stop : Draw.Stopped P done)
    (m : Store I Γ) (b : Bool) : Draw.step P done m b=(done,m,[]) := by
  unfold Draw.step
  rw [stop]
  rfl

/-- A padded run has an exact shorter sequence of evaluator steps.
The remaining numerical allowance is available to the next leaf. -/
private theorem follow (P : Draw.Rule I Γ Q) (done : Q) (stop : Draw.Stopped P done)
    {q r : Q} {m s : Store I Γ} {coins : List Bool} {work : ℕ}
    (run : Draw.Runs P q m r s coins work) :
    ∃ used≤work,∀ allowance tail,
      (bounded (instruction P done) (used+allowance) (q,m)).read (coins++tail)=
        (bounded (instruction P done) allowance (r,s)).read tail := by
  induction run with
  | refl q m =>
    exact ⟨0,Nat.zero_le _,fun allowance tail=>by simp only [Nat.zero_add,List.nil_append]⟩
  | @single q m r s coins b step =>
    refine ⟨1,le_rfl,?_⟩
    intro allowance tail
    by_cases finished : q=done
    · subst q
      rw [stopped_step P done stop m b] at step
      cases step
      rw [List.nil_append,terminal_read,terminal_read]
    · have states : next P q m b=(r,s) := by
        unfold next
        rw [step]
      by_cases toss : (P q (peek m)).1 = true
      · have list : coins=[b] := by
          have only := congrArg (fun u : Q × Store I Γ × List Bool=>u.2.2) step
          simpa only [Draw.step,toss,ite_true] using only.symm
        rw [list,Nat.add_comm 1 allowance]
        cases b <;> simp [instruction,bounded,finished,toss,Reader.read,states]
      · have no : (P q (peek m)).1=false := Bool.eq_false_iff.mpr toss
        have list : coins=[] := by
          have only := congrArg (fun u : Q × Store I Γ × List Bool=>u.2.2) step
          simpa only [Draw.step,no,Bool.false_eq_true,ite_false] using only.symm
        have same : next P q m false=next P q m b := by
          simp only [next,Draw.step,no,Bool.false_eq_true,ite_false]
        rw [list,List.nil_append,Nat.add_comm 1 allowance]
        simp only [bounded,instruction,finished,ite_false,no,Bool.false_eq_true,same,states]
  | @trans q m r s t u a b first second one two ihOne ihTwo =>
    obtain ⟨l,hle,hl⟩ := ihOne
    obtain ⟨n,hne,hn⟩ := ihTwo
    refine ⟨l+n,Nat.add_le_add hle hne,?_⟩
    intro more tail
    rw [Nat.add_assoc,List.append_assoc,hl,hn]
  | mono _ le ih =>
    obtain ⟨n,fit,replay⟩ := ih
    exact ⟨n,fit.trans le,replay⟩

def reader {Tape Public : Type} (P : Draw.Block Tape) (input : Store Tape Cell)
    (budget : ℕ) (observe : Store Tape Cell → Public) : Reader (Option Public) :=
  (bounded (instruction P.rule P.done) budget (P.start,Block.fill P.Aux input)).bind
    (fun x=>.done (x.map (fun m=>observe (fun i=>m (.inl i)))))

theorem depth_le {Tape Public : Type} (P : Draw.Block Tape) (input : Store Tape Cell)
    (budget : ℕ) (observe : Store Tape Cell→Public) : (reader P input budget observe).depth≤budget := by
  have bound (r : Reader (Option (Store (Tape ⊕ P.Aux) Cell))) :
      (r.bind (fun x=>.done (x.map (fun m=>observe (fun i=>m (.inl i)))))).depth=r.depth := by
    induction r <;> simp_all [Reader.bind,Reader.depth]
  rw [reader,bound]
  exact bounded_depth _ _ _

theorem replay {Tape Public : Type} (P : Draw.Block Tape)
    {input output : Store Tape Cell} {coins : List Bool} {work : ℕ}
    (ran : P.Exec input output coins work) (budget : ℕ) (fits : work≤budget)
    (observe : Store Tape Cell → Public) (tail : List Bool) :
    (reader P input budget observe).read (coins++tail)=some (some (observe output),tail) := by
  obtain ⟨paid,cap,reached⟩ := follow P.rule P.done P.stopped ran
  have enough : paid≤budget := cap.trans fits
  have got := reached (budget-paid) tail
  rw [Nat.add_sub_of_le enough,terminal_read] at got
  rw [reader,execute_bind,got]
  rfl

/-- Two reached public executions of the same machine and same input
report the same leaf and the same unread suffix of a common fair word. -/
theorem same_leaf {Tape Public : Type} (P : Draw.Block Tape) {input a b : Store Tape Cell}
    {coinsA coinsB tailA tailB : List Bool} {workA workB : ℕ}
    (left : P.Exec input a coinsA workA) (right : P.Exec input b coinsB workB)
    (same : coinsA++tailA=coinsB++tailB) (observe : Store Tape Cell→Public) :
    observe a=observe b ∧ tailA=tailB := by
  let cap := max workA workB
  have aa := replay P left cap (le_max_left _ _) observe tailA
  have bb := replay P right cap (le_max_right _ _) observe tailB
  rw [same,bb] at aa
  obtain ⟨state,suffix⟩ := Prod.mk.inj (Option.some.inj aa.symm)
  exact ⟨Option.some.inj state,suffix⟩

end ReachedPublicBlockReaderCm

#print axioms ReachedPublicBlockReaderCm.replay
#print axioms ReachedPublicBlockReaderCm.depth_le
#print axioms ReachedPublicBlockReaderCm.same_leaf
