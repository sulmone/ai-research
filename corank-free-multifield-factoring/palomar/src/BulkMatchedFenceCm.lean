/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeMergeTransfer
public import BitTapeSweep
import all BitTapeMergeTransfer
import all BitTapeSweep

public section

/-! Compare the next successful label ticket with the current source
fence. Restore both native records and expose only the strict hit bit. -/
noncomputable section
namespace BulkMatchedFenceCm

open BitTape
open BitTape.Merge (Stack Order order advance bank setup head key both write idle advance_order key_succ)

set_option maxRecDepth 29500
set_option maxHeartbeats 2900000

private inductive PC
  | start | scan (q : Order) | rewindFence | rewindReply | done
  deriving Fintype, DecidableEq

@[expose] def active (q : Order) (prior : List Cell) :=
  match q with | .higher=>Cell.mark::prior | _=>prior

private def publish (q : Order) : Cmd Cell :=
  match q with | .higher=>.push .mark | _=>.stay

private def rule : Rule Stack Cell PC
  | .start, v =>
    match v .edges,v .values with
    | some .mark,some .mark => (.scan .same,both .mark .mark)
    | _,_ => (.done,idle)
  | .scan q,v =>
    match v .edges,v .values with
    | some (.bit x),some (.bit y) => (.scan (advance q x y),both (.bit x) (.bit y))
    | some .sep,some .sep => (.rewindFence,write .pop .pop (.push .sep) (.push .sep) .stay (publish q))
    | _,_ => (.done,idle)
  | .rewindFence,v =>
    match v .oldEdges with
    | some d => (.rewindFence,Merge.backEdge d)
    | none => (.rewindReply,idle)
  | .rewindReply,v =>
    match v .oldValues with
    | some d => (.rewindReply,Merge.backValue d)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

private theorem scan (i j w : ℕ) (e x a b o y : List Cell) :
    Runs rule (.scan (order (i/2^w) (j/2^w)))
      (bank (key i w ++ .sep::e) (key j w ++ .sep::x) a b o y) .rewindFence
      (bank e x (.sep::((key i w).reverse++a)) (.sep::((key j w).reverse++b)) o
        (active (order i j) y)) (w+1) := by
  induction w generalizing a b with
  | zero =>
    simp only [pow_zero,Nat.div_one]
    apply Runs.one rfl
    intro k
    cases order i j <;> cases k <;> rfl
  | succ w ih =>
    rw [key_succ,key_succ]
    have run := ih (.bit (i.testBit w)::a) (.bit (j.testBit w)::b)
    rw [←advance_order] at run
    simp only [List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans run).mono (by omega)

private theorem restoreFence (e x a b o y : List Cell) :
    Runs rule .rewindFence (bank e x a b o y) .rewindReply
      (bank (a.reverse++e) x [] b o y) (a.length+1) := by
  induction a generalizing e with
  | nil => exact .one rfl (by intro k; cases k <;> rfl)
  | cons z a ih =>
    have step : Runs rule .rewindFence (bank e x (z::a) b o y) .rewindFence
        (bank (z::e) x a b o y) 1 := .one rfl (fun k=>by cases k <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_assoc,Nat.add_comm]
      using step.trans (ih (z::e))

private theorem restoreReply (e x a b o y : List Cell) :
    Runs rule .rewindReply (bank e x a b o y) .done
      (bank e (b.reverse++x) a [] o y) (b.length+1) := by
  induction b generalizing x with
  | nil => exact .one rfl (by intro k; cases k <;> rfl)
  | cons z b ih =>
    have step : Runs rule .rewindReply (bank e x a (z::b) o y) .rewindReply
        (bank e (z::x) a b o y) 1 := .one rfl (fun k=>by cases k <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_assoc,Nat.add_comm]
      using step.trans (ih (z::x))

def block := (Sweep.identity Stack).call rule .start .done (fun _=>rfl)
@[expose] def flag (i j : ℕ) : List Cell := if j<i then [.mark] else []

theorem compare {i j w : ℕ} (fitFence : i<2^w) (fitReply : j<2^w)
    (a b : List Bool) (e x : List Cell) :
    block.Exec (setup (BitTape.ready w (i,a)++e) (BitTape.ready w (j,b)++x) [])
      (setup (BitTape.ready w (i,a)++e) (BitTape.ready w (j,b)++x) (flag i j)) (3*w+8) := by
  let u := Merge.tailBits a++e
  let v := Merge.tailBits b++x
  let f := (head i w).reverse
  let t := (head j w).reverse
  let mark := active (order i j) []
  have read := scan i j w u v [.mark] [.mark] [] []
  rw [Nat.div_eq_of_lt fitFence,Nat.div_eq_of_lt fitReply] at read
  have prep : Runs rule .start (setup (head i w++u) (head j w++v) [])
      (.scan .same) (bank (key i w++ .sep::u) (key j w++ .sep::v) [.mark] [.mark] [] []) 1 :=
    .one rfl (fun k=>by
      cases k <;> first | rfl | simp [head,rule,peek,setup,bank,both,Merge.write,Cmd.act,List.append_assoc])
  have restored : Runs rule .rewindFence (bank u v f t [] mark) .done
      (setup (head i w++u) (head j w++v) mark) ((f.length+1)+(t.length+1)) := by
    have fRun := restoreFence u v f t [] mark
    have tRun := restoreReply (f.reverse++u) v [] t [] mark
    simpa [f,t,setup] using fRun.trans tRun
  have revFence : .sep :: ((key i w).reverse ++ [.mark])=f := by simp [f,head,List.reverse_append]
  have revReply : .sep :: ((key j w).reverse ++ [.mark])=t := by simp [t,head,List.reverse_append]
  rw [revFence,revReply] at read
  have path := (prep.trans read).trans restored
  have correct : mark=flag i j := by
    by_cases h : j<i
    · simp [mark,active,flag,h,order,Nat.not_lt_of_ge h.le]
    · by_cases z : i<j <;> simp [mark,active,flag,h,z,order]
  rw [correct] at path
  have charged := path.mono (show 1+(w+1)+((f.length+1)+(t.length+1))≤3*w+8 by
    simp only [f,t,List.length_reverse,Merge.head_length]; omega)
  apply (Sweep.identity Stack).invoke (fun _=>rfl) charged
  · intro p; cases p <;> simp [setup,Merge.ready_eq,u,v,List.append_assoc,Link.get,Sweep.identity]
  · intro p; cases p <;> simp [setup,Merge.ready_eq,u,v,List.append_assoc,Link.get,Sweep.identity]
  · intro _ h; cases h

theorem noReply (fence : List Cell) :
    block.Exec (setup fence [] []) (setup fence [] []) 1 := by
  have idleRun : rule .start (peek (setup fence [] [])) = (.done,idle) := by
    cases h : (peek (setup fence [] []) .edges)
    · simp [rule,peek,setup,bank]
    · rename_i z
      cases z <;> simp [rule,peek,setup,bank]
  have done : Runs rule .start (setup fence [] []) .done (setup fence [] []) 1 :=
    Runs.one (congrArg Prod.fst idleRun) (fun i=>by rw [idleRun]; rfl)
  exact (Sweep.identity Stack).invoke (fun _=>rfl) done (fun _=>rfl) (fun _=>rfl) (by intro _ h; cases h)

end BulkMatchedFenceCm

#print axioms BulkMatchedFenceCm.compare
