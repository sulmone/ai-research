/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryDensePortsCm

public section

/-! Clear stale window frames and the per-target live marker, then
empty the added work tapes before returning to the history scheduler. -/
noncomputable section
namespace NarrowHistoryDenseCleanCm

open BitTape NarrowHistoryDensePortsCm
open scoped BigOperators Classical

set_option maxRecDepth 37500
set_option maxHeartbeats 5800000
set_option synthInstance.maxSize 120000

local instance : DecidableEq Tape := Classical.decEq _

private def erase (v : View Tape Cell) : Prop := ∃ i : Scratch, (v (.inr i)).isSome

private def cleanRule : Rule Tape Cell Bool
  | false,v =>
    if erase v then (false,fun p=>match p with | .inl _=>.stay | .inr _=>.pop)
    else (true,fun _=>.stay)
  | true,_ => (true,fun _=>.stay)

private theorem stopped : Stopped cleanRule true := fun _=>rfl
private def scrape := (Sweep.identity Tape).call cleanRule false true stopped

@[expose] def result (s : Store Tape Cell) : Store History Cell :=
  fun p=>if p=historyWindows ∨ p=historyLive then [] else s (.inl p)

private def withoutWindows (s : Store Tape Cell) : Store Tape Cell :=
  fun p=>if p=(.inl historyWindows : Tape) then [] else s p

def cleared (s : Store Tape Cell) : Store Tape Cell :=
  fun p=>if p=(.inl historyLive : Tape) then [] else withoutWindows s p

private def dropped (s : Store Tape Cell) : Store Tape Cell
  | .inl i=>s (.inl i)
  | .inr i=>(s (.inr i)).drop 1

@[expose] def scratchWidth (s : Store Tape Cell) := ∑ i : Scratch,(s (.inr i)).length

private theorem scraped (m : Store Tape Cell) (n : ℕ) (cap : ∀ i : Scratch,(m (.inr i)).length≤n) :
    Runs cleanRule false m true (Block.fill Scratch (fun p=>m (.inl p))) (n+1) := by
  induction n generalizing m with
  | zero =>
    have empty (i : Scratch) : m (.inr i)=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (cap i))
    have off : ¬erase (peek m) := by
      rintro ⟨i,h⟩
      change ((m (.inr i)).head?).isSome=true at h
      rw [empty] at h
      cases h
    have tick : Runs cleanRule false m true m 1 := by
      apply Runs.one
      · simp [cleanRule,off]
      · intro i; simp [cleanRule,off,Cmd.act]
    have same : m=Block.fill Scratch (fun p=>m (.inl p)) := by
      funext i; rcases i with p|p; rfl; exact empty _
    rw [←same]
    exact tick
  | succ n ih =>
    by_cases on : erase (peek m)
    · have step : Runs cleanRule false m false (dropped m) 1 := by
        apply Runs.one
        · simp [cleanRule,on]
        · rintro (_|_) <;> simp [cleanRule,on,Cmd.act,dropped,List.drop_one]
      have next (i : Scratch) : ((dropped m) (.inr i)).length≤n := by
        change ((m (.inr i)).drop 1).length≤n
        rw [List.length_drop]
        exact Nat.sub_le_of_le_add (cap _)
      have rest := ih (dropped m) next
      simpa only [dropped,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using step.trans rest
    · have empty (i : Scratch) : m (.inr i)=[] := by
        cases h : m (.inr i) with
        | nil => rfl
        | cons a as =>
          exact (on ⟨i,by change ((m (.inr i)).head?).isSome=true; rw [h]; rfl⟩).elim
      have tick : Runs cleanRule false m true m 1 := by
        apply Runs.one
        · simp [cleanRule,on]
        · intro i; simp [cleanRule,on,Cmd.act]
      have same : m=Block.fill Scratch (fun p=>m (.inl p)) := by
        funext i; rcases i with p|p; rfl; exact empty _
      rw [←same]
      exact tick.mono (by omega)

def block := ((Block.clear (.inl historyWindows : Tape)).seq (Block.clear (.inl historyLive : Tape))).seq scrape

@[expose] def price (s : Store Tape Cell) :=
  (s (.inl historyWindows)).length+2+1+(s (.inl historyLive)).length+2+1+scratchWidth s+1

theorem reached (m : Store Tape Cell) : block.Exec m (Block.fill Scratch (result m)) (price m) := by
  have different : (.inl historyWindows : Tape)≠.inl historyLive := by nofun
  have a : (Block.clear (.inl historyWindows : Tape)).Exec m (withoutWindows m)
      ((m (.inl historyWindows)).length+2) :=
    Block.clear_exec _ rfl (by simp [withoutWindows]) (by intro i h; simp [withoutWindows,h])
  have b : (Block.clear (.inl historyLive : Tape)).Exec (withoutWindows m) (cleared m)
      ((m (.inl historyLive)).length+2) :=
    Block.clear_exec _ (by simp [withoutWindows,different.symm]) (by simp [cleared]) (by
      intro i h; simp [cleared,h])
  have cap (i : Scratch) : ((cleared m) (.inr i)).length ≤ scratchWidth m := by
    simp only [cleared,withoutWindows,Sum.inr_ne_inl,ite_false]
    exact Finset.single_le_sum (f:=fun i : Scratch=>(m (.inr i)).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have exactly (p : History) : cleared m (.inl p)=result m p := by
    by_cases h : p=historyWindows <;> by_cases k : p=historyLive <;>
      simp [cleared,withoutWindows,result,h,k]
  have q : scrape.Exec (cleared m) (Block.fill Scratch (result m)) (scratchWidth m+1) := by
    apply (Sweep.identity Tape).invoke stopped (scraped (cleared m) (scratchWidth m) cap)
    · intro i; rfl
    · rintro (p|p)
      · exact exactly p
      · rfl
    · intro i h
      cases h
  simpa only [block,price,Nat.add_assoc] using (a.seq b).seq q

end NarrowHistoryDenseCleanCm

#print axioms NarrowHistoryDenseCleanCm.reached
