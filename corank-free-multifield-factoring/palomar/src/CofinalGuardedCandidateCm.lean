/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactCandidateGuardCm
public import CompactCheckedEpilogueCm
import all CompactCandidateGuardCm
import all CompactCheckedEpilogueCm

@[expose] public section

/-! Every completed candidate keeps the original modulus and presents
a binary candidate to the proper-divisor verifier. -/
noncomputable section
namespace CofinalGuardedCandidateCm

open BitTape
open CompactCandidateGuardCm (bank core restore restored sanitized)
open private main remember from CompactCandidateGuardCm
open private no_coins same_finish from CompactCheckedEpilogueCm
open DrawChainCutCm (read completed projected untouched)

set_option maxRecDepth 39000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 155000

private abbrev publicStore {I A : Type} (m : Store (I ⊕ A) Cell) : Store I Cell :=
  fun i=>m (.inl i)

private theorem cut {I : Type} (P D : Draw.Block I) {m : Store I Cell}
    {out : Store (I ⊕ (P.Aux ⊕ D.Aux)) Cell} {coins : List Bool} {n : ℕ}
    (ran : Draw.Runs (P.seq D).rule (P.seq D).start (Block.fill (P.Aux ⊕ D.Aux) m)
      (P.seq D).done out coins n) :
    ∃ (middle : Store (I ⊕ (P.Aux ⊕ D.Aux)) Cell) (front back : List Bool) (a b : ℕ),
      Draw.Runs P.rule P.start (Block.fill P.Aux m) P.done (read Block.left middle) front a ∧
      Draw.Runs D.rule D.start (Block.fill D.Aux (publicStore middle)) D.done
        (read Block.right out) back b ∧ coins=front++back ∧ a+1+b≤n := by
  let l : Ports (I ⊕ P.Aux) (I ⊕ (P.Aux ⊕ D.Aux)) := Block.left
  let r : Ports (I ⊕ D.Aux) (I ⊕ (P.Aux ⊕ D.Aux)) := Block.right
  have all : Draw.Runs (Draw.chain (Draw.wire l P.rule) P.done (Draw.wire r D.rule) D.start)
      (.inl P.start) (Block.fill (P.Aux ⊕ D.Aux) m) (.inr D.done) out coins n := ran
  obtain ⟨middle,front,back,a,b,left,right,coinsEq,work⟩ := completed all
  have first : read l (Block.fill (P.Aux ⊕ D.Aux) m)=Block.fill P.Aux m := by
    funext i
    cases i <;> rfl
  have next : read r middle=Block.fill D.Aux (publicStore middle) := by
    funext i
    rcases i with i|i
    · rfl
    · exact untouched l left (.inr (.inr i)) rfl
  have began := projected l left
  have ended := projected r right
  rw [first] at began
  rw [next] at ended
  exact ⟨middle,front,back,a,b,began,ended,coinsEq,work⟩

private theorem deterministic {I : Type} {D : Block I} {m s : Store I Cell} {cost n : ℕ}
    {out : Store (I ⊕ D.Aux) Cell} {coins : List Bool} (expected : D.Exec m s cost)
    (ran : Draw.Runs D.draw.rule D.draw.start (Block.fill D.Aux m) D.draw.done out coins n) :
    out=Block.fill D.Aux s := by
  have empty := no_coins ran
  rw [empty] at ran
  exact same_finish D.draw.rule D.draw.done D.draw.stopped ran expected.draw

local instance : DecidableEq CompactCandidateGuardCm.Tape := Classical.decEq _

private theorem remembered (m : Store Compact.Stack Cell) :
    remember.Exec (bank m []) (bank m (m .x)) (3*(m .x).length+4) := by
  have copy : (Block.copy (.inl .x : CompactCandidateGuardCm.Tape) (.inr ()) (by nofun)).Exec
      (bank m []) (bank m (m .x)) (3 * (m .x).length + 4) :=
    Block.copy_exec (m := bank m []) (s := bank m (m .x)) (a := m .x)
      (.inl .x) (.inr ()) (by nofun) rfl rfl rfl (by
        rintro (_|p) off
        · rfl
        · cases p
          exact (off rfl).elim)
  exact copy

private theorem main_keeps (P : Draw.Block Compact.Stack)
    {m : Store CompactCandidateGuardCm.Tape Cell}
    {out : Store (CompactCandidateGuardCm.Tape ⊕ (main.drawSub P).Aux) Cell}
    {coins : List Bool} {n : ℕ}
    (ran : Draw.Runs (main.drawSub P).rule (main.drawSub P).start
      (Block.fill (main.drawSub P).Aux m) (main.drawSub P).done out coins n) :
    out (.inl (.inr ()))=m (.inr ()) := by
  have off : main.fromSlot (.inr ())=none := by
    cases found : main.fromSlot (.inr ()) with
    | none => rfl
    | some i =>
      have impossible : some (.inl i : CompactCandidateGuardCm.Tape)=some (.inr ()) :=
        main.backward _ _ found
      cases Option.some.inj impossible
  exact untouched (main.extend P.Aux).ports ran (.inl (.inr ())) (by simp [Link.ports,Link.extend,off])

theorem original (P : Draw.Block Compact.Stack) (m : Store Compact.Stack Cell)
    {out : Store (Compact.Stack ⊕ (sanitized P).Aux) Cell} {coins : List Bool} {n : ℕ}
    (ran : Draw.Runs (sanitized P).rule (sanitized P).start (Block.fill (sanitized P).Aux m)
      (sanitized P).done out coins n) :
    out (.inl .x)=m .x := by
  have wired : Draw.Runs (Draw.wire BitTape.Private.hidePorts (core P).rule)
      (core P).start (Block.fill (sanitized P).Aux m) (core P).done out coins n := ran
  have bare := projected BitTape.Private.hidePorts wired
  have initial : read BitTape.Private.hidePorts (Block.fill (sanitized P).Aux m)=
      Block.fill (core P).Aux (bank m []) := by
    funext i
    rcases i with (p|u)|a <;> rfl
  rw [initial] at bare
  obtain ⟨mid,_,_,_,_,first,last,_,_⟩ := cut (remember.draw.seq (main.drawSub P)) restore.draw bare
  obtain ⟨afterSave,_,_,_,_,save,body,_,_⟩ := cut remember.draw (main.drawSub P) first
  have saved := deterministic (remembered m) save
  have kept : publicStore mid (.inr ())=m .x := by
    have same := main_keeps P body
    change publicStore mid (.inr ())=afterSave (.inl (.inr ())) at same
    rw [same]
    exact congrArg (fun s=>s (.inl (.inr ()))) saved
  have entry : publicStore mid=bank (fun i=>publicStore mid (.inl i)) (m .x) := by
    funext i
    rcases i with i|⟨⟩
    · rfl
    · exact kept
  rw [entry] at last
  have ended := deterministic (restored (fun i=>publicStore mid (.inl i)) (m .x)) last
  exact congrArg (fun s=>s (.inl (.inl .x))) ended

def beforeCheck (P : Draw.Block Compact.Stack) := (sanitized P).seq CompactCandidateBitsCm.block.draw

theorem input_format (P : Draw.Block Compact.Stack) (m : Store Compact.Stack Cell)
    {out : Store (Compact.Stack ⊕ (beforeCheck P).Aux) Cell} {coins : List Bool} {n : ℕ}
    (ran : Draw.Runs (beforeCheck P).rule (beforeCheck P).start (Block.fill (beforeCheck P).Aux m)
      (beforeCheck P).done out coins n) :
    out (.inl .x)=m .x ∧ ∀ c∈out (.inl .d),∃ b,c=Cell.bit b := by
  obtain ⟨mid,_,_,_,_,first,last,_,_⟩ := cut (sanitized P) CompactCandidateBitsCm.block.draw ran
  have begun := original P m first
  have p := deterministic (CompactCandidateBitsCm.reached (publicStore mid)) last
  have mod := congrArg (fun s=>s (.inl .x)) p
  have digits := congrArg (fun s=>s (.inl .d)) p
  refine ⟨mod.trans begun,fun c hc=>?_⟩
  change out (.inl .d)=bits ((publicStore mid .d).map CompactCandidateBitsCm.digit) at digits
  rw [digits] at hc
  change c∈((publicStore mid .d).map CompactCandidateBitsCm.digit).map Cell.bit at hc
  obtain ⟨b,_,eq⟩ := List.mem_map.mp hc
  exact ⟨b,eq.symm⟩

end CofinalGuardedCandidateCm

#print axioms CofinalGuardedCandidateCm.original
#print axioms CofinalGuardedCandidateCm.input_format
