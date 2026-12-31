/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstFailurePhasesCm
public import DrawChainCutCm
public import Batteries.Tactic.OpenPrivate
import all CompactCandidateGuardCm
import all CofinalClockedGuardCm
import all CompactCandidateBitsCm
import all CompactFinalCheckCm
import all CofinalWideFirstCoreCm
import all CompactCheckedEpilogueCm

@[expose] public section

/-! Recover the actual opening and pre-sweep states from the completed
production suffix. The physical phase latches are read before cleanup. -/
noncomputable section
namespace CofinalWideFirstCompletionCutCm

open BitTape
open DrawChainCutCm (read completed projected separated)
open CofinalNativePrivateLandingCm (Cut openingCut)
open CofinalWinningDriverCm (Tape keepPublic)
open CofinalWideFirstFailurePhasesCm (terminalPhase)
open private main remember from CompactCandidateGuardCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8900000
set_option synthInstance.maxSize 175000

def Continued {I : Type} {P : Draw.Block I} (cut : Cut P) (out : Store (I⊕P.Aux) Cell)
    (bits : List Bool) (work : ℕ) : Prop :=
  Draw.Runs P.rule cut.pc cut.store P.done out bits work

private theorem read_place {I J : Type} (p : Ports I J) (base : Store J Cell) (localData : Store I Cell) :
    read p (p.put base localData) = localData :=
  funext (p.read base localData)

theorem left_split {I : Type} {P : Draw.Block I} (cut : Cut P) (D : Draw.Block I)
    {out : Store (I⊕(P.seq D).Aux) Cell} {bits : List Bool} {work : ℕ}
    (ran : Continued (cut.left D) out bits work) :
    ∃ mid used left cost tailCost,
      Continued cut (read (Block.left (B:=D.Aux)) mid) used cost ∧
      Draw.Runs D.rule D.start (read (Block.right (A:=P.Aux)) mid)
        D.done (read (Block.right (A:=P.Aux)) out) left tailCost ∧
      bits=used++left ∧ cost+1+tailCost ≤ work := by
  let l : Ports (I⊕P.Aux) (I⊕(P.Aux⊕D.Aux)) := Block.left
  let r : Ports (I⊕D.Aux) (I⊕(P.Aux⊕D.Aux)) := Block.right
  have joined : Draw.Runs (Draw.chain (Draw.wire l P.rule) P.done (Draw.wire r D.rule) D.start)
      (.inl cut.pc) (l.put (fun _=>[]) cut.store) (.inr D.done) out bits work := ran
  obtain ⟨mid, used, left, a, b, first, last, coins, workLeft⟩ := completed joined
  have body := projected l first
  rw [read_place l] at body
  exact ⟨mid,used,left,a,b,body,projected r last,coins,workLeft⟩

theorem left_part {I : Type} {P : Draw.Block I} (cut : Cut P) (D : Draw.Block I)
    {out : Store (I⊕(P.seq D).Aux) Cell} {bits : List Bool} {work : ℕ}
    (ran : Continued (cut.left D) out bits work) :
    ∃ mid used left cost, Continued cut mid used cost ∧ bits=used++left ∧ cost ≤ work := by
  obtain ⟨mid,used,left,a,b,head,_,coins,paid⟩ := left_split cut D ran
  exact ⟨_,used,left,a,head,coins,by omega⟩

theorem right_part {I : Type} {D : Draw.Block I} (cut : Cut D) (P : Draw.Block I)
    {out : Store (I⊕(P.seq D).Aux) Cell} {bits : List Bool} {work : ℕ}
    (ran : Continued (cut.right P) out bits work) :
    Continued cut (read (Block.right (A:=P.Aux)) out) bits work := by
  let l : Ports (I⊕P.Aux) (I⊕(P.Aux⊕D.Aux)) := Block.left
  let r : Ports (I⊕D.Aux) (I⊕(P.Aux⊕D.Aux)) := Block.right
  have joined : Draw.Runs (Draw.chain (Draw.wire l P.rule) P.done (Draw.wire r D.rule) D.start)
      (.inr cut.pc) (r.put (fun _=>[]) cut.store) (.inr D.done) out bits work := ran
  cases separated joined with
  | back steps =>
    have body := projected r steps
    rw [read_place r] at body
    exact body

theorem hide_part {I A : Type} [Fintype A] {P : Draw.Block (I⊕A)} (cut : Cut P)
    {out : Store (I⊕(BitTape.Private.hide P).Aux) Cell} {bits : List Bool} {work : ℕ}
    (ran : Continued cut.hide out bits work) :
    Continued cut (read BitTape.Private.hidePorts out) bits work := by
  have bare := projected BitTape.Private.hidePorts ran
  dsimp only [Cut.hide] at bare
  rw [read_place] at bare
  exact bare

theorem sub_part {I J : Type} [Fintype I] {P : Draw.Block I} (cut : Cut P)
    (wire : Link I J) (start : Store J Cell)
    {out : Store (J⊕(wire.drawSub P).Aux) Cell} {bits : List Bool} {work : ℕ}
    (ran : Continued (cut.sub wire start) out bits work) :
    Continued cut (read (wire.extend P.Aux).ports out) bits work := by
  have bare : Draw.Runs P.rule cut.pc
      (read (wire.extend P.Aux).ports ((wire.extend P.Aux).ports.put (Block.fill (wire.drawSub P).Aux start) cut.store))
      P.done (read (wire.extend P.Aux).ports out) bits work :=
    projected (wire.extend P.Aux).ports ran
  have h := read_place (wire.extend P.Aux).ports (Block.fill (wire.drawSub P).Aux start) cut.store
  rw [h] at bare
  exact bare

theorem completed_stores (narrow : Draw.Block Tape) (start : Store Compact.Stack Cell)
    (privateOut : Store PlannedPrivateEntryCm.Tape Cell)
    {out : Store (CofinalPublicWinningTailCm.Full (CofinalWideFirstCoreCm.checked narrow)) Cell}
    {bits : List Bool} {work : ℕ}
    (ran : Continued (CofinalWideFirstCoreCm.rawCut narrow start privateOut) out bits work) :
    ∃ (opened final : Store (Tape⊕(CofinalWideFirstCoreCm.beforeSweep narrow).Aux) Cell)
      (openBits middleBits afterBits : List Bool) (a b c : ℕ),
      Continued (openingCut start privateOut) (read (Block.left (B:=(CofinalWideFirstCoreCm.rest narrow).Aux)) opened)
        openBits a ∧
      Draw.Runs (CofinalWideFirstCoreCm.rest narrow).rule (CofinalWideFirstCoreCm.rest narrow).start
        (read (Block.right (A:=CofinalNativeCoreCm.opening.Aux)) opened)
        (CofinalWideFirstCoreCm.rest narrow).done
        (read (Block.right (A:=CofinalNativeCoreCm.opening.Aux)) final) middleBits c ∧
      Continued ((openingCut start privateOut).left (CofinalWideFirstCoreCm.rest narrow))
        final (openBits++middleBits) b ∧
      bits=openBits++middleBits++afterBits ∧ a+1+c ≤ b ∧ b ≤ work := by
  let c0 := openingCut start privateOut
  let c1 := c0.left (CofinalWideFirstCoreCm.rest narrow)
  let c2 := c1.left (Sweep.program keepPublic).draw
  let c3 := c2.hide
  let base := CompactCandidateGuardCm.bank start (start .x)
  let c4 := c3.sub main base
  let c5 := c4.right remember.draw
  let c6 := c5.left CompactCandidateGuardCm.restore.draw
  let c7 := c6.hide
  let c8 := c7.left CompactCandidateBitsCm.block.draw
  have r9 : Continued (c8.left CompactFinalCheckCm.block.draw) out bits work := ran
  obtain ⟨m8,u8,t9,w8,r8,d9,p8⟩ := left_part c8 CompactFinalCheckCm.block.draw r9
  obtain ⟨m7,u7,t8,w7,r7,d8,p7⟩ := left_part c7 CompactCandidateBitsCm.block.draw r8
  have r6 := hide_part c6 r7
  obtain ⟨m5,u5,t6,w5,r5,d6,p5⟩ := left_part c5 CompactCandidateGuardCm.restore.draw r6
  have r4 := right_part c4 remember.draw r5
  have r3 := sub_part c3 main base r4
  have r2 := hide_part c2 r3
  obtain ⟨final,u1,t2,w1,r1,d2,p1⟩ := left_part c1 (Sweep.program keepPublic).draw r2
  obtain ⟨mid,openBits,middleBits,a,c,opened,resumed,d1,due⟩ := left_split c0 (CofinalWideFirstCoreCm.rest narrow) r1
  refine ⟨mid,final,openBits,middleBits,t2++t6++t8++t9,a,w1,c,opened,resumed,
    ?_, ?_, due, p1.trans (p5.trans (p7.trans p8))⟩
  · rw [←d1]
    exact r1
  · rw [d9,d8,d6,d2,d1]
    simp only [List.append_assoc]

end CofinalWideFirstCompletionCutCm

#print axioms CofinalWideFirstCompletionCutCm.completed_stores
