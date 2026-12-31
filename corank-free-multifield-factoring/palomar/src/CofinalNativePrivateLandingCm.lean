/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeCoreCm
public import CofinalPublicWinningTailCm
public import Batteries.Tactic.OpenPrivate
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
import all CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
import all CofinalMainSignedSchedulerCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm

public section

/-! Cut the literal checked driver immediately after its private entry.
Keep the Main prelude, the continuation scopes and the original-modulus
wrapper on their native program counters and internal tapes. -/
noncomputable section
namespace CofinalNativePrivateLandingCm

open BitTape BitXCode
open CofinalWinningDriverCm (Aux Tape mainCompact mainPort inputPort)
open CofinalPublicWinningTailCm (left_landing subcall_landing)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (aux)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (wide)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open private publicOrPrivate from CofinalWinningDriverCm

set_option maxRecDepth 40000
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 170000

private abbrev setup := RetimedMainPlannedSetupCm.block
private abbrev resident := CofinalMainResidentFeedCm.block

/-- A typed point of a draw block with all tapes retained. -/
structure Cut {I : Type} (P : Draw.Block I) where
  pc : P.PC
  store : Store (I⊕P.Aux) Cell

@[expose] def Cut.reached {I : Type} {P : Draw.Block I} (c : Cut P)
    (start : Store I Cell) (coins : List Bool) (work : ℕ) : Prop :=
  Draw.Runs P.rule P.start (Block.fill P.Aux start) c.pc c.store coins work

@[expose] def Cut.final {I : Type} (P : Draw.Block I) (out : Store I Cell) : Cut P :=
  ⟨P.done,Block.fill P.Aux out⟩

@[expose] def Cut.left {I : Type} {P : Draw.Block I} (c : Cut P) (D : Draw.Block I) : Cut (P.seq D) :=
  ⟨.inl c.pc,(Block.left (B:=D.Aux)).put (fun _=>[]) c.store⟩

@[expose] def Cut.right {I : Type} {D : Draw.Block I} (c : Cut D) (P : Draw.Block I) : Cut (P.seq D) :=
  ⟨.inr c.pc,(Block.right (A:=P.Aux)).put (fun _=>[]) c.store⟩

@[expose] def Cut.sub {I J : Type} [Fintype I] {P : Draw.Block I} (c : Cut P) (wire : Link I J)
    (start : Store J Cell) : Cut (wire.drawSub P) :=
  ⟨c.pc,(wire.extend P.Aux).ports.put (Block.fill (wire.drawSub P).Aux start) c.store⟩

@[expose] def Cut.hide {I A : Type} [Fintype A] {P : Draw.Block (I⊕A)} (c : Cut P) : Cut (BitTape.Private.hide P) :=
  ⟨c.pc,BitTape.Private.hidePorts.put (fun _=>[]) c.store⟩

theorem Cut.reached_left {I : Type} {P D : Draw.Block I} {c : Cut P}
    {start : Store I Cell} {used : List Bool} {work : ℕ} (ran : c.reached start used work) :
    (c.left D).reached start used work := left_landing P D ran

theorem Cut.reached_sub {I J : Type} [Fintype I] {P : Draw.Block I} {c : Cut P}
    (wire : Link I J) (start : Store J Cell) {used : List Bool} {work : ℕ}
    (ran : c.reached (wire.get start) used work) : (c.sub wire start).reached start used work :=
  subcall_landing wire P (wire.get start) start (fun _=>rfl) ran

theorem Cut.reached_hide {I A : Type} [Fintype A] {P : Draw.Block (I⊕A)} {c : Cut P}
    {start : Store I Cell} {used : List Bool} {work : ℕ} (ran : c.reached (Block.fill A start) used work) :
    c.hide.reached start used work := by
  have loaded : BitTape.Private.hidePorts.put (fun _=>[]) (Block.fill P.Aux (Block.fill A start))=
      Block.fill (A⊕P.Aux) start := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  have full : Draw.Runs P.rule P.start (Block.fill P.Aux (Block.fill A start)) c.pc c.store used work := ran
  have wired := Draw.Runs.wire full BitTape.Private.hidePorts (fun _=>[])
  rw [loaded] at wired
  exact wired

theorem Cut.reached_right {I : Type} {P D : Draw.Block I} {c : Cut D}
    {start middle : Store I Cell} {firstCoins suffix : List Bool} {workPrefix workSuffix : ℕ}
    (first : P.Exec start middle firstCoins workPrefix) (later : c.reached middle suffix workSuffix) :
    (c.right P).reached start (firstCoins++suffix) (workPrefix+1+workSuffix) := by
  let l : Ports (I⊕P.Aux) (I⊕(P.Aux⊕D.Aux)) := Block.left
  let r : Ports (I⊕D.Aux) (I⊕(P.Aux⊕D.Aux)) := Block.right
  have leftInput (m : Store I Cell) : l.put (fun _=>[]) (Block.fill P.Aux m)=Block.fill (P.Aux⊕D.Aux) m := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  have rightInput : r.put (fun _=>[]) (Block.fill D.Aux middle)=Block.fill (P.Aux⊕D.Aux) middle := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  have front := Draw.Runs.wire first l (fun _=>[])
  have raw : Draw.Runs D.rule D.start (Block.fill D.Aux middle) c.pc c.store suffix workSuffix := later
  have back := Draw.Runs.wire raw r (fun _=>[])
  rw [leftInput,leftInput] at front
  rw [rightInput] at back
  exact front.follow (Draw.wire_stopped l P.stopped) back

@[expose] def searchStart (start : Store Compact.Stack Cell) : Store Tape Cell := Block.fill Aux start
@[expose] def mainStart (start : Store Compact.Stack Cell) := CofinalWinningDriverCm.main.get (searchStart start)
@[expose] def preludeStart (start : Store Compact.Stack Cell) := link.get (mainStart start)
@[expose] def groupedStart (start : Store Compact.Stack Cell) := oldLink.get (preludeStart start)
@[expose] def firstStart (start : Store Compact.Stack Cell) := front.get (groupedStart start)
@[expose] def privateStart (start : Store Compact.Stack Cell) := privateLink.get (firstStart start)

private def privateAtMain (p : PlannedPrivateEntryCm.Tape) : CofinalWinningDriverCm.Main :=
  .inl (.inl (.inl (.inl (.inl (.inl p)))))

/-- The nested input contains exactly the original Compact slots and
blank private registers before the selected plan has been decoded. -/
theorem private_start (start : Store Compact.Stack Cell) :
    privateStart start=OriginalScheduledPrivateCm.blank start := by
  funext i
  change searchStart start (mainPort (privateAtMain i))=OriginalScheduledPrivateCm.blank start i
  rcases i with ((a|p)|b)
  · have off : ¬∃ p,mainCompact p=privateAtMain (.inl (.inl a)) := by
      rintro ⟨p,eq⟩
      cases eq
    unfold mainPort publicOrPrivate
    rw [dite_eq_right off]
    rfl
  · change searchStart start (mainPort (mainCompact p))=start p
    rw [inputPort]
    rfl
  · have off : ¬∃ p,mainCompact p=privateAtMain (.inr b) := by
      rintro ⟨p,eq⟩
      cases eq
    unfold mainPort publicOrPrivate
    rw [dite_eq_right off]
    rfl

def firstRest := Draw.Block.choose PrivateThenSetupCm.ready (PrivateThenSetupCm.opening setup)
  PrivateThenSetupCm.failed

open GroupedAuxAfterMainCm (aux) in
open private stopped from GroupedAuxAfterMainCm in
def groupedRest := Draw.Block.choose GroupedAuxAfterMainCm.admitted
  (aux.drawSub CofinalGroupedAuxCm.block) stopped

open CofinalGroupedAndWideCm (wide) in
open private stopped from CofinalGroupedAndWideCm in
def preludeRest := Draw.Block.choose CofinalGroupedAndWideCm.admitted
  (wide.drawSub CofinalWideSetupCm.block) stopped

open private idle from CofinalMainSignedSchedulerCm in
def mainRest := Draw.Block.choose CofinalMainSignedSchedulerCm.admitted
  (resident.draw.seq CofinalMainSignedContextCm.block) idle

def openingCut (start : Store Compact.Stack Cell) (out : Store PlannedPrivateEntryCm.Tape Cell) :
    Cut CofinalNativeCoreCm.opening :=
  let collected := Cut.final PlannedPrivateEntryCm.block out
  let first := (collected.sub privateLink (firstStart start)).left firstRest
  let grouped := (first.sub front (groupedStart start)).left groupedRest
  let prelude := (grouped.sub oldLink (preludeStart start)).left preludeRest
  let mainCut := (prelude.sub link (mainStart start)).left mainRest
  mainCut.sub CofinalWinningDriverCm.main (searchStart start)

theorem opening_reached {start : Store Compact.Stack Cell} {out : Store PlannedPrivateEntryCm.Tape Cell}
    {coins : List Bool} {work : ℕ}
    (ran : PlannedPrivateEntryCm.block.Exec (OriginalScheduledPrivateCm.blank start) out coins work) :
    (openingCut start out).reached (searchStart start) coins work := by
  have selected : (Cut.final PlannedPrivateEntryCm.block out).reached (privateStart start) coins work := by
    rw [private_start]
    exact ran
  have first := Cut.reached_left (D:=firstRest) (Cut.reached_sub privateLink (firstStart start) selected)
  have grouped := Cut.reached_left (D:=groupedRest) (Cut.reached_sub front (groupedStart start) first)
  have prelude := Cut.reached_left (D:=preludeRest) (Cut.reached_sub oldLink (preludeStart start) grouped)
  have mainCut := Cut.reached_left (D:=mainRest) (Cut.reached_sub link (mainStart start) prelude)
  exact Cut.reached_sub CofinalWinningDriverCm.main (searchStart start) mainCut

@[expose] def prefixFee (start : Store Compact.Stack Cell) (work : ℕ) := (3*(start .x).length+4)+1+work

end CofinalNativePrivateLandingCm

#print axioms CofinalNativePrivateLandingCm.private_start
#print axioms CofinalNativePrivateLandingCm.opening_reached
