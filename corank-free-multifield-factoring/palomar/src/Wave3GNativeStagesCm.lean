/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BatchStageTraceCm
public import CompactCheckedEpilogueCm
public import TaggedBoundedPhaseCm
import all BatchStageTraceCm
import all CompactCheckedEpilogueCm

public section

/-! Sequence the reached native stages and retain their physical phase tags. -/
noncomputable section
namespace Wave3GNativeStagesCm

open BitTape
open BatchStageTraceCm (Phase Stage)

set_option maxRecDepth 39000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 165000

abbrev Work (A : Type) := Compact.Stack ⊕ A

structure Native (A : Type) where
  phase : Phase
  block : Draw.Block (Work A)
  active : block.PC → Phase
  ready : View (Work A) Cell → Bool

@[expose] def Native.stage {A : Type} (n : Native A) : Stage (Work A) :=
  ⟨n.phase,n.block,fun v=>(v (.inl .flag)).isNone && n.ready v⟩

@[expose] def listed {A : Type} (n : List (Native A)) : List (Stage (Work A)) := n.map Native.stage

def active {A : Type} [Fintype A] [DecidableEq A] : (ss : List (Native A)) →
    (BatchStageTraceCm.run (listed ss)).PC → Phase
  | [],_=>.reconstruction
  | n::_,.inl q=>n.active q
  | _n::next,.inr (some (some (.inl q)))=>active next q
  | n::_,.inr _=>n.phase

abbrev Inside (A Scratch : Type) := (Phase ⊕ Work A) ⊕ Scratch
abbrev Outside (A Scratch : Type) := Compact.Stack ⊕ ((Phase ⊕ A) ⊕ Scratch)

@[expose] def reshape {A Scratch : Type} : Ports (Inside A Scratch) (Outside A Scratch) where
  slot
    | .inl (.inl p)=>.inr (.inl (.inl p))
    | .inl (.inr (.inl p))=>.inl p
    | .inl (.inr (.inr p))=>.inr (.inl (.inr p))
    | .inr p=>.inr (.inr p)
  owner
    | .inl p=>some (.inl (.inr (.inl p)))
    | .inr (.inl (.inl p))=>some (.inl (.inl p))
    | .inr (.inl (.inr p))=>some (.inl (.inr (.inr p)))
    | .inr (.inr p)=>some (.inr p)
  own := by rintro ((_|(_|_))|_) <;> rfl
  unique := by rintro (_|((_ | _)|_)) i h <;> cases h <;> rfl

@[expose] def beforeCheck {A : Type} [Fintype A] [DecidableEq A] (ss : List (Native A)) : Draw.Block Compact.Stack :=
  let p := BatchStageTraceCm.run (listed ss)
  { Aux := (Phase ⊕ A) ⊕ p.Aux
    PC := p.PC
    rule := Draw.wire reshape p.rule
    start := p.start
    done := p.done
    stopped := Draw.wire_stopped reshape p.stopped }

@[expose] def body {A : Type} [Fintype A] [DecidableEq A] (ss : List (Native A)) : Draw.Block Compact.Stack :=
  (beforeCheck ss).seq CompactFinalCheckCm.block.draw

@[expose] def activeBody {A : Type} [Fintype A] [DecidableEq A] (ss : List (Native A)) : (body ss).PC → Phase
  | .inl p=>active ss p
  | .inr _=>.reconstruction

@[expose] def phaseAt {A : Type} [Fintype A] [DecidableEq A] (ss : List (Native A)) (p : Phase) :
    BoundedBatchCm.Internal (body ss) := .inr (.inl (.inl (.inl p)))

@[expose] def reject {A : Type} [Fintype A] [DecidableEq A] (ss : List (Native A))
    (last : View (BoundedBatchCm.Internal (body ss)) Cell → Option Phase)
    (v : View (BoundedBatchCm.Internal (body ss)) Cell) : Phase :=
  match last v with
  | some phase=>phase
  | none=>
    if (v (phaseAt ss .setup)).isSome then .setup
    else if (v (phaseAt ss .cascade)).isSome then .cascade
    else if (v (phaseAt ss .auxiliary)).isSome then .auxiliary
    else if (v (phaseAt ss .sparse)).isSome then .sparse
    else .reconstruction

@[expose] def candidate {A : Type} [Fintype A] [DecidableEq A] (ss : List (Native A))
    (written : ∀ N k,0<N → ∀ s coins work,
      Draw.Runs (beforeCheck ss).rule (beforeCheck ss).start
        (Block.fill (beforeCheck ss).Aux (BoundedBatchCm.input N k)) (beforeCheck ss).done s coins work →
      ∃ j f clock stamp digits,∀ i,
        s (.inl i)=Compact.setup (Compact.bin N) j f clock (bits digits) stamp i) :
    CompactCheckedEpilogueCm.Candidate := ⟨beforeCheck ss,written⟩

def tags {A : Type} [Fintype A] [DecidableEq A] (ss : List (Native A))
    (c : CompactCheckedEpilogueCm.Candidate) (shape : c.raw=beforeCheck ss)
    (last : View (BoundedBatchCm.Internal (body ss)) Cell → Option Phase) :
    BoundedPhaseLawCm.Tags (CompactCheckedEpilogueCm.checked c) := by
  cases c with
  | mk raw wrote =>
    dsimp only at shape
    subst raw
    exact ⟨activeBody ss,fun m=>reject ss last (peek m)⟩

theorem tag_read {A : Type} [Fintype A] [DecidableEq A] (ss : List (Native A))
    (c : CompactCheckedEpilogueCm.Candidate) (shape : c.raw=beforeCheck ss)
    (last : View (BoundedBatchCm.Internal (body ss)) Cell → Option Phase) :
    let C := CompactCheckedEpilogueCm.checked c
    let marks := tags ss c shape last
    ∃ read,TaggedBoundedPhaseCm.agreesAtDone C marks read := by
  cases c with
  | mk raw wrote =>
    dsimp only at shape
    subst raw
    intro C marks
    exact ⟨TaggedBoundedPhaseCm.completedReader C (reject ss last),
      TaggedBoundedPhaseCm.completed_agrees C marks _ (fun _ _ _ _ _=>rfl)⟩

end Wave3GNativeStagesCm

#print axioms Wave3GNativeStagesCm.tag_read
