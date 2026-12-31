/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ResidentRecipeLiteralQueueCm
public import PrivateRecipeQueueBootCm

public section

/-! Feed the descriptors emitted from the resident family directly into
the concrete signed recovery queue on their shared source register. -/
noncomputable section
namespace ResidentRecipeRecoveryMountCm

open BitTape BitXCode BitTape.Packing
open NativeMixedLedger (Family)
open PrivateRecipeResetPortsCm (Context)
open PostPeelSignedArchiveCm (SignedRow)
open PrivateMixedSignedHandoffCm (Loader)

set_option maxRecDepth 36000
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 100000

abbrev RecipePort := Walk.Port
abbrev Stage := PrivateMixedRecoveryQueueCm.Field
abbrev Port := RecipePort ⊕ Stage

@[expose] def bank (recipe : Store RecipePort Cell) (stage : Store Stage Cell) : Store Port Cell :=
  Sum.elim recipe stage

private def recipeLink : Link RecipePort Port where
  toSlot i:=some (.inl i)
  fromSlot | .inl i=>some i | _=>none
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro (_|_) _ h; cases h; rfl; cases h

private def queueLink : Link PrivateMixedRecoveryQueueCm.Tape Port where
  toSlot | .inl i=>some (.inr i) | .inr _=>some (.inl .src)
  fromSlot | .inr i=>some (.inl i) | .inl .src=>some (.inr ()) | _=>none
  forward := by rintro (_|u) _ h; cases h; rfl; cases u; cases h; rfl
  backward := by rintro (r|_) _ h; cases r <;> cases h; rfl; cases h; rfl

def fixedBlock :=
  (recipeLink.subcall ResidentRecipeLiteralQueueCm.block).seq
    (queueLink.subcall PrivateRecipeQueueBootCm.block)

set_option linter.unusedVariables false in
def block {N k : ℕ} {F : Family N k} {resident : T} (_pos : 1<N) := fixedBlock

@[expose] def ready {N k : ℕ} {F : Family N k} {resident : T}
    (rs : List (ResidentRecipeQueueCm.Source N k F resident)) : List (SelectedSignedFieldPacketCm.Recipe N) :=
  rs.map (fun r=>ResidentFieldRecipeCm.recipe F r.id)

theorem wired {N k : ℕ} {F : Family N k} {resident : T}
    (rs : List (ResidentRecipeQueueCm.Source N k F resident)) :
    rs.flatMap ResidentRecipeQueueCm.wire = ReachedPrivateRecoveryQueueCm.jobs (ready rs) := by
  simp only [ready,ReachedPrivateRecoveryQueueCm.jobs,List.flatMap_map]
  rfl

@[expose] def packetsAt : Port := .inr PrivateMixedSignedHandoffCm.packetPort
@[expose] def archiveAt : Port := .inr PrivateMixedSignedHandoffCm.archivePort

@[expose] def stage (c : Context) (localState : Store Loader Cell) :=
  PrivateMixedSignedHandoffCm.bank c.prod c.sparse localState

theorem reached {N k : ℕ} {F : Family N k} {resident : T}
    (pos : 1<N) (rs : List (ResidentRecipeQueueCm.Source N k F resident)) (M : ℕ)
    (numerical : ∀ s∈rs, ResidentRecipeQueueCm.weight s≤M)
    (fits : ∀ s∈rs, TreeIO.width (ResidentRecipeQueueCm.message s)≤M ∧ (ResidentRecipeQueueCm.wire s).length≤M)
    (ctx : TreeIO.width (ResidentRecipeQueueCm.context N resident)≤M)
    (c : Context) (rows : List SignedRow) (A w : ℕ) (reply : Pick.Answer) (tail : List Cell)
    (signed : c.prod PrivateMixedLedgersCm.signedPort=(PostPeelSignedArchiveCm.stream rows).reverse)
    (sealed : c.archive=(PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome]) :
    let context := ResidentRecipeQueueCm.context N resident
    let start := bank (Walk.place (batch ResidentRecipeQueueCm.message rs) context [])
      (stage c (PrivateRecipeQueueBootCm.blank tail))
    ∃ (done : Store Loader Cell) (paid : ℕ),
      (block (F:=F) (resident:=resident) pos).Exec start (bank (Walk.place [] context []) (stage c done)) paid ∧
      bank (Walk.place [] context []) (stage c done) packetsAt =
        MultiFieldFoldCm.stream (PrivateMixedRecoveryQueueCm.packets (ready rs) rows reply)++tail ∧
      bank (Walk.place [] context []) (stage c done) archiveAt =
        (PostPeelSignedArchiveCm.stream rows).reverse := by
  intro context start
  let jobs := ReachedPrivateRecoveryQueueCm.jobs (ready rs)
  let source := stage c (PrivateRecipeQueueBootCm.blank tail)
  have formatted := ResidentRecipeLiteralQueueCm.reached pos rs M numerical fits ctx
  rw [wired rs] at formatted
  have write := recipeLink.subrun formatted
    (m:=start) (s:=bank (Walk.place jobs context []) source)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  obtain ⟨done,paid,ran,packets,archive⟩ := PrivateRecipeQueueBootCm.reached c (ready rs) rows A w reply tail
    signed sealed answer status
  have read := queueLink.subrun ran
    (m:=bank (Walk.place jobs context []) source) (s:=bank (Walk.place [] context []) (stage c done))
    (by rintro (_|u); rfl; cases u; rfl)
    (by rintro (_|u); rfl; cases u; rfl)
    (by
      rintro (p|_) h
      · cases p <;> first | rfl | cases h
      · cases h)
  exact ⟨done,_,write.seq read,packets,archive⟩

end ResidentRecipeRecoveryMountCm

#print axioms ResidentRecipeRecoveryMountCm.reached
