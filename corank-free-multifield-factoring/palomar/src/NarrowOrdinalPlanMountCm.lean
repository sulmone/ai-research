/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowAcceptedOrdinalCm
public import NarrowFieldPlanWalkCm
import all CompactIndexedSourceScanCm
import all NarrowAcceptedOrdinalCm

public section

/-! Use the reached archive to generate the actual field planner queue. -/
noncomputable section
namespace NarrowOrdinalPlanMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open CompactSourceTemplateCm (Window)
open BitTape.Order
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)

set_option maxRecDepth 36000
set_option maxHeartbeats 6300000
set_option synthInstance.maxSize 150000

abbrev Plan := NarrowFieldPlanWalkCm.Tape
abbrev Frame := FieldArchiveDecodeCm.Tape
abbrev Tape := Plan ⊕ (Frame ⊕ Walk.Port)
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (p : Store Plan Cell) (f : Store Frame Cell) (w : Store Walk.Port Cell) : Store Tape Cell :=
  Sum.elim p (Sum.elim f w)

@[expose] def archiveAt : Tape := .inl (.inl (.inl (.inl CompactSourcePlanCm.archivePort)))
@[expose] def pendingAt : Tape := .inl NarrowFieldPlanWalkCm.pendingAt
@[expose] def resultAt : Tape := .inl NarrowFieldPlanWalkCm.resultAt
private def frameInput : Tape := .inr (.inl .source)
private def numberInput : Tape := .inr (.inr .src)
private def counterAt : Tape := .inr (.inr .ctx)

private def framePort : Frame → Tape
  | .output=>numberInput
  | p=>.inr (.inl p)

private def frame := injection framePort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
private def number := injection (fun i : Walk.Port=>(.inr (.inr i) : Tape))
  (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))
private def plan := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

private def copy := Block.copy archiveAt frameInput (by nofun)
private def zero := Order.Control.one (fun (_ : View Tape Cell) i=>match i with
  | .inr (.inr .ctx)=>.push (.bit true)
  | _=>.stay)
private def move := Block.move numberInput pendingAt (by nofun)
private def activate := Order.Control.one (fun (v : View Tape Cell) i=>match i with
  | .inl (.inl (.inr .more))=>if (v pendingAt).isSome then .push .mark else .stay
  | _=>.stay)
private def clear := Block.clear counterAt

def prepare := ((((copy.seq zero).seq (frame.subcall NarrowCarrierArchiveFramesCm.block)).seq
  (number.subcall NarrowAcceptedOrdinalCm.block)).seq move).seq activate

def block := (prepare.seq (plan.subcall NarrowFieldPlanWalkCm.block)).seq clear

@[expose] def start (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) :=
  bank (NarrowFieldPlanWalkCm.start s w []) (fun _=>[]) (fun _=>[])

@[expose] def done (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (rs : List NarrowFieldPlanWalkCm.Outcome) :=
  bank (NarrowFieldPlanWalkCm.done s w rs) (fun _=>[]) (fun _=>[])

@[expose] def fits (M count : ℕ) (rows : List T) :=
  (∀ r∈rows,TreeIO.width (NarrowAcceptedOrdinalCm.raw r)≤M) ∧
  ∀ j≤count,NarrowAcceptedOrdinalCm.numeric M j

private def queued (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (l : List Cell) : Store Plan Cell :=
  NarrowFieldPlanWalkCm.bank (CompactIndexedSourceScanCm.store (CompactSourcePlanCm.bank s [] [] [] [])
    l (TreeIO.tape w.tree) []) [] []

private theorem active (n : ℕ) :
    (if (CompactIndexedSourceScanCm.records (List.range n)).head?.isSome then Cmd.push Cell.mark
      else Cmd.stay).act ([] : List Cell)=(if (List.range n).isEmpty then [] else [Cell.mark]) := by
  cases n with
  | zero => rfl
  | succ n => rw [List.range_eq_range',List.range'_succ]; rfl

theorem prepared {N n : ℕ} {outs : List (Outcome N (Accepted n))} {rows : List T}
    (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (M : ℕ)
    (related : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (actual : s CompactSourcePlanCm.archivePort=FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (fit : fits M (AcceptedFieldArchiveCm.accepted outs).length rows) :
    let count := (AcceptedFieldArchiveCm.accepted outs).length
    let is := List.range count
    ∃ paid, prepare.Exec (start s w)
      (bank (NarrowFieldPlanWalkCm.start s w is) (fun _=>[]) (Walk.place [] (num count) [])) paid := by
  intro count is
  let old := NarrowFieldPlanWalkCm.start s w []
  let tagged := rows.map NarrowAcceptedOrdinalCm.raw
  let raw := FieldArchiveDecodeCm.archive tagged
  let data := CompactIndexedSourceScanCm.records is
  let copied := bank old (FieldArchiveDecodeCm.bank raw [] [] []) (fun _=>[])
  let initialized := bank old (FieldArchiveDecodeCm.bank raw [] [] []) (Walk.place [] (num 0) [])
  let framed := bank old (fun _=>[]) (Walk.place (batch id tagged) (num 0) [])
  let listed := bank old (fun _=>[]) (Walk.place data (num count) [])
  let loaded := bank (queued s w data) (fun _=>[]) (Walk.place [] (num count) [])
  let ready := bank (NarrowFieldPlanWalkCm.start s w is) (fun _=>[]) (Walk.place [] (num count) [])
  have a : copy.Exec (start s w) copied (3*raw.length+4) :=
    Block.copy_exec (m:=start s w) (s:=copied) (a:=raw) archiveAt frameInput (by nofun) actual rfl rfl (by
      rintro (_|(p|_)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have b : zero.Exec copied initialized 1 := by
    apply Order.Control.exec
    rintro (_|(_|p))
    · rfl
    · rfl
    · cases p <;> rfl
  have c := frame.subrun (NarrowCarrierArchiveFramesCm.reached tagged) (m:=initialized) (s:=framed)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (_|(i|p)) no
      · rfl
      · cases i <;> first | rfl | cases (no.symm.trans (frame.forward .source frameInput rfl))
      · cases p <;> first | rfl | cases (no.symm.trans (frame.forward .output numberInput rfl)))
  have numeric : ∀ j : ℕ, 0≤j → j≤0+count → NarrowAcceptedOrdinalCm.numeric M j := by
    intro j _ h
    exact fit.2 j (by simpa only [Nat.zero_add,count] using h)
  have listedRun := NarrowAcceptedOrdinalCm.numbered related 0 M fit.1 numeric
  dsimp only at listedRun
  rw [←List.range_eq_range', Nat.zero_add] at listedRun
  rw [show batch NarrowAcceptedOrdinalCm.raw rows=batch id tagged by simp only [tagged,batch,List.flatMap_map,id_eq]] at listedRun
  have d := number.subrun listedRun (m:=framed) (s:=listed) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|(_|i)) off
    · rfl
    · rfl
    · cases (off.symm.trans (number.forward i (.inr (.inr i)) rfl)))
  have e : move.Exec listed loaded (4*data.length+7) :=
    Block.move_exec (m:=listed) (s:=loaded) (a:=data) numberInput pendingAt (by nofun) rfl rfl rfl rfl (by
      rintro (((i|i)|b)|(_|p)) off target
      · rfl
      · cases i <;> first | rfl | exact (target rfl).elim
      · cases b <;> rfl
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  have f : activate.Exec loaded ready 1 := by
    apply Order.Control.exec
    rintro (((i|i)|b)|(_|_))
    · rfl
    · cases i <;> try rfl
      change (if data.head?.isSome then Cmd.push Cell.mark else Cmd.stay).act ([] : List Cell)=
        (if is.isEmpty then [] else [Cell.mark])
      exact active count
    · cases b <;> rfl
    · rfl
    · rfl
  exact ⟨_,(((((a.seq b).seq c).seq d).seq e).seq f)⟩

theorem reached {N n : ℕ} {outs : List (Outcome N (Accepted n))} {rows : List T}
    (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (M : ℕ)
    (related : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (actual : s CompactSourcePlanCm.archivePort=FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (fit : fits M (AcceptedFieldArchiveCm.accepted outs).length rows) (rs : List NarrowFieldPlanWalkCm.Outcome)
    (ran : (NarrowFieldPlanWalkCm.block).Exec
      (NarrowFieldPlanWalkCm.start s w (List.range (AcceptedFieldArchiveCm.accepted outs).length))
      (NarrowFieldPlanWalkCm.done s w rs) (NarrowFieldPlanWalkCm.price w rs)) :
    ∃ paid, block.Exec (start s w) (done s w rs) paid := by
  let count := (AcceptedFieldArchiveCm.accepted outs).length
  let clock := Walk.place [] (num count) []
  let planned := bank (NarrowFieldPlanWalkCm.done s w rs) (fun _=>[]) clock
  obtain ⟨_,loading⟩ := prepared s w M related actual fit
  have run := plan.subrun ran
    (m:=bank (NarrowFieldPlanWalkCm.start s w (List.range count)) (fun _=>[]) clock) (s:=planned)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · cases (off.symm.trans (plan.forward i (.inl i) rfl))
      · rfl)
  have rest : clear.Exec planned (done s w rs) ((TreeIO.tape (num count)).length+2) :=
    Block.clear_exec (m:=planned) (s:=done s w rs) (a:=TreeIO.tape (num count)) counterAt rfl rfl (by
      rintro (_|(_|p)) off
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  exact ⟨_,(loading.seq run).seq rest⟩

end NarrowOrdinalPlanMountCm

#print axioms NarrowOrdinalPlanMountCm.prepared
#print axioms NarrowOrdinalPlanMountCm.reached
