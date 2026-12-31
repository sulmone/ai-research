/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandPairSupplyReadyCm
public import NarrowBandCommitQueueCm

public section

/-! After one physical join for the band, copy its dense target
reply tape to the ordered commit queue. Preserve the reached reply log. -/
noncomputable section
namespace NarrowBandDenseCommitCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowSourceRepliesCm (Item)

set_option maxRecDepth 33800
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 120000

abbrev Dense := NarrowBandPairSupplyReadyCm.Tape
abbrev Queue := NarrowBandCommitQueueCm.Tape
abbrev Tape := Dense ⊕ Queue

@[expose] def bank (d : Store Dense Cell) (q : Store Queue Cell) : Store Tape Cell := Sum.elim d q

private def dense := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def queue := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)
private def joinedAt : Tape := .inl NarrowBandPairSupplyReadyCm.resultAt
private def targetAt : Tape := .inr NarrowBandCommitQueueCm.inputPort

private def copy := Block.copy joinedAt targetAt (by nofun)

def block (trackMiss : Bool) :=
  ((dense.subcall NarrowBandPairSupplyReadyCm.block).seq copy).seq
    (queue.subcall (NarrowBandCommitQueueCm.block trackMiss))

theorem reached {s : Store FreshSetupEntryCm.Tape Cell}
    (before after : Store Dense Cell) (actual : List T) {bulkWork work : ℕ}
    (joint : NarrowBandPairSupplyReadyCm.block.Exec before after bulkWork)
    (saved : after NarrowBandPairSupplyReadyCm.resultAt=batch id actual)
    {old new keys nextKeys : List Cell} {report : List Bool}
    (trace : NarrowBandCommitQueueCm.Trace s actual old new keys nextKeys report work)
    (trackMiss failed : Bool) :
    (block trackMiss).Exec
      (bank before (NarrowBandCommitQueueCm.state s [] [] keys old failed))
      (bank after (NarrowBandCommitQueueCm.state s [] [] nextKeys new
        (failed || (trackMiss && NarrowBandCommitQueueCm.missed report))))
      (bulkWork+1+(3*(batch id actual).length+4)+1+(work+1)) := by
  let empty := NarrowBandCommitQueueCm.state s [] [] keys old failed
  let loaded := NarrowBandCommitQueueCm.state s (batch id actual) [] keys old failed
  let finished := NarrowBandCommitQueueCm.state s [] [] nextKeys new
    (failed || (trackMiss && NarrowBandCommitQueueCm.missed report))
  have joinRun := dense.subrun joint (m:=bank before empty) (s:=bank after empty)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · have bad := off.symm.trans (dense.forward i (.inl i) rfl)
        cases bad
      · rfl)
  have copied : copy.Exec (bank after empty) (bank after loaded) (3*(batch id actual).length+4) :=
    Block.copy_exec _ _ _ saved rfl rfl (by
      rintro (i|(_|(p|_))) off
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have committed := queue.subrun (NarrowBandCommitQueueCm.reached trace trackMiss failed)
    (m:=bank after loaded) (s:=bank after finished) (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|i) off
      · rfl
      · have bad := off.symm.trans (queue.forward i (.inr i) rfl)
        cases bad)
  exact (joinRun.seq copied).seq committed

end NarrowBandDenseCommitCm

#print axioms NarrowBandDenseCommitCm.reached
