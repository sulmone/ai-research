/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryRollCm

public section

/-! Preserve the first narrow band's result separately before
reusing the active certificate and failure tapes on later bands. -/
noncomputable section
namespace NarrowFirstResultHandoffCm

open BitTape
open HistoryDemandLiveInputCm (Port)
open LaterBandTargetLatchCm (latch)

set_option maxRecDepth 31000
set_option maxHeartbeats 4800000

abbrev Tape := Port ⊕ Unit
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (m : Store Port Cell) (firstMiss : List Cell) : Store Tape Cell :=
  Sum.elim m (fun _=>firstMiss)

@[expose] def firstAt : Tape := .inl (.inl PrivateSeededPairedBandsCm.firstKeyPort)
@[expose] def activeKeys : Tape := .inl (.inl PrivateSeededPairedBandsCm.laterKeyPort)
@[expose] def activeMiss : Tape := .inl (.inl PrivateSeededPairedBandsCm.failurePort)
@[expose] def firstMiss : Tape := .inr ()

private def saveKeys := Block.move activeKeys firstAt (by nofun)
private def saveMiss := Block.move activeMiss firstMiss (by nofun)

def block := saveKeys.seq saveMiss

@[expose] def keys (m : Store Port Cell) : Store Port Cell
  | .inl (.inr .firstKeys)=>m (.inl PrivateSeededPairedBandsCm.laterKeyPort)
  | .inl (.inr .laterKeys)=>[]
  | i=>m i

@[expose] def ready (m : Store Port Cell) : Store Port Cell
  | .inl (.inr .failure)=>[]
  | i=>keys m i

theorem reached (m : Store Port Cell) (firstBlank : m (.inl PrivateSeededPairedBandsCm.firstKeyPort)=[]) :
    block.Exec (bank m []) (bank (ready m) (m (.inl PrivateSeededPairedBandsCm.failurePort)))
      (4*(m (.inl PrivateSeededPairedBandsCm.laterKeyPort)).length+7+1+
        (4*(m (.inl PrivateSeededPairedBandsCm.failurePort)).length+7)) := by
  let b := bank (keys m) []
  have a := Block.move_exec activeKeys firstAt (by nofun) (m:=bank m []) (s:=b)
    (a:=m (.inl PrivateSeededPairedBandsCm.laterKeyPort)) rfl firstBlank rfl rfl (by
      rintro (((_|i)|_)|_) off notAt
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim | exact (notAt rfl).elim
      · rfl
      · rfl)
  have c := Block.move_exec activeMiss firstMiss (by nofun) (m:=b)
    (s:=bank (ready m) (m (.inl PrivateSeededPairedBandsCm.failurePort)))
    (a:=m (.inl PrivateSeededPairedBandsCm.failurePort)) rfl rfl rfl rfl (by
      rintro (((_|i)|_)|_) off notAt
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl
      · exact (notAt rfl).elim)
  exact a.seq c

theorem actual (m : Store Port Cell) (saved : List Cell) (bad : Bool)
    (log : m (.inl PrivateSeededPairedBandsCm.laterKeyPort)=saved)
    (miss : m (.inl PrivateSeededPairedBandsCm.failurePort)=latch bad) :
    let completed := bank (ready m) (m (.inl PrivateSeededPairedBandsCm.failurePort))
    completed firstAt=saved ∧ completed activeKeys=[] ∧ completed activeMiss=[] ∧
      completed firstMiss=latch bad := by
  exact ⟨log,rfl,rfl,miss⟩

end NarrowFirstResultHandoffCm

#print axioms NarrowFirstResultHandoffCm.reached
