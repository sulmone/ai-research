/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandLiveInputCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm

public section

/-! Send the combined numbered survey through the existing width and
demand emitters. Mount its exact stream on the live target ports. -/
noncomputable section
namespace HistoryDemandEmitCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open HistoryDemandLiveInputCm (Live Port bank)
open private widthPort demands from CorrectedRuntimeBandQueueCm

set_option maxRecDepth 29000
set_option maxHeartbeats 3400000

local instance : DecidableEq Live := Classical.decEq _
local instance : DecidableEq Port := Classical.decEq _

def widthWire : Live := .inl (.inr widthPort)
def demandWire : Live := .inl (.inr demands)
private def headerWire : Port := .inr (.inl (.inr .x))
private def streamWire : Port := .inr (.inl (.inr .out))

theorem distinct : widthWire ≠ demandWire := by nofun

def install (band : Store Live Cell) (size data : List Cell) : Store Live Cell :=
  fun p => if p=widthWire then size else if p=demandWire then data else band p

def surveyState (band : Store Live Cell) (header numbered : List Cell) :=
  bank band (HistoryDemandNumberedCm.bank (Once.bank [] []) (Once.bank header numbered)) []

private def headerLink : Link Once.Port Port where
  toSlot | .x => some headerWire | .out => some (.inl widthWire)
  fromSlot
    | .inl p => if p=widthWire then some .out else none
    | .inr (.inl (.inr .x)) => some .x
    | _ => none
  forward := by
    intro i j h
    cases i with
    | x => cases h; rfl
    | out => cases h; simp
  backward := by
    rintro (p|((_ | q)|u)) j h
    · simp only at h
      split at h
      · rename_i e
        subst p
        cases h
        rfl
      · cases h
    · cases h
    · cases q <;> cases h; rfl
    · cases h

private def emitLink : Link Once.Port Port where
  toSlot | .x => some (.inl widthWire) | .out => some streamWire
  fromSlot
    | .inl p => if p=widthWire then some .x else none
    | .inr (.inl (.inr .out)) => some .out
    | _ => none
  forward := by
    intro i j h
    cases i with
    | x => cases h; simp
    | out => cases h; rfl
  backward := by
    rintro (p|((_ | q)|u)) j h
    · simp only at h
      split at h
      · rename_i e
        subst p
        cases h
        rfl
      · cases h
    · cases h
    · cases q <;> cases h; rfl
    · cases h

private def header := headerLink.subcall (Survey.Before.block false)
private def emit := emitLink.subcall (Wire.walk Emit.fast.code)
private def transfer := Block.move streamWire (.inl demandWire) (by nofun)
private def clear := Block.clear headerWire

def block := ((header.seq emit).seq transfer).seq clear

@[expose] def fee (hdr : Survey.Before.Info) (rs : List (List ℕ)) :=
  ((Survey.Before.cost false hdr.size + 1 +
      Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap hdr.u)) rs.length) + 1 +
      (4*(Emit.stream hdr.u rs 0).length+7)) + 1 + ((tape hdr.h).length+2)

theorem emit_to_live (band : Store Live Cell) (hdr : Survey.Before.Info) (rs : List (List ℕ))
    (count : hdr.i = rs.length) (largest : hdr.d = Survey.largest rs)
    (emptyWidth : band widthWire = []) (emptyDemand : band demandWire = []) :
    block.Exec (surveyState band (tape hdr.h) (Survey.records rs 0))
      (surveyState (install band (tape (num hdr.u)) (Emit.stream hdr.u rs 0)) [] []) (fee hdr rs) := by
  let tagged := Survey.records rs 0
  let encoded := Emit.stream hdr.u rs 0
  let size := tape (num hdr.u)
  let stored := install band size []
  let complete := install band size encoded
  have sizeEq : hdr.u = Emit.space rs.length (Survey.largest rs) := by
    change Emit.space hdr.i hdr.d = Emit.space rs.length (Survey.largest rs)
    rw [count, largest]
  have sized : (Survey.Before.block false).Exec (Once.bank (tape hdr.h) [])
      (Once.bank (tape hdr.h) size) (Survey.Before.cost false hdr.size) := by
    exact Survey.Before.exec false hdr le_rfl
  have a := headerLink.subrun sized (m:=surveyState band (tape hdr.h) tagged)
    (s:=surveyState stored (tape hdr.h) tagged)
    (by intro i; cases i <;> first | rfl | exact emptyWidth.symm)
    (by intro i; cases i <;> simp [surveyState, bank, Link.get, headerLink, headerWire, HistoryDemandNumberedCm.bank, Once.bank, stored, install, size])
    (by
      rintro (p|((_ | q)|u)) h
      · have no : p ≠ widthWire := by intro hp; subst p; simp [headerLink] at h
        by_cases dep : p=demandWire
        · subst p
          simp [surveyState, bank, stored, install, distinct.symm, emptyDemand]
        · simp [surveyState, bank, stored, install, no, dep]
      · rfl
      · cases q <;> rfl
      · rfl)
  have encodedRecords : Walk.Rounds Emit.fast.code (Emit.fast.fee (Emit.cap hdr.u)) tagged
      (num hdr.u) encoded (num hdr.u) rs.length := by
    simpa only [tagged, encoded, sizeEq] using Emit.compiled rs
  have b := emitLink.subrun (Wire.walk_run encodedRecords)
    (m:=surveyState stored (tape hdr.h) tagged) (s:=surveyState stored (tape hdr.h) encoded)
    (by intro i; cases i <;> simp [surveyState, bank, Link.get, emitLink, streamWire, HistoryDemandNumberedCm.bank, Once.bank, stored, install, size])
    (by intro i; cases i <;> simp [surveyState, bank, Link.get, emitLink, streamWire, HistoryDemandNumberedCm.bank, Once.bank, stored, install, size])
    (by
      rintro (_|((_ | q)|_)) h
      · rfl
      · rfl
      · cases q <;> first | rfl | cases h
      · rfl)
  have e : stored demandWire = [] := by simp [stored, install, distinct.symm]
  have f : complete demandWire = encoded := by simp [complete, install, distinct.symm]
  have c := Block.move_exec streamWire (.inl demandWire : Port) (by nofun)
    (m:=surveyState stored (tape hdr.h) encoded) (s:=surveyState complete (tape hdr.h) [])
    (a:=encoded) rfl e rfl f (by
      rintro (p|((_ | q)|u)) ns nd
      · have ne : p ≠ demandWire := fun h => nd (congrArg Sum.inl h)
        simp [surveyState, bank, stored, complete, install, ne]
      · rfl
      · cases q <;> first | rfl | exact (ns rfl).elim
      · cases u
        rfl)
  have d := Block.clear_exec headerWire (m:=surveyState complete (tape hdr.h) [])
    (s:=surveyState complete [] []) (a:=tape hdr.h) rfl rfl (by
      rintro (_|((_ | q)|u)) h
      · rfl
      · rfl
      · cases q <;> first | rfl | exact (h rfl).elim
      · cases u
        rfl)
  exact (((a.seq b).seq c).seq d)

open BitYBackend (Cost Rate) in
theorem finite_scans_rate {X : ℕ → Type} {a : ℝ} {scan : Cost X}
    (each : Rate a scan) (stages : ℕ) :
    Rate a (fun N x => stages*scan N x + stages) :=
  ((Rate.c stages).left each).add ((Rate.c stages).widen each.sign)

end HistoryDemandEmitCm

#print axioms HistoryDemandEmitCm.emit_to_live
#print axioms HistoryDemandEmitCm.finite_scans_rate
