/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QualifiedRetainedMainCm
public import ExpandedPublicWalkCm

public section

/-! Produce the complete ordered expanded frame tape by walking the
actual retained Main frames, followed by the reached corrected public
history and frontier. The source tapes are read on copies. -/
noncomputable section
namespace FullExpandedFrameLedgerCm

open BitTape BitXCode BitTape.Packing
open BitTape.Packing.Queue (Reg place)
open ExpandedSignedLedgerAppendCm (stream)
open ExpandedLedgerSurveyCm (Record)
open CorrectedPrivateSurveyCm (Public)

set_option maxRecDepth 33000
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 100000

abbrev Port (Work : Type) := (QualifiedRetainedMainCm.Port ⊕ Once.Port) ⊕ (ExpandedFrameWalkCm.Port Work ⊕ Unit)

variable {Work : Type} [Fintype Work]

local instance : DecidableEq (Port Work) := Classical.decEq _

@[expose] def bank (privateRows : Store QualifiedRetainedMainCm.Port Cell) (publicRows : Store Once.Port Cell)
    (machine : Store (ExpandedFrameWalkCm.Port Work) Cell) (spare : List Cell) : Store (Port Work) Cell :=
  Sum.elim (Sum.elim privateRows publicRows) (Sum.elim machine fun _=>spare)

@[expose] def expandedPort : Port Work := .inr (.inl (.inl .rev))
private def retainedSource : Port Work := .inl (.inl QualifiedRetainedMainCm.outputPort)
private def publicPast : Port Work := .inl (.inr .x)
private def publicFront : Port Work := .inl (.inr .out)
private def sparePort : Port Work := .inr (.inr ())
private def sourcePort : Port Work := .inr (.inl (.inl .src))

private def prepLink : Link Bool (Port Work) where
  toSlot | false => some sparePort | true => some sourcePort
  fromSlot | .inr (.inr ()) => some false | .inr (.inl (.inl .src)) => some true | _ => none
  forward := by intro b p h; cases b <;> cases h <;> rfl
  backward := by
    rintro (_|((p|_)|u)) j h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases u; cases h; rfl

private def orient := (prepLink (Work:=Work)).subcall PrivateRowChronologyCm.flush

private def copy (p : Port Work) (ne : p ≠ sparePort) :=
  Block.copy p sparePort ne

private def mount (p : Port Work) (ne : p ≠ sparePort) := (copy p ne).seq orient

private def machineLink : Link (ExpandedFrameWalkCm.Port Work) (Port Work) where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def privateWalk (P : Block (Pair.Port ⊕ Work)) := machineLink.subcall (ExpandedFrameWalkCm.block P)
private def publicWalk := machineLink.subcall (ExpandedPublicWalkCm.block Work)

def block (P : Block (Pair.Port ⊕ Work)) :=
  ((((mount retainedSource (by nofun)).seq (privateWalk P)).seq
    (mount publicFront (by nofun))).seq (mount publicPast (by nofun))).seq publicWalk

@[expose] def mountFee (raw : List Cell) := 3*raw.length+4+1+(raw.length+1)

omit [Fintype Work] in
private theorem mounted (p : Port Work) (ne : p≠sparePort) (privateRows : Store QualifiedRetainedMainCm.Port Cell)
    (publicRows : Store Once.Port Cell) (ctx : T) (prior ledger raw : List Cell) (w : Store Work Cell)
    (source : bank privateRows publicRows (ExpandedFrameWalkCm.bank (place ctx prior ledger) w) [] p = raw.reverse) :
    (mount p ne).Exec
      (bank privateRows publicRows (ExpandedFrameWalkCm.bank (place ctx prior ledger) w) [])
      (bank privateRows publicRows (ExpandedFrameWalkCm.bank (place ctx (raw++prior) ledger) w) [])
      (mountFee raw) := by
  let state (src spare : List Cell) := bank privateRows publicRows (ExpandedFrameWalkCm.bank (place ctx src ledger) w) spare
  have a := Block.copy_exec p sparePort ne (m:=state prior []) (s:=state prior raw.reverse)
    (a:=raw.reverse) source rfl rfl (by
      rintro (_|(_|u)) h
      · rfl
      · rfl
      · cases u
        exact (h rfl).elim)
  have b := prepLink.subrun (PrivateRowChronologyCm.flush_exec raw prior)
    (m:=state prior raw.reverse) (s:=state (raw++prior) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_|((p|_)|u)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · rfl
      · cases u
        cases h)
  simpa only [mount, copy, orient, mountFee, List.length_reverse] using a.seq b

theorem reached (P : Block (Pair.Port ⊕ Work)) (privateRows : Store QualifiedRetainedMainCm.Port Cell)
    (publicRows : Store Once.Port Cell) (ctx : T) (w : Store Work Cell)
    (selected : List T) (privateOut : List Record) (past front : List ExpandedPublicWalkCm.Row)
    (sourcePrivate : privateRows QualifiedRetainedMainCm.outputPort = (batch id selected).reverse)
    (sourcePast : publicRows .x = (batch ExpandedPublicFrameCm.raw (past.map ExpandedPublicWalkCm.Row.raw)).reverse)
    (sourceFront : publicRows .out = (batch ExpandedPublicFrameCm.raw (front.map ExpandedPublicWalkCm.Row.raw)).reverse)
    {paid : ℕ} (trace : ExpandedFrameWalkCm.Trace P ctx selected privateOut w w paid) :
    let output := privateOut++(past++front).map ExpandedPublicWalkCm.Row.expanded
    (block P).Exec (bank privateRows publicRows (ExpandedFrameWalkCm.bank (place ctx [] []) w) [])
      (bank privateRows publicRows (ExpandedFrameWalkCm.bank (place ctx [] (stream output).reverse) w) [])
      (mountFee (batch id selected)+1+(paid+1)+1+
        mountFee (batch ExpandedPublicFrameCm.raw (front.map ExpandedPublicWalkCm.Row.raw))+1+
        mountFee (batch ExpandedPublicFrameCm.raw (past.map ExpandedPublicWalkCm.Row.raw))+1+
        (ExpandedPublicWalkCm.fee ctx (past++front)+1)) := by
  intro output
  let selectedTape := batch id selected
  let pf := batch ExpandedPublicFrameCm.raw (front.map ExpandedPublicWalkCm.Row.raw)
  let pp := batch ExpandedPublicFrameCm.raw (past.map ExpandedPublicWalkCm.Row.raw)
  let stored := (stream privateOut).reverse
  let stage (src ledger : List Cell) :=
    bank privateRows publicRows (ExpandedFrameWalkCm.bank (place ctx src ledger) w) []
  have a := mounted retainedSource (by nofun) privateRows publicRows ctx [] [] selectedTape w sourcePrivate
  rw [List.append_nil] at a
  have walked := ExpandedFrameWalkCm.reached trace []
  simp only [List.append_nil] at walked
  have b := machineLink.subrun walked
    (m:=stage selectedTape []) (s:=stage [] stored) (fun _=>rfl) (fun _=>rfl)
    (by rintro (_|(_|u)) h; rfl; cases h; cases u; rfl)
  have c := mounted publicFront (by nofun) privateRows publicRows ctx [] stored pf w sourceFront
  have d := mounted publicPast (by nofun) privateRows publicRows ctx (pf++[]) stored pp w sourcePast
  have publicInput : pp++(pf++[]) = batch ExpandedPublicFrameCm.raw ((past++front).map ExpandedPublicWalkCm.Row.raw) := by
    simp [pp,pf,batch,List.flatMap_append]
  have publicOutput :
      (stream ((past++front).map ExpandedPublicWalkCm.Row.expanded)).reverse++stored = (stream output).reverse := by
    simp [output, stored, stream, batch, List.flatMap_append]
  have pubWalk := ExpandedPublicWalkCm.reached ctx (past++front) w stored
  rw [← publicInput, publicOutput] at pubWalk
  have e := machineLink.subrun pubWalk (m:=stage (pp++(pf++[])) stored)
    (s:=stage [] (stream output).reverse) (fun _=>rfl) (fun _=>rfl)
    (by rintro (_|(_|u)) h; rfl; cases h; cases u; rfl)
  exact (((a.seq b).seq c).seq d).seq e

end FullExpandedFrameLedgerCm

#print axioms FullExpandedFrameLedgerCm.reached
