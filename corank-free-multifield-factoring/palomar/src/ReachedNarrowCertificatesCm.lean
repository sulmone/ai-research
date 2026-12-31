/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedBandPrivateDriverCm
public import BitTapePackWire
import all BitTapePackWire

public section

/-! Read both actual narrow certificate stacks from the retained band
receipt. Install the combined reverse log in the erasure gate. -/
noncomputable section
namespace ReachedNarrowCertificatesCm

open BitTape BitTape.Packing
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (frames)
open ReachedBandPrivateDriverCm (Tape Bands Driver bank)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 36000
set_option maxHeartbeats 4900000
set_option synthInstance.maxSize 100000

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def firstAt : Tape := .inl (.inl PrivateSeededPairedBandsCm.firstKeyPort)
@[expose] def laterAt : Tape := .inl (.inl PrivateSeededPairedBandsCm.laterKeyPort)

@[expose] def gateAt (i : WideCompletionGateCm.Port) : Tape := .inr (.inl (.inr (.inr (.inl i))))

private def catPort : Once.Port→Tape
  | .x=>gateAt .buffer
  | .out=>gateAt .narrow

private def catLink := injection catPort (by rintro (_|_) (_|_) h <;> cases h <;> rfl)

private def keepFirst := Block.copy firstAt (gateAt .narrow) (by nofun)
private def keepLater := Block.copy laterAt (gateAt .buffer) (by nofun)

def block := (keepFirst.seq keepLater).seq (catLink.subcall Wire.Cat.block)

@[expose] def place (band : Store Bands Cell) (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell) (wide firstMiss narrow temp : List Cell)
    (driver : Store Driver Cell) : Store Tape Cell :=
  bank band (PrivateMixedErasureDriverCm.bank
    (WideQualifiedMaskCm.bank mask requests (WideCompletionGateCm.bank wide narrow firstMiss temp []) []) driver)

@[expose] def price (first later : List Cell) := 3*first.length+4+1+(3*later.length+4)+1+(2*later.length+2)

theorem mounted (band : Store Bands Cell) (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell) (wide firstMiss : List Cell)
    (first later : List Certificate) (driver : Store Driver Cell)
    (readFirst : band (.inl PrivateSeededPairedBandsCm.firstKeyPort)=(frames first).reverse)
    (readLater : band (.inl PrivateSeededPairedBandsCm.laterKeyPort)=(frames later).reverse) :
    block.Exec (place band mask requests wide firstMiss [] [] driver)
      (place band mask requests wide firstMiss (frames (first++later)).reverse [] driver)
      (price (frames first).reverse (frames later).reverse) := by
  let a := (frames first).reverse
  let b := (frames later).reverse
  let s (n t : List Cell) := place band mask requests wide firstMiss n t driver
  have copiedA := Block.copy_exec firstAt (gateAt .narrow) (by nofun)
    (m:=s [] []) (s:=s a []) readFirst rfl rfl (by
      rintro (_|((m|(q|(g|u)))|_)) h
      · rfl
      · rcases m with (i|j)|p <;> rfl
      · rfl
      · cases g <;> first | rfl | exact (h rfl).elim
      · cases u; rfl
      · rfl)
  have copiedB := Block.copy_exec laterAt (gateAt .buffer) (by nofun)
    (m:=s a []) (s:=s a b) readLater rfl rfl (by
      rintro (_|((m|(q|(g|u)))|_)) h
      · rfl
      · rcases m with (i|j)|p <;> rfl
      · rfl
      · cases g <;> first | rfl | exact (h rfl).elim
      · cases u; rfl
      · rfl)
  have joined := catLink.subrun (Wire.Cat.exec b a) (m:=s a b) (s:=s (b++a) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_|((m|(q|(g|u)))|_)) h
      · rfl
      · rcases m with (i|j)|p <;> rfl
      · rfl
      · cases g
        · rfl
        · have used := catLink.forward .out (gateAt .narrow) rfl
          change catLink.fromSlot (gateAt .narrow)=none at h
          rw [used] at h
          cases h
        · rfl
        · have used := catLink.forward .x (gateAt .buffer) rfl
          change catLink.fromSlot (gateAt .buffer)=none at h
          rw [used] at h
          cases h
        · rfl
      · cases u; rfl
      · rfl)
  have same : (frames (first++later)).reverse=b++a := by simp [frames, batch, List.flatMap_append,a,b]
  rw [same]
  exact (copiedA.seq copiedB).seq joined

end ReachedNarrowCertificatesCm

#print axioms ReachedNarrowCertificatesCm.mounted
