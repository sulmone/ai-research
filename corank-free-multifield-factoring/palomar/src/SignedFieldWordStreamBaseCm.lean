/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedAtomWordPairCm
public import FieldConfigReplayCm
public import BitTapeSweep
import all BitTapeSweep
import all FieldConfigReplayCm
import all SignedAtomWordPairCm
import all SignedAtomFieldInputCm
import all SignedWordPairRepeatCm
import all SignedOccurrenceFieldMountCm

public section

/-! Traverse the selected signed atom stream. Each reached atom
contributes both word groups with its exact unsigned multiplicity. -/
noncomputable section
namespace SignedFieldWordStreamCm

open BitTape BitTape.Packing BitTape.Order BitTape.Order.Stream BitTape.Order.Lift
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open ExpandedSignedFieldPacketCm (numerator denominatorWords)
open ExpandedRadixRecoveryCm (injection injection_off)
open LiteralPublicOrder (Word)
open scoped Classical

set_option maxHeartbeats 2300000
set_option maxRecDepth 32000

abbrev Work := SignedAtomWordPairCm.Tape
abbrev Tape := Work ⊕ (Slot ⊕ Unit)

@[expose] def bank (w : Store Work Cell) (cfg : Mem) (frames : List Cell) : Store Tape Cell
  | .inl i => w i
  | .inr (.inl i) => cfg i
  | .inr (.inr _) => frames

@[expose] def framesAt : Tape := .inr (.inr ())
@[expose] def numeratorOut : Tape := .inl SignedAtomWordPairCm.numeratorOut
@[expose] def denominatorOut : Tape := .inl SignedAtomWordPairCm.denominatorOut

private def liveTree : Tape := .inl (.inl (.inl .x))
private def treeFlag : Tape := .inl (.inl (.inl .second))
private def localField (i : Slot) : Tape := .inl (.inr (.inl (.inr (.inl i))))

private def loadLink : Link Add.Port Tape where
  toSlot
    | .x => some framesAt
    | .y => some liveTree
    | .out => none
  fromSlot
    | .inr (.inr ()) => some .x
    | .inl (.inl (.inl .x)) => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((p|u)|w)|(cfg|raw)) j h
    · cases p <;> cases h
      rfl
    · cases u
      cases h
    · cases h
    · cases h
    · cases raw
      cases h
      rfl

private def replayPort : FieldConfigReplayCm.Tape Slot → Tape
  | .inl i => .inr (.inl i)
  | .inr i => localField i

private def replayLink := injection replayPort (by
  rintro (i|i) (j|j) h <;> cases h <;> rfl)

@[expose] def atomLink := injection (J := Tape) Sum.inl (fun _ _ => Sum.inl.inj)
@[expose] def flag := Order.Control.one (fun (_ : View Tape Cell) i =>
  match i with | .inl (.inl (.inl .second)) => .push (.bit true) | _ => .stay)

def load := loadLink.subcall (Stream.Shift.action (.read false))
def replay := replayLink.subcall (FieldConfigReplayCm.block (List.finRange 32))
private def produce := atomLink.subcall SignedAtomWordPairCm.block

@[expose] def keepCell : Tape → Bool
  | .inl (.inr (.inr .numeratorOut)) => true
  | .inl (.inr (.inr .denominatorOut)) => true
  | .inl _ => false
  | .inr _ => true

def atomCore := ((load.seq flag).seq replay).seq produce
def atomLap := atomCore.seq (Sweep.program keepCell)
def block := atomLap.loop framesAt

@[expose] def frame (e : SignedAtom) := Packing.segment (signedAtomTree e)
@[expose] def input (es : List SignedAtom) := Packing.batch signedAtomTree es

@[expose] def blankWork (outNum outDen : List Cell) :=
  SignedAtomWordPairCm.bank (fun _ => []) (fun _ => [])
    (SignedWordPairRepeatCm.bank [] [] outNum outDen 0)

@[expose] def start (cfg : Mem) (frames outNum outDen : List Cell) := bank (blankWork outNum outDen) cfg frames

private def treeWork (treeTape status : List Cell) :=
  SignedAtomFieldInputCm.bank (Pair.setup treeTape [] [] status) []

def placed (treeTape status : List Cell) (outNum outDen : List Cell) : Store Work Cell :=
  SignedAtomWordPairCm.bank (treeWork treeTape status)
    (fun _ => [])
    (SignedWordPairRepeatCm.bank [] [] outNum outDen 0)

@[expose] def frameFee (e : SignedAtom) := 2*(TreeIO.width (signedAtomTree e))+2

@[expose] def coreFee (A : ℕ) (cfg : Mem) (low : Word) (a : ℤ) (e : SignedAtom) :=
  frameFee e + 1 + 1 + 1 +
    FieldConfigReplayCm.price cfg (List.finRange 32) + 1 + SignedAtomWordPairCm.price A e low a

@[expose] def lapFee (A : ℕ) (cfg : Mem) (low : Word) (a : ℤ) (e : SignedAtom) :=
  2*coreFee A cfg low a e+2

theorem frame_exec (e : SignedAtom) (cfg : Mem) (rest outNum outDen : List Cell) :
    load.Exec (start cfg (frame e ++ rest) outNum outDen)
      (bank (placed (TreeIO.tape (signedAtomTree e)) [] outNum outDen) cfg rest) (frameFee e) := by
  let bs := TreeIO.word (signedAtomTree e)
  have down := Stream.Shift.read false bs rest [] []
  simp only [Stream.Shift.saving, Bool.false_eq_true, ite_false, List.append_nil] at down
  have up := Stream.Shift.back rest [] [] ((bits bs).reverse)
  have both := down.trans up
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, List.length_map, bits] at both
  have size : bs.length = TreeIO.width (signedAtomTree e) := by
    simpa only [TreeIO.tape, bits, List.length_map, bs] using TreeIO.tape_len (signedAtomTree e)
  have shape : frame e ++ rest = bits bs ++ .last :: rest := by
    simp only [frame, Packing.segment, TreeIO.tape, bs, List.append_assoc, List.singleton_append]
  have act : (Stream.Shift.action (.read false)).Exec (Add.bank (frame e++rest) [] [])
      (Add.bank rest (TreeIO.tape (signedAtomTree e)) []) (frameFee e) := by
    rw [shape, frameFee, ← size]
    exact (Stream.Shift.act both).mono (by omega)
  exact loadLink.subrun act (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((i|u)|f)|(j|r)) h
      · cases i <;> first | rfl | cases h
      · rfl
      · cases f <;> rfl
      · rfl
      · cases r
        cases h)

theorem arm (x : List Cell) (cfg : Mem) (rest outNum outDen : List Cell) :
    flag.Exec (bank (placed x [] outNum outDen) cfg rest)
      (bank (placed x [.bit true] outNum outDen) cfg rest) 1 := by
  apply Order.Control.exec
  rintro (((i|u)|w)|(j|r))
  · cases i <;> rfl
  · rfl
  · cases w <;> rfl
  · rfl
  · rfl

theorem install {N : ℕ} (e : SignedAtom) (low : Word) (a : ℤ) (m : ZMod N) (p v : Word)
    (rest outNum outDen : List Cell) :
    let cfg := Field.running low a m [] p v
    let x := TreeIO.tape (signedAtomTree e)
    replay.Exec (bank (placed x [.bit true] outNum outDen) cfg rest)
      (bank (SignedAtomWordPairCm.initial e low a m p v outNum outDen) cfg rest)
      (FieldConfigReplayCm.price cfg (List.finRange 32)) := by
  intro cfg x
  have copied := FieldConfigReplayCm.exec cfg (fun _ => []) (List.finRange 32)
    (List.nodup_finRange _) (fun _ _ => rfl)
  apply replayLink.subrun copied
  · rintro (_|_) <;> rfl
  · rintro (i|i)
    · rfl
    · change FieldConfigReplayCm.result cfg (fun _ => []) (List.finRange 32) i = cfg i
      simp [FieldConfigReplayCm.result, List.mem_finRange]
  · rintro (w|(i|u)) off
    · rcases w with (i|(f|r))
      · rfl
      · rcases f with (h|(slot|extra))
        · rcases h with ((j|j)|j)
          · cases j <;> rfl
          · cases j <;> rfl
          · cases j <;> rfl
        · have hit := replayLink.forward (.inr slot) (localField slot) rfl
          change replayLink.fromSlot (localField slot) = none at off
          rw [hit] at off
          cases off
        · cases extra <;> rfl
      · rfl
    · have hit := replayLink.forward (.inl i) (.inr (.inl i)) rfl
      rw [hit] at off
      cases off
    · rfl

end SignedFieldWordStreamCm
