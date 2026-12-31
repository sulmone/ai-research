/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryShellMountCm
public import NarrowBandContextWireCm
public import BitTapeModMount
import all BitTapeModMount

public section

/-! Read the original integer from the reached field setup header and
install both exact cap contexts on the band runner. -/
noncomputable section
namespace NarrowHistoryCapsMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape)
open NarrowHistoryShellMountCm (Tape port fieldAt)
open ResidentTreeProjectionCm (source result)

set_option maxRecDepth 38000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 155000

abbrev Scratch := Pair.Port ⊕ Pair.Port
abbrev Full := Tape ⊕ Scratch
local instance : DecidableEq Full := Classical.decEq _
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def headerAt : Tape := port (fieldAt CompactSourcePlanCm.headerPort)
@[expose] def sourceAt : Tape := port (.inl NarrowShellWindowQueueCm.capAt)
@[expose] def bulkAt : Tape := port NarrowBandShellsCm.bulkCapAt

private def firstPort (i : Pair.Port) : Full := .inr (.inl i)
private def decodePort (i : Pair.Port) : Full := .inr (.inr i)
private def first := injection firstPort (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))
private def getPort : ResidentTreeProjectionCm.Tape → Full
  | .inl i=>decodePort i
  | .inr false=>.inl headerAt
  | .inr true=>firstPort .x

private def project := injection getPort (by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (Sum.inr.inj (Sum.inr.inj h))
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl)

private def splitPort (dst : Tape) : ResidentTreeProjectionCm.Tape → Full
  | .inl i=>decodePort i
  | .inr false=>firstPort .x
  | .inr true=>.inl dst

private def split (dst : Tape) := injection (splitPort dst) (by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (Sum.inr.inj (Sum.inr.inj h))
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl)

private def arm := Order.Control.one (fun (_ : View Full Cell) i=>
  match i with | .inr (.inl .second)=>.push (.bit true) | _=>.stay)

def inside := (((((project.subcall NarrowBandContextWireCm.readN).seq arm).seq
  (first.subcall NarrowCensusCapsWireCm.block)).seq
  ((split sourceAt).subcall (ResidentTreeProjectionCm.block [false]))).seq
  ((split bulkAt).subcall (ResidentTreeProjectionCm.block [true]))).seq
  ((Block.clear (firstPort .x)).seq (Block.clear (firstPort .second)))

def block := BitTape.Mod.Mount.hide inside

@[expose] def placed (m : Store Tape Cell) (N : ℕ) (a b : Bool) : Store Tape Cell :=
  fun p=>if a ∧ p=sourceAt then NarrowBandShellsCm.context (NarrowScheduledCapsCm.sourceCap N) else
    if b ∧ p=bulkAt then NarrowBandShellsCm.context (NarrowScheduledCapsCm.bulkCap N) else m p

@[expose] def bank (m : Store Tape Cell) (p q : Store Pair.Port Cell) : Store Full Cell := Sum.elim m (Sum.elim p q)

private def changeAt (m : Store Tape Cell) (dst : Tape) (v : List Cell) : Store Tape Cell :=
  fun i=>if i=dst then v else m i

private theorem select_cap (path : List Bool) (m : Store Tape Cell) (dst : Tape) (x : T)
    (vacant : m dst=[]) :
    let y := RunBandPlanCm.follow path x
    ((split dst).subcall (ResidentTreeProjectionCm.block path)).Exec
      (bank m (TreeIO.state x true) RunBandPlanCm.emptyPair)
      (bank (changeAt m dst (tape y)) (TreeIO.state x true) RunBandPlanCm.emptyPair)
      (ResidentTreeProjectionCm.fee path x) := by
  intro y
  apply (split dst).subrun (ResidentTreeProjectionCm.run path x)
  · rintro (p|b)
    · rfl
    · cases b <;> first | rfl | exact vacant.symm
  · rintro (p|b)
    · rfl
    · cases b
      · rfl
      · change tape y=(if dst=dst then tape y else m dst)
        rw [ite_eq_left rfl]
  · rintro (p|(i|i)) absent
    · by_cases eq : p=dst
      · subst p
        cases (absent.symm.trans ((split dst).forward result (.inl dst) rfl))
      · change m p=(if p=dst then tape y else m p)
        rw [ite_eq_right eq]
    · rfl
    · rfl

private theorem located (m : Store Tape Cell) (N n Q r : ℕ) (seed : T)
    (read : m headerAt=tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed)) :
    (project.subcall NarrowBandContextWireCm.readN).Exec
      (bank m RunBandPlanCm.emptyPair RunBandPlanCm.emptyPair)
      (bank m (TreeIO.state (num N) false) RunBandPlanCm.emptyPair)
      (ResidentTreeProjectionCm.fee [true,true,true,false] (CompactSourceArchivePlanCm.savedHeader N n Q r seed)) := by
  have selected := ResidentTreeProjectionCm.run [true,true,true,false]
    (CompactSourceArchivePlanCm.savedHeader N n Q r seed)
  dsimp only at selected
  rw [NarrowBandContextWireCm.original] at selected
  apply project.subrun selected
  · rintro (_|b)
    · rfl
    · cases b <;> first | rfl | exact read.symm
  · rintro (_|b)
    · rfl
    · cases b <;> first | rfl | exact read.symm
  · rintro (_|(p|_)) off
    · rfl
    · cases p <;> first | rfl | cases (off.symm.trans (project.forward result (firstPort .x) rfl))
    · rfl

theorem reached (m : Store Tape Cell) (N n Q r : ℕ) (seed : T) (pos : 0<N)
    (read : m headerAt=tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (sourceBlank : m sourceAt=[]) (bulkBlank : m bulkAt=[]) :
    ∃ work, block.Exec m (placed m N true true) work := by
  let x := NarrowCensusCapsWireCm.output N
  let empty := RunBandPlanCm.emptyPair
  let ready := bank m (TreeIO.state (num N) true) empty
  let packed := bank m (TreeIO.state x true) empty
  let both := bank (placed m N true true) (TreeIO.state x true) empty
  let after := bank (placed m N true true) (Pair.setup [] [] [] [.bit true]) empty
  have mount := located m N n Q r seed read
  have flag : arm.Exec (bank m (TreeIO.state (num N) false) empty) ready 1 := by
    apply Order.Control.exec
    rintro (_|(p|_))
    · rfl
    · cases p <;> rfl
    · rfl
  have caps := first.subrun (NarrowCensusCapsWireCm.reached pos) (m:=ready) (s:=packed)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(p|_)) off
      · rfl
      · cases (off.symm.trans (first.forward p (firstPort p) rfl))
      · rfl)
  have sourceRun := select_cap [false] m sourceAt x sourceBlank
  dsimp only at sourceRun
  have sourceValue : RunBandPlanCm.follow [false] x=
      NarrowGroupFramesCm.context none (NarrowScheduledCapsCm.sourceCap N) := rfl
  rw [sourceValue] at sourceRun
  have sourcePlace : changeAt m sourceAt (tape (RunBandPlanCm.follow [false] x))=placed m N true false := by
    funext i
    simp [changeAt,placed,sourceValue,NarrowBandShellsCm.context]
  rw [sourceValue] at sourcePlace
  rw [sourcePlace] at sourceRun
  have different : bulkAt≠sourceAt := by nofun
  have available : placed m N true false bulkAt=[] := by
    simp [placed,different,bulkBlank]
  have bulkRun := select_cap [true] (placed m N true false) bulkAt x available
  dsimp only at bulkRun
  have bulkValue : RunBandPlanCm.follow [true] x=
      NarrowGroupFramesCm.context none (NarrowScheduledCapsCm.bulkCap N) := rfl
  rw [bulkValue] at bulkRun
  have full : changeAt (placed m N true false) bulkAt (tape (RunBandPlanCm.follow [true] x))=placed m N true true := by
    funext i
    by_cases cutoff : i=sourceAt
    · subst i
      simp [changeAt,placed,different.symm]
    · simp [changeAt,placed,cutoff,bulkValue,NarrowBandShellsCm.context]
  rw [bulkValue] at full
  rw [full] at bulkRun
  have clean : (Block.clear (firstPort .x)).Exec both after ((tape x).length+2) :=
    Block.clear_exec (m:=both) (s:=after) (a:=tape x) _ rfl rfl (by
      rintro (_|(p|_)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have reset : (Block.clear (firstPort .second)).Exec after (Block.fill Scratch (placed m N true true)) 3 :=
    Block.clear_exec (m:=after) (s:=Block.fill Scratch (placed m N true true)) (a:=[Cell.bit true]) _ rfl rfl (by
      rintro (_|(p|q)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · cases q <;> rfl)
  have total := ((((mount.seq flag).seq caps).seq sourceRun).seq bulkRun).seq (clean.seq reset)
  have initial : bank m empty empty=Block.fill Scratch m := by
    funext i
    rcases i with (_|(p|p))
    · rfl
    · cases p <;> rfl
    · cases p <;> rfl
  rw [initial] at total
  exact ⟨_,BitTape.Mod.Mount.hide_exec (P:=inside) total⟩

end NarrowHistoryCapsMountCm

#print axioms NarrowHistoryCapsMountCm.reached
