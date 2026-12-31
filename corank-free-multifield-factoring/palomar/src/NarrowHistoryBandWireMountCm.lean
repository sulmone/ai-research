/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryShellMountCm
public import NarrowBandContextWireCm
public import BitTapeModMount
import all BitTapeModMount
import all CompactSourceTemplateCm
import all CorrectedBandTargetQueueCm
import all RuntimeBandJobFramesCm

public section

/-! Install the shell bounds and bulk window from the reached band suffix. -/
noncomputable section
namespace NarrowHistoryBandWireMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open CompactSourceTemplateCm (Window)
open NarrowHistoryShellMountCm (Tape port)
open TreeIO (tape)

set_option maxRecDepth 38000
set_option maxHeartbeats 7400000
set_option synthInstance.maxSize 155000

abbrev Frame := BandTargetWindowFramesCm.Port
abbrev Scratch := Pair.Port ⊕ Frame
abbrev Full := Tape ⊕ Scratch
local instance : DecidableEq Full := Classical.decEq _
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bandAt : Tape := .inl (.inl (NarrowBandWindowRequestMountCm.fromQueue (.inr (.inr .band))))
@[expose] def bulkAt : Tape := port NarrowBandShellsCm.bulkWindowAt
@[expose] def limitsAt : Tape := port (.inl (.inl (.inr (.inr (.inr .ctx)))))

private def localAt (p : Pair.Port) : Full := .inr (.inl p)
private def frameAt (p : Frame) : Full := .inr (.inr p)
private def seedAt : Full := frameAt .source

private def pair := injection localAt (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))
private def framePort : Frame → Full
  | .band=>.inl bandAt
  | .output=>.inl bulkAt
  | p=>frameAt p
private def frame := injection framePort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)

private def load := Block.copy (.inl bandAt : Full) (localAt .x) (by nofun)
private def arm := Order.Control.one (fun (_ : View Full Cell) p=>match p with
  | .inr (.inl .second)=>.push (.bit true)
  | _=>.stay)
private def publish := Block.move (localAt .x) (.inl limitsAt) (by nofun)
private def readLimits := ((load.seq arm).seq (pair.subcall NarrowBandContextWireCm.boundBlock)).seq publish

private def idle := Order.Control.one (fun (_ : View Full Cell) _=>.stay)
private def push (c : Cell) := Order.Control.one (fun (_ : View Full Cell) p=>
  if p=seedAt then .push c else .stay)
private def seed : List Cell → Block Full
  | []=>idle
  | c::cs=>(seed cs).seq (push c)

private def inside := (readLimits.seq (seed (RelaxedTerminalQueueCm.records 2 [2]))).seq
  (frame.subcall BandTargetWindowFramesCm.block)

def block := BitTape.Mod.Mount.hide inside

def placed (m : Store Tape Cell) (w : Window) (armBulk : Bool) : Store Tape Cell :=
  fun p=>if p=limitsAt then tape (NarrowBandContextWireCm.limits w) else
    if armBulk ∧ p=bulkAt then CorrectedBandTargetQueueCm.queue [NarrowBandContextWireCm.bulk w] else m p

@[expose] def bank (m : Store Tape Cell) (p : Store Pair.Port Cell) (f : Store Frame Cell) : Store Full Cell :=
  Sum.elim m (Sum.elim p f)

private def putSeed (m : Store Full Cell) (data : List Cell) : Store Full Cell :=
  fun i=>if i=seedAt then data else m i

private theorem seeded (m : Store Full Cell) (data prior : List Cell) :
    (seed data).Exec (putSeed m prior) (putSeed m (data++prior)) (2*data.length+1) := by
  induction data generalizing prior with
  | nil => exact Order.Control.exec _ _ _ (fun _=>rfl)
  | cons c cs ih =>
    have write : (push c).Exec (putSeed m (cs++prior)) (putSeed m ((c::cs)++prior)) 1 := by
      apply Order.Control.exec
      intro i
      by_cases a : i=seedAt
      · subst i
        have input : putSeed m (cs++prior) seedAt=cs++prior := ite_eq_left rfl
        have output : putSeed m ((c::cs)++prior) seedAt=(c::cs)++prior := ite_eq_left rfl
        rw [ite_eq_left (show seedAt=seedAt from rfl),input,output]
        rfl
      · have input : putSeed m (cs++prior) i=m i := ite_eq_right a
        have output : putSeed m ((c::cs)++prior) i=m i := ite_eq_right a
        rw [ite_eq_right a,input,output]
        rfl
    have whole := (ih prior).seq write
    have count : 2*cs.length+1+1+1=2*(c::cs).length+1 := by simp only [List.length_cons]; omega
    rw [count] at whole
    exact whole

private theorem limits (m : Store Tape Cell) (w : Window)
    (read : m bandAt=BandTargetWindowFramesCm.suffix w) (blank : m limitsAt=[]) :
    ∃ work, readLimits.Exec (Block.fill Scratch m) (Block.fill Scratch (placed m w false)) work := by
  let x := w.tree.right
  let filled := bank m (TreeIO.state x false) (fun _=>[])
  let armed := bank m (TreeIO.state x true) (fun _=>[])
  let printed := bank m (TreeIO.state (NarrowBandContextWireCm.limits w) false) (fun _=>[])
  let ready := Block.fill Scratch (placed m w false)
  have copied : load.Exec (Block.fill Scratch m) filled (3*(tape x).length+4) :=
    Block.copy_exec (m:=Block.fill Scratch m) (s:=filled) (a:=tape x) _ _ _ read rfl rfl (by
      rintro (_|(p|_)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have flag : arm.Exec filled armed 1 := by
    apply Order.Control.exec
    rintro (_|(p|_))
    · rfl
    · cases p <;> rfl
    · rfl
  have coded := pair.subrun (NarrowBandContextWireCm.bounds w) (m:=armed) (s:=printed)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(p|_)) off
      · rfl
      · cases (off.symm.trans (pair.forward p (localAt p) rfl))
      · rfl)
  let output := tape (NarrowBandContextWireCm.limits w)
  have writes : ready (.inl limitsAt)=output := by
    change (if limitsAt=limitsAt then output else
      if false ∧ limitsAt=bulkAt then CorrectedBandTargetQueueCm.queue [NarrowBandContextWireCm.bulk w]
      else m limitsAt)=output
    rw [ite_eq_left rfl]
  have preserves (i : Full) (off : i≠localAt .x) (dst : i≠.inl limitsAt) : printed i=ready i := by
    rcases i with (p|(p|p))
    · have h : p≠limitsAt := fun h=>dst (congrArg Sum.inl h)
      change m p=(if p=limitsAt then output else if false ∧ p=bulkAt then _ else m p)
      simp [h]
    · cases p <;> first | rfl | exact (off rfl).elim
    · rfl
  have sent : publish.Exec printed ready (4*output.length+7) :=
    Block.move_exec (m:=printed) (s:=ready) (a:=output) _ _ _ rfl blank rfl writes preserves
  exact ⟨_,((copied.seq flag).seq coded).seq sent⟩

theorem reached (m : Store Tape Cell) (w : Window)
    (read : m bandAt=BandTargetWindowFramesCm.suffix w) (blank : m limitsAt=[])
    (bulkBlank : m bulkAt=[]) :
    ∃ work, block.Exec m (placed m w true) work := by
  let original := placed m w false
  let seedData := RelaxedTerminalQueueCm.records 2 [2]
  let before := Block.fill Scratch original
  have identity : putSeed before []=before := by
    funext i
    by_cases same : i=seedAt
    · subst i
      simp [putSeed,before,seedAt,frameAt,Block.fill]
    · simp [putSeed,same]
  obtain ⟨_,readRun⟩ := limits m w read blank
  have seedRun := seeded before seedData []
  rw [identity,List.append_nil] at seedRun
  let ready := putSeed before seedData
  let full := Block.fill Scratch (placed m w true)
  have unequal : bulkAt≠limitsAt := by nofun
  have bandDifferent : bandAt≠limitsAt := by nofun
  have bandBulk : bandAt≠bulkAt := by nofun
  have bandsOriginal : original bandAt=BandTargetWindowFramesCm.suffix w := by
    simp [original,placed,bandDifferent,read]
  have bandsAfter : placed m w true bandAt=BandTargetWindowFramesCm.suffix w := by
    simp [placed,bandDifferent,bandBulk,read]
  have bulkInitial : original bulkAt=[] := by simp [original,placed,unequal,bulkBlank]
  have bulkOutput : placed m w true bulkAt=CorrectedBandTargetQueueCm.queue [NarrowBandContextWireCm.bulk w] := by
    simp [placed,unequal]
  have run := frame.subrun (BandTargetWindowFramesCm.run w 2 [2]) (m:=ready) (s:=full) (by
    intro i
    cases i
    · change seedData=(if seedAt=seedAt then seedData else before seedAt)
      rw [ite_eq_left rfl]
    · change BandTargetWindowFramesCm.suffix w =
        (if (.inl bandAt : Full)=seedAt then seedData else original bandAt)
      rw [ite_eq_right (by nofun : (.inl bandAt : Full)≠seedAt)]
      exact bandsOriginal.symm
    · change []=(if frameAt .copy=seedAt then seedData else [])
      rw [ite_eq_right (by nofun : frameAt .copy≠seedAt)]
    · change []=(if frameAt .reverse=seedAt then seedData else [])
      rw [ite_eq_right (by nofun : frameAt .reverse≠seedAt)]
    · change []=(if (.inl bulkAt : Full)=seedAt then seedData else original bulkAt)
      rw [ite_eq_right (by nofun : (.inl bulkAt : Full)≠seedAt)]
      exact bulkInitial.symm) (by
    intro i
    cases i
    · rfl
    · exact bandsAfter.symm
    · rfl
    · rfl
    · exact bulkOutput.symm) (by
    rintro (p|(p|i)) off
    · by_cases hit : p=bulkAt
      · subst p
        cases (off.symm.trans (frame.forward .output (.inl bulkAt) rfl))
      · change (if (.inl p : Full)=seedAt then seedData else placed m w false p)=placed m w true p
        rw [ite_eq_right (by nofun : (.inl p : Full)≠seedAt)]
        simp [placed,hit]
    · change (if localAt p=seedAt then seedData else [])=[]
      rw [ite_eq_right (by nofun : localAt p≠seedAt)]
    · by_cases atSource : i=.source
      · subst i
        cases (off.symm.trans (frame.forward .source seedAt rfl))
      · have other : frameAt i≠seedAt := fun eq=>atSource (Sum.inr.inj (Sum.inr.inj eq))
        change (if frameAt i=seedAt then seedData else [])=[]
        rw [ite_eq_right other])
  exact ⟨_,BitTape.Mod.Mount.hide_exec ((readRun.seq seedRun).seq run)⟩

end NarrowHistoryBandWireMountCm

#print axioms NarrowHistoryBandWireMountCm.reached
