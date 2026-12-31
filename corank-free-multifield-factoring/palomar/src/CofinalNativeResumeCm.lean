/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWinningMixedDriverCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWinningMixedDriverCm
public import NarrowWideFactorMountCm
import all NarrowWideFactorMountCm
import all CofinalNarrowWideStageCm
import all CofinalWinningDriverCm
import all CorrectedBandTargetQueueCm
import all BoundedBatchCm
import all PrivateEarlyDispatchCm
import all TerminalExitCm

public section

/-! Mount the actual certificate collection and reached CRT driver in
the native continuation. The normalized Compact return is on the same
public ports used by the raw sweep. -/

noncomputable section
namespace CofinalNativeResumeCm

open BitTape BitTape.Packing
open ExpandedRadixRecoveryCm (overlay overlay_at drawSub)
open CofinalWinningDriverCm (Tape finish finishPort)
open NarrowWideFactorMountCm (Base tailAt compactAt)
open WideReachedMainErasureCm (certPort)
open NarrowWideFactorMountCm (base recover)
open private tail from NarrowWideFactorMountCm
open private driverLink factorLink from CofinalWinningMixedDriverCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9100000
set_option synthInstance.maxSize 180000

open CofinalWinningMixedDriverCm (resume)

@[expose] def outerView (m : Store Tape Cell) : Store CofinalNarrowWideStageCm.Tape Cell :=
  fun p=>m (finishPort p)

@[expose] def innerView (m : Store Tape Cell) : Store NarrowWideDirectRecoveryCm.Tape Cell :=
  fun p=>outerView m (.inr p)

@[expose] def view (m : Store Tape Cell) : Store NarrowWideFactorMountCm.Tape Cell :=
  fun p=>innerView m (.inl p)

def installed (m : Store Tape Cell) (out : Store NarrowWideFactorMountCm.Tape Cell) : Store Tape Cell :=
  overlay finish m (overlay driverLink (outerView m) (overlay factorLink (innerView m) out))

theorem installed_port (m : Store Tape Cell) (out : Store NarrowWideFactorMountCm.Tape Cell)
    (p : NarrowWideFactorMountCm.Tape) :
    installed m out (finishPort (.inr (.inl p)))=out p := by
  rw [installed,overlay_at finish m _ rfl,overlay_at driverLink (outerView m) _ rfl,
    overlay_at factorLink (innerView m) _ rfl]

theorem installed_compact (m : Store Tape Cell) (out : Store NarrowWideFactorMountCm.Tape Cell)
    (p : Compact.Stack) : installed m out (.inl p)=out (compactAt p) := by
  have port := CofinalWinningDriverCm.outputPort p
  have hit := installed_port m out (compactAt p)
  change finishPort (.inr (.inl (compactAt p)))=.inl p at port
  rwa [port] at hit

theorem mounted {m : Store Tape Cell} {out : Store NarrowWideFactorMountCm.Tape Cell}
    {used : List Bool} {work : ℕ} (ran : recover.Exec (view m) out used work) :
    resume.Exec m (installed m out) used work :=
  drawSub finish finishPort (fun _=>rfl) (m:=m)
    (drawSub driverLink Sum.inr (fun _=>rfl) (m:=outerView m)
      (drawSub factorLink Sum.inl (fun _=>rfl) (m:=innerView m) ran (fun _=>rfl)) (fun _=>rfl)) (fun _=>rfl)

@[expose] def tailView (m : Store Base Cell) : Store ReachedBandPrivateDriverCm.Tape Cell :=
  fun i=>m (.inr (.inr i))

def tailOut (m : Store Base Cell) (s : Store Walk.Port Cell)
    (out : Store ReachedBandPrivateDriverCm.Tape Cell) : Store NarrowWideFactorMountCm.Tape Cell :=
  overlay tail (NarrowWideFactorMountCm.bank m s) out

theorem returned {m : Store Tape Cell} {b : Store Base Cell} {scratch : Store Walk.Port Cell}
    {out : Store ReachedBandPrivateDriverCm.Tape Cell} {used : List Bool} {work N : ℕ} {answer : Option ℕ}
    (before : view m=NarrowWideFactorMountCm.bank b scratch)
    (first : b NarrowErasureInputsCm.firstLog=[]) (later : b NarrowErasureInputsCm.laterLog=[])
    (firstMiss : b NarrowErasureInputsCm.firstLatch=[]) (laterMiss : b NarrowErasureInputsCm.laterLatch=[])
    (wide : b NarrowErasureInputsCm.wideLog=[])
    (ran : ReachedNarrowDriverCm.fixedBlock.Exec
      (tailView (NarrowErasureInputsCm.installed b certPort)) out used work)
    (compact : ∀ p,out (ReachedBandPrivateDriverCm.compactAt p)=Compact.output N answer p) :
    let done := installed m (tailOut (NarrowErasureInputsCm.installed b certPort) scratch out)
    ∃ paid,resume.Exec m done used paid ∧ ∀ p,done (.inl p)=Compact.output N answer p := by
  intro done
  let ready := NarrowErasureInputsCm.installed b certPort
  obtain ⟨copyWork,copied⟩ := NarrowErasureInputsCm.reached certPort b first later firstMiss laterMiss wide
  have collect := base.subrun copied (m:=NarrowWideFactorMountCm.bank b scratch)
    (s:=NarrowWideFactorMountCm.bank ready scratch) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|i) off
      · cases (off.symm.trans (base.forward i (.inl i) rfl))
      · rfl)
  have finish := drawSub tail tailAt (fun _=>rfl) (m:=NarrowWideFactorMountCm.bank ready scratch) ran (fun _=>rfl)
  have tailRan : recover.Exec (view m) (tailOut ready scratch out) used (copyWork+1+work) := by
    rw [before]
    simpa only [recover,tailOut,List.nil_append] using collect.draw.seq finish
  refine ⟨_,mounted tailRan,?_⟩
  intro p
  exact (installed_compact m _ p).trans
    ((overlay_at tail (NarrowWideFactorMountCm.bank ready scratch) out
      (show tail.toSlot (ReachedBandPrivateDriverCm.compactAt p)=some (compactAt p) from rfl)).trans (compact p))

end CofinalNativeResumeCm

#print axioms CofinalNativeResumeCm.returned
