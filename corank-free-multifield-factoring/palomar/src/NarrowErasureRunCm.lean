/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowErasureInputsCm
public import Batteries.Tactic.OpenPrivate
import all NarrowErasureInputsCm
import all NarrowTwoPassCommitCm
import all ReachedNarrowDriverCm
import all ReachedNarrowCertificatesCm
import all NarrowBandCommitQueueCm
import all PrivateMixedErasureDriverCm
import all ReachedBandPrivateDriverCm

public section

/-! Run the wide export, mount the reached narrow and wide outputs,
and run the single erasure and recovery block. -/
noncomputable section
namespace NarrowErasureRunCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection)
open NativeMixedLedger (Family)
open NarrowErasureInputsCm (Tape Narrow Base bank installed)
open private narrowFirst narrowLater narrowFirstMiss narrowLaterMiss from NarrowErasureInputsCm
open scoped Classical

set_option maxRecDepth 35000
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 150000

private def widePort {W : Type} (i : W) : Tape W := .inr (.inl i)
private def tailPort {W : Type} (i : Base) : Tape W := .inr (.inr i)

private def wideLink {W : Type} := injection (widePort (W:=W)) (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))
private def tailLink {W : Type} := injection (tailPort (W:=W)) (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))

def block {W : Type} [Fintype W] {N k : ℕ} {F : Family N k} {f : T} (big : 1<N)
    (widePrefix : Draw.Block W) (wideCert : W) : Draw.Block (Tape W) :=
  ((wideLink.drawSub widePrefix).seq (NarrowErasureInputsCm.block wideCert).draw).seq
    (tailLink.drawSub (ReachedNarrowDriverCm.block (F:=F) (f:=f) big))

def fixedBlock {W : Type} [Fintype W] (widePrefix : Draw.Block W) (wideCert : W) : Draw.Block (Tape W) :=
  ((wideLink.drawSub widePrefix).seq (NarrowErasureInputsCm.block wideCert).draw).seq
    (tailLink.drawSub ReachedNarrowDriverCm.fixedBlock)

theorem block_fixed {W : Type} [Fintype W] {N k : ℕ} {F : Family N k} {f : T} (big : 1<N)
    (widePrefix : Draw.Block W) (wideCert : W) :
    block (F:=F) (f:=f) big widePrefix wideCert=fixedBlock widePrefix wideCert := by rfl

@[expose] def bandOf (n : Store Narrow Cell) (old : Store ReachedBandPrivateDriverCm.Bands Cell) :
    Store ReachedBandPrivateDriverCm.Bands Cell :=
  fun i=>if i=.inl PrivateSeededPairedBandsCm.firstKeyPort then n NarrowTwoPassCommitCm.firstKeys
    else if i=.inl PrivateSeededPairedBandsCm.laterKeyPort then n NarrowTwoPassCommitCm.laterKeys
    else if i=ReachedBandPrivateDriverCm.bandFailure then n NarrowTwoPassCommitCm.laterMiss else old i

set_option linter.unusedSimpArgs false in
theorem data {W : Type} (n : Store Narrow Cell) (wide : Store W Cell) (cert : W)
    (band : Store ReachedBandPrivateDriverCm.Bands Cell)
    (mask : Store WideQualifiedMaskCm.Mask Cell) (requests : Store WideQualifiedMaskCm.Demand Cell)
    (driver : Store ReachedBandPrivateDriverCm.Driver Cell) :
    installed (bank n wide (ReachedNarrowCertificatesCm.place band mask requests [] [] [] [] driver)) cert =
      bank n wide (ReachedNarrowCertificatesCm.place (bandOf n band) mask requests
        (wide cert) (n NarrowTwoPassCommitCm.firstMiss) [] [] driver) := by
  funext i
  rcases i with (a| (b | (p | q)))
  · simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
      ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
      NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
      narrowFirstMiss,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
      ReachedNarrowCertificatesCm.gateAt,PrivateMixedErasureDriverCm.bank,WideQualifiedMaskCm.bank,
      WideCompletionGateCm.bank]
  · simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
      ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
      NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
      narrowFirstMiss,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
      ReachedNarrowCertificatesCm.gateAt,PrivateMixedErasureDriverCm.bank,WideQualifiedMaskCm.bank,
      WideCompletionGateCm.bank]
  · by_cases h₁ : p=.inl PrivateSeededPairedBandsCm.firstKeyPort
    · subst p
      simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
        ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
        NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
        narrowFirst,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
        ReachedNarrowCertificatesCm.gateAt,ReachedBandPrivateDriverCm.bandFailure,
        PrivateSeededPairedBandsCm.firstKeyPort,PrivateSeededPairedBandsCm.laterKeyPort,
        PrivateSeededPairedBandsCm.failurePort]
    · by_cases h₂ : p=.inl PrivateSeededPairedBandsCm.laterKeyPort
      · subst p
        simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
          ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
          NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
          narrowLater,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
          ReachedNarrowCertificatesCm.gateAt,ReachedBandPrivateDriverCm.bandFailure,
          PrivateSeededPairedBandsCm.firstKeyPort,PrivateSeededPairedBandsCm.laterKeyPort,
          PrivateSeededPairedBandsCm.failurePort]
      · by_cases h₃ : p=ReachedBandPrivateDriverCm.bandFailure
        · subst p
          simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
            ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
            NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
            narrowLaterMiss,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
            ReachedNarrowCertificatesCm.gateAt,ReachedBandPrivateDriverCm.bandFailure,
            PrivateSeededPairedBandsCm.firstKeyPort,PrivateSeededPairedBandsCm.laterKeyPort,
            PrivateSeededPairedBandsCm.failurePort]
        · simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
            ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
            NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
            ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
            ReachedNarrowCertificatesCm.gateAt,h₁,h₂,h₃]
  · rcases q with (((_ | (_ | (g | _)))) | _)
    · simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
      ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
      NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
      narrowFirstMiss,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
      ReachedNarrowCertificatesCm.gateAt,PrivateMixedErasureDriverCm.bank,WideQualifiedMaskCm.bank,
      WideCompletionGateCm.bank]
      rename_i mi
      rcases mi with ((i|j)|p) <;> rfl
    · simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
      ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
      NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
      narrowFirstMiss,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
      ReachedNarrowCertificatesCm.gateAt,PrivateMixedErasureDriverCm.bank,WideQualifiedMaskCm.bank,
      WideCompletionGateCm.bank]
    · cases g <;> simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
        ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
        NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
        narrowFirstMiss,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
        ReachedNarrowCertificatesCm.gateAt,PrivateMixedErasureDriverCm.bank,WideQualifiedMaskCm.bank,
        WideCompletionGateCm.bank]
    · simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
      ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
      NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
      narrowFirstMiss,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
      ReachedNarrowCertificatesCm.gateAt,PrivateMixedErasureDriverCm.bank,WideQualifiedMaskCm.bank,
      WideCompletionGateCm.bank]
    · simp [installed,NarrowErasureInputsCm.write,bank,bandOf,ReachedNarrowCertificatesCm.place,
      ReachedBandPrivateDriverCm.bank,NarrowErasureInputsCm.firstLog,NarrowErasureInputsCm.laterLog,
      NarrowErasureInputsCm.firstLatch,NarrowErasureInputsCm.laterLatch,NarrowErasureInputsCm.wideLog,
      narrowFirstMiss,ReachedNarrowCertificatesCm.firstAt,ReachedNarrowCertificatesCm.laterAt,
      ReachedNarrowCertificatesCm.gateAt,PrivateMixedErasureDriverCm.bank,WideQualifiedMaskCm.bank,
      WideCompletionGateCm.bank]

theorem reached {W : Type} [Fintype W] {N k : ℕ} {F : Family N k} {f : T}
    (big : 1<N) (widePrefix : Draw.Block W) (cert : W)
    (n : Store Narrow Cell) (wideStart wideDone : Store W Cell)
    (band : Store ReachedBandPrivateDriverCm.Bands Cell)
    (mask : Store WideQualifiedMaskCm.Mask Cell) (requests : Store WideQualifiedMaskCm.Demand Cell)
    (driver : Store ReachedBandPrivateDriverCm.Driver Cell)
    {out : Store Base Cell} {a b : List Bool} {frontWork tailWork : ℕ} {w : Stream}
    (front : widePrefix.Exec wideStart wideDone a frontWork) (fairFront : Draw.Covers w 0 a)
    (first : band (.inl PrivateSeededPairedBandsCm.firstKeyPort)=[])
    (later : band (.inl PrivateSeededPairedBandsCm.laterKeyPort)=[])
    (latch : band ReachedBandPrivateDriverCm.bandFailure=[])
    (finish : (ReachedNarrowDriverCm.block (F:=F) (f:=f) big).Exec
      (ReachedNarrowCertificatesCm.place (bandOf n band) mask requests
        (wideDone cert) (n NarrowTwoPassCommitCm.firstMiss) [] [] driver) out b tailWork)
    (fairTail : Draw.Covers (Fair.drop a.length w) 0 b) :
    ∃ paid, (block (F:=F) (f:=f) big widePrefix cert).Exec
      (bank n wideStart (ReachedNarrowCertificatesCm.place band mask requests [] [] [] [] driver))
      (bank n wideDone out) (a++b) paid ∧ Draw.Covers w 0 (a++b) := by
  let before := ReachedNarrowCertificatesCm.place band mask requests [] [] [] [] driver
  let ready := ReachedNarrowCertificatesCm.place (bandOf n band) mask requests
    (wideDone cert) (n NarrowTwoPassCommitCm.firstMiss) [] [] driver
  have began := wideLink.drawRun front (m:=bank n wideStart before) (s:=bank n wideDone before)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(i|_)) off
      · rfl
      · have bad := off.symm.trans (wideLink.forward i (widePort i) rfl)
        cases bad
      · rfl)
  obtain ⟨_,loaded⟩ := NarrowErasureInputsCm.reached cert (bank n wideDone before) first later rfl latch rfl
  have exactStore : installed (bank n wideDone before) cert = bank n wideDone ready :=
    data n wideDone cert band mask requests driver
  rw [exactStore] at loaded
  have ran := tailLink.drawRun finish (m:=bank n wideDone ready) (s:=bank n wideDone out)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|i)) off
      · rfl
      · rfl
      · have bad := off.symm.trans (tailLink.forward i (tailPort i) rfl)
        cases bad)
  have after : Draw.Covers w (0+a.length) b := by
    simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp fairTail)
  exact ⟨_,by simpa only [block,List.append_nil] using (began.seq loaded.draw).seq ran,
    Draw.covers_append.mpr ⟨fairFront,after⟩⟩

end NarrowErasureRunCm

#print axioms NarrowErasureRunCm.reached
