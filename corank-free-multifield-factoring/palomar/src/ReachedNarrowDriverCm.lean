/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCertificatesCm
public import Batteries.Tactic.OpenPrivate
public import ReachedBandPrivateDriverCm
import all ReachedBandPrivateDriverCm
public import PrivateMixedErasureDriverCm

public section

/-! Use the reached narrow certificate stacks before erasure, or return
immediately when the actual later-band latch is set. -/
noncomputable section
namespace ReachedNarrowDriverCm

open BitTape BitXCode
open NativeMixedLedger (Family)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (frames)
open ReachedBandPrivateDriverCm (Tape Bands Erasure bandFailure erasureBand compactAt tagAt)
open private laterClear from ReachedBandPrivateDriverCm
open PrivateMixedErasureDriverCm (start)

set_option maxRecDepth 38000
set_option maxHeartbeats 6600000
set_option synthInstance.maxSize 100000

def block {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  Draw.Block.choose laterClear
    (ReachedNarrowCertificatesCm.block.draw.seq (ReachedBandPrivateDriverCm.block (F:=F) (f:=f) big))
    (ReachedBandPrivateDriverCm.block (F:=F) (f:=f) big)

def fixedBlock := Draw.Block.choose laterClear
  (ReachedNarrowCertificatesCm.block.draw.seq ReachedBandPrivateDriverCm.fixedBlock)
  ReachedBandPrivateDriverCm.fixedBlock

theorem block_fixed {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :
    block (F:=F) (f:=f) big=fixedBlock := by rfl

theorem continued {N k C : ℕ} [NeZero N] (big : 1<N) (F : Family N k) (f : T)
    (l : PrivateMixedDriverTailCm.Ledger N) (p : PrivateMixedRationalTailCm.Caps) (seed : ZMod N)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0<q) (fair : Stream) (cursor : ℕ)
    (band : Store Bands Cell) (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell) (wide firstMiss : List Cell)
    (first later : List Certificate) {eraseCost : ℕ}
    (clear : band bandFailure=[])
    (readFirst : band (.inl PrivateSeededPairedBandsCm.firstKeyPort)=(frames first).reverse)
    (readLater : band (.inl PrivateSeededPairedBandsCm.laterKeyPort)=(frames later).reverse)
    (sameBand : ∀ i, mask (.inl (.inl i))=band (.inl i))
    (keptBand : ∀ i, l.resident.erasure (erasureBand i)=band (.inl i))
    (erased : WideErasureUseCm.block.Exec (WideQualifiedMaskCm.bank mask requests
      (WideCompletionGateCm.bank wide (frames (first++later)).reverse firstMiss [] []) [])
      l.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F f C) (solveFits : PrivateMixedDriverTailCm.SolveFit l solverLimit)
    (recoverFits : PrivateMixedDriverTailCm.RecoverFit l p slots big M) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let driver := start l s q (fun _=>[]) (fun _=>[])
    let outcome := PrivateMixedDriverTailCm.chosen l p A q qPos seed slots fair cursor
    let coins := PrivateMixedDriverTailCm.drawBits l q fair cursor
    ∃ out paid, (block (F:=F) (f:=f) big).Exec
        (ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver) out coins paid ∧
      Draw.Covers fair cursor coins ∧ out tagAt=[outcome.tag] ∧
      (∀ i,out (compactAt i)=Compact.output N outcome.answer i) ∧
      (∀ i,out (.inl i)=band i) ∧
      ∀ d,outcome.answer=some d → BitXHeap.Safe N d := by
  intro s driver outcome coins
  have collect := ReachedNarrowCertificatesCm.mounted band mask requests wide firstMiss first later driver readFirst readLater
  let before := WideQualifiedMaskCm.bank mask requests (WideCompletionGateCm.bank wide
    (frames (first++later)).reverse firstMiss [] []) []
  obtain ⟨out,paid,ran,covered,tag,compactProof,bandProof,safe⟩ :=
    ReachedBandPrivateDriverCm.continued big F f l p seed c slots A q solverLimit M qPos fair cursor band before
      clear sameBand keptBand erased ready solveFits recoverFits
  have on : laterClear (peek (ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver))=true := by
    change (band bandFailure).head?.isNone=true
    rw [clear]
    rfl
  exact ⟨out,_,Draw.Block.choose_yes (D:=ReachedBandPrivateDriverCm.block (F:=F) (f:=f) big)
    (cond:=laterClear) on (collect.draw.seq ran),covered,tag,compactProof,bandProof,safe⟩

theorem exhausted {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) (c : ReachedRecoverStageCm.Scratch)
    (band : Store Bands Cell) (erasure : Store Erasure Cell) (live : Store PrivateMixedSparsePortCm.Port Cell)
    (s : PrivateMixedRecoveryTailCm.Local) (comp : s.compact=ReachedRecoverStageCm.initial N c)
    (failed : band bandFailure≠[]) :
    ∃ paid, (block (F:=F) (f:=f) big).Exec
      (ReachedBandPrivateDriverCm.bank band (PrivateMixedErasureDriverCm.bank erasure
        (PrivateMixedDriverTailCm.bank live s [])))
      (ReachedBandPrivateDriverCm.bank band (PrivateMixedErasureDriverCm.bank erasure
        (PrivateMixedDriverTailCm.bank live {s with compact:=Compact.output N none} [.bit false]))) [] paid := by
  obtain ⟨_,ran⟩ := ReachedBandPrivateDriverCm.exhausted big c band erasure live s comp failed
  have no : laterClear (peek (ReachedBandPrivateDriverCm.bank band (PrivateMixedErasureDriverCm.bank erasure
    (PrivateMixedDriverTailCm.bank live s []))))=false := by
    change (band bandFailure).head?.isNone=false
    cases seen : band bandFailure with
    | nil => exact (failed seen).elim
    | cons _ _ => rfl
  exact ⟨_,Draw.Block.choose_no (P:=ReachedNarrowCertificatesCm.block.draw.seq
    (ReachedBandPrivateDriverCm.block (F:=F) (f:=f) big)) (cond:=laterClear) no ran⟩

end ReachedNarrowDriverCm

#print axioms ReachedNarrowDriverCm.continued

#print axioms ReachedNarrowDriverCm.exhausted
