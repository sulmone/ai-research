/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedDriverTailCm
public import FieldConfigReplayCm
public import Batteries.Tactic.OpenPrivate
public import PrivateMixedLedgersCm
import all PrivateMixedRecoveryTailCm
import all QualifiedRetainedMainCm
import all PostPeelSignedArchiveCm
import all PrivateRadixCompletionCm
import all CappedPrivateFirstBandCm
import all PairedSubstitutionPeelCm
import all FieldConfigReplayCm
import all PrivateMixedLedgersCm
import all PrivateMixedDriverTailCm
import all ExpandedSignedSplitCm
import all CompactFactorReturnCm
import all ExpandedSignedParityCm
import all FullExpandedFrameLedgerCm

public section

/-! Mount the reached mixed erasure carrier into both private-ledger
readers, then enter the sparse and recovery driver. -/
noncomputable section
namespace PrivateMixedErasureDriverCm

open BitTape BitXCode BitTape.Packing
open NativeMixedLedger (Family)
open ExpandedRadixRecoveryCm (injection)
open PrivateMixedDriverTailCm (Ledger)
open PrivateMixedLedgersCm (work)

set_option maxRecDepth 39000
set_option maxHeartbeats 6900000
set_option synthInstance.maxSize 100000

abbrev Erasure := WideQualifiedMaskCm.Port
abbrev Driver := PrivateMixedDriverTailCm.Tape
abbrev Producer := PrivateMixedLedgersCm.Port
abbrev Tape := Erasure ⊕ Driver

@[expose] def bank (erasure : Store Erasure Cell) (driver : Store Driver Cell) : Store Tape Cell :=
  Sum.elim erasure driver

private def selector (i : Erasure) : Producer := .inl (.inl (.inl (.inl i)))
private def worker (i : Erasure) : Producer := .inr (.inl (.inr (.inl (.inl (.inl (.inl (.inl i)))))))

private def producerAt (p : Producer) : Tape := .inr (PrivateMixedDriverTailCm.liveAt (.inl p))
private def copyPort (there : Erasure→Producer) : FieldConfigReplayCm.Tape Erasure→Tape
  | .inl i=>.inl i
  | .inr i=>producerAt (there i)

private def selectLink := injection (copyPort selector) (by
  rintro (_|_) (_|_) h <;> cases h <;> rfl)
private def workerLink := injection (copyPort worker) (by
  rintro (_|_) (_|_) h <;> cases h <;> rfl)
private def erasureLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def driverLink := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)

@[expose] def ports : List Erasure := Finset.univ.toList
@[expose] def empty : Store Erasure Cell := fun _=>[]

def install := (selectLink.subcall (FieldConfigReplayCm.block ports)).seq
  (workerLink.subcall (FieldConfigReplayCm.block ports))

def block {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  ((erasureLink.subcall WideErasureUseCm.block).seq install).draw.seq
    (driverLink.drawSub (PrivateMixedDriverTailCm.block (F:=F) (f:=f) big))

def fixedBlock := ((erasureLink.subcall WideErasureUseCm.block).seq install).draw.seq
  (driverLink.drawSub PrivateMixedDriverTailCm.fixedBlock)

theorem block_fixed {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :
    block (F:=F) (f:=f) big=fixedBlock := by rfl

private def producer {N : ℕ} (l : Ledger N) (selected peeled : Store Erasure Cell) : Store Producer Cell :=
  FullExpandedFrameLedgerCm.bank
    (QualifiedRetainedMainCm.bank selected l.signedTape (CompletedPrivatePrefixCm.bank [] [] [] 0))
    (fun _=>[]) (ExpandedFrameWalkCm.bank (BitTape.Packing.Queue.place l.context [] []) (work {l.resident with erasure:=peeled} [])) []

private theorem selectorOther {N : ℕ} (l : Ledger N) (a b c : Store Erasure Cell) (p : Producer)
    (h : ∀ i, p≠selector i) : producer l a c p=producer l b c p := by
  rcases p with ((((i|r)|q)|u)|((q|w)|u))
  · exact (h i rfl).elim
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases u; rfl

private theorem workerOther {N : ℕ} (l : Ledger N) (a b c : Store Erasure Cell) (p : Producer)
    (h : ∀ i, p≠worker i) : producer l c a p=producer l c b p := by
  rcases p with _|((_|w)|u)
  · rfl
  · rfl
  · rcases w with (((((i|r)|q)|b)|u)|f)
    · exact (h i rfl).elim
    · rfl
    · rfl
    · rcases b with _|b
      · rfl
      · cases b <;> rfl
    · cases u; rfl
    · cases f <;> rfl
  · cases u; rfl

def start {N : ℕ} (l : Ledger N) (s : PrivateMixedRecoveryTailCm.Local) (q : ℕ)
    (sel wk : Store Erasure Cell) : Store Driver Cell :=
  PrivateMixedDriverTailCm.bank
    (PrivateMixedSolveMirrorsCm.pending (producer l sel wk) (ExpandedSparseCm.start [] 0) (Compact.bin q) [])
    s []

private theorem copied (actual : Store Erasure Cell) :
    (FieldConfigReplayCm.block ports).Exec (FieldConfigReplayCm.bank actual empty)
      (FieldConfigReplayCm.bank actual actual) (FieldConfigReplayCm.price actual ports) := by
  have same : FieldConfigReplayCm.result actual empty ports=actual := by
    funext p
    simp [ports, FieldConfigReplayCm.result]
  have work := FieldConfigReplayCm.exec actual empty ports (Finset.nodup_toList _) (fun _ _=>rfl)
  rw [same] at work
  exact work

private theorem exclude (link : Link (FieldConfigReplayCm.Tape Erasure) Tape) (p : Tape)
    (off : link.fromSlot p=none) (i : Erasure) (same : link.toSlot (.inr i)=some p) : False := by
  rw [link.forward (.inr i) p same] at off
  cases off

theorem installed {N : ℕ} (l : Ledger N) (s : PrivateMixedRecoveryTailCm.Local) (q : ℕ) :
    install.Exec (bank l.resident.erasure (start l s q empty empty))
      (bank l.resident.erasure (start l s q l.resident.erasure l.resident.erasure))
      (FieldConfigReplayCm.price l.resident.erasure ports+1+FieldConfigReplayCm.price l.resident.erasure ports) := by
  let actual := l.resident.erasure
  let place (sel wk : Store Erasure Cell) := bank actual (start l s q sel wk)
  have a := selectLink.subrun (copied actual) (m:=place empty empty) (s:=place actual empty)
    (by rintro (_|_); rfl; rfl) (by rintro (_|_); rfl; rfl) (by
      rintro (_|((p|r)|u)) off
      · rfl
      · rcases p with i|q
        · apply selectorOther
          intro j h
          cases h
          exact exclude selectLink _ off j rfl
        · rcases q with _|(_|(_|(b|u)))
          · rfl
          · rfl
          · rfl
          · cases b <;> rfl
          · cases u; rfl
      · rcases r with _|(_|(_|(_|_))) <;> rfl
      · cases u; rfl)
  have b := workerLink.subrun (copied actual) (m:=place actual empty) (s:=place actual actual)
    (by rintro (_|_); rfl; rfl) (by rintro (_|_); rfl; rfl) (by
      rintro (_|((p|r)|u)) off
      · rfl
      · rcases p with i|q
        · apply workerOther
          intro j h
          cases h
          exact exclude workerLink _ off j rfl
        · rcases q with _|(_|(_|(b|u)))
          · rfl
          · rfl
          · rfl
          · cases b <;> rfl
          · cases u; rfl
      · rcases r with _|(_|(_|(_|_))) <;> rfl
      · cases u; rfl)
  exact a.seq b

theorem reached {N k C : ℕ} [NeZero N] (big : 1<N) (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (seed : ZMod N)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0<q) (fair : Stream) (cursor : ℕ)
    (before : Store Erasure Cell) {eraseCost : ℕ}
    (erased : WideErasureUseCm.block.Exec before l.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F f C) (solveFits : PrivateMixedDriverTailCm.SolveFit l solverLimit)
    (recoverFits : PrivateMixedDriverTailCm.RecoverFit l p slots big M) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let outcome := PrivateMixedDriverTailCm.chosen l p A q qPos seed slots fair cursor
    let coins := PrivateMixedDriverTailCm.drawBits l q fair cursor
    ∃ out paid, (block (F:=F) (f:=f) big).Exec (bank before (start l s q empty empty))
        (bank l.resident.erasure out) coins paid ∧
      Draw.Covers fair cursor coins ∧ out PrivateMixedDriverTailCm.tagAt=[outcome.tag] ∧
      (∀ i,out (PrivateMixedDriverTailCm.compactAt i)=Compact.output N outcome.answer i) ∧
      ∀ d,outcome.answer=some d → BitXHeap.Safe N d := by
  intro s outcome coins
  let cold := start l s q empty empty
  let warm := start l s q l.resident.erasure l.resident.erasure
  have a := erasureLink.subrun erased (m:=bank before cold) (s:=bank l.resident.erasure cold)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · rw [erasureLink.forward i (.inl i) rfl] at h
        cases h
      · rfl)
  have prepared := (a.seq (installed l s q)).draw
  obtain ⟨out,paid,actual,covered,tag,compactProof,safe⟩ :=
    PrivateMixedDriverTailCm.reached big F f l p seed c slots A q solverLimit M qPos fair cursor ready solveFits recoverFits
  have b := driverLink.drawRun actual (m:=bank l.resident.erasure warm) (s:=bank l.resident.erasure out)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|i) h
      · rfl
      · rw [driverLink.forward i (.inr i) rfl] at h
        cases h)
  exact ⟨out,_,prepared.seq b,covered,tag,compactProof,safe⟩

end PrivateMixedErasureDriverCm

#print axioms PrivateMixedErasureDriverCm.reached
