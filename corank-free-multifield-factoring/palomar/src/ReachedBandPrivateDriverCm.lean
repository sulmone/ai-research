/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedErasureDriverCm
public import HistorySeededBandsCm
public import Batteries.Tactic.OpenPrivate
public import PrivateMixedDriverTailCm
import all PrivateMixedDriverTailCm
import all HistorySeededBandsCm
import all PrivateMixedErasureDriverCm
import all CappedPrivateFirstBandCm
import all CompactFactorReturnCm
import all CompactSourceTemplateCm
import all FieldConfigReplayCm

public section

/-! The settled all-band receipt occupies the actual band ports of
erasure. An exhausted later band returns through Compact before recovery. -/
noncomputable section
namespace ReachedBandPrivateDriverCm

open BitTape BitXCode
open NativeMixedLedger (Family)
open ExpandedRadixRecoveryCm (injection overlay overlay_at overlay_off drawSub)
open PrivateMixedDriverTailCm (reject mark)
open private reject_exec mark_bank from PrivateMixedDriverTailCm
open PrivateMixedErasureDriverCm (start)

set_option maxRecDepth 39000
set_option maxHeartbeats 7200000
set_option synthInstance.maxSize 100000

abbrev Bands := HistoryDemandLiveInputCm.Port
abbrev Band := HistoryDemandLiveInputCm.Live
abbrev Tail := PrivateMixedErasureDriverCm.Tape
abbrev Driver := PrivateMixedDriverTailCm.Tape
abbrev Erasure := WideQualifiedMaskCm.Port
abbrev Tape := Bands ⊕ Tail

@[expose] def erasureBand (p : Band) : Erasure := .inl (.inl (.inl p))
@[expose] def bandFailure : Bands := .inl PrivateSeededPairedBandsCm.failurePort

@[expose] def bank (band : Store Bands Cell) (tail : Store Tail Cell) : Store Tape Cell
  | .inl p=>band p
  | .inr (.inl (.inl (.inl (.inl _))))=>[]
  | .inr i=>tail i

@[expose] def compactAt (p : Compact.Stack) : Tape := .inr (.inr (PrivateMixedDriverTailCm.compactAt p))
@[expose] def tagAt : Tape := .inr (.inr PrivateMixedDriverTailCm.tagAt)

private def tailPort : Tail→Tape
  | .inl (.inl (.inl (.inl i)))=>.inl (.inl i)
  | p=>.inr p

private def tailLink := injection tailPort (by
  intro a b h
  rcases a with (((i|p)|q)|r)|z <;> rcases b with (((i'|p')|q')|r')|z' <;> cases h <;> rfl)

private def driverPort (p : Driver) : Tape := .inr (.inr p)
private def driverLink := injection driverPort (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))

private def laterClear (v : View Tape Cell) := (v (.inl bandFailure)).isNone
private def stop := driverLink.subcall (reject.seq (mark (.bit false)))

def block {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  Draw.Block.choose laterClear (tailLink.drawSub (PrivateMixedErasureDriverCm.block (F:=F) (f:=f) big))
    stop.draw

def fixedBlock := Draw.Block.choose laterClear (tailLink.drawSub PrivateMixedErasureDriverCm.fixedBlock) stop.draw

theorem block_fixed {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :
    block (F:=F) (f:=f) big=fixedBlock := by rfl

private theorem wired (band : Store Bands Cell) (tail : Store Tail Cell)
    (actual : ∀ i, tail (.inl (erasureBand i))=band (.inl i)) (i : Tail) :
    tail i=bank band tail (tailPort i) := by
  rcases i with (((i|p)|q)|r)|z
  · exact actual i
  · rfl
  · rfl
  · rfl
  · rfl

private theorem aside (i : HistoryDemandNumberedCm.Port ⊕ Unit) :
    tailLink.fromSlot (.inl (.inr i))=none := by
  classical
  have absent : ¬ ∃ p, tailPort p = .inl (.inr i) := by
    rintro ⟨(((t|p)|q)|r)|z,h⟩ <;> cases h
  simp only [tailLink,injection,dite_eq_right absent]

theorem continued {N k C : ℕ} [NeZero N] (big : 1<N) (F : Family N k) (f : T)
    (l : PrivateMixedDriverTailCm.Ledger N) (p : PrivateMixedRationalTailCm.Caps) (seed : ZMod N)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0<q) (fair : Stream) (cursor : ℕ)
    (band : Store Bands Cell) (before : Store Erasure Cell) {eraseCost : ℕ}
    (clear : band bandFailure=[])
    (liveBand : ∀ i, before (erasureBand i)=band (.inl i))
    (keptBand : ∀ i, l.resident.erasure (erasureBand i)=band (.inl i))
    (erased : WideErasureUseCm.block.Exec before l.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F f C) (solveFits : PrivateMixedDriverTailCm.SolveFit l solverLimit)
    (recoverFits : PrivateMixedDriverTailCm.RecoverFit l p slots big M) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let work := PrivateMixedErasureDriverCm.bank before (start l s q (fun _=>[]) (fun _=>[]))
    let outcome := PrivateMixedDriverTailCm.chosen l p A q qPos seed slots fair cursor
    let coins := PrivateMixedDriverTailCm.drawBits l q fair cursor
    ∃ out paid, (block (F:=F) (f:=f) big).Exec (bank band work) out coins paid ∧
      Draw.Covers fair cursor coins ∧ out tagAt=[outcome.tag] ∧
      (∀ i,out (compactAt i)=Compact.output N outcome.answer i) ∧
      (∀ i,out (.inl i)=band i) ∧
      ∀ d,outcome.answer=some d → BitXHeap.Safe N d := by
  intro s work outcome coins
  obtain ⟨out,paid,ran,covered,tag,compactProof,safe⟩ := PrivateMixedErasureDriverCm.reached big F f l p seed
    c slots A q solverLimit M qPos fair cursor before erased ready solveFits recoverFits
  let carried := overlay tailLink (bank band work) (PrivateMixedErasureDriverCm.bank l.resident.erasure out)
  have loaded := drawSub tailLink tailPort (fun _=>rfl) ran (m:=bank band work) (wired band work liveBand)
  have good : laterClear (peek (bank band work))=true := by
    change (band bandFailure).head?.isNone=true
    rw [clear]
    rfl
  refine ⟨carried,_,Draw.Block.choose_yes (D:=stop.draw) (cond:=laterClear) good loaded,covered,?_,?_,?_,safe⟩
  · exact (overlay_at tailLink (bank band work) _ (i:=.inr PrivateMixedDriverTailCm.tagAt) (j:=tagAt) rfl).trans tag
  · intro i
    exact (overlay_at tailLink (bank band work) _ (i:=.inr (PrivateMixedDriverTailCm.compactAt i))
      (j:=compactAt i) rfl).trans (compactProof i)
  · rintro (i|i)
    · exact (overlay_at tailLink (bank band work) _ (i:=.inl (erasureBand i)) (j:=.inl (.inl i)) rfl).trans
        (keptBand i)
    · exact overlay_off tailLink (bank band work) _ (aside i)

theorem exhausted {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) (c : ReachedRecoverStageCm.Scratch)
    (band : Store Bands Cell) (erasure : Store Erasure Cell) (live : Store PrivateMixedSparsePortCm.Port Cell)
    (s : PrivateMixedRecoveryTailCm.Local) (comp : s.compact=ReachedRecoverStageCm.initial N c)
    (failed : band bandFailure≠[]) :
    ∃ paid, (block (F:=F) (f:=f) big).Exec
      (bank band (PrivateMixedErasureDriverCm.bank erasure (PrivateMixedDriverTailCm.bank live s [])))
      (bank band (PrivateMixedErasureDriverCm.bank erasure
        (PrivateMixedDriverTailCm.bank live {s with compact:=Compact.output N none} [.bit false]))) [] paid := by
  let before := bank band (PrivateMixedErasureDriverCm.bank erasure (PrivateMixedDriverTailCm.bank live s []))
  let after := bank band (PrivateMixedErasureDriverCm.bank erasure
    (PrivateMixedDriverTailCm.bank live {s with compact:=Compact.output N none} [.bit false]))
  obtain ⟨cost,done⟩ := reject_exec N c live s comp
  have stamped := mark_bank live {s with compact:=Compact.output N none} (.bit false)
  have run := driverLink.subrun (done.seq stamped) (m:=before) (s:=after)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(p|i)) h
      · rfl
      · rcases p with (((a|b)|c)|d) <;> rfl
      · change driverLink.fromSlot (driverPort i)=none at h
        rw [driverLink.forward i (driverPort i) rfl] at h
        cases h)
  have bad : laterClear (peek before)=false := by
    change (band bandFailure).head?.isNone=false
    cases h : band bandFailure with
    | nil => exact (failed h).elim
    | cons _ _ => rfl
  exact ⟨_,Draw.Block.choose_no (P:=tailLink.drawSub (PrivateMixedErasureDriverCm.block (F:=F) (f:=f) big))
    (cond:=laterClear) bad run.draw⟩

end ReachedBandPrivateDriverCm

#print axioms ReachedBandPrivateDriverCm.continued

#print axioms ReachedBandPrivateDriverCm.exhausted
