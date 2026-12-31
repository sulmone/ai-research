/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryResultTransferCm
public import NarrowWideDirectRecoveryCm
public import CofinalReachedPhaseClassifierCm
import all RelaxedTerminalReaderCm
import all NarrowWideDirectRecoveryCm
import all CofinalReachedPhaseClassifierCm

public section

/-! Route the narrow history outputs to the literal wide and recovery stage. -/
noncomputable section
namespace CofinalNarrowWideStageCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection)
open BatchStageTraceCm (Phase)
open CofinalReachedPhaseClassifierCm (branch narrowActive tailRead)

set_option maxRecDepth 38000
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 160000

abbrev History := NarrowHistoryTwoPassCm.Tape
abbrev Driver := NarrowWideDirectRecoveryCm.Tape
abbrev Tape := History ⊕ Driver

def bank (h : Store History Cell) (d : Store Driver Cell) : Store Tape Cell := Sum.elim h d

def narrowAt (p : NarrowTwoPassCommitCm.Tape) : Driver := .inl (.inl (.inl p))
def compactAt (p : Compact.Stack) : Tape := .inr (.inl (NarrowWideFactorMountCm.compactAt p))

private def history := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def recovery := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)
private def transferPort : NarrowHistoryResultTransferCm.Tape → Tape
  | .inl h=>.inl h
  | .inr n=>.inr (narrowAt n)
private def transfer := injection transferPort (by rintro (a|a) (b|b) h <;> cases h <;> rfl)

def narrow := history.drawSub NarrowHistoryTwoPassCm.fixedBlock
def handoff := transfer.subcall NarrowHistoryResultTransferCm.block
def finish := recovery.drawSub NarrowWideDirectRecoveryCm.fixedBlock
def block := (narrow.seq handoff.draw).seq finish

def active : block.PC → Phase
  | .inl _=>.auxiliary
  | .inr (.inl _)=>.auxiliary
  | .inr (.inr (.inl _))=>.auxiliary
  | .inr (.inr (.inr q))=>
    branch .auxiliary (fun _=>.auxiliary)
      (fun pc=>match pc with | .inl _=>.auxiliary | .inr r=>narrowActive r) q

@[expose] def terminalAt : Tape := .inr (.inl (NarrowWideFactorMountCm.tailAt ReachedBandPrivateDriverCm.tagAt))
@[expose] def rejected (before : Phase) (v : View Tape Cell) : Phase := tailRead before (v terminalAt)

@[expose] def readResult (d : Store Driver Cell) (p : NarrowTwoPassCommitCm.Tape) := d (narrowAt p)

theorem reached {first last : Store History Cell} {start middle out : Store Driver Cell}
    {front back : List Bool} {frontWork tailWork : ℕ}
    (ran : NarrowHistoryTwoPassCm.fixedBlock.Exec first last front frontWork)
    (empty : ∀ i,readResult start (NarrowHistoryResultTransferCm.target i)=[])
    (written : ∀ p,NarrowHistoryResultTransferCm.completed last (readResult start) p=readResult middle p)
    (aside : ∀ p : Driver,(∀ q,p≠narrowAt q) → start p=middle p)
    (continued : NarrowWideDirectRecoveryCm.fixedBlock.Exec middle out back tailWork) :
    ∃ work, block.Exec (bank first start) (bank last out) (front++back) work := by
  have began := history.drawRun ran (m:=bank first start) (s:=bank last start) (fun _=>rfl) (fun _=>rfl) (by
    rintro (p|_) off
    · cases (off.symm.trans (history.forward p (.inl p) rfl))
    · rfl)
  obtain ⟨_,copied⟩ := NarrowHistoryResultTransferCm.reached last (readResult start) empty
  have sent := transfer.subrun copied (m:=bank last start) (s:=bank last middle) (by
    rintro (_|_) <;> rfl) (by
    rintro (_|p)
    · rfl
    · exact written p) (by
    rintro (_|p) off
    · rfl
    · apply aside p
      intro q eq
      subst p
      cases (off.symm.trans (transfer.forward (.inr q) (.inr (narrowAt q)) rfl)))
  have done := recovery.drawRun continued (m:=bank last middle) (s:=bank last out) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|p) off
    · rfl
    · cases (off.symm.trans (recovery.forward p (.inr p) rfl)))
  exact ⟨_,by simpa only [block,narrow,handoff,finish,List.append_nil] using (began.seq sent.draw).seq done⟩

end CofinalNarrowWideStageCm

#print axioms CofinalNarrowWideStageCm.reached
