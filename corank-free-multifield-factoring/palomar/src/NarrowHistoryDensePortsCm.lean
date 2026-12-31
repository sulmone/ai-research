/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandDenseCommitCm
public import NarrowBandHistoryRequestBoundsCm
public import NarrowHistoryRollCm
public import BitTapePrivateRawPair
import all BitTapePrivateRawPair

@[expose] public section

/-! Identify the live history ledger, keys, failure marker and resident
setup as ports of the native narrow commit. -/
noncomputable section
namespace NarrowHistoryDensePortsCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open HistoryDemandLiveInputCm (Port)
open NarrowBandWindowRequestMountCm (fromQueue)

set_option maxRecDepth 38000
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 120000

abbrev History := HistoryDemandLiveInputCm.Port
abbrev Commit := NarrowBandDenseCommitCm.Tape
abbrev Scratch := Commit ⊕ Walk.Port
abbrev Tape := History ⊕ Scratch

local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq History := Classical.decEq _

def historyLedger : History := fromQueue (.inr (.inl (.inl (.inr ()))))
def historyKeys : History := .inl PrivateSeededPairedBandsCm.laterKeyPort
def historyFailure : History := .inl PrivateSeededPairedBandsCm.failurePort
def historyWindows : History := fromQueue (.inr (.inl (.inr .targets)))
def historyLive : History := fromQueue (.inr (.inl (.inr .live)))
def historySetup (p : FreshSetupEntryCm.Tape) : History :=
  fromQueue (.inr (.inl (.inl (.inl (.inl (.inl p))))))

def commitLedger : Commit := .inr (.inl (.inl (.inl (.inr ()))))
def commitKeys : Commit := .inr (.inl (.inr ()))
def commitFailure : Commit := .inr NarrowBandCommitQueueCm.failurePort
def commitSetup (p : FreshSetupEntryCm.Tape) : Commit :=
  .inr (.inl (.inl (.inl (.inl (.inl p)))))

def commitPort : Commit → Tape
  | .inr (.inl (.inl (.inl (.inl (.inl p))))) => .inl (historySetup p)
  | .inr (.inl (.inl (.inl (.inr ())))) => .inl historyLedger
  | .inr (.inl (.inr ())) => .inl historyKeys
  | .inr (.inr (.inr ())) => .inl historyFailure
  | p => .inr (.inl p)

def link := injection commitPort (by
  intro a b same
  rcases a with (a|(((((a|a)|⟨⟩)|⟨⟩)|⟨⟩)|(a|⟨⟩))) <;>
    rcases b with (b|(((((b|b)|⟨⟩)|⟨⟩)|⟨⟩)|(b|⟨⟩))) <;>
    simp [commitPort,historySetup,historyLedger,historyKeys,historyFailure,fromQueue,
      PrivateSeededPairedBandsCm.laterKeyPort,PrivateSeededPairedBandsCm.failurePort] at same ⊢ <;>
    exact same)

def pinned (commit : Store Commit Cell) : Store Commit Cell := fun p=>
  match commitPort p with
  | .inl _=>[]
  | .inr _=>commit p

def bank (history : Store History Cell) (commit : Store Commit Cell) (work : Store Walk.Port Cell) :
    Store Tape Cell :=
  Sum.elim history (Sum.elim (pinned commit) work)

def injectHistory := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

def requestPort : NarrowBandWindowRequestMountCm.Tape→Tape
  | .inl p=>.inl p
  | .inr (.inl p)=>.inr (.inl (.inl p))
  | .inr (.inr p)=>.inr (.inr p)

def requestLink := injection requestPort (by
  rintro (a|(a|a)) (b|(b|b)) h <;> cases h <;> rfl)

def pairCtx : NarrowBandPairSupplyReadyCm.Tape := .inl (.inl (.inr (.inl .ctx)))
def pairCtxAt : Tape := .inr (.inl (.inl pairCtx))

def rereadWidth := Block.copy (.inl NarrowBandWindowRequestMountCm.widthAt : Tape) pairCtxAt (by nofun)

def setCtx (s : Store Tape Cell) (width : List Cell) : Store Tape Cell :=
  fun p=>if p=pairCtxAt then width else s p

theorem widthCopied (s : Store Tape Cell) (width : List Cell)
    (source : s (.inl NarrowBandWindowRequestMountCm.widthAt)=width) (blank : s pairCtxAt=[]) :
    rereadWidth.Exec s (setCtx s width) (3*width.length+4) := by
  apply Block.copy_exec _ _ _ source blank
  · simp [setCtx]
  · intro i h
    simp [setCtx,h]

def changeHistory (history : Store History Cell) (ledger keys failure pending live : List Cell) :
    Store History Cell :=
  fun p => if p=historyLedger then ledger else if p=historyKeys then keys else
    if p=historyFailure then failure else if p=historyWindows then pending else
      if p=historyLive then live else history p

private theorem unmounted (p : Tape) (off : link.fromSlot p=none) (i : Commit) (on : commitPort i=p) : False := by
  rw [link.forward i p (congrArg some on)] at off
  cases off

theorem commitRun {h : Store History Cell} {work : Store Walk.Port Cell}
    {before after : Store Commit Cell} {cost : ℕ}
    (ran : (NarrowBandDenseCommitCm.block true).Exec before after cost)
    (ready : ∀ p, before p=bank h before work (commitPort p))
    (setup : ∀ p, before (commitSetup p)=after (commitSetup p)) :
    (link.subcall (NarrowBandDenseCommitCm.block true)).Exec (bank h before work)
      (bank (changeHistory h (after commitLedger) (after commitKeys) (after commitFailure)
        (h historyWindows) (h historyLive)) after work) cost := by
  apply link.subrun ran ready
  · rintro (_|(((((a|_)|⟨⟩)|⟨⟩)|⟨⟩)|(_|⟨⟩)))
    · rfl
    · have eq := setup a
      have old := ready (commitSetup a)
      change before (commitSetup a)=h (historySetup a) at old
      change after (commitSetup a)=changeHistory h _ _ _ _ _ (historySetup a)
      rw [←eq,old]
      simp [changeHistory,historySetup,historyLedger,historyKeys,historyFailure,historyWindows,
        historyLive,fromQueue,PrivateSeededPairedBandsCm.laterKeyPort,PrivateSeededPairedBandsCm.failurePort]
    · rfl
    · change after commitLedger=changeHistory h _ _ _ _ _ historyLedger
      simp [changeHistory]
    · rfl
    · change after commitKeys=changeHistory h _ _ _ _ _ historyKeys
      simp [changeHistory,historyKeys,historyLedger,fromQueue,PrivateSeededPairedBandsCm.laterKeyPort]
    · rfl
    · change after commitFailure=changeHistory h _ _ _ _ _ historyFailure
      simp [changeHistory,historyFailure,historyLedger,historyKeys,fromQueue,
        PrivateSeededPairedBandsCm.laterKeyPort,PrivateSeededPairedBandsCm.failurePort]
  · rintro (p|(p|p)) off
    · by_cases l : p=historyLedger
      · exact (unmounted _ off commitLedger (congrArg Sum.inl l.symm)).elim
      by_cases k : p=historyKeys
      · exact (unmounted _ off commitKeys (congrArg Sum.inl k.symm)).elim
      by_cases f : p=historyFailure
      · exact (unmounted _ off commitFailure (congrArg Sum.inl f.symm)).elim
      change h p=changeHistory h _ _ _ _ _ p
      simp only [changeHistory,l,k,f,ite_false]
      split_ifs with x y
      · rw [x]
      · rw [y]
      · rfl
    · cases hEq : commitPort p with
      | inl a => simp [bank,pinned,hEq]
      | inr a =>
        have own : commitPort p=.inr (.inl p) := by
          rcases p with (_|(((((a|_)|⟨⟩)|⟨⟩)|⟨⟩)|(_|⟨⟩)))
          all_goals first | rfl | cases hEq
        exact (unmounted _ off p own).elim
    · rfl

end NarrowHistoryDensePortsCm

#print axioms NarrowHistoryDensePortsCm.commitRun
