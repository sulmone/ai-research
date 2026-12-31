/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandCommitQueueCm

public section

/-! Keep first-narrow misses and later exhaustion on distinct tapes.
Both passes append to the same ordered public archive. -/
noncomputable section
namespace NarrowTwoPassCommitCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 33500
set_option maxHeartbeats 4800000

abbrev Local := NarrowBandCommitQueueCm.Tape
abbrev Ledger := NarrowPairedLedgerCommitCm.Tape

inductive Port where
  | replies | keys | misses
  deriving DecidableEq

@[expose] instance : Fintype Port :=
  ⟨{.replies,.keys,.misses},by intro p; cases p <;> simp⟩

abbrev Tape := Ledger ⊕ ((Bool×Port) ⊕ Walk.Port)

@[expose] def bank (ledger : Store Ledger Cell) (first later : Store Port Cell) : Store Tape Cell
  | .inl i=>ledger i
  | .inr (.inl (false,i))=>first i
  | .inr (.inl (true,i))=>later i
  | .inr (.inr _) => []

@[expose] def passPort (b : Bool) : Local → Tape
  | .inl (.inr ())=>.inr (.inl (b,.keys))
  | .inl i=>.inl i
  | .inr (.inl .src)=>.inr (.inl (b,.replies))
  | .inr (.inl i)=>.inr (.inr i)
  | .inr (.inr ())=>.inr (.inl (b,.misses))

private def restore (b : Bool) : Tape → Option Local
  | .inl i=>some (.inl i)
  | .inr (.inl (c,p))=>
    if c=b then some (match p with
      | .replies=>.inr (.inl .src)
      | .keys=>.inl (.inr ())
      | .misses=>.inr (.inr ())) else none
  | .inr (.inr i)=>some (.inr (.inl i))

private theorem restored (b : Bool) (i : Local) : restore b (passPort b i)=some i := by
  rcases i with ((i|_)|(i|_))
  · rfl
  · simp [restore,passPort]
  · cases i <;> simp [restore,passPort]
  · simp [restore,passPort]

private theorem pass_injective (b : Bool) : Function.Injective (passPort b) := by
  intro i j eq
  exact Option.some.inj ((restored b i).symm.trans ((congrArg (restore b) eq).trans (restored b j)))

private def pass (b : Bool) := injection (passPort b) (pass_injective b)

@[expose] def firstMiss : Tape := .inr (.inl (false,.misses))
@[expose] def laterMiss : Tape := .inr (.inl (true,.misses))
@[expose] def firstKeys : Tape := .inr (.inl (false,.keys))
@[expose] def laterKeys : Tape := .inr (.inl (true,.keys))

def block := ((pass false).subcall (NarrowBandCommitQueueCm.block true)).seq
  ((pass true).subcall (NarrowBandCommitQueueCm.block true))

@[expose] def phase (replies keys : List Cell) (bad : Bool) : Store Port Cell
  | .replies=>replies
  | .keys=>keys
  | .misses=>NarrowBandCommitQueueCm.failTape bad

@[expose] def state (s : Store FreshSetupEntryCm.Tape Cell) (raw : List Cell)
    (first later : Store Port Cell) : Store Tape Cell :=
  bank (NarrowPairedLedgerCommitCm.state s [] [] raw []) first later

private theorem sameFirst (s : Store FreshSetupEntryCm.Tape Cell)
    (replies keys raw : List Cell) (bad : Bool) (later : Store Port Cell) (i : Local) :
    NarrowBandCommitQueueCm.state s replies [] keys raw bad i =
      state s raw (phase replies keys bad) later (passPort false i) := by
  rcases i with ((i|_)|(i|_))
  · rfl
  · rfl
  · cases i <;> rfl
  · rfl

private theorem sameLater (s : Store FreshSetupEntryCm.Tape Cell)
    (replies keys raw : List Cell) (bad : Bool) (first : Store Port Cell) (i : Local) :
    NarrowBandCommitQueueCm.state s replies [] keys raw bad i =
      state s raw first (phase replies keys bad) (passPort true i) := by
  rcases i with ((i|_)|(i|_))
  · rfl
  · rfl
  · cases i <;> rfl
  · rfl

theorem reached {s : Store FreshSetupEntryCm.Tape Cell} {a b : List T}
    {old mid new firstPrev firstDone laterPrev laterDone : List Cell}
    {firstReport laterReport : List Bool} {firstWork laterWork : ℕ}
    (first : NarrowBandCommitQueueCm.Trace s a old mid firstPrev firstDone firstReport firstWork)
    (later : NarrowBandCommitQueueCm.Trace s b mid new laterPrev laterDone laterReport laterWork) :
    block.Exec
      (state s old (phase (batch id a) firstPrev false) (phase (batch id b) laterPrev false))
      (state s new (phase [] firstDone (NarrowBandCommitQueueCm.missed firstReport))
        (phase [] laterDone (NarrowBandCommitQueueCm.missed laterReport)))
      (firstWork+1+1+(laterWork+1)) := by
  let before := state s old (phase (batch id a) firstPrev false) (phase (batch id b) laterPrev false)
  let middle := state s mid (phase [] firstDone (NarrowBandCommitQueueCm.missed firstReport))
    (phase (batch id b) laterPrev false)
  let after := state s new (phase [] firstDone (NarrowBandCommitQueueCm.missed firstReport))
    (phase [] laterDone (NarrowBandCommitQueueCm.missed laterReport))
  have firstRun := NarrowBandCommitQueueCm.reached first true false
  simp only [Bool.true_and,Bool.false_or] at firstRun
  have early := (pass false).subrun firstRun (m:=before) (s:=middle)
    (sameFirst s _ _ _ _ _) (sameFirst s _ _ _ _ _) (by
      rintro ((i|_)|(⟨b,i⟩|j)) off
      · have bad := off.symm.trans ((pass false).forward (.inl (.inl i)) _ rfl)
        cases bad
      · rfl
      · cases b
        · cases i
          · have bad := off.symm.trans ((pass false).forward (.inr (.inl .src)) _ rfl)
            cases bad
          · have bad := off.symm.trans ((pass false).forward (.inl (.inr ())) _ rfl)
            cases bad
          · have bad := off.symm.trans ((pass false).forward (.inr (.inr ())) _ rfl)
            cases bad
        · rfl
      · rfl)
  have laterRun := NarrowBandCommitQueueCm.reached later true false
  simp only [Bool.true_and,Bool.false_or] at laterRun
  have late := (pass true).subrun laterRun (m:=middle) (s:=after)
    (sameLater s _ _ _ _ _) (sameLater s _ _ _ _ _) (by
      rintro ((i|_)|(⟨b,i⟩|j)) off
      · have bad := off.symm.trans ((pass true).forward (.inl (.inl i)) _ rfl)
        cases bad
      · rfl
      · cases b
        · rfl
        · cases i
          · have bad := off.symm.trans ((pass true).forward (.inr (.inl .src)) _ rfl)
            cases bad
          · have bad := off.symm.trans ((pass true).forward (.inl (.inr ())) _ rfl)
            cases bad
          · have bad := off.symm.trans ((pass true).forward (.inr (.inr ())) _ rfl)
            cases bad
      · rfl)
  exact early.seq late

end NarrowTwoPassCommitCm

#print axioms NarrowTwoPassCommitCm.reached
