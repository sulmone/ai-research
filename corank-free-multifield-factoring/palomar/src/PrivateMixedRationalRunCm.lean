/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedRationalViewCm
public import ReachedRationalPortCm
public import Batteries.Tactic.OpenPrivate
public import ReachedSignedEvaluatorCm
import all LedgerSelectedRowsCm
import all ReachedSignedEvaluatorCm
import all ReachedSignedViewRowCm
import all PrivateRadixCompletionCm
import all CappedPrivateFirstBandCm
import all MainTerminalSurveyFormatCm

public section

/-! Run the signed rational fold with the view built from the actual
post-peel rows, the reached mixed family and the canonical sparse reply. -/
noncomputable section
namespace PrivateMixedRationalRunCm

open BitTape BitXCode
open MainInternalChildLoop (Outcome)
open NativeMixedLedger (Family)
open BitPublicRationalReserve (exponentMass)
open BitPublicBackendClock (keyWidths)
open ReachedSignedEvaluatorCm (arithmeticBank)
open scoped Classical

set_option maxRecDepth 35500
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 100000

abbrev View := PrivateMixedRationalViewCm.Tape
abbrev Evaluate := SelectedRationalRootsCm.Tape ReachedSignedEvaluatorCm.Arithmetic
abbrev Tape := View ⊕ Evaluate

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (reached : Store View Cell) (evaluated : Store Evaluate Cell) : Store Tape Cell :=
  Sum.elim reached evaluated

private def dataAt : Evaluate := .inl (some .data)
@[expose] def answerAt : Tape := .inr (.inl (some .answer))
@[expose] def statusAt : Tape := .inr (.inl (some .status))
@[expose] def resultAt : Tape := .inr (.inr (.inl .x))

private def link : Link Evaluate Tape where
  toSlot
    | .inl (some .data) => some (.inl PrivateMixedRationalViewCm.pickerAt)
    | p => some (.inr p)
  fromSlot
    | .inl (.inr (.inr true)) => some dataAt
    | .inl _ | .inr (.inl (some .data)) => none
    | .inr p => some p
  forward := by
    rintro ((_|p)|_) i h
    · cases h; rfl
    · cases p <;> cases h <;> rfl
    · cases h; rfl
  backward := by
    rintro (p|((_|i)|_)) j h
    · rcases p with (_|(_|b))
      · cases h
      · cases h
      · cases b <;> cases h; rfl
    · cases h; rfl
    · cases i <;> cases h <;> rfl
    · cases h; rfl

private def picking (answer status : List Cell) : Store (Option Pick.Stack) Cell
  | some .answer => answer
  | some .status => status
  | _ => []

private def copyAnswer := Block.copy (.inl PrivateMixedRationalViewCm.answerAt : Tape) answerAt (by nofun)
private def copyStatus := Block.copy (.inl PrivateMixedRationalViewCm.statusAt : Tape) statusAt (by nofun)
def block := (copyAnswer.seq copyStatus).seq (link.subcall ReachedSignedEvaluatorCm.block)

def waiting (state : Store View Cell) (head : List Cell) : Store Tape Cell :=
  bank state (SelectedRationalRootsCm.bank (picking [] [])
    (arithmeticBank (TreeIO.state .nil true) [] head))

theorem reached {N k C : ℕ} (w budget W M K L B : ℕ) (F : Family N k) (f : T)
    (state : Store View Cell) (rs : List PostPeelSignedArchiveCm.SignedRow) (reply : Pick.Answer)
    (view : state PrivateMixedRationalViewCm.pickerAt = ReachedSignedRationalArchiveCm.payload rs)
    (answer : state PrivateMixedRationalViewCm.answerAt = Validate.binary w reply)
    (status : state PrivateMixedRationalViewCm.statusAt = [.bit reply.isSome])
    (big : 1<N) (ready : BitYFlag.Ready F f C) (positive : 1≤M)
    (fits : ∀ r ∈ ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply,
      ReachedSignedEvaluatorCm.shape M r ∧ (ReachedSignedEvaluatorCm.entries r).length≤L ∧
        ReachedSignedEvaluatorCm.rowCost M r≤K)
    (keys : keyWidths (ReachedSignedEvaluatorCm.signed
      (ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply)) ≤ W)
    (mass : (exponentMass (ReachedSignedEvaluatorCm.signed
      (ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply))).size ≤ W)
    (debit : (ReachedSignedEvaluatorCm.outcome budget F
      (ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply)).2.size≤B) :
    let y := ReachedSignedEvaluatorCm.outcome budget F
      (ReachedSignedEvaluatorCm.picked (ReachedSignedRationalArchiveCm.rows rs) reply)
    ∃ out spent, block.Exec (waiting state (ReachedSignedEvaluatorCm.header budget N k f)) out spent ∧
      out resultAt = TreeIO.tape (ReachedRationalPortCm.report y.1 y.2) ∧
      ∀ p, out (.inl p) = state p := by
  intro y
  let words := ReachedSignedEvaluatorCm.view (ReachedSignedRationalArchiveCm.rows rs)
  let a := Validate.binary w reply
  let flag := [Cell.bit reply.isSome]
  let head := ReachedSignedEvaluatorCm.header budget N k f
  let base (x z : List Cell) := bank state (SelectedRationalRootsCm.bank (picking x z)
    (arithmeticBank (TreeIO.state .nil true) [] head))
  have saved := Block.copy_exec (.inl PrivateMixedRationalViewCm.answerAt : Tape) answerAt (by nofun)
    (m:=waiting state head) (s:=base a []) answer rfl rfl (by
      rintro (_|((_|i)|_)) off
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl)
  have flagged := Block.copy_exec (.inl PrivateMixedRationalViewCm.statusAt : Tape) statusAt (by nofun)
    (m:=base a []) (s:=base a flag) status rfl rfl (by
      rintro (_|((_|i)|_)) off
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl)
  let result := SelectedRationalRootsCm.bank (SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output words reply))
    (arithmeticBank (TreeIO.state (ReachedRationalPortCm.report y.1 y.2) true) [] [])
  let out := bank state (fun p => if p=dataAt then [] else result p)
  have source := ReachedSignedEvaluatorCm.exec w budget W M K L B F f big ready
    (ReachedSignedRationalArchiveCm.rows rs) reply positive fits keys mass debit
  have used := link.subrun source (m:=base a flag) (s:=out)
    (by
      rintro ((_|i)|(p|b))
      · rfl
      · cases i <;> first | rfl | exact view.symm
      · cases p <;> rfl
      · cases b <;> rfl)
    (by
      rintro ((_|i)|(p|b))
      · rfl
      · cases i <;> first | rfl | exact view.symm
      · cases p <;> rfl
      · cases b <;> rfl)
    (by
      rintro (_|((_|i)|_)) off
      · rfl
      · cases off
      · cases i <;> first | rfl | cases off
      · cases off)
  exact ⟨out,_,(saved.seq flagged).seq used,rfl,fun _=>rfl⟩

end PrivateMixedRationalRunCm

#print axioms PrivateMixedRationalRunCm.reached
