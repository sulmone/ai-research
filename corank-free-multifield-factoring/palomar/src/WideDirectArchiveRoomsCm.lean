/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideSignedFormatterWidthCm
public import WideDirectDescentCm

@[expose] public section

/-! Every reached archive item has the required physical export room
from the same raw descent and queue ordinal bounds. -/
noncomputable section
namespace WideDirectArchiveRoomsCm

open BitTape BitXCode
open TreeIO (width)
open RelaxedDispatchCm (Mount)
open FairStoppedSuffix FairStoppedSuffix.Reader
open RelaxedTerminalReaderCm (rootReader root_eq)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open WideReachedQueueArchiveCm (Item items)
open WideReachedQueueBookCm (Book reader outcome)
open BitTape.Private

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000

variable {N W : ℕ} {c : Mount N}

def room (B : ℕ) := 2*WideSignedFormatterWidthCm.outputBound B+4*B+5

theorem reached (ready : WideDirectCoefficientCm.Ready c W) (algCost B occurrence : ℕ)
    (reports : ∀ R,c.field.Active R → WideDirectDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (range : W≤B) (positive : 2≤B) (field : occurrence.size≤B)
    (area : WideDirectDescentCm.area c W (WideDirectDescentCm.depth c)≤B)
    (ps : List ℕ) (fits : ∀ p∈ps,p.size≤W) (i : ℕ) (index : (i+ps.length).size≤B)
    {coins tail : List Bool} {outs : List (Outcome N Word)}
    (read : (reader c ps).read coins=some (outs,tail)) :
    ∀ x∈items occurrence i ps outs,∀ kind,x.room kind≤ room B := by
  induction ps generalizing i coins tail outs with
  | nil => intro x hx; cases hx
  | cons p ps ih =>
    rw [reader,Reader.execute_bind] at read
    cases first : (rootReader c p).read coins with
    | none => simp [first] at read
    | some pair =>
      obtain ⟨o,left⟩ := pair
      simp only [first,SmallFactorStreamedTrials.read_map] at read
      unfold SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead SmallFactorStreamedTrials.ret at read
      cases rest : (reader c ps).read left with
      | none => simp [rest] at read
      | some pair =>
        obtain ⟨os,remaining⟩ := pair
        rw [rest] at read
        have eq : o::os=outs := congrArg Prod.fst (Option.some.inj read)
        subst outs
        have literal : c.top p coins=some (o,left) := by simpa only [root_eq] using first
        have hp := fits p List.mem_cons_self
        obtain ⟨_,_,raw,_⟩ := WideDirectDescentCm.run ready algCost reports p hp literal
        have iFit := (Nat.size_le_size (Nat.le_add_right i (p::ps).length)).trans index
        have tailIndex : ((i+1)+ps.length).size≤B := by
          rw [show (i+1)+ps.length=i+(p::ps).length by simp only [List.length_cons]; omega]
          exact index
        intro x hx kind
        change x∈⟨occurrence,i,p,o⟩::items occurrence (i+1) ps os at hx
        rcases List.mem_cons.mp hx with h|h
        · subst x
          exact WideSignedFormatterWidthCm.room B _ positive field iFit (hp.trans range) (raw.trans area) kind
        · exact ih (fun q hq=>fits q (List.mem_cons_of_mem _ hq)) (i+1) tailIndex rest x h kind

theorem book (ready : WideDirectCoefficientCm.Ready c W) (algCost B occurrence : ℕ)
    (reports : ∀ R,c.field.Active R → WideDirectDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (range : W≤B) (positive : 2≤B) (field : occurrence.size≤B)
    (area : WideDirectDescentCm.area c W (WideDirectDescentCm.depth c)≤B)
    (ps : List ℕ) (fits : ∀ p∈ps,p.size≤W) (i : ℕ) (index : (i+ps.length).size≤B) (b : Book c ps) :
    ∀ x∈items occurrence i ps (outcome c ps b),∀ kind,x.room kind≤ room B := by
  obtain ⟨tail,read⟩ := WideReachedQueueBookCm.book_read c ps b
  exact reached ready algCost B occurrence reports range positive field area ps fits i index read

end WideDirectArchiveRoomsCm

#print axioms WideDirectArchiveRoomsCm.book
