/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDirectSourceCm
public import WideReachedQueueCapCm
import all WideAuxJobQueueCm
import all WideAuxSignedCm

@[expose] public section

/-! The same finite suffix book runs through the literal resident
coefficient callback. Its exact administrative charge is conserved. -/
noncomputable section
namespace WideDirectQueueTraceCm

open BitTape BitXCode BitTape.Packing
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open RelaxedTerminalReaderCm (rootReader root_eq)
open WideReachedQueueBookCm (reader Book outcome)
open WideReachedQueueExecCm (replies read_length)

set_option maxRecDepth 27000
set_option maxHeartbeats 6600000

variable {N : ℕ}

theorem additive (c : Mount N) (addrW W algCost occurrence i p : ℕ) (o : Outcome N Word) :
    WideAuxJobQueueCm.fee addrW i p (WideAuxSourceCm.mount c.field occurrence)
      (WideAuxSignedCm.output occurrence i p o) (WideDirectSourceCm.price c W algCost occurrence i p o)+2 =
    WideDirectDescentCm.price c W algCost+WideReachedQueueCapCm.overhead c addrW occurrence i p o := by
  unfold WideReachedQueueCapCm.overhead WideAuxJobQueueCm.fee WideDirectSourceCm.price WideAuxSignedCm.price Suspend.roundFee
  omega

theorem trace {W addrW : ℕ} {c : Mount N} (ready : WideDirectCoefficientCm.Ready c W) (algCost occurrence : ℕ)
    (reports : ∀ R,c.field.Active R → WideDirectDescentCm.reportUnit c W*
      LateInternalGatePrices.genus R.child≤algCost)
    (ps : List ℕ) (fits : ∀p∈ps,p.size≤W)
    (i : ℕ) (fair : Stream) {coins left : List Bool} {outs : List (Outcome N Word)}
    (covered : Draw.Covers fair 0 coins)
    (read : (reader c ps).read coins=some (outs,left)) :
    ∃ used work, coins=used++left ∧
      work≤ps.length*WideDirectDescentCm.price c W algCost+
        WideReachedQueueCapCm.administrative c addrW occurrence i ps ∧
      WideAuxJobQueueCm.Trace WideDirectSourceCm.block addrW (WideAuxSourceCm.mount c.field occurrence)
        i ps (replies occurrence i ps outs) fair used work := by
  induction ps generalizing i fair coins left outs with
  | nil =>
    have eq : ([],coins)=(outs,left) := Option.some.inj read
    have remain : coins=left := congrArg Prod.snd eq
    exact ⟨[],0,by simpa only [List.nil_append] using remain,Nat.zero_le _,.done i fair⟩
  | cons p ps ih =>
    rw [reader,Reader.execute_bind] at read
    cases head : (rootReader c p).read coins with
    | none => simp [head] at read
    | some pair =>
      obtain ⟨out,rest⟩ := pair
      simp only [head,SmallFactorStreamedTrials.read_map] at read
      unfold SmallFactorStreamedTrials.transform SmallFactorStreamedTrials.thenRead SmallFactorStreamedTrials.ret at read
      cases after : (reader c ps).read rest with
      | none => simp [after] at read
      | some pair =>
        obtain ⟨suffix,tail⟩ := pair
        rw [after] at read
        have eq : (out::suffix,tail)=(outs,left) := Option.some.inj read
        have eqOut : out::suffix=outs := congrArg Prod.fst eq
        have eqTail : tail=left := congrArg Prod.snd eq
        have source : c.top p coins=some (out,rest) := by simpa only [root_eq] using head
        have label := fits p List.mem_cons_self
        obtain ⟨used,used_eq,_,_⟩ := WideDirectDescentCm.run ready algCost reports p label source
        have all : Draw.Covers fair 0 (used++rest) := used_eq ▸ covered
        obtain ⟨first,afterCover⟩ := Draw.covers_append.mp all
        have restFair : Draw.Covers (Fair.drop used.length fair) 0 rest := by
          apply (Fair.covers_drop _ _ _ _).mpr
          simpa only [Nat.zero_add,Nat.add_zero] using afterCover
        obtain ⟨ts,work,rest_eq,tailBound,rest_trace⟩ :=
          ih (fun q hq=>fits q (List.mem_cons_of_mem _ hq)) (i+1) (Fair.drop used.length fair) restFair after
        have literal : c.top p (used++rest)=some (out,rest) := used_eq ▸ source
        obtain ⟨actual,same,ran⟩ := WideDirectSourceCm.run ready algCost reports occurrence i p label literal
        have coins_eq : used=actual := List.append_cancel_right same
        subst actual
        let fee := WideAuxJobQueueCm.fee addrW i p (WideAuxSourceCm.mount c.field occurrence)
          (WideAuxSignedCm.output occurrence i p out) (WideDirectSourceCm.price c W algCost occurrence i p out)
        have rootBound := WideReachedQueueCapCm.read_le
          (WideReachedQueueCapCm.overhead c addrW occurrence i p) (rootReader c p) head
        refine ⟨used++ts,fee+2+work,?_,?_,?_⟩
        · rw [used_eq,rest_eq,eqTail,List.append_assoc]
        · dsimp only [fee]
          rw [additive,List.length_cons,Nat.succ_mul,WideReachedQueueCapCm.administrative]
          omega
        · rw [←eqOut]
          exact .next ran first rest_trace

theorem book {W addrW : ℕ} {c : Mount N} (ready : WideDirectCoefficientCm.Ready c W) (algCost occurrence i : ℕ)
    (reports : ∀ R,c.field.Active R → WideDirectDescentCm.reportUnit c W*
      LateInternalGatePrices.genus R.child≤algCost)
    (ps : List ℕ) (fits : ∀p∈ps,p.size≤W) (fair : Stream) (b : Book c ps)
    (covered : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b)) :
    ∃ used left work, MainInternalFreshTape.toList _ b=used++left ∧
      (outcome c ps b).length=ps.length ∧
      work≤ps.length*WideDirectDescentCm.price c W algCost+
        WideReachedQueueCapCm.administrative c addrW occurrence i ps ∧
      WideAuxJobQueueCm.Trace WideDirectSourceCm.block addrW (WideAuxSourceCm.mount c.field occurrence)
        i ps (replies occurrence i ps (outcome c ps b)) fair used work := by
  obtain ⟨left,read⟩ := WideReachedQueueBookCm.book_read c ps b
  obtain ⟨used,work,eq,paid,raw⟩ := trace (addrW:=addrW) ready algCost occurrence reports ps fits i fair covered read
  exact ⟨used,left,work,eq,read_length c ps read,paid,raw⟩

end WideDirectQueueTraceCm

#print axioms WideDirectQueueTraceCm.book
