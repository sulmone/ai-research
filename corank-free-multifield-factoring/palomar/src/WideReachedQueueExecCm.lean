/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueBookCm
public import WideMainJobQueueCm

@[expose] public section

/-! Run the reached wide queue on one finite prefix and retain the
complete ordered replies, including explicit misses and factors. -/
noncomputable section
namespace WideReachedQueueExecCm

open BitTape BitXCode BitTape.Packing
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open RelaxedTerminalReaderCm (rootReader root_eq)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open TreeIO (width tape)
open WideReachedQueueBookCm (reader Book outcome)
open scoped Classical

set_option maxRecDepth 24500
set_option maxHeartbeats 7400000

variable {N : ℕ}

def replies (occurrence : ℕ) : ℕ → List ℕ → List (Outcome N Word) → List T
  | i,p::ps,o::os => WideAuxSignedCm.output occurrence i p o :: replies occurrence (i+1) ps os
  | _,_,_ => []

theorem read_length (c : Mount N) (ps : List ℕ) {coins tail : List Bool} {outs : List (Outcome N Word)}
    (read : (reader c ps).read coins=some (outs,tail)) : outs.length=ps.length := by
  induction ps generalizing coins tail outs with
  | nil =>
    have eq : []=outs := congrArg Prod.fst (Option.some.inj read)
    simp [←eq]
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
        obtain ⟨suffix,left⟩ := pair
        rw [after] at read
        have eq : (out::suffix,left)=(outs,tail) := Option.some.inj read
        have same : out::suffix=outs := congrArg Prod.fst eq
        rw [←same,List.length_cons,List.length_cons,ih after]

theorem trace {W addrW : ℕ} {c : Mount N} (ready : c.Ready W) (algCost occurrence : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*
      LateInternalGatePrices.genus R.child≤algCost)
    (ps : List ℕ) (fits : ∀p∈ps,p.size≤W)
    (i : ℕ) (fair : Stream) {coins left : List Bool} {outs : List (Outcome N Word)}
    (covered : Draw.Covers fair 0 coins)
    (read : (reader c ps).read coins=some (outs,left)) :
    ∃ used work, coins=used++left ∧
      WideRetimedMainQueueCm.Trace c addrW W algCost occurrence i ps (replies occurrence i ps outs) fair used work := by
  induction ps generalizing i fair coins left outs with
  | nil =>
    have eq : ([],coins)=(outs,left) := Option.some.inj read
    have remain : coins=left := congrArg Prod.snd eq
    exact ⟨[],0,by simpa only [List.nil_append] using remain,.done i fair⟩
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
        obtain ⟨used,used_eq,_,_⟩ := RelaxedDescentCm.run ready algCost reports p label source
        have all : Draw.Covers fair 0 (used++rest) := used_eq ▸ covered
        obtain ⟨first,afterCover⟩ := Draw.covers_append.mp all
        have restFair : Draw.Covers (Fair.drop used.length fair) 0 rest := by
          apply (Fair.covers_drop _ _ _ _).mpr
          simpa only [Nat.zero_add,Nat.add_zero] using afterCover
        obtain ⟨ts,work,rest_eq,rest_trace⟩ :=
          ih (fun q hq=>fits q (List.mem_cons_of_mem _ hq)) (i+1) (Fair.drop used.length fair) restFair after
        have literal : c.top p (used++rest)=some (out,rest) := used_eq ▸ source
        let fee := WideAuxJobQueueCm.fee addrW i p (WideAuxSourceCm.mount c.field occurrence)
          (WideAuxSignedCm.output occurrence i p out) (WideRelaxedAuxSourceCm.price c W algCost occurrence i p out)
        refine ⟨used++ts,fee+2+work,?_,?_⟩
        · rw [used_eq,rest_eq,eqTail,List.append_assoc]
        · rw [←eqOut]
          exact .next label literal first rest_trace

theorem book {W addrW : ℕ} {c : Mount N} (ready : c.Ready W) (algCost occurrence i : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*
      LateInternalGatePrices.genus R.child≤algCost)
    (ps : List ℕ) (fits : ∀p∈ps,p.size≤W) (fair : Stream) (b : Book c ps)
    (covered : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b)) :
    ∃ used left work, MainInternalFreshTape.toList _ b=used++left ∧
      (outcome c ps b).length=ps.length ∧
      WideAuxJobQueueCm.Trace WideRelaxedAuxSourceCm.block addrW (WideAuxSourceCm.mount c.field occurrence)
        i ps (replies occurrence i ps (outcome c ps b)) fair used work := by
  obtain ⟨left,read⟩ := WideReachedQueueBookCm.book_read c ps b
  obtain ⟨used,work,eq,raw⟩ := trace (addrW:=addrW) ready algCost occurrence reports ps fits i fair covered read
  exact ⟨used,left,work,eq,read_length c ps read,WideRetimedMainQueueCm.physical ready algCost occurrence reports raw⟩

theorem main {W : ℕ} {c : Mount N} (ready : c.Ready W) (algCost occurrence ordinal : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*
      LateInternalGatePrices.genus R.child≤algCost)
    (main : Store WideMainDemandCm.Base Cell)
    (lo hi firstLo firstHi M : ℕ) (rs : List (Record N)) (log : List Cell)
    (archive : main CappedPrivateDescendantBatchCm.descendantPort = (batch (mainFrame firstLo firstHi) rs).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo hi)≤M) (count : rs.length.size≤M)
    (shape : ∀ r∈rs,width (mainFrame firstLo firstHi r)≤M ∧
      Survey.wr (mainKeys lo hi r)≤M ∧ mainFee lo hi r≤M)
    (fits : ∀ p∈WideMainDemandCm.primes lo hi rs,p.size≤W)
    (fair : Stream) (b : Book c (WideMainDemandCm.primes lo hi rs))
    (covered : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b)) :
    let ps := WideMainDemandCm.primes lo hi rs
    let hdr := WideMainDemandCm.info lo hi rs
    let field := WideAuxSourceCm.mount c.field occurrence
    let out := outcome c ps b
    let before := WideMainDemandCm.bank main
      (WideDemandDictionaryCm.bank (tape (Survey.state (BandLowerDependenciesCm.bounds lo hi) 0 0)) [] [] []) []
    let after := WideMainDemandCm.bank main
      (WideDemandDictionaryCm.bank (tape hdr.h) (tape (num hdr.u)) [] []) []
    ∃ used left work,
      MainInternalFreshTape.toList _ b=used++left ∧ out.length=ps.length ∧ Draw.Covers fair 0 used ∧
      (WideMainJobQueueCm.block WideRelaxedAuxSourceCm.block).Exec
        (WideMainJobQueueCm.bank before (BitTape.Packing.Queue.place (WideAuxJobInputCm.context ordinal field) [] log))
        (WideMainJobQueueCm.bank after (BitTape.Packing.Queue.place (WideAuxJobInputCm.context (ordinal+ps.length) field) []
          ((batch id (replies occurrence ordinal ps out)).reverse++log))) used
        (WideMainDemandCm.fee lo hi firstLo firstHi M rs+1+(work+1)) := by
  intro ps hdr field out before after
  obtain ⟨used,left,work,eq,len,trace⟩ := book (addrW:=hdr.u) ready algCost occurrence ordinal reports ps fits fair b covered
  have hit := WideMainJobQueueCm.reached WideRelaxedAuxSourceCm.block main lo hi firstLo firstHi M ordinal
    rs field log archive ctx count shape trace
  exact ⟨used,left,work,eq,len,hit⟩

end WideReachedQueueExecCm

#print axioms WideReachedQueueExecCm.trace
#print axioms WideReachedQueueExecCm.main
