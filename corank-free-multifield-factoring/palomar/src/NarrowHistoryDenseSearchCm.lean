/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryDenseCleanCm

@[expose] public section

/-! Dispatch actual history windows and publish their target requests
before invoking the reached paid producer. Commit into the shared
history ports and hide the band-local scratch. -/
noncomputable section
namespace NarrowHistoryDenseSearchCm

open BitTape BitXCode BitTape.Packing
open CompactSourceTemplateCm (Window)
open BandTargetWindowFramesCm (windows)
open BandDemandTargetMountCm (keys)
open NarrowBandWindowRequestsCm (context jobs)
open NarrowHistoryDensePortsCm
open NarrowSourceRepliesCm (Item)
open LaterBandTargetLatchCm (latch)
open scoped Classical

set_option maxRecDepth 38800
set_option maxHeartbeats 8300000
set_option synthInstance.maxSize 130000

def queue (s : Store FreshSetupEntryCm.Tape Cell) (old ks : List Cell) (bad : Bool)
    (bulk : Store BulkMatchedOrdinaryCm.Tape Cell) (w : ℕ) (ps : List ℕ) : Store Commit Cell :=
  NarrowBandDenseCommitCm.bank (NarrowBandWindowRequestMountCm.pending bulk w ps)
    (NarrowBandCommitQueueCm.state s [] [] ks old bad)

def emptyBulk : Store BulkMatchedOrdinaryCm.Tape Cell := fun _=>[]

def armed (history : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (bulk : Store BulkMatchedOrdinaryCm.Tape Cell) (w : ℕ) (ps : List ℕ) (old ks : List Cell) (bad : Bool) :
    Store Tape Cell :=
  bank history (queue s old ks bad bulk w ps) (Walk.place [] (context w ps.length) [])

def prepare := ((injectHistory.subcall HistoryBandTargetsCm.block).seq rereadWidth).seq
  (requestLink.subcall NarrowBandWindowRequestMountCm.block)

def expanded (produce : Draw.Block Tape) :=
  ((prepare.draw.seq produce).seq (link.subcall (NarrowBandDenseCommitCm.block true)).draw).seq
    NarrowHistoryDenseCleanCm.block.draw

def callback (produce : Draw.Block Tape) : Draw.Block History := BitTape.Private.hide (expanded produce)

def dispatchPrice (historyWork w M : ℕ) (ts : List Window) :=
  historyWork+1+(3*(TreeIO.tape (num w)).length+4)+1+NarrowBandWindowRequestMountCm.price w M ts

set_option linter.unusedSimpArgs false in
private theorem requestInputs (h : Store History Cell) (w : ℕ) (ps : List ℕ) :
    let pair := NarrowBandWindowRequestMountCm.pending emptyBulk w ps
    let blank := NarrowBandWindowRequestMountCm.start h (NarrowBandWindowRequestMountCm.request pair [])
    ∀ p, blank p=setCtx (Block.fill Scratch h) (TreeIO.tape (num w)) (requestPort p) := by
  intro pair blank p
  rcases p with (p|(p|p))
  · simp [blank,NarrowBandWindowRequestMountCm.start,NarrowBandWindowRequestMountCm.bank,
      setCtx,pairCtxAt,requestPort,Block.fill]
  · rcases p with (((a|(b|(c|d)))|((e|f)|g))|j)
    all_goals try first | cases b | cases c | cases d | cases e | cases f | cases g | cases j
    all_goals
      simp [blank,pair,NarrowBandWindowRequestMountCm.start,NarrowBandWindowRequestMountCm.bank,
        NarrowBandWindowRequestMountCm.request,NarrowBandWindowRequestMountCm.queryAt,
        NarrowBandWindowRequestMountCm.pending,NarrowBandPairSupplyReadyCm.bank,
        NarrowBandPairSupplyReadyCm.pending,NarrowBandPairSupplyReadyCm.queryAt,NarrowBandTargetDenseMountCm.bank,
        NarrowBandPairSupplyCm.start,NarrowBandPairSupplyCm.parked,NarrowBandPairSupplyCm.bank,
        NarrowBandTargetLookupCm.start,BulkMarkedRadixCm.bank,Lookup.store,Merge.setup,Merge.bank,
        NarrowBandTargetDenseCm.bank,BulkMatchedSelectCm.bank,Walk.place,Walk.bank,
        emptyBulk,setCtx,pairCtxAt,pairCtx,requestPort,Block.fill]
  · cases p <;>
      simp [blank,NarrowBandWindowRequestMountCm.start,NarrowBandWindowRequestMountCm.bank,
        setCtx,pairCtxAt,pairCtx,requestPort,Block.fill,Walk.bank]

set_option linter.unusedSimpArgs false in
private theorem preparedAside (h : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (w : ℕ) (ps : List ℕ) (old ks : List Cell) (bad : Bool) (p : Tape) (off : requestLink.fromSlot p=none) :
    setCtx (Block.fill Scratch h) (TreeIO.tape (num w)) p=armed h s emptyBulk w ps old ks bad p := by
  rcases p with (p|((p|p)|p))
  · rw [requestLink.forward (.inl p) (.inl p) rfl] at off
    cases off
  · rw [requestLink.forward (.inr (.inl p)) (.inr (.inl (.inl p))) rfl] at off
    cases off
  · rcases p with (((((a|a)|⟨⟩)|⟨⟩)|⟨⟩)|(a|⟨⟩))
    all_goals
      simp [armed,queue,bank,pinned,commitPort,setCtx,pairCtxAt,pairCtx,Block.fill,
        NarrowBandDenseCommitCm.bank,NarrowBandCommitQueueCm.state,NarrowBandCommitQueueCm.bank,
        NarrowPairedLedgerCommitCm.state,PairedBandKeyCm.bank,PairedBandLedgerCm.bank,
        CorrectedArchiveLedgerAppendCm.bank,CompactSourcePlanCm.bank,Pair.setup,Walk.bank]
    all_goals cases a <;> rfl
  · rw [requestLink.forward (.inr (.inr p)) (.inr (.inr p)) rfl] at off
    cases off

theorem prepared (before h : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (band : Window) (requests : List (List ℕ)) (old ks : List Cell) (bad : Bool) (historyWork M : ℕ)
    (history : HistoryBandTargetsCm.block.Exec before h historyWork)
    (windowsActual : h historyWindows=CorrectedBandTargetQueueCm.queue (windows band (keys requests)))
    (widthActual : h NarrowBandWindowRequestMountCm.widthAt=TreeIO.tape (num (AnchorBandBody.codeWidth requests)))
    (bounds : NarrowBandHistoryRequestCm.fits band requests M) :
    prepare.Exec (Block.fill Scratch before)
      (armed h s emptyBulk (AnchorBandBody.codeWidth requests) (keys requests) old ks bad)
      (dispatchPrice historyWork (AnchorBandBody.codeWidth requests) M (windows band (keys requests))) := by
  let w := AnchorBandBody.codeWidth requests
  let ps := keys requests
  let pair := NarrowBandWindowRequestMountCm.pending emptyBulk w ps
  let initial : Store Tape Cell := Block.fill Scratch h
  have hist := injectHistory.subrun history (m:=Block.fill Scratch before) (s:=initial)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (p|_) no
      · rw [injectHistory.forward p (.inl p) rfl] at no
        cases no
      · rfl)
  have copiedWidth := widthCopied initial (TreeIO.tape (num w)) widthActual rfl
  have format := NarrowBandWindowRequestMountCm.demand h emptyBulk band requests M windowsActual widthActual bounds
  have fmt := requestLink.subrun format (m:=setCtx initial (TreeIO.tape (num w)))
    (s:=armed h s emptyBulk w ps old ks bad) (requestInputs h w ps)
    (by rintro (_|(_|_)) <;> rfl) (preparedAside h s w ps old ks bad)
  simpa only [prepare,dispatchPrice,w,ps,Nat.add_assoc] using (hist.seq copiedWidth).seq fmt

private theorem commitInputs (h : Store History Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (bulk : Store BulkMatchedOrdinaryCm.Tape Cell) (w : ℕ) (ps : List ℕ)
    (old ks : List Cell) (bad : Bool)
    (resident : ∀ p,h (historySetup p)=s p)
    (archived : h historyLedger=old) (keysRead : h historyKeys=ks) (failure : h historyFailure=latch bad) :
    ∀ p, queue s old ks bad bulk w ps p=armed h s bulk w ps old ks bad (commitPort p) := by
  rintro (_|(((((p|_)|⟨⟩)|⟨⟩)|⟨⟩)|(_|⟨⟩)))
  · rfl
  · exact (resident p).symm
  · rfl
  · exact archived.symm
  · rfl
  · exact keysRead.symm
  · rfl
  · exact failure.symm

theorem searched (produce : Draw.Block Tape) (before h : Store History Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (band : Window) (requests : List (List ℕ))
    (old ks new nextKeys : List Cell) (bad : Bool) (report : List Bool)
    (historyWork M : ℕ) (history : HistoryBandTargetsCm.block.Exec before h historyWork)
    (windowsActual : h historyWindows=CorrectedBandTargetQueueCm.queue (windows band (keys requests)))
    (widthActual : h NarrowBandWindowRequestMountCm.widthAt=TreeIO.tape (num (AnchorBandBody.codeWidth requests)))
    (bounds : NarrowBandHistoryRequestCm.fits band requests M)
    (resident : ∀ p,h (historySetup p)=s p) (archived : h historyLedger=old)
    (keysRead : h historyKeys=ks) (failure : h historyFailure=latch bad)
    (bulk : Store BulkMatchedOrdinaryCm.Tape Cell) {coins : List Bool} {work : ℕ}
    (made :
      let w := AnchorBandBody.codeWidth requests
      let ps := keys requests
      produce.Exec (armed h s emptyBulk w ps old ks bad) (armed h s bulk w ps old ks bad) coins work)
    {after : Store NarrowBandDenseCommitCm.Dense Cell} {joinWork commitWork : ℕ}
    (actual : List T)
    (joined :
      let w := AnchorBandBody.codeWidth requests
      let ps := keys requests
      NarrowBandPairSupplyReadyCm.block.Exec (NarrowBandWindowRequestMountCm.pending bulk w ps) after joinWork)
    (saved : after NarrowBandPairSupplyReadyCm.resultAt=batch id actual)
    (trace : NarrowBandCommitQueueCm.Trace s actual old new ks nextKeys report commitWork) :
    let w := AnchorBandBody.codeWidth requests
    let ps := keys requests
    let finalBad := bad || NarrowBandCommitQueueCm.missed report
    let committed := changeHistory h new nextKeys (latch finalBad) (h historyWindows) (h historyLive)
    let afterComm := bank committed
      (NarrowBandDenseCommitCm.bank after (NarrowBandCommitQueueCm.state s [] [] nextKeys new finalBad))
      (Walk.place [] (context w ps.length) [])
    let total := dispatchPrice historyWork w M (windows band ps)+1+work+1+
      (joinWork+1+(3*(batch id actual).length+4)+1+(commitWork+1))+1+NarrowHistoryDenseCleanCm.price afterComm
    (callback produce).Exec before (changeHistory h new nextKeys (latch finalBad) [] []) coins total := by
  intro w ps finalBad committed afterComm total
  have prep := prepared before h s band requests old ks bad historyWork M history windowsActual widthActual bounds
  have settled := NarrowBandDenseCommitCm.reached _ after actual joined saved trace true bad
  simp only [Bool.true_and] at settled
  have comm := commitRun settled (commitInputs h s bulk w ps old ks bad resident archived keysRead failure)
    (fun _=>rfl)
  have wiped := NarrowHistoryDenseCleanCm.reached afterComm
  have endState : NarrowHistoryDenseCleanCm.result afterComm=changeHistory h new nextKeys (latch finalBad) [] [] := by
    funext p
    change (if p=historyWindows ∨ p=historyLive then [] else committed p) =
      changeHistory h new nextKeys (latch finalBad) [] [] p
    by_cases a : p=historyWindows
    · subst p
      simp [changeHistory,historyWindows,historyLedger,historyKeys,historyFailure,
        NarrowBandWindowRequestMountCm.fromQueue,PrivateSeededPairedBandsCm.laterKeyPort,
        PrivateSeededPairedBandsCm.failurePort]
    · by_cases b : p=historyLive
      · subst p
        simp [changeHistory,historyWindows,historyLive,historyLedger,historyKeys,historyFailure,
          NarrowBandWindowRequestMountCm.fromQueue,PrivateSeededPairedBandsCm.laterKeyPort,
          PrivateSeededPairedBandsCm.failurePort]
      · simp [committed,changeHistory,a,b]
  rw [endState] at wiped
  apply BitTape.Private.hide_exec
  have ran := (((prep.draw.seq made).seq comm.draw).seq wiped.draw)
  simpa only [expanded,total,List.nil_append,List.append_nil,Nat.add_assoc] using ran

end NarrowHistoryDenseSearchCm

#print axioms NarrowHistoryDenseSearchCm.prepared
#print axioms NarrowHistoryDenseSearchCm.searched
