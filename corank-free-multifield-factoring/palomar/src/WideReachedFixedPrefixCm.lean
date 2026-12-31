/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedMainErasureCm
public import WideReachedLiteralExportCm
public import Batteries.Tactic.OpenPrivate
import all WideReachedMainErasureCm

public section

/-! Standalone reached wide prefix. The rule and certificate outputs
can be mounted by an independently owned later erasure stage. -/
noncomputable section
namespace WideReachedFixedPrefixCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width)
open RelaxedDispatchCm (Mount)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open PrivateCompletionDictionaryCm (frames)
open WideReachedQueueBookCm (Book reader outcome)
open WideReachedQueueArchiveCm (Item items certificates rules)
open WideReachedMainErasureCm
open private runQueue copyReplies copy_reached queueLink exportLink from WideReachedMainErasureCm

set_option maxRecDepth 35000
set_option maxHeartbeats 7200000
set_option synthInstance.maxSize 150000

abbrev Port := WideReachedMainErasureCm.Port
local instance : DecidableEq Port := Classical.decEq _

private def runExport := exportLink.subcall WideReachedLiteralExportCm.block

def block := runQueue.seq ((copyReplies.seq runExport).draw)

private theorem export_reached {N : ℕ} (q : Store Q Cell) (mask : Store M Cell) (xs : List (Item N))
    (B : ℕ) (fit : ∀ x∈xs,∀ form,x.room form≤B) :
    runExport.Exec (bank q (exportStart (batch Item.raw xs).reverse) mask) (bank q (exportEnd xs) mask)
      (WideReachedLiteralExportCm.fee xs B) :=
  exportLink.subrun (WideReachedLiteralExportCm.reached xs B fit)
    (m:=bank q (exportStart (batch Item.raw xs).reverse) mask) (s:=bank q (exportEnd xs) mask)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|_)) h; rfl; cases h; rfl)

@[expose] def exportFee {N : ℕ} (xs : List (Item N)) (B : ℕ) :=
  3*(batch Item.raw xs).length+4+1+WideReachedLiteralExportCm.fee xs B

@[expose] def cap {N : ℕ} (c : Mount N) (W algCost occurrence ordinal lo hi firstLo firstHi B K : ℕ)
    (main : List (Record N)) :=
  let ps := WideMainDemandCm.primes lo hi main
  let adr := (WideMainDemandCm.info lo hi main).u
  WideMainDemandCm.fee lo hi firstLo firstHi K main+1+
    (ps.length*RelaxedDescentCm.price c W algCost+WideReachedQueueCapCm.administrative c adr occurrence ordinal ps+1)+1+
    WideReachedQueueCapCm.maximum (fun outs=>exportFee (items occurrence ordinal ps outs) B) (reader c ps)

theorem reached {N W : ℕ} {c : Mount N} (ready : c.Ready W) (algCost occurrence ordinal : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (source : Store WideMainDemandCm.Base Cell) (main : List (Record N))
    (mask : Store WideQualifiedMaskCm.Port Cell) (lo hi firstLo firstHi B K : ℕ)
    (sourceMain : source CappedPrivateDescendantBatchCm.descendantPort=(batch (mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo hi)≤K) (count : main.length.size≤K)
    (fitMain : ∀ r∈main,width (mainFrame firstLo firstHi r)≤K ∧ Survey.wr (mainKeys lo hi r)≤K ∧ mainFee lo hi r≤K)
    (fits : ∀ p∈WideMainDemandCm.primes lo hi main,p.size≤W)
    (fair : Stream) (b : Book c (WideMainDemandCm.primes lo hi main))
    (cover : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b))
    (fitWide : ∀ x∈items occurrence ordinal (WideMainDemandCm.primes lo hi main)
      (outcome c (WideMainDemandCm.primes lo hi main) b),∀ form,x.room form≤B) :
    let ps := WideMainDemandCm.primes lo hi main
    let outs := outcome c ps b
    let xs := items occurrence ordinal ps outs
    let last := bank (queueEnd c source lo hi occurrence ordinal main xs) (exportEnd xs) mask
    ∃ used left work,
      MainInternalFreshTape.toList _ b=used++left ∧ Draw.Covers fair 0 used ∧ outs.length=ps.length ∧
      block.Exec (bank (queueStart c source lo hi occurrence ordinal) (exportStart []) mask)
        last used (WideMainDemandCm.fee lo hi firstLo firstHi K main+1+(work+1)+1+exportFee xs B) ∧
      block.Exec (bank (queueStart c source lo hi occurrence ordinal) (exportStart []) mask)
        last used (cap c W algCost occurrence ordinal lo hi firstLo firstHi B K main) ∧
      last replyPort=(batch Item.raw xs).reverse ∧
      last rulesPort=OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules xs) ∧
      last certPort=(frames (certificates xs)).reverse ∧ ∀ p,last (.inr (.inr p))=mask p := by
  intro ps outs xs last
  let q := queueEnd c source lo hi occurrence ordinal main xs
  let adr := (WideMainDemandCm.info lo hi main).u
  obtain ⟨used,left,work,eq,length,bound,trace⟩ := WideReachedQueueCapCm.book (addrW:=adr)
    ready algCost occurrence ordinal reports ps fits fair b cover
  obtain ⟨consumed,go⟩ := WideMainJobQueueCm.reached WideRelaxedAuxSourceCm.block source lo hi firstLo firstHi K ordinal
    main (WideAuxSourceCm.mount c.field occurrence) [] sourceMain ctx count fitMain trace
  simp only [List.append_nil] at go
  have archive : batch id (WideReachedQueueExecCm.replies occurrence ordinal ps outs)=batch Item.raw xs := by
    rw [←WideReachedQueueArchiveCm.raw_items]
    simp only [batch,List.flatMap_map,id_eq,xs]
  rw [archive] at go
  have queue := queueLink.drawRun go
    (m:=bank (queueStart c source lo hi occurrence ordinal) (exportStart []) mask)
    (s:=bank q (exportStart []) mask)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  have saved := copy_reached q mask xs rfl
  have printed := export_reached q mask xs B fitWide
  have run := queue.seq ((saved.seq printed).draw)
  rw [List.append_nil] at run
  obtain ⟨tail,read⟩ := WideReachedQueueBookCm.book_read c ps b
  have overhead := WideReachedQueueCapCm.read_le (fun os=>exportFee (items occurrence ordinal ps os) B) (reader c ps) read
  have bounded : WideMainDemandCm.fee lo hi firstLo firstHi K main+1+(work+1)+1+exportFee xs B ≤
      cap c W algCost occurrence ordinal lo hi firstLo firstHi B K main := by
    dsimp only [cap]
    change exportFee xs B ≤ _ at overhead
    dsimp only [ps,adr] at overhead bound
    omega
  exact ⟨used,left,work,eq,consumed,length,run,run.mono bounded,rfl,rfl,rfl,fun _=>rfl⟩

end WideReachedFixedPrefixCm

#print axioms WideReachedFixedPrefixCm.reached
