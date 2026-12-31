/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueCapCm
public import WideReachedQueueCoverageCm
public import WideReachedErasureMountCm

public section

/-! The reached Main queue feeds the qualified erasure mask on the
same machine and fair cursor. Raw replies, wide rules, and certificates
are all available at their original tape identities. -/
noncomputable section
namespace WideReachedMainErasureCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width tape)
open CappedPrivateDescendantDemandCm (Record requests)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open RelaxedDispatchCm (Mount)
open WideReachedQueueBookCm (Book reader outcome foundFactor)
open WideReachedQueueArchiveCm (Item items certificates rules)
open PrivateCompletionDictionaryCm (ReachedTag frames)
open WideReachedErasureMountCm (selected)
open RelaxedTerminalReaderCm (rootReader)
open MainInternalDepthFirst (budgetScale)
open ReachedProductMeanDraft (avg)
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 150000

abbrev Q := WideMainJobQueueCm.Port
abbrev E := WideReachedQueueExportCm.Port
abbrev M := WideQualifiedMaskCm.Port
abbrev Port := Q ⊕ (E ⊕ M)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (q : Store Q Cell) (e : Store E Cell) (m : Store M Cell) : Store Port Cell :=
  Sum.elim q (Sum.elim e m)

@[expose] def replyPort : Port := .inl WideMainJobQueueCm.replyPort
@[expose] def archivePort : Port := .inr (.inl (.inl .out))
@[expose] def rulesPort : Port := .inr (.inl WideReachedQueueExportCm.rulesPort)
@[expose] def certPort : Port := .inr (.inl WideReachedQueueExportCm.certPort)
@[expose] def maskPort : Port := .inr (.inr WideQualifiedMaskCm.maskPort)
@[expose] def countPort : Port := .inr (.inr WideQualifiedMaskCm.countPort)

private def queueLink : Link Q Port where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def exportLink : Link E Port where
  toSlot p := some (.inr (.inl p))
  fromSlot | .inr (.inl p) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def maskLink : Link WideReachedErasureMountCm.Port Port where
  toSlot p := some (.inr p)
  fromSlot | .inr p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def copyReplies := Block.copy replyPort archivePort (by nofun)
private def runQueue := queueLink.drawSub (WideMainJobQueueCm.block WideRelaxedAuxSourceCm.block)
private def runExport (N : ℕ) := exportLink.subcall (WideReachedQueueExportCm.block N)
private def useMask := maskLink.subcall WideReachedErasureMountCm.block

def block (N : ℕ) := runQueue.seq (((copyReplies.seq (runExport N)).seq useMask).draw)

@[expose] def exportStart (xs : List Cell) :=
  WideReachedQueueExportCm.bank (Walk.place [] T.nil xs) (Walk.place [] T.nil [])

@[expose] def exportEnd {N : ℕ} (xs : List (Item N)) :=
  WideReachedQueueExportCm.bank
    (Walk.place (OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules xs)) T.nil [])
    (Walk.place [] T.nil (frames (certificates xs)).reverse)

@[expose] def tailFee {N : ℕ} {valid : ℕ→T→Prop} (lower firstLo firstHi w room erasureRoom : ℕ)
    (main : List (Record N)) (xs : List (Item N)) (narrow : List (ReachedTag valid)) (report : List Bool) :=
  3*(batch Item.raw xs).length+4 + 1 + WideReachedQueueExportCm.fee xs room + 1 +
    WideReachedErasureMountCm.fee lower firstLo firstHi w erasureRoom main xs narrow report

@[expose] def queueStart {N : ℕ} (c : Mount N) (source : Store WideMainDemandCm.Base Cell)
    (lo hi occurrence ordinal : ℕ) :=
  WideMainJobQueueCm.bank
    (WideMainDemandCm.bank source
      (WideDemandDictionaryCm.bank (tape (Survey.state (BandLowerDependenciesCm.bounds lo hi) 0 0)) [] [] []) [])
    (BitTape.Packing.Queue.place (WideAuxJobInputCm.context ordinal (WideAuxSourceCm.mount c.field occurrence)) [] [])

@[expose] def queueEnd {N : ℕ} (c : Mount N) (source : Store WideMainDemandCm.Base Cell)
    (lo hi occurrence ordinal : ℕ) (main : List (Record N)) (xs : List (Item N)) :=
  let hdr := WideMainDemandCm.info lo hi main
  WideMainJobQueueCm.bank
    (WideMainDemandCm.bank source (WideDemandDictionaryCm.bank (tape hdr.h) (tape (num hdr.u)) [] []) [])
    (BitTape.Packing.Queue.place
      (WideAuxJobInputCm.context (ordinal+(WideMainDemandCm.primes lo hi main).length)
        (WideAuxSourceCm.mount c.field occurrence)) [] (batch Item.raw xs).reverse)

private theorem copy_reached {N : ℕ} (q : Store Q Cell) (mask : Store M Cell) (xs : List (Item N))
    (read : q WideMainJobQueueCm.replyPort=(batch Item.raw xs).reverse) :
    copyReplies.Exec (bank q (exportStart []) mask) (bank q (exportStart (batch Item.raw xs).reverse) mask)
      (3*(batch Item.raw xs).length+4) := by
  have copied := Block.copy_exec replyPort archivePort (by nofun)
    (m:=bank q (exportStart []) mask) (s:=bank q (exportStart (batch Item.raw xs).reverse) mask)
    (a:=(batch Item.raw xs).reverse) read rfl rfl (by
      rintro (_|(((p|_)|_))) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl
      · rfl)
  simpa only [copyReplies,List.length_reverse] using copied

private theorem export_reached {N : ℕ} (q : Store Q Cell) (mask : Store M Cell) (xs : List (Item N))
    (B : ℕ) (fit : ∀ x∈xs,∀ form,x.room form≤B) :
    (runExport N).Exec (bank q (exportStart (batch Item.raw xs).reverse) mask) (bank q (exportEnd xs) mask)
      (WideReachedQueueExportCm.fee xs B) := by
  exact exportLink.subrun (WideReachedQueueExportCm.reached xs B fit)
    (m:=bank q (exportStart (batch Item.raw xs).reverse) mask) (s:=bank q (exportEnd xs) mask)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|_)) h; rfl; cases h; rfl)

theorem covered_book {N : ℕ} (c : Mount N) (lo hi occurrence ordinal : ℕ) (main : List (Record N))
    (narrow : List PrivateCompletionMaskCm.Certificate) (report : List Bool)
    (clear : ¬LaterBandTargetLatchCm.missed report)
    (debit : ∀ p∈WideMainDemandCm.primes lo hi main,
      (rootReader c p).mean WideReachedTreeDebitCm.failure≤1/(budgetScale N:ℝ)) :
    let ps := WideMainDemandCm.primes lo hi main
    avg (fun b : Book c ps=>
      let out := outcome c ps b
      let cs := WideCompletionGateCm.qualified report (certificates (items occurrence ordinal ps out)) narrow
      if (∃ p∈ps,PrivateCompletionMaskCm.covered cs p=false) ∧ ¬foundFactor out then (1:ℝ) else 0)≤
      (ps.length:ℝ)/(budgetScale N:ℝ) := by
  intro ps
  apply le_trans _ (WideReachedQueueBookCm.book_misses c ps debit)
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro b _
  dsimp only
  split
  · rename_i missing
    rw [ite_eq_left]
    constructor
    · apply Nat.pos_of_ne_zero
      intro all
      obtain ⟨tail,read⟩ := WideReachedQueueBookCm.book_read c ps b
      have len := WideReachedQueueExecCm.read_length c ps read
      obtain ⟨p,mem,bad⟩ := missing.1
      have done := WideReachedQueueCoverageCm.qualified_target occurrence ordinal ps
        (outcome c ps b) len all narrow report clear p mem
      rw [bad] at done
      exact Bool.noConfusion done
    · exact missing.2
  · split <;> norm_num

theorem reached {N W : ℕ} {c : Mount N} (ready : c.Ready W) (algCost occurrence ordinal : ℕ)
    (reports : ∀ R,c.field.Active R → RelaxedDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    {valid : ℕ→T→Prop} (band : Store LiveDescendantRadixMaskCm.Live Cell) (source : Store WideMainDemandCm.Base Cell)
    (main : List (Record N)) (narrow : List (ReachedTag valid)) (report : List Bool) (lo hi lower firstLo firstHi w B K : ℕ)
    (readMain : band (.inl (.inl CappedPrivateFirstBandCm.ledger))=(batch (mainFrame firstLo firstHi) main).reverse)
    (sourceMain : source CappedPrivateDescendantBatchCm.descendantPort=(batch (mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo hi)≤K) (count : main.length.size≤K)
    (fitMain : ∀ r∈main,width (mainFrame firstLo firstHi r)≤K ∧ Survey.wr (mainKeys lo hi r)≤K ∧ mainFee lo hi r≤K)
    (fits : ∀ p∈WideMainDemandCm.primes lo hi main,p.size≤W)
    (erasureCtx : width (BandLowerDependenciesCm.bounds lower (FifthOwnRationalPopulation.rationalCutoff N))≤K)
    (fitErasure : ∀ r∈main,width (mainFrame firstLo firstHi r)≤K ∧
      Survey.wr (mainKeys lower (FifthOwnRationalPopulation.rationalCutoff N) r)≤K ∧
      mainFee lower (FifthOwnRationalPopulation.rationalCutoff N) r≤K)
    (time : 30≤K)
    (rowWidth : Survey.largest (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main)≤w) (numericWidth : w≤K)
    (keyFit : ∀ k∈PrivateRadixQueriesCm.keys (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0,k<2^w)
    (ticketFit : (PrivateRadixQueriesCm.keys (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0).length≤2^w)
    (fair : Stream) (b : Book c (WideMainDemandCm.primes lo hi main))
    (cover : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b))
    (fitWide : ∀ x∈items occurrence ordinal (WideMainDemandCm.primes lo hi main)
      (outcome c (WideMainDemandCm.primes lo hi main) b),∀ form,x.room form≤B)
    (certFit : ∀ v∈selected (items occurrence ordinal (WideMainDemandCm.primes lo hi main)
      (outcome c (WideMainDemandCm.primes lo hi main) b)) narrow report,
      PrivateRadixQueriesCm.primeKey v.1<2^w ∧ width (PrivateCompletionDictionaryCm.record v)≤K) :
    let ps := WideMainDemandCm.primes lo hi main
    let outs := outcome c ps b
    let xs := items occurrence ordinal ps outs
    let adr := (WideMainDemandCm.info lo hi main).u
    let clean := SuccessfulDescendantMaskCm.mask main (selected xs narrow report) lower (FifthOwnRationalPopulation.rationalCutoff N)
    ∃ used left work output,
      MainInternalFreshTape.toList _ b=used++left ∧ Draw.Covers fair 0 used ∧
      outs.length=ps.length ∧
      work≤ps.length*RelaxedDescentCm.price c W algCost+WideReachedQueueCapCm.administrative c adr occurrence ordinal ps ∧
      (block N).Exec
        (bank (queueStart c source lo hi occurrence ordinal) (exportStart [])
          (WideReachedErasureMountCm.start band source N lower w narrow report))
        (bank (queueEnd c source lo hi occurrence ordinal main xs) (exportEnd xs) output) used
        (WideMainDemandCm.fee lo hi firstLo firstHi K main+1+(work+1)+1+
          tailFee lower firstLo firstHi w B K main xs narrow report) ∧
      output WideQualifiedMaskCm.maskPort=bits clean ∧ output WideQualifiedMaskCm.countPort=Compact.bin (clean.count true) := by
  intro ps outs xs adr clean
  let q := queueEnd c source lo hi occurrence ordinal main xs
  let e := exportEnd xs
  let m := WideReachedErasureMountCm.start band source N lower w narrow report
  obtain ⟨used,left,work,eq,length,bound,trace⟩ := WideReachedQueueCapCm.book (addrW:=adr)
    ready algCost occurrence ordinal reports ps fits fair b cover
  obtain ⟨consumed,go⟩ := WideMainJobQueueCm.reached WideRelaxedAuxSourceCm.block source lo hi firstLo firstHi K ordinal
    main (WideAuxSourceCm.mount c.field occurrence) [] sourceMain ctx count fitMain trace
  simp only [List.append_nil] at go
  have archive : batch id (WideReachedQueueExecCm.replies occurrence ordinal ps outs)=batch Item.raw xs := by
    rw [←WideReachedQueueArchiveCm.raw_items]
    simp only [batch,List.flatMap_map,id_eq,xs]
  rw [archive] at go
  have qRun := queueLink.drawRun go
    (m:=bank (queueStart c source lo hi occurrence ordinal) (exportStart []) m) (s:=bank q (exportStart []) m)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  have saved := copy_reached q m xs rfl
  have printed := export_reached q m xs B fitWide
  obtain ⟨output,erased,mask,counted⟩ := WideReachedErasureMountCm.reached band source main xs e rfl narrow report
    lower firstLo firstHi w K readMain sourceMain erasureCtx count fitErasure time rowWidth numericWidth keyFit ticketFit certFit
  have erasure := maskLink.subrun erased (m:=bank q e m) (s:=bank q e output)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; rfl; cases h)
  have run := qRun.seq (((saved.seq printed).seq erasure).draw)
  rw [List.append_nil] at run
  exact ⟨used,left,work,output,eq,consumed,length,bound,run,mask,counted⟩

end WideReachedMainErasureCm

#print axioms WideReachedMainErasureCm.covered_book
#print axioms WideReachedMainErasureCm.reached
