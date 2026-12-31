/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5Cm
public import Batteries.Tactic.OpenPrivate
import all CofinalNarrowWideStageCm
public import NarrowWideDirectRecoveryCm
import all WideEnumeratedReachedPrefixCm
import all WideReachedMainErasureCm
import all WideReachedFixedPrefixCm
import all Wave3GConcreteGoldenNarrowPlanBridgeCm
import all CofinalWinningPostNarrowCm
import all CofinalWinningDriverCm
import all WideMainJobQueueCm
import all WideDirectSourceCm
import all WideDirectFixedPrefixCm
import all NarrowWideDirectRecoveryCm
import all AuxiliaryFromPlanCm
import all BoundedBatchCm
import all CompactFactorReturnCm
import all CompactSourceTemplateCm

@[expose] public section

/-! Section 5b of `TopHelperCm`:
1. `wideRun_exact_split_afterMain`: proves `afterMain = cWideRef ++ midN` and `wideRun.Exec`
   on `bookOfAfterMain` via `drawBlock_exec_coins_unique`.
2. `reconstructOriginal_length_eq` & `reconstructOriginal_map_idx_ans`: exact length and
   record preservation for `reconstructOriginal`.
3. `adaptiveNarrowReader_report_len_eq_multis_of_no_miss`: proves
   `narSum.report.length = (narSum.firstMulti ++ narSum.laterMulti).length` whenever
   `missed narSum.report = false`.
4. `bandCertEvidence_multi_bounds` & `narBands_of_forall2`: proves `hNarTotal`,
   `hNarBandsFirst`, and `hNarBandsLater` directly from `List.Forall₂ BandCertEvidence`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5bCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open RoughInitializedSetupPacket (Accepted)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record)
open InitialMainSignedLedgerCm (ReachedRow)
open CorrectedRuntimeBandQueueCm (Job)
open LaterBandTargetLatchCm (missed latch)
open ReachedNarrowMultiRuleFramesCm (Multi)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open NativeMixedLedger (Family FieldSlot slotID)
open Wave3GConcreteOpeningWiringCm (nGrp MGrp)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut golden_stage3_wideRun_from_billed)
open Wave3GConcreteGoldenStage3InstCm (wideRates)
open Wave3GConcreteGoldenWideExecBridgeCm
  (bookOfAfterMain bookOfAfterMain_spec toList_tapeOfList_eq_take
   mWideOfPrep mWideOfPrep_end mWideOfPrep_other)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut assembleNarrowAfterWide)
open Wave3GConcreteGoldenOddNarrowLossCm
  (dfltBandReadOut singleBandShellReader singleBandShellReader_read_iff)
open Wave3GConcreteGoldenAdaptiveNarrowCm
  (readAdaptiveBandsFrom adaptiveNarrowOfStep concreteAdaptiveBandStep adaptiveNarrowReader
   reader_read_append)
open Wave3GConcreteGoldenNarrowPlanBridgeCm
  (BandCertEvidence assembleShiftedBandReadOut ShiftedBandPlanBundle)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5Cm

open private recovery from CofinalNarrowWideStageCm
open NarrowWideDirectRecoveryCm (wide)
open private prefixLink from WideEnumeratedReachedPrefixCm
open private copyReplies copy_reached queueLink from WideReachedMainErasureCm
open private runExport export_reached from WideReachedFixedPrefixCm
open private slotMulti mkBulkJobs from Wave3GConcreteGoldenNarrowPlanBridgeCm

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq CofinalWinningDriverCm.Tape := Classical.decEq _

/-! ### Section 5b.1. Exact Post-Main Coin Split for `wideRun` -/

/-- Exact coin-prefix split for `wideRun` on `bookOfAfterMain`:
when `(reader c ps).read afterMain = some (wideOuts, midN)` with `depth ≤ afterMain.length`
and `Draw.Covers fairWide 0 afterMain`, the `cWideRef` returned by `golden_stage3_wideRun_from_billed`
satisfies `afterMain = cWideRef ++ midN`! -/
theorem wideRun_exact_split_afterMain
    (r : WideAuxNumericScheduleCm.Rates) (q : ProbePlanNumbersCm.Query)
    (x : WideReachedContextCodecCm.Input) (u : T)
    (wideStore : Store WideDirectContextWireCm.Wide Cell)
    (geometry : wideStore WideDirectContextWireCm.geometryAt =
      tape (WideDirectContextBlockCm.payload x u))
    (archive : wideStore WideDirectContextWireCm.rowsAt =
      tape (WideReachedResidentRowCm.entry x.row))
    (ready : WideDirectCoefficientCm.Ready (WideDirectContextBlockCm.mounted r x)
      (CofinalWideResidentGeometryCm.physical r ⟨x, rfl⟩))
    (paid : ∀ R, (WideDirectContextBlockCm.mounted r x).field.Active R →
      WideDirectDescentCm.reportUnit (WideDirectContextBlockCm.mounted r x)
        (CofinalWideResidentGeometryCm.physical r ⟨x, rfl⟩) *
        LateInternalGatePrices.genus R.child ≤
      CofinalWideResidentGeometryCm.reports r (⟨x, rfl⟩ : CofinalWideResidentGeometryCm.Reached x.row.N))
    (sourceWide : Store WideMainDemandCm.Base Cell) (main : List (Record x.row.N))
    (mask : Store WideQualifiedMaskCm.Port Cell) (lo hi firstLo firstHi K : ℕ)
    (stock : hi ≤ FifthOwnRationalPopulation.rationalCutoff x.row.N)
    (sourceMain : sourceWide CappedPrivateDescendantBatchCm.descendantPort =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo hi) ≤ K)
    (count : main.length.size ≤ K)
    (fitMain : ∀ a ∈ main,
      width (HistoryDemandSurveyCm.mainFrame firstLo firstHi a) ≤ K ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lo hi a) ≤ K ∧
      HistoryDemandSurveyCm.mainFee lo hi a ≤ K)
    (fair : Stream) (afterMain midN : List Bool) (wideOuts : List (Outcome x.row.N Word))
    (hDepthLe : (WideReachedQueueBookCm.reader (WideDirectContextBlockCm.mounted r x)
      (WideMainDemandCm.primes lo hi main)).depth ≤ afterMain.length)
    (hCovAfter : Draw.Covers fair 0 afterMain)
    (hWideRead : (WideReachedQueueBookCm.reader (WideDirectContextBlockCm.mounted r x)
      (WideMainDemandCm.primes lo hi main)).read afterMain = some (wideOuts, midN))
    (mPrep mWide : Store CofinalWinningDriverCm.Tape Cell)
    (hStart : ∀ i,
      (WideEnumeratedReachedPrefixCm.bank
        (WideEnumeratedContextWireCm.start wideStore x (WideEnumeratedContextWireCm.saved q r))
        (WideEnumeratedReachedPrefixCm.vacant
          (WideReachedMainErasureCm.bank
            (WideReachedMainErasureCm.queueStart (WideDirectContextBlockCm.mounted r x)
              sourceWide lo hi x.row.occurrence x.row.ordinal)
            (WideReachedMainErasureCm.exportStart []) mask))) i =
      mPrep (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))))
    (hEnd : ∀ i,
      (WideEnumeratedReachedPrefixCm.bank
        (WideEnumeratedContextWireCm.done r wideStore x (WideEnumeratedContextWireCm.saved q r))
        (WideReachedMainErasureCm.bank
          (WideReachedMainErasureCm.queueEnd (WideDirectContextBlockCm.mounted r x)
            sourceWide lo hi x.row.occurrence x.row.ordinal main
            (WideReachedQueueArchiveCm.items x.row.occurrence x.row.ordinal
              (WideMainDemandCm.primes lo hi main)
              (WideReachedQueueBookCm.outcome (WideDirectContextBlockCm.mounted r x)
                (WideMainDemandCm.primes lo hi main)
                (bookOfAfterMain (WideDirectContextBlockCm.mounted r x)
                  (WideMainDemandCm.primes lo hi main) afterMain))))
          (WideReachedMainErasureCm.exportEnd
            (WideReachedQueueArchiveCm.items x.row.occurrence x.row.ordinal
              (WideMainDemandCm.primes lo hi main)
              (WideReachedQueueBookCm.outcome (WideDirectContextBlockCm.mounted r x)
                (WideMainDemandCm.primes lo hi main)
                (bookOfAfterMain (WideDirectContextBlockCm.mounted r x)
                  (WideMainDemandCm.primes lo hi main) afterMain))))
          mask)) i =
      mWide (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))))
    (hOther : ∀ p,
      (∀ i, p ≠ CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) →
      mPrep p = mWide p) :
    let c := WideDirectContextBlockCm.mounted r x
    let ps := WideMainDemandCm.primes lo hi main
    let bookWide := bookOfAfterMain c ps afterMain
    ∃ cWideRef leftWideRef,
      MainInternalFreshTape.toList _ bookWide = cWideRef ++ leftWideRef ∧
      afterMain = cWideRef ++ midN ∧
      Draw.Covers fair 0 (MainInternalFreshTape.toList _ bookWide) ∧
      Draw.Covers fair 0 cWideRef ∧
      WideReachedQueueBookCm.outcome c ps bookWide = wideOuts ∧
      CofinalWinningPostNarrowCm.wideRun.Exec mPrep mWide cWideRef
        (CofinalWideSharpPrefixRateCm.price r q ⟨x, rfl⟩ u lo hi firstLo firstHi K main) := by
  intro c ps bookWide
  obtain ⟨hCovBook, hOutEq⟩ :=
    bookOfAfterMain_spec c ps fair afterMain midN wideOuts hDepthLe hCovAfter hWideRead
  obtain ⟨cWideRef, leftWideRef, hSplit, hCovW, hWideExec⟩ :=
    golden_stage3_wideRun_from_billed r q x u wideStore geometry archive ready paid
      sourceWide main mask lo hi firstLo firstHi K stock sourceMain ctx count fitMain
      fair bookWide hCovBook mPrep mWide hStart hEnd hOther
  -- Build a second `WideEnumeratedReachedPrefixCm.block.Exec` directly from `WideReachedQueueBookCm.book_read`
  -- so `drawBlock_exec_coins_unique` identifies `cWideRef = usedT` and `leftWideRef = leftB`!
  obtain ⟨leftB, hBookR⟩ := WideReachedQueueBookCm.book_read c ps bookWide
  let z : CofinalWideResidentGeometryCm.Reached x.row.N := ⟨x, rfl⟩
  let W := CofinalWideResidentGeometryCm.physical r z
  let B := CofinalWideResidentGeometryCm.room r z ps.length
  let alg := CofinalWideResidentGeometryCm.reports r z
  have fits : ∀ p ∈ ps, p.size ≤ W := fun _ key => CofinalWideSharpPrefixRateCm.stockFit r z main stock key
  let adr := (WideMainDemandCm.info lo hi main).u
  obtain ⟨usedT, workT, hEqT, _, hTraceT⟩ :=
    WideDirectQueueTraceCm.trace (addrW := adr) ready alg x.row.occurrence paid ps fits
      x.row.ordinal fair hCovBook hBookR
  obtain ⟨_, hGoT⟩ := WideMainJobQueueCm.reached WideDirectSourceCm.block sourceWide lo hi firstLo firstHi K
    x.row.ordinal main (WideAuxSourceCm.mount c.field x.row.occurrence) [] sourceMain ctx count fitMain hTraceT
  simp only [List.append_nil] at hGoT
  let xs := WideReachedQueueArchiveCm.items x.row.occurrence x.row.ordinal ps
    (WideReachedQueueBookCm.outcome c ps bookWide)
  have hArchive : batch id (WideReachedQueueExecCm.replies x.row.occurrence x.row.ordinal ps
      (WideReachedQueueBookCm.outcome c ps bookWide)) = batch WideReachedQueueArchiveCm.Item.raw xs := by
    rw [← WideReachedQueueArchiveCm.raw_items]
    simp only [batch, List.flatMap_map, id_eq, xs]
  rw [hArchive] at hGoT
  let before := WideReachedMainErasureCm.bank
    (WideReachedMainErasureCm.queueStart c sourceWide lo hi x.row.occurrence x.row.ordinal)
    (WideReachedMainErasureCm.exportStart []) mask
  let qEnd := WideReachedMainErasureCm.queueEnd c sourceWide lo hi x.row.occurrence x.row.ordinal main xs
  let after := WideReachedMainErasureCm.bank qEnd (WideReachedMainErasureCm.exportEnd xs) mask
  have hQRun := queueLink.drawRun hGoT
    (m := before) (s := WideReachedMainErasureCm.bank qEnd (WideReachedMainErasureCm.exportStart []) mask)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h; cases h; rfl)
  have hCopy := copy_reached qEnd mask xs rfl
  have hArchRoom := WideDirectArchiveRoomsCm.book ready alg B x.row.occurrence paid
    (show W ≤ B by dsimp only [B, CofinalWideResidentGeometryCm.room]; omega)
    (show 2 ≤ B by dsimp only [B, CofinalWideResidentGeometryCm.room]; omega)
    (show x.row.occurrence.size ≤ B by dsimp only [B, CofinalWideResidentGeometryCm.room, z]; omega)
    (show WideDirectDescentCm.area (WideDirectContextBlockCm.mounted r x) W
        (WideDirectDescentCm.depth (WideDirectContextBlockCm.mounted r x)) ≤ B by
      change WideDirectDescentCm.area (CofinalWideResidentGeometryCm.config r z) W
        (WideDirectDescentCm.depth (CofinalWideResidentGeometryCm.config r z)) ≤ B
      dsimp only [B, CofinalWideResidentGeometryCm.room, W]; omega)
    ps fits x.row.ordinal
    (show (x.row.ordinal + ps.length).size ≤ B by dsimp only [B, CofinalWideResidentGeometryCm.room, z]; omega)
    bookWide
  have hExp := export_reached qEnd mask xs (WideDirectArchiveRoomsCm.room B) hArchRoom
  have hFixRun := hQRun.seq ((hCopy.seq hExp).draw)
  rw [List.append_nil] at hFixRun
  let plan := WideEnumeratedContextWireCm.saved q r
  let startB := WideEnumeratedReachedPrefixCm.bank
    (WideEnumeratedContextWireCm.start wideStore x plan) (WideEnumeratedReachedPrefixCm.vacant before)
  let midB := WideEnumeratedReachedPrefixCm.bank
    (WideEnumeratedContextWireCm.done r wideStore x plan) before
  let lastB := WideEnumeratedReachedPrefixCm.bank
    (WideEnumeratedContextWireCm.done r wideStore x plan) after
  have hPrepB := WideEnumeratedReachedPrefixCm.prepared r q x u wideStore before geometry archive rfl
  have hPrefRun := prefixLink.drawRun hFixRun (m := midB) (s := lastB)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | i) off
      · rfl
      · cases (off.symm.trans (prefixLink.forward i (.inr i) rfl)))
  have hExec2 := hPrepB.draw.seq hPrefRun
  rw [List.nil_append] at hExec2
  have hExec1 := drawSub_exec_proj wide WideEnumeratedReachedPrefixCm.block
    (drawSub_exec_proj recovery _ (drawSub_exec_proj CofinalWinningDriverCm.finish _ hWideExec))
  have hStartEq : wide.get (recovery.get (CofinalWinningDriverCm.finish.get mPrep)) = startB := by
    funext i; exact (hStart i).symm
  rw [hStartEq] at hExec1
  have hCoinsEq : cWideRef = usedT :=
    drawBlock_exec_coins_unique WideEnumeratedReachedPrefixCm.block hExec1 hExec2 hSplit hEqT
  have hLeftEq : leftWideRef = leftB := by
    have hBoth : cWideRef ++ leftWideRef = cWideRef ++ leftB := hSplit.symm.trans (hCoinsEq ▸ hEqT)
    exact List.append_cancel_left hBoth
  have hToList : MainInternalFreshTape.toList _ bookWide =
      afterMain.take (WideReachedQueueBookCm.reader c ps).depth :=
    toList_tapeOfList_eq_take (WideReachedQueueBookCm.reader c ps).depth afterMain hDepthLe
  have hAfterEq : afterMain = (cWideRef ++ leftB) ++ afterMain.drop (WideReachedQueueBookCm.reader c ps).depth := by
    rw [← hLeftEq, ← hSplit, hToList, List.take_append_drop]
  have hBookR' : (WideReachedQueueBookCm.reader c ps).read (cWideRef ++ leftB) = some (wideOuts, leftB) := by
    have h1 := hBookR
    rw [hSplit, hLeftEq, hOutEq] at h1
    exact h1
  have hAppRead := reader_read_append (WideReachedQueueBookCm.reader c ps)
    (cWideRef ++ leftB) leftB (afterMain.drop (WideReachedQueueBookCm.reader c ps).depth)
    wideOuts hBookR'
  rw [← hAfterEq] at hAppRead
  have hMidEq : midN = leftB ++ afterMain.drop (WideReachedQueueBookCm.reader c ps).depth :=
    (Prod.mk.inj (Option.some.inj (hWideRead.symm.trans hAppRead))).2
  have hAfterSplit : afterMain = cWideRef ++ midN := by
    rw [hMidEq, ← List.append_assoc, ← hAfterEq]
  exact ⟨cWideRef, leftWideRef, hSplit, hAfterSplit, hCovBook, hCovW, hOutEq, hWideExec⟩

/-! ### Section 5b.2. `reconstructOriginal` Exact Length & Record Preservation -/

theorem reconstructOriginal_length_eq {N : ℕ}
    (rows : List (Row N)) (mainRecs : List (Record N))
    (hIdxLt : ∀ rec ∈ mainRecs, rec.1 < rows.length) :
    (reconstructOriginal rows mainRecs).length = mainRecs.length := by
  unfold reconstructOriginal
  induction mainRecs with
  | nil => rfl
  | cons rec tl ih =>
    have hLt := hIdxLt rec List.mem_cons_self
    simp only [List.filterMap_cons, List.getElem?_eq_getElem hLt, Option.map_some, List.length_cons]
    exact congrArg Nat.succ (ih fun r hr => hIdxLt r (List.mem_cons_of_mem _ hr))

theorem reconstructOriginal_map_idx_ans {N : ℕ}
    (rows : List (Row N)) (mainRecs : List (Record N))
    (hIdxLt : ∀ rec ∈ mainRecs, rec.1 < rows.length) :
    (reconstructOriginal rows mainRecs).map (fun r => (r.index, r.answer)) = mainRecs := by
  unfold reconstructOriginal
  induction mainRecs with
  | nil => rfl
  | cons rec tl ih =>
    have hLt := hIdxLt rec List.mem_cons_self
    simp only [List.filterMap_cons, List.getElem?_eq_getElem hLt, Option.map_some, List.map_cons]
    exact congrArg (rec :: ·) (ih fun r hr => hIdxLt r (List.mem_cons_of_mem _ hr))

/-! ### Section 5b.3. `narSum.report.length = (narSum.firstMulti ++ narSum.laterMulti).length` -/

private theorem missed_append_false {xs ys : List Bool} (h : missed (xs ++ ys) = false) :
    missed xs = false ∧ missed ys = false := by
  induction xs with
  | nil => exact ⟨rfl, h⟩
  | cons b tl ih =>
    simp only [List.cons_append, missed, Bool.or_eq_false_iff, Bool.not_eq_false'] at h ⊢
    obtain ⟨h1, h2⟩ := ih h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

private theorem assembleShiftedBandReadOut_report_len_eq_multis {N nGrp m : ℕ}
    (P : FieldSlot m → NativeInitializedField.Proposal N nGrp)
    (book : LateUniformProbeFamily.Tuple P)
    (acc : List (Accepted nGrp)) (bandJob : Job) (main : List (Record N))
    (past front : List CorrectedPrivateSurveyCm.Public)
    (maxSrcFields maxEvFields maxOdFields : ℕ)
    (hKeyFit : BulkJoinRadixWidthCm.keyBits (m + 2) bandJob.band.upper ≤ NarrowHistoryWidthMountCm.width N)
    (srcLists : List (List Cell)) (evCells odCells : List Cell)
    (hNoMiss : missed (assembleShiftedBandReadOut P book acc bandJob main past front
      maxSrcFields maxEvFields maxOdFields hKeyFit srcLists evCells odCells).bandReport = false) :
    (assembleShiftedBandReadOut P book acc bandJob main past front
      maxSrcFields maxEvFields maxOdFields hKeyFit srcLists evCells odCells).bandReport.length =
    (assembleShiftedBandReadOut P book acc bandJob main past front
      maxSrcFields maxEvFields maxOdFields hKeyFit srcLists evCells odCells).multis.length := by
  unfold assembleShiftedBandReadOut at hNoMiss ⊢
  dsimp only at hNoMiss ⊢
  set req := HistoryOpenedBandCm.requests bandJob main past front
  set ps := BandDemandTargetMountCm.keys req
  set ws := BandTargetWindowFramesCm.windows bandJob.band ps
  set wNum := NarrowHistoryWidthMountCm.width N
  set lo := bandJob.band.lower
  set hi := bandJob.band.upper
  set blk := NarrowBandContextWireCm.bulk bandJob.band
  set srcReqs := Wave3GConcreteGoldenNarrowPlanBridgeCm.decodeSourceWindowsReqs (N := N) acc m lo hi maxSrcFields ws srcLists
  set evReqs := (Wave3GConcreteGoldenNarrowPlanBridgeCm.canonShellList (N := N) acc m lo hi blk.rational blk.upper
    (NarrowReadyGroupedPlanCm.parent blk .evenBulk) (NarrowReadyGroupedPlanCm.span blk .evenBulk)
    (maxEvFields * NarrowGroupedStripTranscriptCm.scheduledCap N .evenBulk) true evCells).filterMap id
  set odReqs := (Wave3GConcreteGoldenNarrowPlanBridgeCm.canonShellList (N := N) acc m lo hi blk.rational blk.upper
    (NarrowReadyGroupedPlanCm.parent blk .oddBulk) (NarrowReadyGroupedPlanCm.span blk .oddBulk)
    (maxOdFields * NarrowGroupedStripTranscriptCm.scheduledCap N .oddBulk) true odCells).filterMap id
  set ordReqs := odReqs ++ evReqs
  set hs := Wave3GConcreteGoldenNarrowPlanBridgeCm.canonWitnesses wNum
    (BulkMarkedBatchJoinCm.entries (if h : (∀ r ∈ ordReqs, r.archive.field ≤ m + 2) ∧ (∀ r ∈ ordReqs, r.upper ≤ hi) then
      mkBulkJobs (w := wNum) ordReqs h.1 h.2 hKeyFit else [])) 0 srcReqs
  set cs := NarrowOddHistoryEvidenceCm.options srcReqs hs
  set slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
  have hAllTrue : ∀ bs : List Bool, missed bs = false → ∀ flag ∈ bs, flag = true := by
    intro bs
    induction bs with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
      intro hm flag hf
      simp only [missed, Bool.or_eq_false_iff, Bool.not_eq_false'] at hm
      rcases List.mem_cons.mp hf with rfl | htl
      · exact hm.1
      · exact ih hm.2 flag htl
  have hSlotInCs : ∀ cert, some cert ∈ slots → some cert ∈ cs := by
    intro cert hm
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
    have h1 := List.mem_of_find?_eq_some hq
    obtain ⟨o, ho, hid⟩ := List.mem_filterMap.mp h1
    cases o with
    | none => simp at hid
    | some c2 => simp at hid; subst hid; exact ho
  have hSlotSome : ∀ o ∈ slots, ∃ cert, o = some cert ∧ some cert ∈ cs := by
    intro o ho
    have hTrue := hAllTrue (slots.map Option.isSome) hNoMiss o.isSome (List.mem_map_of_mem ho)
    cases o with
    | none => cases hTrue
    | some cert => exact ⟨cert, rfl, hSlotInCs cert ho⟩
  have hLenGo : ∀ sls : List (Option PrivateCompletionMaskCm.Certificate),
      (∀ o ∈ sls, ∃ cert, o = some cert ∧ some cert ∈ cs) →
      (sls.map Option.isSome).length = (sls.flatMap (slotMulti srcReqs hs)).length := by
    intro sls
    induction sls with
    | nil => intro _; rfl
    | cons o tl ih =>
      intro hS
      obtain ⟨cert, rfl, hcIn⟩ := hS o List.mem_cons_self
      have hTail := ih (fun o' ho' => hS o' (List.mem_cons_of_mem _ ho'))
      simp only [List.map_cons, List.length_cons, List.flatMap_cons, List.length_append, ← hTail]
      have hcIn' : some cert ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs := hcIn
      unfold slotMulti
      dsimp only
      rw [dite_eq_left hcIn']
      simp only [List.length_singleton]
      omega
  exact hLenGo slots hSlotSome

theorem adaptiveNarrowReader_report_len_eq_multis_of_no_miss
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (pos : 0 < u * v) (fresh : ℕ)
    (a : WidePoolOut) (mainRecs : List (Record (u * v))) (wideOuts : List (Outcome (u * v) Word))
    (coins rem : List Bool) (narSum : NarrowAfterWideOut)
    (hRead : (adaptiveNarrowReader rh grh room column fresh
      (canonicalBandStepSpecOf rh grh column privateRates margin pos)
      a mainRecs wideOuts).read coins = some (narSum, rem))
    (hNoMiss : missed narSum.report = false) :
    narSum.report.length = (narSum.firstMulti ++ narSum.laterMulti).length := by
  let step := concreteAdaptiveBandStep rh grh room column fresh
    (canonicalBandStepSpecOf rh grh column privateRates margin pos) a mainRecs wideOuts
  have hStepLen : ∀ (i : Fin column.descending.length)
      (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
      (bs tail : List Bool) (bOut : BandReadOut),
      (step i pastItems frontItems).read bs = some (bOut, tail) →
      missed bOut.bandReport = false →
      bOut.bandReport.length = bOut.multis.length := by
    intro i pastItems frontItems bs tail bOut hR hM
    dsimp only [step] at hR
    unfold concreteAdaptiveBandStep at hR
    dsimp only at hR
    cases hSp : canonicalBandStepSpecOf rh grh column privateRates margin pos a mainRecs wideOuts i pastItems frontItems with
    | none =>
      rw [hSp] at hR
      simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hR
      rw [← hR.1]; rfl
    | some spec =>
      rw [hSp] at hR
      dsimp only at hR
      split_ifs at hR with hCond
      · obtain ⟨srcLists, _, evCells, _, odCells, _, _, _, hAsm⟩ :=
          (singleBandShellReader_read_iff rh (Link1AcceptedClosure.production_character_grh grh) spec bs tail bOut).mp hR
        unfold canonicalBandStepSpecOf at hSp
        dsimp only at hSp
        cases hA22 : a.2.2 with
        | none => rw [hA22] at hSp; simp at hSp
        | some wordGrp =>
          rw [hA22] at hSp
          cases hGP : canonicalGrpProposals (u * v) (nGrp (u * v))
              (Wave3GConcreteOpeningWiringCm.groupedAcceptedFields (u * v) (nGrp (u * v)) a.2.1.2) with
          | none => rw [hGP] at hSp; simp at hSp
          | some pPair =>
            rw [hGP] at hSp
            rcases pPair with ⟨mP, PGrp⟩
            dsimp only at hSp
            cases hBk : canonicalBookOfWord PGrp (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh) wordGrp with
            | none => rw [hBk] at hSp; simp at hSp
            | some bookGrp =>
              rw [hBk] at hSp
              dsimp only at hSp
              split_ifs at hSp with hEx
              · have hSpecEq : (Classical.choose hEx).spec = spec := Option.some.inj hSp
                rw [← hSpecEq] at hAsm
                rw [← hAsm] at hM ⊢
                exact assembleShiftedBandReadOut_report_len_eq_multis PGrp bookGrp
                  (AcceptedFieldArchiveCm.accepted (Classical.choose hEx).outsGrp) _ _ _ _ _ _ _
                  (Classical.choose hEx).hKeyFit srcLists evCells odCells hM
      · simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hR
        rw [← hR.1]; rfl
  have hChain : ∀ (j : ℕ) (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
      (bs tail : List Bool) (outs : List BandReadOut),
      (readAdaptiveBandsFrom step j pastItems frontItems).read bs = some (outs, tail) →
      missed (outs.flatMap BandReadOut.bandReport) = false →
      (outs.flatMap BandReadOut.bandReport).length = (outs.flatMap BandReadOut.multis).length := by
    intro j
    induction hd : column.descending.length - j generalizing j with
    | zero =>
      intro pastItems frontItems bs tail outs hR _
      have hGe : ¬ j < column.descending.length := by omega
      rw [readAdaptiveBandsFrom, dite_eq_right hGe] at hR
      simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hR
      rw [← hR.1]; rfl
    | succ d ih =>
      intro pastItems frontItems bs tail outs hR hM
      have hLt : j < column.descending.length := by omega
      rw [readAdaptiveBandsFrom, dite_eq_left hLt] at hR
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hR
      obtain ⟨out0, mid1, hOut0, hRest⟩ := hR
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRest
      obtain ⟨rest, tail', hRestR, hDone⟩ := hRest
      simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
      obtain ⟨rfl, rfl⟩ := hDone
      simp only [List.flatMap_cons] at hM ⊢
      obtain ⟨hM0, hMRest⟩ := missed_append_false hM
      have hL0 := hStepLen ⟨j, hLt⟩ pastItems frontItems bs mid1 out0 hOut0 hM0
      have hLRest := ih (j + 1) (by omega) (pastItems ++ frontItems) out0.items mid1 tail' rest hRestR hMRest
      simp only [List.length_append, hL0, hLRest]
  unfold adaptiveNarrowReader adaptiveNarrowOfStep at hRead
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
  obtain ⟨outs, tail', hOutsR, hDone⟩ := hRead
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
  obtain ⟨hNarEq, _⟩ := hDone
  rw [← hNarEq] at hNoMiss ⊢
  cases outs with
  | nil => rfl
  | cons b0 rest =>
    dsimp only [assembleNarrowAfterWide] at hNoMiss ⊢
    simpa only [List.flatMap_cons] using hChain 0 [] [] coins tail' (b0 :: rest) hOutsR hNoMiss

/-! ### Section 5b.4. `BandCertEvidence` Multi Bounds & `hNarBands` for `hPeelBands_of_concrete` -/

theorem bandCertEvidence_multi_bounds {N nGrp m : ℕ}
    {acc : List (Accepted nGrp)} {book : T} {bandJob : Job} {bOut : BandReadOut}
    (hEv : BandCertEvidence (N := N) (m := m) acc book bandJob bOut)
    (hAddr : ∀ a ∈ acc, a.Q ∈ FifthIncoming.fieldPrimes bandJob.band.height ∧
      a.r ∈ FifthIncoming.offsets bandJob.band.height)
    (hSrcRoom : 16 ≤ bandJob.band.height * bandJob.band.sourceSpan)
    (hBlkRoom : 16 ≤ bandJob.band.height * bandJob.band.bulkSpan)
    (hSpanLeM : max bandJob.band.sourceSpan bandJob.band.bulkSpan ≤ bandJob.band.height)
    (hHeightLeN : bandJob.band.height ≤ N)
    (hBandCut : bandJob.upper ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (hBandLoCut : bandJob.lower ≤ FifthOwnRationalPopulation.rationalCutoff N) :
    ∀ mRule ∈ bOut.multis,
      bandJob.lower < mRule.source.parent ∧
      mRule.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      ∀ a ∈ mRule.archives,
        a.field ≤ m + 2 ∧
        ∀ pe ∈ a.rational.factors,
          pe.1.Prime ∧ pe.1 ≤ bandJob.lower ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
            pe.2 ≤ 3 * N.size := by
  intro mRule hmRule
  obtain ⟨_, hLoLtP, hPLeHi⟩ := hEv.parentPrime mRule hmRule
  obtain ⟨_, hSrcF, _, ⟨RSrc, hRepSrc, ⟨hIdxS, _, hRS⟩, hYS⟩, hBlkAll⟩ := hEv.reports mRule hmRule
  have hCube : N ^ 3 < 2 ^ (3 * N.size) := by
    have hLt : N < 2 ^ N.size := Nat.lt_size_self N
    calc N ^ 3 < (2 ^ N.size) ^ 3 := Nat.pow_lt_pow_left hLt (by decide)
      _ = 2 ^ (3 * N.size) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hRatCube : bandJob.band.height * bandJob.band.height ≤ N ^ 3 := by
    have h1 : bandJob.band.height * bandJob.band.height ≤ N * N := Nat.mul_le_mul hHeightLeN hHeightLeN
    have hPosN : 1 ≤ N := by
      have : 0 < bandJob.band.height := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, Nat.zero_mul] at hSrcRoom; omega
      omega
    calc bandJob.band.height * bandJob.band.height ≤ N * N := h1
      _ = N * N * 1 := (Nat.mul_one _).symm
      _ ≤ N * N * N := Nat.mul_le_mul_left _ hPosN
      _ = N ^ 3 := by ring
  have hItemOfArch : ∀ a ∈ mRule.archives, ∃ it ∈ bOut.items, it.job.archive = a := by
    intro a ha
    have hIn : a ∈ bOut.multis.flatMap Multi.archives := List.mem_flatMap.mpr ⟨mRule, hmRule, ha⟩
    rw [← hEv.itemsRawEq] at hIn
    obtain ⟨it, hit, hEq⟩ := List.mem_map.mp hIn
    exact ⟨it, hit, hEq⟩
  refine ⟨hLoLtP, hPLeHi.trans hBandCut, fun a ha => ?_⟩
  obtain ⟨it, hit, hItEq⟩ := hItemOfArch a ha
  have hBox := hEv.item_box hAddr hSrcRoom hBlkRoom it hit
  have hPt2 : a.point.2 ≤ bandJob.band.height := hItEq ▸ hBox.2.trans hSpanLeM
  have hExpOf : ∀ {R : BitYSource.Rank.Request N} {blk : Bool},
      ReachedNarrowCRTGroupedReportsCm.ReportAt R blk a →
      R.s.r ≤ bandJob.band.height →
      R.params.y = bandJob.lower →
      ∀ pe ∈ a.rational.factors,
        pe.1.Prime ∧ pe.1 ≤ bandJob.lower ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
          pe.2 ≤ 3 * N.size := by
    intro R blk hRep hRLe hYEq pe hpe
    have hChk := hRep.checked
    have hMul := (multiplicity_le_size_of_accepts hChk).2 pe hpe
    have hMagLe : ReachedNarrowCRTArchiveRulesCm.magnitude R.s.Q R.s.r a /
        NarrowGroupedStripRationalSoundCm.divisor R blk ≤ N ^ 3 := by
      refine (Nat.div_le_self _ _).trans ?_
      change BandCandidateCm.rational R.s.Q R.s.r a.point ≤ N ^ 3
      unfold BandCandidateCm.rational
      exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul hRLe hPt2).trans hRatCube)
    have hSzLe : (ReachedNarrowCRTArchiveRulesCm.magnitude R.s.Q R.s.r a /
        NarrowGroupedStripRationalSoundCm.divisor R blk).size ≤ 3 * N.size :=
      (Nat.size_le_size hMagLe).trans (Nat.size_le.mpr hCube)
    have hPeLo : pe.1 ≤ bandJob.lower := hYEq ▸ hMul.2.1
    exact ⟨hMul.1, hPeLo, hPeLo.trans hBandLoCut, hMul.2.2.2.trans hSzLe⟩
  rcases List.mem_cons.mp ha with rfl | hInBlk
  · have hRLe : RSrc.s.r ≤ bandJob.band.height := by
      rw [hRS]
      have hMem := (hAddr _ (List.getElem_mem hIdxS)).2
      exact (Finset.mem_Ioc.mp hMem).2.trans (by omega)
    exact ⟨hSrcF, hExpOf hRepSrc hRLe hYS⟩
  · obtain ⟨_, hBlkF, _, RBlk, hRepBlk, ⟨hIdxB, _, hRB⟩, hYB⟩ := hBlkAll a hInBlk
    have hRLe : RBlk.s.r ≤ bandJob.band.height := by
      rw [hRB]
      have hMem := (hAddr _ (List.getElem_mem hIdxB)).2
      exact (Finset.mem_Ioc.mp hMem).2.trans (by omega)
    exact ⟨hBlkF, hExpOf hRepBlk hRLe hYB⟩

private theorem narBandsLater_of_forall2 {N nGrp m : ℕ}
    {acc : List (Accepted nGrp)} {book : T}
    (hAddr : ∀ a ∈ acc, ∀ bandJob : Job, bandJob.band.height = MGrp N →
      a.Q ∈ FifthIncoming.fieldPrimes bandJob.band.height ∧
      a.r ∈ FifthIncoming.offsets bandJob.band.height)
    (base0 : ℕ) :
    ∀ (jobs : List Job) (outs : List BandReadOut),
      List.Forall₂ (BandCertEvidence (N := N) (m := m) acc book) jobs outs →
      (∀ j ∈ jobs,
        j.band.height = MGrp N ∧
        16 ≤ j.band.height * j.band.sourceSpan ∧
        16 ≤ j.band.height * j.band.bulkSpan ∧
        max j.band.sourceSpan j.band.bulkSpan ≤ j.band.height ∧
        j.band.height ≤ N ∧
        j.upper ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
        j.lower ≤ FifthOwnRationalPopulation.rationalCutoff N) →
      ∃ bands : List (ℕ × List (OrderedPhysicalPeelCm.Rule StampedAtom)),
        bands.length = jobs.length ∧
        ReachedNarrowMultiRuleFramesCm.rules base0 (outs.flatMap BandReadOut.multis) =
          bands.flatMap Prod.snd ∧
        ∀ b ∈ bands, ∃ idx0 ms0,
          (∀ mu ∈ ms0, mu ∈ outs.flatMap BandReadOut.multis) ∧
          idx0 + ReachedNarrowMultiRuleFramesCm.count ms0 ≤
            ReachedNarrowMultiRuleFramesCm.count (outs.flatMap BandReadOut.multis) ∧
          b.2 = ReachedNarrowMultiRuleFramesCm.rules (base0 + idx0) ms0 ∧
          (∀ mu ∈ ms0, b.1 < mu.source.parent ∧
            ∀ a ∈ mu.archives, ∀ pe ∈ a.rational.factors, pe.1 ≤ b.1) := by
  intro jobs outs hF2
  induction hF2 generalizing base0 with
  | nil =>
    intro _
    exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | @cons j b0 js bs hEv hRest ih =>
    intro hJobs
    obtain ⟨hH, hSR, hBR, hSp, hHN, hCut, hLoCut⟩ := hJobs j List.mem_cons_self
    have hB0 := bandCertEvidence_multi_bounds hEv (fun a ha => hAddr a ha j hH)
      hSR hBR hSp hHN hCut hLoCut
    obtain ⟨bTail, hLenT, hFlatT, hPropsT⟩ :=
      ih (base0 + ReachedNarrowMultiRuleFramesCm.count b0.multis)
        (fun j' hj' => hJobs j' (List.mem_cons_of_mem _ hj'))
    have hCountFlat : ReachedNarrowMultiRuleFramesCm.count ((b0 :: bs).flatMap BandReadOut.multis) =
        ReachedNarrowMultiRuleFramesCm.count b0.multis +
          ReachedNarrowMultiRuleFramesCm.count (bs.flatMap BandReadOut.multis) := by
      simp [ReachedNarrowMultiRuleFramesCm.count, List.flatMap_cons, List.map_append, List.sum_append]
    refine ⟨(j.lower, ReachedNarrowMultiRuleFramesCm.rules base0 b0.multis) :: bTail,
      by simp [hLenT], ?_, ?_⟩
    · simp only [List.flatMap_cons, CofinalOddLiveRationalOrderCm.rules_append, hFlatT]
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbT
      · refine ⟨0, b0.multis, fun mu hmu => List.mem_flatMap.mpr ⟨b0, List.mem_cons_self, hmu⟩,
          by rw [hCountFlat]; omega, by simp, fun mu hmu => ⟨(hB0 mu hmu).1,
            fun a ha pe hpe => ((hB0 mu hmu).2.2 a ha).2 pe hpe |>.2.1⟩⟩
      · obtain ⟨idx0, ms0, hSub0, hCnt0, hB2Eq, hLow0⟩ := hPropsT b hbT
        refine ⟨ReachedNarrowMultiRuleFramesCm.count b0.multis + idx0, ms0,
          fun mu hmu => by
            rw [List.flatMap_cons]; exact List.mem_append_right _ (hSub0 mu hmu),
          by rw [hCountFlat]; omega,
          by rw [hB2Eq, Nat.add_assoc], hLow0⟩

/-- Direct discharge of `hNarTotal`, `hNarBandsFirst`, and `hNarBandsLater` for
`hPeelBands_of_concrete` from `List.Forall₂ BandCertEvidence (firstJob :: restJobs) outs`! -/
theorem narBands_of_forall2 {N nGrp m : ℕ}
    {acc : List (Accepted nGrp)} {book : T}
    {firstJob : Job} {restJobs : List Job} {b0 : BandReadOut} {bs : List BandReadOut}
    (rowCount narArchCap : ℕ)
    (hF2 : List.Forall₂ (BandCertEvidence (N := N) (m := m) acc book) (firstJob :: restJobs) (b0 :: bs))
    (hAddr : ∀ a ∈ acc,
      a.Q ∈ FifthIncoming.fieldPrimes (MGrp N) ∧ a.r ∈ FifthIncoming.offsets (MGrp N))
    (hJobs : ∀ j ∈ firstJob :: restJobs,
      j.band.height = MGrp N ∧
      16 ≤ j.band.height * j.band.sourceSpan ∧
      16 ≤ j.band.height * j.band.bulkSpan ∧
      max j.band.sourceSpan j.band.bulkSpan ≤ j.band.height ∧
      j.band.height ≤ N ∧
      j.upper ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      j.lower ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (hArchCaps : ∀ mu ∈ b0.multis ++ bs.flatMap BandReadOut.multis,
      mu.archives.length ≤ narArchCap ∧ width mu.source.tree ≤ narArchCap ∧
      ∀ a ∈ mu.archives, width a.tree ≤ narArchCap) :
    (∀ mu ∈ b0.multis ++ bs.flatMap BandReadOut.multis,
      mu.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
      mu.archives.length ≤ narArchCap ∧
      width mu.source.tree ≤ narArchCap ∧
      ∀ a ∈ mu.archives, width a.tree ≤ narArchCap ∧ a.field ≤ m + 2 ∧
        ∀ pe ∈ a.rational.factors,
          pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N ∧ pe.2 ≤ 3 * N.size) ∧
    (∀ mu ∈ b0.multis,
      firstJob.lower < mu.source.parent ∧
      ∀ a ∈ mu.archives, ∀ pe ∈ a.rational.factors, pe.1 ≤ firstJob.lower) ∧
    (∃ bandsLater : List (ℕ × List (OrderedPhysicalPeelCm.Rule StampedAtom)),
      bandsLater.length = restJobs.length ∧
      ReachedNarrowMultiRuleFramesCm.rules (rowCount + ReachedNarrowMultiRuleFramesCm.count b0.multis)
        (bs.flatMap BandReadOut.multis) = bandsLater.flatMap Prod.snd ∧
      ∀ b ∈ bandsLater, ∃ idx0 ms0,
        (∀ mu ∈ ms0, mu ∈ bs.flatMap BandReadOut.multis) ∧
        idx0 + ReachedNarrowMultiRuleFramesCm.count ms0 ≤
          ReachedNarrowMultiRuleFramesCm.count (bs.flatMap BandReadOut.multis) ∧
        b.2 = ReachedNarrowMultiRuleFramesCm.rules
          (rowCount + ReachedNarrowMultiRuleFramesCm.count b0.multis + idx0) ms0 ∧
        (∀ mu ∈ ms0, b.1 < mu.source.parent ∧
          ∀ a ∈ mu.archives, ∀ pe ∈ a.rational.factors, pe.1 ≤ b.1)) := by
  cases hF2 with
  | cons hEv0 hF2Tail =>
    have hAllMulti : ∀ (jobs : List Job) (outs : List BandReadOut),
        List.Forall₂ (BandCertEvidence (N := N) (m := m) acc book) jobs outs →
        (∀ j ∈ jobs,
          j.band.height = MGrp N ∧
          16 ≤ j.band.height * j.band.sourceSpan ∧
          16 ≤ j.band.height * j.band.bulkSpan ∧
          max j.band.sourceSpan j.band.bulkSpan ≤ j.band.height ∧
          j.band.height ≤ N ∧
          j.upper ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
          j.lower ≤ FifthOwnRationalPopulation.rationalCutoff N) →
        ∀ mu ∈ outs.flatMap BandReadOut.multis,
          mu.source.parent ≤ FifthOwnRationalPopulation.rationalCutoff N ∧
          ∀ a ∈ mu.archives, a.field ≤ m + 2 ∧
            ∀ pe ∈ a.rational.factors,
              pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N ∧ pe.2 ≤ 3 * N.size := by
      intro jobs outs hF
      induction hF with
      | nil => intro _ _ h; cases h
      | @cons j b js' bs' hEv hR ih =>
        intro hJ mu hmu
        obtain ⟨hH, hSR, hBR, hSp, hHN, hCut, hLoCut⟩ := hJ j List.mem_cons_self
        rw [List.flatMap_cons] at hmu
        rcases List.mem_append.mp hmu with h0 | h1
        · have hB := bandCertEvidence_multi_bounds hEv (fun a ha => hH ▸ hAddr a ha)
            hSR hBR hSp hHN hCut hLoCut mu h0
          exact ⟨hB.2.1, fun a ha => ⟨(hB.2.2 a ha).1, fun pe hpe =>
            let h := (hB.2.2 a ha).2 pe hpe; ⟨h.1, h.2.2.1, h.2.2.2⟩⟩⟩
        · exact ih (fun j' hj' => hJ j' (List.mem_cons_of_mem _ hj')) mu h1
    have hAll := hAllMulti (firstJob :: restJobs) (b0 :: bs) (.cons hEv0 hF2Tail) hJobs
    obtain ⟨hH0, hSR0, hBR0, hSp0, hHN0, hCut0, hLoCut0⟩ := hJobs firstJob List.mem_cons_self
    have hFirst := bandCertEvidence_multi_bounds hEv0 (fun a ha => hH0 ▸ hAddr a ha)
      hSR0 hBR0 hSp0 hHN0 hCut0 hLoCut0
    have hLater := narBandsLater_of_forall2 (fun a ha _ hH => hH ▸ hAddr a ha)
      (rowCount + ReachedNarrowMultiRuleFramesCm.count b0.multis) restJobs bs hF2Tail
      (fun j' hj' => hJobs j' (List.mem_cons_of_mem _ hj'))
    refine ⟨fun mu hmu => ?_, fun mu hmu => ?_, hLater⟩
    · have hmu' : mu ∈ (b0 :: bs).flatMap BandReadOut.multis := by simpa only [List.flatMap_cons] using hmu
      obtain ⟨hPar, hEach⟩ := hAll mu hmu'
      obtain ⟨hAL, hSW, hAW⟩ := hArchCaps mu hmu
      exact ⟨hPar, hAL, hSW, fun a ha => ⟨hAW a ha, (hEach a ha).1, (hEach a ha).2⟩⟩
    · exact ⟨(hFirst mu hmu).1, fun a ha pe hpe => ((hFirst mu hmu).2.2 a ha).2 pe hpe |>.2.1⟩

end Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5bCm
