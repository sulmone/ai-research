/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSuccessTallyCm
public import CofinalPairedMainCapLoadCm
public import CofinalPublicReceiptCostCm
public import BitTapeDrawSweep
import all BitTapeDrawSweep

public section

/-! Build the 64-fold unary success ceiling from the 32-fold binary minimum,
cap both the signed Main frames and projected Main demand receipts to genuine
successful Main rows, and write the capped archives back to the three live
Main receipt ports before preparing Wide and Narrow. -/
noncomputable section
namespace CofinalOversampleMainTrimCm

open BitTape BitXCode BitYBackend Filter BitTape.Packing
open TreeIO (width)
open CappedPrivateDescendantDemandCm (Record frame)
open HistoryDemandSurveyCm (mainFrame)
open InitialMainSignedLedgerCm (ReachedRow)
open MainOutcomeBitsCm (flags)
open CofinalPairedMainCapLoadCm (Live Scratch signedRows receiptRows signedOut receiptOut)
open ExpandedRadixRecoveryCm (injection)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8800000
set_option synthInstance.maxSize 175000

abbrev Driver := CofinalWinningDriverCm.Tape
abbrev Full := CofinalPairedMainCapLoadCm.Tape

@[expose] def driverSignedAt : Driver := .inr CofinalMainReceiptMountCm.signedAt
@[expose] def driverHistoryAt : Driver := .inr CofinalMainReceiptMountCm.historyAt
@[expose] def driverWideAt : Driver := .inr CofinalMainReceiptMountCm.wideAt

@[expose] def fullSignedAt : Full := .inl (.inl driverSignedAt)
@[expose] def fullHistoryAt : Full := .inl (.inl driverHistoryAt)
@[expose] def fullWideAt : Full := .inl (.inl driverWideAt)

private def scratchLink := injection (J := Full) Sum.inr (fun _ _ h => Sum.inr.inj h)
private def boolLink := injection (J := Live) Sum.inr (fun _ _ h => Sum.inr.inj h)

private def scratchSweep : Block Full :=
  scratchLink.subcall (Sweep.program (fun _ : Scratch => false))

private def boolSweep : Block Live :=
  boolLink.subcall (Sweep.program (fun _ : Bool => false))

@[expose] def put (s : Store Full Cell) (p : Full) (v : List Cell) : Store Full Cell :=
  fun i => if i = p then v else s i

private theorem put_here (s : Store Full Cell) (p : Full) (v : List Cell) :
    put s p v p = v := ite_eq_left rfl

private theorem put_away (s : Store Full Cell) (p q : Full) (v : List Cell) (dis : q ≠ p) :
    put s p v q = s q := ite_eq_right dis

private theorem dHS_ne : driverHistoryAt ≠ driverSignedAt :=
  fun e => nomatch Sum.inr.inj e

private theorem dWS_ne : driverWideAt ≠ driverSignedAt :=
  fun e => nomatch Sum.inr.inj e

private theorem dWH_ne : driverWideAt ≠ driverHistoryAt :=
  fun e => nomatch Sum.inr.inj (Sum.inr.inj e)

private theorem fHS_ne : fullHistoryAt ≠ fullSignedAt :=
  fun e => dHS_ne (Sum.inl.inj (Sum.inl.inj e))

private theorem fWS_ne : fullWideAt ≠ fullSignedAt :=
  fun e => dWS_ne (Sum.inl.inj (Sum.inl.inj e))

private theorem fWH_ne : fullWideAt ≠ fullHistoryAt :=
  fun e => dWH_ne (Sum.inl.inj (Sum.inl.inj e))

private theorem out_ne_inl {x : Live} {y : Scratch} : (Sum.inr y : Full) ≠ .inl x :=
  fun e => nomatch e

private theorem inl_inr_ne_inl_inl {x : Driver} {b : Bool} :
    (Sum.inl (Sum.inr b) : Full) ≠ .inl (.inl x) :=
  fun e => nomatch Sum.inl.inj e

private def writeBack : Block Full :=
  (((((Block.clear fullSignedAt).seq (Block.copy signedOut fullSignedAt out_ne_inl)).seq
    (Block.clear fullHistoryAt)).seq (Block.copy receiptOut fullHistoryAt out_ne_inl)).seq
    (Block.clear fullWideAt)).seq (Block.copy receiptOut fullWideAt out_ne_inl)

def innerCap : Draw.Block Live :=
  BitTape.Private.hide ((CofinalPairedMainCapLoadCm.block.seq writeBack.draw).seq scratchSweep.draw)

def block : Draw.Block Driver :=
  BitTape.Private.hide ((CofinalMainSuccessTallyCm.block.draw.seq innerCap).seq boolSweep.draw)

@[expose] def installed (m : Store Driver Cell) (signed receipt : List Cell) : Store Driver Cell :=
  fun p =>
    if p = driverSignedAt then signed
    else if p = driverHistoryAt ∨ p = driverWideAt then receipt
    else m p

@[expose] def liveInstalled (live : Store Live Cell) (signed receipt : List Cell) : Store Live Cell :=
  Sum.elim (installed (fun p => live (.inl p)) signed receipt) (fun b => live (.inr b))

@[expose] def writeBackFee (oldSigned oldHistory oldWide newSigned newReceipt : List Cell) : ℕ :=
  ((((oldSigned.length + 2) + 1 + (3 * newSigned.length + 4)) + 1 + (oldHistory.length + 2)) + 1 +
    (3 * newReceipt.length + 4)) + 1 + (oldWide.length + 2) + 1 + (3 * newReceipt.length + 4)

private theorem writeBack_exec {N : ℕ} (live : Store Live Cell) (field lo hi cap : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N))
    (paired : ss.map (ReachedRow.receipt lo hi) = rs.map (frame lo hi)) :
    let picked := ((ss.zip (flags rs)).filter Prod.snd).take cap
    let newSigned := (batch (ReachedRow.output field lo hi ∘ Prod.fst) picked).reverse
    let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
    let s0 := CofinalPairedMainCapLoadCm.returned live field lo hi cap rs ss
    let sFinal : Store Full Cell :=
      CofinalPairedMainCapLoadCm.bank (liveInstalled live newSigned newReceipt)
        (CofinalPairedSuccessfulMainCapCm.bank
          (CofinalCappedSuccessfulMainCm.output (signedRows field lo hi rs ss) cap)
          (CofinalCappedSuccessfulMainCm.output (receiptRows lo hi rs) cap)) (fun _ => []) []
    writeBack.Exec s0 sFinal
      (writeBackFee (live (.inl driverSignedAt)) (live (.inl driverHistoryAt)) (live (.inl driverWideAt))
        newSigned newReceipt) := by
  intro picked newSigned newReceipt s0 sFinal
  obtain ⟨outSigned, outReceipt⟩ := CofinalPairedMainCapLoadCm.capped_archives live field lo hi cap rs ss paired
  let s1 := put s0 fullSignedAt []
  let s2 := put s1 fullSignedAt newSigned
  let s3 := put s2 fullHistoryAt []
  let s4 := put s3 fullHistoryAt newReceipt
  let s5 := put s4 fullWideAt []
  let s6 := put s5 fullWideAt newReceipt
  have neHS : fullHistoryAt ≠ fullSignedAt := fHS_ne
  have neWS : fullWideAt ≠ fullSignedAt := fWS_ne
  have neWH : fullWideAt ≠ fullHistoryAt := fWH_ne
  have a1 : (Block.clear fullSignedAt).Exec s0 s1 ((live (.inl driverSignedAt)).length + 2) :=
    Block.clear_exec _ rfl (put_here _ _ _) (fun _ h => (put_away _ _ _ _ h).symm)
  have rSigned1 : s1 signedOut = newSigned :=
    (put_away s0 fullSignedAt signedOut [] out_ne_inl).trans outSigned
  have a2 : (Block.copy signedOut fullSignedAt out_ne_inl).Exec s1 s2 (3 * newSigned.length + 4) :=
    Block.copy_exec _ _ _ rSigned1 (put_here _ _ _) (put_here _ _ _) (fun _ h => (put_away _ _ _ _ h).symm)
  have rHist2 : s2 fullHistoryAt = live (.inl driverHistoryAt) :=
    (put_away s1 fullSignedAt fullHistoryAt newSigned neHS).trans (put_away s0 fullSignedAt fullHistoryAt [] neHS)
  have a3 : (Block.clear fullHistoryAt).Exec s2 s3 ((live (.inl driverHistoryAt)).length + 2) :=
    Block.clear_exec _ rHist2 (put_here _ _ _) (fun _ h => (put_away _ _ _ _ h).symm)
  have rRec3 : s3 receiptOut = newReceipt :=
    (put_away s2 fullHistoryAt receiptOut [] out_ne_inl).trans
      ((put_away s1 fullSignedAt receiptOut newSigned out_ne_inl).trans
        ((put_away s0 fullSignedAt receiptOut [] out_ne_inl).trans outReceipt))
  have a4 : (Block.copy receiptOut fullHistoryAt out_ne_inl).Exec s3 s4 (3 * newReceipt.length + 4) :=
    Block.copy_exec _ _ _ rRec3 (put_here _ _ _) (put_here _ _ _) (fun _ h => (put_away _ _ _ _ h).symm)
  have rWide4 : s4 fullWideAt = live (.inl driverWideAt) :=
    (put_away s3 fullHistoryAt fullWideAt newReceipt neWH).trans
      ((put_away s2 fullHistoryAt fullWideAt [] neWH).trans
        ((put_away s1 fullSignedAt fullWideAt newSigned neWS).trans
          (put_away s0 fullSignedAt fullWideAt [] neWS)))
  have a5 : (Block.clear fullWideAt).Exec s4 s5 ((live (.inl driverWideAt)).length + 2) :=
    Block.clear_exec _ rWide4 (put_here _ _ _) (fun _ h => (put_away _ _ _ _ h).symm)
  have rRec5 : s5 receiptOut = newReceipt :=
    (put_away s4 fullWideAt receiptOut [] out_ne_inl).trans
      ((put_away s3 fullHistoryAt receiptOut newReceipt out_ne_inl).trans rRec3)
  have a6 : (Block.copy receiptOut fullWideAt out_ne_inl).Exec s5 s6 (3 * newReceipt.length + 4) :=
    Block.copy_exec _ _ _ rRec5 (put_here _ _ _) (put_here _ _ _) (fun _ h => (put_away _ _ _ _ h).symm)
  have hs6 : s6 = sFinal := by
    funext q
    rcases q with ((p | b) | r)
    · by_cases hW : p = driverWideAt
      · subst p
        rw [show s6 (.inl (.inl driverWideAt)) = newReceipt from put_here s5 fullWideAt newReceipt]
        change newReceipt = installed (fun p => live (.inl p)) newSigned newReceipt driverWideAt
        unfold installed
        rw [ite_eq_right dWS_ne, ite_eq_left (Or.inr rfl)]
      · have fW : (Sum.inl (Sum.inl p) : Full) ≠ fullWideAt := fun e => hW (Sum.inl.inj (Sum.inl.inj e))
        have stepW : s6 (.inl (.inl p)) = s4 (.inl (.inl p)) :=
          (put_away s5 fullWideAt _ newReceipt fW).trans (put_away s4 fullWideAt _ [] fW)
        rw [stepW]
        by_cases hH : p = driverHistoryAt
        · subst p
          rw [show s4 (.inl (.inl driverHistoryAt)) = newReceipt from put_here s3 fullHistoryAt newReceipt]
          change newReceipt = installed (fun p => live (.inl p)) newSigned newReceipt driverHistoryAt
          unfold installed
          rw [ite_eq_right dHS_ne, ite_eq_left (Or.inl rfl)]
        · have fH : (Sum.inl (Sum.inl p) : Full) ≠ fullHistoryAt := fun e => hH (Sum.inl.inj (Sum.inl.inj e))
          have stepH : s4 (.inl (.inl p)) = s2 (.inl (.inl p)) :=
            (put_away s3 fullHistoryAt _ newReceipt fH).trans (put_away s2 fullHistoryAt _ [] fH)
          rw [stepH]
          by_cases hS : p = driverSignedAt
          · subst p
            rw [show s2 (.inl (.inl driverSignedAt)) = newSigned from put_here s1 fullSignedAt newSigned]
            change newSigned = installed (fun p => live (.inl p)) newSigned newReceipt driverSignedAt
            unfold installed
            rw [ite_eq_left rfl]
          · have fS : (Sum.inl (Sum.inl p) : Full) ≠ fullSignedAt := fun e => hS (Sum.inl.inj (Sum.inl.inj e))
            have stepS : s2 (.inl (.inl p)) = s0 (.inl (.inl p)) :=
              (put_away s1 fullSignedAt _ newSigned fS).trans (put_away s0 fullSignedAt _ [] fS)
            rw [stepS]
            change live (.inl p) = installed (fun p => live (.inl p)) newSigned newReceipt p
            unfold installed
            rw [ite_eq_right hS, ite_eq_right (fun h => h.elim hH hW)]
    · have fW : (Sum.inl (Sum.inr b) : Full) ≠ fullWideAt := inl_inr_ne_inl_inl
      have fH : (Sum.inl (Sum.inr b) : Full) ≠ fullHistoryAt := inl_inr_ne_inl_inl
      have fS : (Sum.inl (Sum.inr b) : Full) ≠ fullSignedAt := inl_inr_ne_inl_inl
      exact (put_away s5 fullWideAt _ newReceipt fW).trans
        ((put_away s4 fullWideAt _ [] fW).trans
          ((put_away s3 fullHistoryAt _ newReceipt fH).trans
            ((put_away s2 fullHistoryAt _ [] fH).trans
              ((put_away s1 fullSignedAt _ newSigned fS).trans
                (put_away s0 fullSignedAt _ [] fS)))))
    · have fW : (Sum.inr r : Full) ≠ fullWideAt := out_ne_inl
      have fH : (Sum.inr r : Full) ≠ fullHistoryAt := out_ne_inl
      have fS : (Sum.inr r : Full) ≠ fullSignedAt := out_ne_inl
      exact (put_away s5 fullWideAt _ newReceipt fW).trans
        ((put_away s4 fullWideAt _ [] fW).trans
          ((put_away s3 fullHistoryAt _ newReceipt fH).trans
            ((put_away s2 fullHistoryAt _ [] fH).trans
              ((put_away s1 fullSignedAt _ newSigned fS).trans
                (put_away s0 fullSignedAt _ [] fS)))))
  have joined := (((((a1.seq a2).seq a3).seq a4).seq a5).seq a6)
  rw [hs6] at joined
  simpa only [writeBack, writeBackFee, Nat.add_assoc] using joined

@[expose] def innerCapWork {N : ℕ} (live : Store Live Cell) (lo hi M cap : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N)) : ℕ :=
  let picked := ((ss.zip (flags rs)).filter Prod.snd).take cap
  let newSigned := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked).reverse
  let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
  let step1 := CofinalPairedMainCapLoadCm.fee 0 lo hi M cap rs ss + 1 +
    CofinalPairedSuccessfulMainCapCm.cost (signedRows 0 lo hi rs ss) (receiptRows lo hi rs) cap
  let step2 := writeBackFee (live (.inl driverSignedAt)) (live (.inl driverHistoryAt))
    (live (.inl driverWideAt)) newSigned newReceipt
  2 * (step1 + 1 + step2) + 2

@[expose] def work {N : ℕ} (m : Store Driver Cell) (lo hi M minRows : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N)) : ℕ :=
  let tallied := CofinalMainSuccessTallyCm.bank m (.bit false :: Compact.bin minRows) (Arena.tally (2 * minRows))
  2 * (CofinalMainSuccessTallyCm.fee minRows + 1 + innerCapWork tallied lo hi M (2 * minRows) rs ss) + 2

theorem reached {N : ℕ} (m : Store Driver Cell) (lo hi M minRows : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N))
    (minimum : m CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows)
    (readMain : m driverHistoryAt = (batch (mainFrame lo hi) rs).reverse)
    (signed : m driverSignedAt = (batch (ReachedRow.output 0 lo hi) ss).reverse)
    (paired : ss.map (ReachedRow.receipt lo hi) = rs.map (frame lo hi))
    (time : 30 ≤ M) (fits : ∀ r ∈ rs, width (mainFrame lo hi r) ≤ M) :
    let picked := ((ss.zip (flags rs)).filter Prod.snd).take (2 * minRows)
    let newSigned := (batch (ReachedRow.output 0 lo hi ∘ Prod.fst) picked).reverse
    let newReceipt := (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse
    block.Exec m (installed m newSigned newReceipt) [] (work m lo hi M minRows rs ss) := by
  intro picked newSigned newReceipt
  let tallied := CofinalMainSuccessTallyCm.bank m (.bit false :: Compact.bin minRows) (Arena.tally (2 * minRows))
  let sFinal : Store Full Cell :=
    CofinalPairedMainCapLoadCm.bank (liveInstalled tallied newSigned newReceipt)
      (CofinalPairedSuccessfulMainCapCm.bank
        (CofinalCappedSuccessfulMainCm.output (signedRows 0 lo hi rs ss) (2 * minRows))
        (CofinalCappedSuccessfulMainCm.output (receiptRows lo hi rs) (2 * minRows))) (fun _ => []) []
  have stepTally := (CofinalMainSuccessTallyCm.reached m minRows minimum).draw
  have stepLoad := CofinalPairedMainCapLoadCm.reached tallied 0 lo hi M (2 * minRows) rs ss
    readMain signed rfl paired time fits
  have stepWrite : writeBack.draw.Exec (CofinalPairedMainCapLoadCm.returned tallied 0 lo hi (2 * minRows) rs ss)
      sFinal [] _ := (writeBack_exec tallied 0 lo hi (2 * minRows) rs ss paired).draw
  have innerBoth := stepLoad.seq stepWrite
  rw [List.append_nil] at innerBoth
  let innerStepWork := CofinalPairedMainCapLoadCm.fee 0 lo hi M (2 * minRows) rs ss + 1 +
    CofinalPairedSuccessfulMainCapCm.cost (signedRows 0 lo hi rs ss) (receiptRows lo hi rs) (2 * minRows) + 1 +
    writeBackFee (tallied (.inl driverSignedAt)) (tallied (.inl driverHistoryAt))
      (tallied (.inl driverWideAt)) newSigned newReceipt
  have sw1Loc := Sweep.exec (fun _ : Scratch => false) (fun p => sFinal (.inr p)) innerStepWork (fun p _ => by
    have w := innerBoth.width (.inr p)
    change (sFinal (.inr p)).length ≤ ([] : List Cell).length + innerStepWork at w
    simpa only [List.length_nil, Nat.zero_add] using w)
  have sw1 := scratchLink.subrun sw1Loc (m := sFinal)
    (s := Block.fill Scratch (liveInstalled tallied newSigned newReceipt))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (p | p) off
      · rfl
      · cases (off.symm.trans (scratchLink.forward p (.inr p) rfl)))
  have innerCleaned := innerBoth.seq sw1.draw
  rw [List.append_nil] at innerCleaned
  have hidden1 : innerCap.Exec tallied (liveInstalled tallied newSigned newReceipt) []
      (innerCapWork tallied lo hi M (2 * minRows) rs ss) :=
    BitTape.Private.hide_exec (innerCleaned.mono (by
      dsimp only [innerCapWork, innerStepWork, newSigned, newReceipt, picked, tallied]
      omega))
  have outerBoth := stepTally.seq hidden1
  rw [List.append_nil] at outerBoth
  let outerStepWork := CofinalMainSuccessTallyCm.fee minRows + 1 +
    innerCapWork tallied lo hi M (2 * minRows) rs ss
  have sw2Loc := Sweep.exec (fun _ : Bool => false)
    (fun b => liveInstalled tallied newSigned newReceipt (.inr b)) outerStepWork (fun b _ => by
      have w := outerBoth.width (.inr b)
      change (liveInstalled tallied newSigned newReceipt (.inr b)).length ≤ ([] : List Cell).length + outerStepWork at w
      simpa only [List.length_nil, Nat.zero_add] using w)
  have sw2 := boolLink.subrun sw2Loc (m := liveInstalled tallied newSigned newReceipt)
    (s := Block.fill Bool (installed m newSigned newReceipt))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (p | b) off
      · rfl
      · cases (off.symm.trans (boolLink.forward b (.inr b) rfl)))
  have outerCleaned := outerBoth.seq sw2.draw
  rw [List.append_nil] at outerCleaned
  exact BitTape.Private.hide_exec (outerCleaned.mono (by
    dsimp only [work, outerStepWork, tallied]
    omega))

end CofinalOversampleMainTrimCm

#print axioms CofinalOversampleMainTrimCm.reached
