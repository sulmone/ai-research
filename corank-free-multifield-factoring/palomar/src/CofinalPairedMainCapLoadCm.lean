/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPairedSuccessfulMainCapCm
public import CofinalWinningDriverCm
public import MainOutcomeBitsCm
import all CofinalCappedSuccessfulMainCm
import all CorrectedBandTargetQueueCm
import all CappedPrivateFirstBandCm
import all CompactIndexedSourceScanCm
import all CompactSourceTemplateCm
import all RelaxedTerminalQueueCm

public section

/-! Copy the already reached Main receipts and signed archive into the
paired success cap. Read the success cells once from the copied
history and use the same unary ceiling on both cap inputs. -/
noncomputable section
namespace CofinalPairedMainCapLoadCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record frame)
open HistoryDemandSurveyCm (mainFrame)
open InitialMainSignedLedgerCm (ReachedRow)
open MainOutcomeBitsCm (flags)
open ExpandedRadixRecoveryCm (injection)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9300000
set_option synthInstance.maxSize 175000

abbrev Driver := CofinalWinningDriverCm.Tape
abbrev Live := Driver⊕Bool
abbrev Cap := CofinalPairedSuccessfulMainCapCm.Tape
abbrev Scratch := Cap⊕(Walk.Port⊕Unit)
abbrev Tape := Live⊕Scratch

@[expose] def historyAt : Live := .inl (.inr CofinalMainReceiptMountCm.historyAt)
@[expose] def signedAt : Live := .inl (.inr CofinalMainReceiptMountCm.signedAt)
@[expose] def tallyAt : Live := .inr true

@[expose] def capPort (p : Cap) : Tape := .inr (.inl p)
@[expose] def walkPort (p : Walk.Port) : Tape := .inr (.inr (.inl p))
private def reversedAt : Tape := .inr (.inr (.inr ()))

@[expose] def signedResident : Tape := capPort (.inl (.inl .resident))
@[expose] def receiptResident : Tape := capPort (.inr (.inl .resident))
@[expose] def signedFlags : Tape := capPort (.inl (.inl .completion))
@[expose] def receiptFlags : Tape := capPort (.inr (.inl .completion))
@[expose] def signedTally : Tape := capPort (.inl (.inr .count))
@[expose] def receiptTally : Tape := capPort (.inr (.inr .count))
@[expose] def signedOut : Tape := capPort (.inl (.inr .dst))
@[expose] def receiptOut : Tape := capPort (.inr (.inr .dst))

@[expose] def bank (live : Store Live Cell) (cap : Store Cap Cell)
    (work : Store Walk.Port Cell) (reversed : List Cell) : Store Tape Cell :=
  Sum.elim live (Sum.elim cap (Sum.elim work (fun _=>reversed)))

private def orientAt : Bool→Tape
  | false => reversedAt
  | true => walkPort .src

private def orient := injection orientAt (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)

private def walkLink := injection walkPort (fun _ _ h=>Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
private def capLink := injection capPort (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))

private def copyHistory := Block.copy (.inl historyAt : Tape) reversedAt (by nofun)
private def seed := Order.Control.one (fun (_ : View Tape Cell) p=>match p with
  | .inr (.inr (.inl .ctx)) => .push (.bit true)
  | _ => .stay)

private def measure :=
  ((copyHistory.seq (orient.subcall PrivateRowChronologyCm.flush)).seq seed).seq
    (walkLink.subcall MainOutcomeBitsCm.block)

private def copySigned := Block.copy (.inl signedAt : Tape) signedResident (by nofun)
private def copyReceipt := Block.copy (.inl historyAt : Tape) receiptResident (by nofun)
private def copySignedFlags := Block.copy (walkPort .src) signedFlags (by nofun)
private def copyReceiptFlags := Block.copy (walkPort .src) receiptFlags (by nofun)
private def copySignedTally := Block.copy (.inl tallyAt : Tape) signedTally (by nofun)
private def copyReceiptTally := Block.copy (.inl tallyAt : Tape) receiptTally (by nofun)
private def feeds := ((((copySigned.seq copyReceipt).seq copySignedFlags).seq
  copyReceiptFlags).seq copySignedTally).seq copyReceiptTally
private def cleanup := (Block.clear (walkPort .src)).seq (Block.clear (walkPort .ctx))
def load := (measure.seq feeds).seq cleanup
def block := load.draw.seq (capLink.drawSub CofinalPairedSuccessfulMainCapCm.block)

private theorem off {I : Type} (l : Link I Tape) (p : Tape) (h : l.fromSlot p=none)
    (i : I) (on : l.toSlot i=some p) : False := by
  rw [l.forward i p on] at h
  cases h

private def measureFee (raw : List Cell) (M n : ℕ) :=
  (3*raw.length+4)+1+(raw.length+1)+1+1+1+Walk.price MainOutcomeBitsCm.program M n

private theorem measured {N : ℕ} (live : Store Live Cell) (cap : Store Cap Cell)
    (lo hi M : ℕ) (rs : List (Record N))
    (source : live historyAt=(batch (mainFrame lo hi) rs).reverse)
    (time : 30 ≤ M) (fits : ∀ r∈rs,width (mainFrame lo hi r) ≤ M) :
    measure.Exec (bank live cap (fun _=>[]) [])
      (bank live cap (Walk.place (bits (flags rs)) .nil []) [])
      (measureFee (batch (mainFrame lo hi) rs) M rs.length) := by
  let raw := batch (mainFrame lo hi) rs
  let y := bits (flags rs)
  let empty := bank live cap (fun _=>[]) []
  let clone := bank live cap (fun _=>[]) raw.reverse
  let forward := bank live cap (Walk.bank raw [] [] [] []) []
  let state := bank live cap (Walk.place raw .nil []) []
  let done := bank live cap (Walk.place y .nil []) []
  have a : copyHistory.Exec empty clone (3*raw.reverse.length+4) :=
    Block.copy_exec _ _ _ source rfl rfl (by
      rintro (_|(_|(_|u))) different
      · rfl
      · rfl
      · rfl
      · cases u
        exact (different rfl).elim)
  have b := orient.subrun (PrivateRowChronologyCm.flush_exec raw [])
    (m:=clone) (s:=forward) (by intro i; cases i <;> rfl)
    (by intro i; cases i; rfl; exact List.append_nil _) (by
      rintro (_|(_|(p|u))) h
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (off orient _ h true rfl).elim
      · cases u
        exact (off orient _ h false rfl).elim)
  have c : seed.Exec forward state 1 := by
    apply Order.Control.exec
    rintro (_|(_|(p|u)))
    · rfl
    · rfl
    · cases p <;> rfl
    · cases u; rfl
  have d := walkLink.subrun (MainOutcomeBitsCm.exec lo hi M rs time fits)
    (m:=state) (s:=done) (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|(p|u))) h
      · rfl
      · rfl
      · exact (off walkLink _ h p rfl).elim
      · cases u; rfl)
  simpa only [measure,measureFee,raw,y,List.length_reverse,Nat.add_assoc] using (((a.seq b).seq c).seq d)

private def capState (signed receipt signedMask receiptMask signedLimit receiptLimit : List Cell) : Store Cap Cell :=
  CofinalPairedSuccessfulMainCapCm.bank
    (Sum.elim (CompletedPrivatePrefixCm.bank signed [] signedMask 0)
      (PrivateArchiveCapCm.bank [] [] signedLimit))
    (Sum.elim (CompletedPrivatePrefixCm.bank receipt [] receiptMask 0)
      (PrivateArchiveCapCm.bank [] [] receiptLimit))

private def feedFee (signed receipt mask unary : List Cell) :=
  (3*signed.length+4)+1+(3*receipt.length+4)+1+(3*mask.length+4)+1+(3*mask.length+4)+
    1+(3*unary.length+4)+1+(3*unary.length+4)

private theorem fed (live : Store Live Cell) (signed receipt mask unary : List Cell)
    (readSigned : live signedAt=signed) (readReceipt : live historyAt=receipt) (readLimit : live tallyAt=unary) :
    feeds.Exec (bank live (capState [] [] [] [] [] []) (Walk.place mask .nil []) [])
      (bank live (capState signed receipt mask mask unary unary) (Walk.place mask .nil []) [])
      (feedFee signed receipt mask unary) := by
  let s (a b c d e f : List Cell) := bank live (capState a b c d e f) (Walk.place mask .nil []) []
  have a : copySigned.Exec (s [] [] [] [] [] []) (s signed [] [] [] [] []) (3*signed.length+4) :=
    Block.copy_exec _ _ _ readSigned rfl rfl (by
      rintro (_|(((p|p)|_)|_)) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases p <;> rfl
      · rfl
      · rfl)
  have b : copyReceipt.Exec (s signed [] [] [] [] []) (s signed receipt [] [] [] []) (3*receipt.length+4) :=
    Block.copy_exec _ _ _ readReceipt rfl rfl (by
      rintro (_|((_ | (p|p))|_)) h
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases p <;> rfl
      · rfl)
  have c : copySignedFlags.Exec (s signed receipt [] [] [] []) (s signed receipt mask [] [] []) (3*mask.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (_|(((p|p)|_)|_)) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases p <;> rfl
      · rfl
      · rfl)
  have d : copyReceiptFlags.Exec (s signed receipt mask [] [] []) (s signed receipt mask mask [] []) (3*mask.length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (_|((_ | (p|p))|_)) h
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases p <;> rfl
      · rfl)
  have e : copySignedTally.Exec (s signed receipt mask mask [] []) (s signed receipt mask mask unary []) (3*unary.length+4) :=
    Block.copy_exec _ _ _ readLimit rfl rfl (by
      rintro (_|(((p|p)|_)|_)) h
      · rfl
      · cases p <;> rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl
      · rfl)
  have f : copyReceiptTally.Exec (s signed receipt mask mask unary []) (s signed receipt mask mask unary unary) (3*unary.length+4) :=
    Block.copy_exec _ _ _ readLimit rfl rfl (by
      rintro (_|((_ | (p|p))|_)) h
      · rfl
      · rfl
      · cases p <;> rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl)
  exact ((((a.seq b).seq c).seq d).seq e).seq f

private theorem cleaned (live : Store Live Cell) (cap : Store Cap Cell) (mask : List Cell) :
    cleanup.Exec (bank live cap (Walk.place mask .nil []) [])
      (bank live cap (fun _=>[]) []) (mask.length+2+1+3) := by
  let m := bank live cap (Walk.place mask .nil []) []
  let after := bank live cap (Walk.place [] .nil []) []
  let done := bank live cap (fun _=>[]) []
  have a : (Block.clear (walkPort .src)).Exec m after (mask.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (_|(_|(p|u))) h
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases u; rfl)
  have b : (Block.clear (walkPort .ctx)).Exec after done 3 :=
    Block.clear_exec _ (a:=[.bit true]) rfl rfl (by
      rintro (_|(_|(p|u))) h
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases u; rfl)
  exact a.seq b

@[expose] def signedRows {N : ℕ} (field lo hi : ℕ) (rs : List (Record N)) (ss : List (ReachedRow N)) :=
  (ss.map (ReachedRow.output field lo hi)).zip (flags rs)

@[expose] def receiptRows {N : ℕ} (lo hi : ℕ) (rs : List (Record N)) :=
  (rs.map (mainFrame lo hi)).zip (flags rs)

@[expose] def loaded {N : ℕ} (live : Store Live Cell) (field lo hi cap : ℕ) (rs : List (Record N))
    (ss : List (ReachedRow N)) : Store Tape Cell :=
  bank live (CofinalPairedSuccessfulMainCapCm.bank
    (CofinalCappedSuccessfulMainCm.input (signedRows field lo hi rs ss) cap)
    (CofinalCappedSuccessfulMainCm.input (receiptRows lo hi rs) cap)) (fun _=>[]) []

def fee {N : ℕ} (field lo hi M cap : ℕ) (rs : List (Record N)) (ss : List (ReachedRow N)) :=
  let raw := batch (mainFrame lo hi) rs
  let source := batch (ReachedRow.output field lo hi) ss
  let mask := bits (flags rs)
  (measureFee raw M rs.length+1+feedFee source.reverse raw.reverse mask (Arena.tally cap))+
    1+(mask.length+2+1+3)

theorem load_reached {N : ℕ} (live : Store Live Cell) (field lo hi M cap : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N))
    (readMain : live historyAt=(batch (mainFrame lo hi) rs).reverse)
    (signed : live signedAt=(batch (ReachedRow.output field lo hi) ss).reverse)
    (tally : live tallyAt=Arena.tally cap)
    (paired : ss.map (ReachedRow.receipt lo hi)=rs.map (frame lo hi))
    (time : 30 ≤ M) (fits : ∀ r∈rs,width (mainFrame lo hi r) ≤ M) :
    load.Exec (Block.fill Scratch live) (loaded live field lo hi cap rs ss) (fee field lo hi M cap rs ss) := by
  let mask := bits (flags rs)
  let raw := batch (mainFrame lo hi) rs
  let signedRaw := batch (ReachedRow.output field lo hi) ss
  let unary := Arena.tally cap
  have same : ss.length=rs.length := by
    simpa only [List.length_map] using congrArg List.length paired
  have len : (flags rs).length=rs.length := by simp [flags]
  have zip_exact {α β : Type} (a : List α) (b : List β) (h : a.length=b.length) :
      (a.zip b).map Prod.fst=a ∧ (a.zip b).map Prod.snd=b := by
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => exact ⟨rfl,rfl⟩
      | cons b bs => cases h
    | cons x xs ih =>
      cases b with
      | nil => cases h
      | cons y ys =>
        obtain ⟨left,right⟩ := ih ys (Nat.succ.inj h)
        exact ⟨congrArg (List.cons x) left,congrArg (List.cons y) right⟩
  have hSigned : (ss.map (ReachedRow.output field lo hi)).length=(flags rs).length := by
    rw [List.length_map,len]
    exact same
  have hMain : (rs.map (mainFrame lo hi)).length=(flags rs).length := by simp only [List.length_map,len]
  obtain ⟨sRows,sBits⟩ := zip_exact (ss.map (ReachedRow.output field lo hi)) (flags rs) hSigned
  obtain ⟨rRows,rBits⟩ := zip_exact (rs.map (mainFrame lo hi)) (flags rs) hMain
  have a := measured live (capState [] [] [] [] [] []) lo hi M rs readMain time fits
  have b := fed live signedRaw.reverse raw.reverse mask unary signed readMain tally
  have c := cleaned live (capState signedRaw.reverse raw.reverse mask mask unary unary) mask
  have target : bank live (capState signedRaw.reverse raw.reverse mask mask unary unary) (fun _=>[]) []=
      loaded live field lo hi cap rs ss := by
    unfold loaded CofinalCappedSuccessfulMainCm.input RetainedSignedMainFramesCm.input
      RetainedSignedMainFramesCm.framed RetainedSignedMainFramesCm.inputRows RetainedSignedMainFramesCm.decisions
      signedRows receiptRows
    rw [sRows,rRows,sBits,rBits]
    simp only [batch,List.flatMap_map,id_eq,Function.comp_apply] <;> rfl
  have start : Block.fill Scratch live=bank live (capState [] [] [] [] [] []) (fun _=>[]) [] := by
    funext p
    rcases p with _|(((p|p)|(p|p))|(_|_))
    · rfl
    · cases p <;> rfl
    · cases p <;> rfl
    · cases p <;> rfl
    · cases p <;> rfl
    · rfl
    · rfl
  rw [←start] at a
  rw [target] at c
  exact (a.seq b).seq c

@[expose] def returned {N : ℕ} (live : Store Live Cell) (field lo hi cap : ℕ) (rs : List (Record N))
    (ss : List (ReachedRow N)) : Store Tape Cell :=
  bank live (CofinalPairedSuccessfulMainCapCm.bank
    (CofinalCappedSuccessfulMainCm.output (signedRows field lo hi rs ss) cap)
    (CofinalCappedSuccessfulMainCm.output (receiptRows lo hi rs) cap)) (fun _=>[]) []

theorem reached {N : ℕ} (live : Store Live Cell) (field lo hi M cap : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N))
    (readMain : live historyAt=(batch (mainFrame lo hi) rs).reverse)
    (signed : live signedAt=(batch (ReachedRow.output field lo hi) ss).reverse)
    (tally : live tallyAt=Arena.tally cap)
    (paired : ss.map (ReachedRow.receipt lo hi)=rs.map (frame lo hi))
    (time : 30 ≤ M) (fits : ∀ r∈rs,width (mainFrame lo hi r) ≤ M) :
    block.Exec (Block.fill Scratch live) (returned live field lo hi cap rs ss) []
      (fee field lo hi M cap rs ss+1+CofinalPairedSuccessfulMainCapCm.cost
        (signedRows field lo hi rs ss) (receiptRows lo hi rs) cap) := by
  have prep := load_reached live field lo hi M cap rs ss readMain signed tally paired time fits
  have clip := capLink.drawRun (CofinalPairedSuccessfulMainCapCm.reached
    (signedRows field lo hi rs ss) (receiptRows lo hi rs) cap)
    (m:=loaded live field lo hi cap rs ss) (s:=returned live field lo hi cap rs ss)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(p|_)) h
      · rfl
      · exact (off capLink _ h p rfl).elim
      · rfl)
  exact prep.draw.seq clip

theorem capped_archives {N : ℕ} (live : Store Live Cell) (field lo hi cap : ℕ)
    (rs : List (Record N)) (ss : List (ReachedRow N))
    (paired : ss.map (ReachedRow.receipt lo hi)=rs.map (frame lo hi)) :
    let picked := ((ss.zip (flags rs)).filter Prod.snd).take cap
    returned live field lo hi cap rs ss signedOut =
      (batch (ReachedRow.output field lo hi ∘ Prod.fst) picked).reverse ∧
    returned live field lo hi cap rs ss receiptOut =
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst) picked).reverse := by
  intro picked
  obtain ⟨one,two⟩ := CofinalPairedSuccessfulMainCapCm.aligned field lo hi cap ss rs paired
  constructor
  · change (batch id ((RetainedSignedMainFramesCm.retained (signedRows field lo hi rs ss)).take cap)).reverse=_
    rw [show (RetainedSignedMainFramesCm.retained (signedRows field lo hi rs ss)).take cap=
      picked.map (ReachedRow.output field lo hi ∘ Prod.fst) from one]
    simp only [batch,List.flatMap_map,id_eq,Function.comp_apply]
  · change (batch id ((RetainedSignedMainFramesCm.retained (receiptRows lo hi rs)).take cap)).reverse=_
    rw [show (RetainedSignedMainFramesCm.retained (receiptRows lo hi rs)).take cap=
      picked.map (ReachedRow.receipt lo hi ∘ Prod.fst) from two]
    simp only [batch,List.flatMap_map,id_eq,Function.comp_apply]

end CofinalPairedMainCapLoadCm

#print axioms CofinalPairedMainCapLoadCm.load_reached
#print axioms CofinalPairedMainCapLoadCm.reached
#print axioms CofinalPairedMainCapLoadCm.capped_archives
