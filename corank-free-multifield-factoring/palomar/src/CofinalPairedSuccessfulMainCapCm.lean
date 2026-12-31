/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalCappedSuccessfulMainCm
public import CofinalMainReceiptMountCm

public section

/-! Use one success mask and one stock ceiling on both the signed
Main frames and their projected demand receipts. -/
noncomputable section
namespace CofinalPairedSuccessfulMainCapCm

open BitTape BitXCode BitTape.Packing
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open MainOutcomeBitsCm (flags successful)
open RetainedSignedMainFramesCm (Entry retained)
open ExpandedRadixRecoveryCm (injection)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 7800000

abbrev Cap := CofinalCappedSuccessfulMainCm.Tape
abbrev Tape := Cap ⊕ Cap
private def signedLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def receiptLink := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)

@[expose] def bank (signed receipt : Store Cap Cell) : Store Tape Cell := Sum.elim signed receipt

def block := (signedLink.drawSub CofinalCappedSuccessfulMainCm.block).seq
  (receiptLink.drawSub CofinalCappedSuccessfulMainCm.block)

@[expose] def cost (signed receipt : List Entry) (n : ℕ) :=
  CofinalCappedSuccessfulMainCm.fee signed n+1+CofinalCappedSuccessfulMainCm.fee receipt n

theorem reached (signed receipt : List Entry) (n : ℕ) :
    block.Exec (bank (CofinalCappedSuccessfulMainCm.input signed n) (CofinalCappedSuccessfulMainCm.input receipt n))
      (bank (CofinalCappedSuccessfulMainCm.output signed n) (CofinalCappedSuccessfulMainCm.output receipt n))
      [] (cost signed receipt n) := by
  let a := CofinalCappedSuccessfulMainCm.input signed n
  let b := CofinalCappedSuccessfulMainCm.input receipt n
  let c := CofinalCappedSuccessfulMainCm.output signed n
  let d := CofinalCappedSuccessfulMainCm.output receipt n
  have first := signedLink.drawRun (CofinalCappedSuccessfulMainCm.reached signed n)
    (m:=bank a b) (s:=bank c b) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|i) off
      · cases (off.symm.trans (signedLink.forward i (.inl i) rfl))
      · rfl)
  have second := receiptLink.drawRun (CofinalCappedSuccessfulMainCm.reached receipt n)
    (m:=bank c b) (s:=bank c d) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|i) off
      · rfl
      · cases (off.symm.trans (receiptLink.forward i (.inr i) rfl)))
  exact first.seq second

theorem aligned {N : ℕ} (field lo hi cap : ℕ)
    (signed : List (ReachedRow N)) (main : List (Record N))
    (same : signed.map (ReachedRow.receipt lo hi)=main.map (frame lo hi)) :
    let picked := ((signed.zip (flags main)).filter Prod.snd).take cap
    (retained ((signed.map (ReachedRow.output field lo hi)).zip (flags main))).take cap =
      picked.map (ReachedRow.output field lo hi ∘ Prod.fst) ∧
    (retained ((main.map (frame lo hi)).zip (flags main))).take cap =
      picked.map (ReachedRow.receipt lo hi ∘ Prod.fst) := by
  intro picked
  have transfer {R : Type} (xs : List R) (f : R→T) (mask : List Bool) :
      (retained ((xs.map f).zip mask)).take cap=
      (((xs.zip mask).filter Prod.snd).take cap).map (f ∘ Prod.fst) := by
    have before : retained ((xs.map f).zip mask) =
        ((xs.zip mask).filter Prod.snd).map (f ∘ Prod.fst) := by
      induction xs generalizing mask with
      | nil => rfl
      | cons r rs ih =>
        cases mask with
        | nil => rfl
        | cons keep more =>
          cases keep with
          | false =>
            simp only [RetainedSignedMainFramesCm.retained, List.map_cons, List.zip_cons_cons, List.filter_cons,
              Bool.false_eq_true, ↓reduceIte]
            exact ih more
          | true =>
            simp only [RetainedSignedMainFramesCm.retained, List.map_cons, List.zip_cons_cons, List.filter_cons,
              ↓reduceIte, Function.comp_apply]
            congr 1
            exact ih more
    rw [before, List.map_take]
  exact ⟨transfer signed (ReachedRow.output field lo hi) (flags main),
    by rw [←same]; exact transfer signed (ReachedRow.receipt lo hi) (flags main)⟩

end CofinalPairedSuccessfulMainCapCm

#print axioms CofinalPairedSuccessfulMainCapCm.reached
#print axioms CofinalPairedSuccessfulMainCapCm.aligned
