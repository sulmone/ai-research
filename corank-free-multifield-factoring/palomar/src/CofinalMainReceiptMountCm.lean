/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainReceiptProjectionCm
public import CofinalMainSignedSchedulerCm
public import CofinalNarrowWideStageCm
public import BitTapeModMount
import all BitTapeModMount

public section

/-! Copy the actual numbered Main receipts once into each demand reader. -/
noncomputable section
namespace CofinalMainReceiptMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open InitialMainSignedLedgerCm (ReachedRow)

set_option maxRecDepth 39000
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 160000

abbrev Main := CofinalMainSignedSchedulerCm.Tape
abbrev Next := CofinalNarrowWideStageCm.Tape
abbrev Tape := Main ⊕ Next
abbrev Scratch := Unit ⊕ Walk.Port
abbrev Full := Tape ⊕ Scratch
local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq Full := Classical.decEq _

@[expose] def signedAt : Tape := .inl CofinalMainSignedContextCm.signedPort
@[expose] def historyAt : Tape := .inr (.inl (.inl (.inl HistoryDemandLiveInputCm.mainLedger)))
@[expose] def rawWideAt : WideReachedMainErasureCm.Port := .inl (.inl (.inl CappedPrivateDescendantBatchCm.descendantPort))
@[expose] def wideAt : Tape := .inr (.inr (.inl (NarrowWideFactorMountCm.wideAt rawWideAt)))

private def reverseAt : Full := .inr (.inl ())
private def walkAt (p : Walk.Port) : Full := .inr (.inr p)
private def localWalk := injection walkAt (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))
private def orientPort : Bool → Full
  | false=>reverseAt
  | true=>walkAt .src
private def orient := injection orientPort (by intro i j eq;cases i <;> cases j <;> cases eq <;> rfl)

private def copy := Block.copy (.inl signedAt : Full) reverseAt (by nofun)
def history := Block.copy (walkAt .out) (.inl historyAt) (by nofun)
def wide := Block.move (walkAt .out) (.inl wideAt) (by nofun)
private def zero := Order.Control.one (fun (_ : View Full Cell) p=>match p with
  | .inr (.inr .ctx)=>.push (.bit true)
  | _=>.stay)
private def clear := Block.clear (walkAt .ctx)

def inside := (((((copy.seq (orient.subcall PrivateRowChronologyCm.flush)).seq zero).seq
  (localWalk.subcall MainReceiptProjectionCm.scan)).seq history).seq wide).seq clear

def block := BitTape.Mod.Mount.hide inside

@[expose] def installed (m : Store Tape Cell) (main : List Cell) : Store Tape Cell :=
  fun p=>if p=historyAt ∨ p=wideAt then main else m p

@[expose] def bank (m : Store Tape Cell) (raw : List Cell) (walk : Store Walk.Port Cell) : Store Full Cell :=
  Sum.elim m (Sum.elim (fun _=>raw) walk)

theorem exact_frames {N : ℕ} (lo hi : ℕ) (signed : List (ReachedRow N))
    (rows : List (CappedPrivateDescendantDemandCm.Record N))
    (same : signed.map (ReachedRow.receipt lo hi)=rows.map (CappedPrivateDescendantDemandCm.frame lo hi)) :
    (batch (ReachedRow.receipt lo hi) signed).reverse=(batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse := by
  have eq := congrArg (fun frames : List T=>(batch id frames).reverse) same
  simpa only [batch,List.flatMap_map,id_eq,HistoryDemandSurveyCm.mainFrame] using eq

theorem reached {N : ℕ} (m : Store Tape Cell) (lo hi M : ℕ) (rows : List (ReachedRow N))
    (saved : m signedAt=(batch (ReachedRow.output 0 lo hi) rows).reverse)
    (emptyHistory : m historyAt=[]) (emptyWide : m wideAt=[])
    (fits : MainReceiptProjectionCm.fits lo hi M rows) :
    ∃ paid,block.Exec m (installed m (batch (ReachedRow.receipt lo hi) rows).reverse) paid := by
  let raw := batch (ReachedRow.output 0 lo hi) rows
  let receipt := (batch (ReachedRow.receipt lo hi) rows).reverse
  let copied := bank m raw.reverse (fun _=>[])
  let ordered := bank m [] (Walk.bank raw [] [] [] [])
  let armed := bank m [] (Walk.place raw .nil [])
  let printed := bank m [] (Walk.place [] .nil receipt)
  let h := fun i=>if i=historyAt then receipt else m i
  let staged := bank h [] (Walk.place [] .nil receipt)
  let out := bank (installed m receipt) [] (Walk.place [] .nil [])
  have a : copy.Exec (Block.fill Scratch m) copied (3*raw.reverse.length+4) :=
    Block.copy_exec (m:=Block.fill Scratch m) (s:=copied) (a:=raw.reverse) _ _ _ saved rfl rfl (by
      rintro (_|(u|_)) off
      · rfl
      · cases u
        exact (off rfl).elim
      · rfl)
  have b := orient.subrun (PrivateRowChronologyCm.flush_exec raw []) (m:=copied) (s:=ordered)
    (by intro i;cases i <;> rfl) (by
      rintro (_|_)
      · rfl
      · change raw++[]=raw
        exact List.append_nil _) (by
      rintro (_|(u|p)) off
      · rfl
      · cases u
        cases (off.symm.trans (orient.forward false reverseAt rfl))
      · cases p <;> first | rfl | cases (off.symm.trans (orient.forward true (walkAt .src) rfl)))
  have c : zero.Exec ordered armed 1 := by
    apply Order.Control.exec
    rintro (_|(_|p))
    · rfl
    · rfl
    · cases p <;> rfl
  have d := localWalk.subrun (MainReceiptProjectionCm.scanned lo hi M rows [] fits)
    (m:=armed) (s:=printed) (fun _=>rfl) (by
      intro p
      cases p
      · rfl
      · rfl
      · change receipt++[]=receipt
        exact List.append_nil _
      · rfl
      · rfl)
    (by rintro (_|(_|p)) off; rfl; rfl; cases (off.symm.trans (localWalk.forward p (walkAt p) rfl)))
  have e : history.Exec printed staged (3*receipt.length+4) :=
    Block.copy_exec (m:=printed) (s:=staged) (a:=receipt) _ _ _ rfl emptyHistory
      (by change (if historyAt=historyAt then receipt else m historyAt)=receipt; rw [ite_eq_left rfl]) (by
        rintro (p|_) off
        · change m p=(if p=historyAt then receipt else m p)
          have away : p≠historyAt := fun same=>off (congrArg Sum.inl same)
          rw [ite_eq_right away]
        · rfl)
  have separate : wideAt≠historyAt := by nofun
  have available : h wideAt=[] := by simp [h,separate,emptyWide]
  have f : wide.Exec staged out (4*receipt.length+7) :=
    Block.move_exec (m:=staged) (s:=out) (a:=receipt) _ _ _ rfl available rfl
      (by simp [out,installed,bank]) (by
        rintro (p|(_|q)) off other
        · have away : p≠wideAt := fun same=>other (congrArg Sum.inl same)
          change (if p=historyAt then receipt else m p)=(if p=historyAt ∨ p=wideAt then receipt else m p)
          simp [away]
        · rfl
        · cases q <;> first | rfl | exact (off rfl).elim)
  have g : clear.Exec out (Block.fill Scratch (installed m receipt)) 3 :=
    Block.clear_exec (m:=out) (s:=Block.fill Scratch (installed m receipt)) (a:=[Cell.bit true]) _ rfl rfl (by
      rintro (_|(_|p)) off
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  exact ⟨_,BitTape.Mod.Mount.hide_exec ((((((a.seq b).seq c).seq d).seq e).seq f).seq g)⟩

end CofinalMainReceiptMountCm

#print axioms CofinalMainReceiptMountCm.exact_frames
#print axioms CofinalMainReceiptMountCm.reached
