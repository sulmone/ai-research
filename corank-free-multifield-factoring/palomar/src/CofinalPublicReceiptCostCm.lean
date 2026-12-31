/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainReceiptMountCm
public import CofinalPrepareReceiptsCm
public import Batteries.Tactic.OpenPrivate
import all CofinalMainReceiptMountCm
public import CofinalWinningSurveyMountCm
import all CofinalWinningSurveyMountCm
import all CofinalPrepareReceiptsCm
import all CofinalMainSignedSchedulerCm
import all ResidentTreeProjectionCm
import all TreeTapePairCm
import all CofinalWidePortsMountCm
import all CofinalNarrowWideStageCm

public section

/-! Expose the physical Main receipt and post-Main copy charges,
including each sequence transition and the winning survey header mount. -/
noncomputable section
namespace CofinalPublicReceiptCostCm

open BitTape BitXCode BitYBackend Filter BitTape.Packing
open InitialMainSignedLedgerCm (ReachedRow)
open CofinalMainReceiptMountCm (Tape Full Scratch bank signedAt historyAt wideAt installed)
open CofinalMainReceiptMountCm (history wide)
open private copy orient zero localWalk clear reverseAt walkAt orientPort from CofinalMainReceiptMountCm
open private inside clonePlan cloneBounds pair arm compile select finish store projected
  codecAt codecLink pairLink from CofinalWinningSurveyMountCm
open scoped Classical
local instance : DecidableEq Full := Classical.decEq _
local instance : DecidableEq CofinalWinningSurveyMountCm.Full := Classical.decEq _

set_option maxRecDepth 39000
set_option maxHeartbeats 7500000

@[expose] def receiptWork (rawCells receiptCells rows M : ℕ) : ℕ :=
  4*rawCells + 7*receiptCells + (rows*(Walk.unit MainReceiptProjectionCm.program M+2)+1) + 26

theorem receipt {N : ℕ} (m : Store Tape Cell) (lo hi M : ℕ) (rows : List (ReachedRow N))
    (saved : m signedAt=(batch (ReachedRow.output 0 lo hi) rows).reverse)
    (emptyHistory : m historyAt=[]) (emptyWide : m wideAt=[])
    (fits : MainReceiptProjectionCm.fits lo hi M rows) :
    CofinalMainReceiptMountCm.block.Exec m (installed m (batch (ReachedRow.receipt lo hi) rows).reverse)
      (receiptWork (batch (ReachedRow.output 0 lo hi) rows).length
        (batch (ReachedRow.receipt lo hi) rows).length rows.length M) := by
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
  have executed := (((((a.seq b).seq c).seq d).seq e).seq f).seq g
  have bill : 3*raw.reverse.length+4+1+(raw.length+1)+1+1+1+
      (rows.length*(Walk.unit MainReceiptProjectionCm.program M+2)+1)+1+
      (3*receipt.length+4)+1+(4*receipt.length+7)+1+3 =
      receiptWork raw.length receipt.length rows.length M := by
    rw [List.length_reverse]
    unfold receiptWork
    omega
  rw [bill] at executed
  simpa only [CofinalMainReceiptMountCm.block,raw,receipt,List.length_reverse] using
    (BitTape.Mod.Mount.hide_exec (P := CofinalMainReceiptMountCm.inside) executed)


theorem receipt_rate {X : ℕ → Type} {a : ℝ} {rawCells receiptCells rows M : Cost X}
    (rawRate : Rate a rawCells) (printedRate : Rate a receiptCells) (rowRate : Rate a rows)
    (width : Rate 0 M) :
    Rate a (fun N x => receiptWork (rawCells N x) (receiptCells N x) (rows N x) (M N x)) := by
  have scan := Walk.price_rate MainReceiptProjectionCm.program width rowRate
  apply (((((Rate.c 4).left rawRate).add ((Rate.c 7).left printedRate)).add scan).add
    ((Rate.c 26).widen rawRate.sign)).mono
  exact Eventually.of_forall fun N x => by
    unfold receiptWork Walk.price
    omega

section Prepare
open CofinalPrepareReceiptsCm (solverSigned stockReceipt solverQuota signedSource stockSource quotaSource ready prepared)

@[expose] def surveyWork (x : CofinalWinningSurveyHeadersCm.Input) : ℕ :=
  let a := TreeIO.width (ProbePlanNumbersCm.saved x.plan)
  let b := TreeIO.width (BandLowerDependenciesCm.bounds x.firstLo x.firstHi)
  let out := CofinalWinningSurveyHeadersCm.output x
  (((((((3 * a + 4) + 1 + (3 * b + 4)) + 1 + TreeTapePairCm.fee (ProbePlanNumbersCm.saved x.plan)) + 1 + 1) + 1 +
    CofinalWinningSurveyHeadersCm.bill x) + 1 + ResidentTreeProjectionCm.fee [false] out) + 1 +
    ResidentTreeProjectionCm.fee [true] out) + 1 + (TreeIO.width out + 2)

theorem survey_exec (m : Store CofinalWinningSurveyMountCm.Tape Cell)
    (x : CofinalWinningSurveyHeadersCm.Input)
    (saved : m CofinalWidePortsMountCm.savedAt = TreeIO.tape (ProbePlanNumbersCm.saved x.plan))
    (bounds : m CofinalWinningSurveyMountCm.firstBoundsAt =
      TreeIO.tape (BandLowerDependenciesCm.bounds x.firstLo x.firstHi))
    (noWide : m CofinalWinningSurveyMountCm.wideAt = [])
    (noMask : m CofinalWinningSurveyMountCm.maskAt = []) :
    CofinalWinningSurveyMountCm.block.Exec m (CofinalWinningSurveyMountCm.installed m x) (surveyWork x) := by
  let a := TreeIO.tape (ProbePlanNumbersCm.saved x.plan)
  let b := TreeIO.tape (BandLowerDependenciesCm.bounds x.firstLo x.firstHi)
  let one := store m (Pair.setup [] a [] [])
  let two := store m (Pair.setup b a [] [])
  let packed := store m (TreeIO.state (CofinalWinningSurveyHeadersCm.input x) false)
  let armed := store m (TreeIO.state (CofinalWinningSurveyHeadersCm.input x) true)
  let printed := store m (TreeIO.state (CofinalWinningSurveyHeadersCm.output x) false)
  let w := CofinalWidePortsMountCm.write m CofinalWinningSurveyMountCm.wideAt
    (TreeIO.tape (CofinalWinningSurveyHeadersCm.wide x))
  have c : clonePlan.Exec (Block.fill CofinalWinningSurveyMountCm.Scratch m) one (3 * a.length + 4) :=
    Block.copy_exec (.inl CofinalWidePortsMountCm.savedAt) (codecAt .arg) (by nofun)
      (m := Block.fill CofinalWinningSurveyMountCm.Scratch m) (s := one) saved rfl rfl (by
        rintro (_ | (i | j)) off
        · rfl
        · cases i <;> first | rfl | exact (off rfl).elim
        · cases j <;> rfl)
  have d : cloneBounds.Exec one two (3 * b.length + 4) :=
    Block.copy_exec (.inl CofinalWinningSurveyMountCm.firstBoundsAt) (codecAt .x) (by nofun)
      (m := one) (s := two) bounds rfl rfl (by
        rintro (_ | (i | j)) off
        · rfl
        · cases i <;> first | rfl | exact (off rfl).elim
        · cases j <;> rfl)
  have e := pairLink.subrun (TreeTapePairCm.exec (ProbePlanNumbersCm.saved x.plan)
    (BandLowerDependenciesCm.bounds x.firstLo x.firstHi)) (m := two) (s := packed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | (i | j)) off
      · rfl
      · cases i <;> first | rfl | cases (off.symm.trans (pairLink.forward .x (codecAt .arg) rfl)) |
          cases (off.symm.trans (pairLink.forward .out (codecAt .x) rfl))
      · cases j <;> rfl)
  have f : arm.Exec packed armed 1 := by
    apply Order.Control.exec
    rintro (p | (i | j))
    · simp [codecAt, Cmd.act]; rfl
    · cases i <;> simp [codecAt, Cmd.act] <;> rfl
    · cases j <;> simp [codecAt, Cmd.act] <;> rfl
  have g := codecLink.subrun (CofinalWinningSurveyHeadersCm.computed x) (m := armed) (s := printed)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (i | j)) off
      · rfl
      · cases (off.symm.trans (codecLink.forward i (codecAt i) rfl))
      · cases j <;> rfl)
  have h := projected m x false noWide
  have k := projected w x true ((show w CofinalWinningSurveyMountCm.maskAt =
    m CofinalWinningSurveyMountCm.maskAt from ite_eq_right (by nofun)).trans noMask)
  have clear : finish.Exec (store (CofinalWinningSurveyMountCm.installed m x)
      (TreeIO.state (CofinalWinningSurveyHeadersCm.output x) false))
      (Block.fill CofinalWinningSurveyMountCm.Scratch (CofinalWinningSurveyMountCm.installed m x))
      ((TreeIO.tape (CofinalWinningSurveyHeadersCm.output x)).length + 2) :=
    Block.clear_exec (a := TreeIO.tape (CofinalWinningSurveyHeadersCm.output x)) _ rfl rfl (by
      rintro (_ | (i | j)) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases j <;> rfl)
  have linked := ((((((c.seq d).seq e).seq f).seq g).seq h).seq k).seq clear
  simpa only [CofinalWinningSurveyMountCm.block, surveyWork, a, b, TreeIO.tape_len] using
    (BitTape.Mod.Mount.hide_exec (P := inside) linked)

@[expose] def preparedWork (resident jobs wide signed stock quota : ℕ) :=
  resident + jobs + wide + 3*signed + 3*stock + 3*quota + 17

@[expose] def preparedSurveyWork (resident jobs wide signed stock quota survey : ℕ) :=
  preparedWork resident jobs wide signed stock quota + 1 + survey + 1 + 1

theorem prepared {initial resident history wide : CofinalPrepareReceiptsCm.Tape → List Cell}
    {feeA feeB feeC : ℕ}
    (x : CofinalWinningSurveyHeadersCm.Input)
    (a : CofinalHistoryResidentMountCm.block.Exec initial resident feeA)
    (b : CofinalHistoryJobsMountCm.block.Exec resident history feeB)
    (c : CofinalWidePortsMountCm.block.Exec history wide feeC)
    (signedFree : wide solverSigned=[]) (stockFree : wide stockReceipt=[]) (quotaFree : wide solverQuota=[])
    (saved : wide CofinalWidePortsMountCm.savedAt = TreeIO.tape (ProbePlanNumbersCm.saved x.plan))
    (bounds : wide CofinalWinningSurveyMountCm.firstBoundsAt =
      TreeIO.tape (BandLowerDependenciesCm.bounds x.firstLo x.firstHi))
    (noWide : wide CofinalWinningSurveyMountCm.wideAt=[])
    (noMask : wide CofinalWinningSurveyMountCm.maskAt=[])
    (noRuleCtx : wide CofinalPrepareReceiptsCm.ruleCtxAt=[])
    (noCertCtx : wide CofinalPrepareReceiptsCm.certCtxAt=[])
    (noScanCtx : wide CofinalPrepareReceiptsCm.scanCtxAt=[])
    (noMaskWalkCtx : wide CofinalPrepareReceiptsCm.maskWalkCtxAt=[]) :
    CofinalPrepareReceiptsCm.block.Exec initial (prepared wide x)
      (preparedSurveyWork feeA feeB feeC (wide signedSource).length (wide stockSource).length
        (wide quotaSource).length (surveyWork x)) := by
  have rows := CofinalPrepareReceiptsCm.recovery_rows wide signedFree stockFree
  have threshold := CofinalPrepareReceiptsCm.solver_quota wide quotaFree
  have run0 := ((a.seq b).seq c).seq (rows.seq threshold)
  have amount :
      (feeA+1+feeB+1+feeC)+1+
        ((3*(wide signedSource).length+4)+1+(3*(wide stockSource).length+4)+1+(3*(wide quotaSource).length+4)) =
      preparedWork feeA feeB feeC (wide signedSource).length (wide stockSource).length (wide quotaSource).length := by
    unfold preparedWork
    omega
  rw [amount] at run0
  have hSaved : ready wide CofinalWidePortsMountCm.savedAt = TreeIO.tape (ProbePlanNumbersCm.saved x.plan) :=
    (CofinalPrepareReceiptsCm.ready_other wide (by nofun) (by nofun) (by nofun)).trans saved
  have hBounds : ready wide CofinalWinningSurveyMountCm.firstBoundsAt =
      TreeIO.tape (BandLowerDependenciesCm.bounds x.firstLo x.firstHi) :=
    (CofinalPrepareReceiptsCm.ready_other wide (by nofun) (by nofun) (by nofun)).trans bounds
  have hNoWide : ready wide CofinalWinningSurveyMountCm.wideAt = [] :=
    (CofinalPrepareReceiptsCm.ready_other wide (by nofun) (by nofun) (by nofun)).trans noWide
  have hNoMask : ready wide CofinalWinningSurveyMountCm.maskAt = [] :=
    (CofinalPrepareReceiptsCm.ready_other wide (by nofun) (by nofun) (by nofun)).trans noMask
  have hSurv := survey_exec (ready wide) x hSaved hBounds hNoWide hNoMask
  have hNoRule : CofinalWinningSurveyMountCm.installed (ready wide) x CofinalPrepareReceiptsCm.ruleCtxAt = [] := by
    unfold CofinalWinningSurveyMountCm.installed CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact (CofinalPrepareReceiptsCm.ready_other wide (by nofun) (by nofun) (by nofun)).trans noRuleCtx
  have hNoCert : CofinalWinningSurveyMountCm.installed (ready wide) x CofinalPrepareReceiptsCm.certCtxAt = [] := by
    unfold CofinalWinningSurveyMountCm.installed CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact (CofinalPrepareReceiptsCm.ready_other wide (by nofun) (by nofun) (by nofun)).trans noCertCtx
  have hNoScan : CofinalWinningSurveyMountCm.installed (ready wide) x CofinalPrepareReceiptsCm.scanCtxAt = [] := by
    unfold CofinalWinningSurveyMountCm.installed CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact (CofinalPrepareReceiptsCm.ready_other wide (by nofun) (by nofun) (by nofun)).trans noScanCtx
  have hNoMaskWalk : CofinalWinningSurveyMountCm.installed (ready wide) x CofinalPrepareReceiptsCm.maskWalkCtxAt = [] := by
    unfold CofinalWinningSurveyMountCm.installed CofinalWidePortsMountCm.write
    rw [ite_eq_right (by nofun), ite_eq_right (by nofun)]
    exact (CofinalPrepareReceiptsCm.ready_other wide (by nofun) (by nofun) (by nofun)).trans noMaskWalkCtx
  have hSeed := CofinalPrepareReceiptsCm.seed_nil_ctx
    (CofinalWinningSurveyMountCm.installed (ready wide) x) hNoRule hNoCert hNoScan hNoMaskWalk
  exact (run0.seq hSurv).seq hSeed

theorem prepared_rate {X : ℕ → Type} {a : ℝ} {resident jobs wide signed stock quota : Cost X}
    (residentRate : Rate a resident) (jobRate : Rate a jobs) (wideRate : Rate a wide)
    (signedRate : Rate a signed) (stockRate : Rate a stock) (quotaRate : Rate a quota) :
    Rate a (fun N x => preparedWork (resident N x) (jobs N x) (wide N x)
      (signed N x) (stock N x) (quota N x)) := by
  exact ((((((residentRate.add jobRate).add wideRate).add ((Rate.c 3).left signedRate)).add
    ((Rate.c 3).left stockRate)).add ((Rate.c 3).left quotaRate)).add ((Rate.c 17).widen wideRate.sign))

theorem preparedSurvey_rate {X : ℕ → Type} {a : ℝ} {resident jobs wide signed stock quota survey : Cost X}
    (residentRate : Rate a resident) (jobRate : Rate a jobs) (wideRate : Rate a wide)
    (signedRate : Rate a signed) (stockRate : Rate a stock) (quotaRate : Rate a quota)
    (surveyRate : Rate a survey) :
    Rate a (fun N x => preparedSurveyWork (resident N x) (jobs N x) (wide N x)
      (signed N x) (stock N x) (quota N x) (survey N x)) :=
  ((((prepared_rate residentRate jobRate wideRate signedRate stockRate quotaRate).add
    ((Rate.c 1).widen wideRate.sign)).add surveyRate).add
    ((Rate.c 1).widen wideRate.sign)).add ((Rate.c 1).widen wideRate.sign)

end Prepare
end CofinalPublicReceiptCostCm

#print axioms CofinalPublicReceiptCostCm.receipt
#print axioms CofinalPublicReceiptCostCm.receipt_rate
#print axioms CofinalPublicReceiptCostCm.survey_exec
#print axioms CofinalPublicReceiptCostCm.prepared
#print axioms CofinalPublicReceiptCostCm.prepared_rate
#print axioms CofinalPublicReceiptCostCm.preparedSurvey_rate
