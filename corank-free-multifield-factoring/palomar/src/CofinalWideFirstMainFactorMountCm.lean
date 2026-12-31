/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstMixedCm
public import MainReachedFactorReturnCm

public section

/-! Scan the copied original Main receipts before preparing Wide's
demand. A reached proper factor keeps the checked Compact output. -/
noncomputable section
namespace CofinalWideFirstMainFactorMountCm

open BitTape BitXCode BitTape.Packing
open CofinalWinningDriverCm (Tape receipt)
open MainReachedFactorReturnCm (bank scanFee)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame)
open MainFactorPickCm (Fits Proper first saved)
open ExpandedRadixRecoveryCm (injection)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8200000
set_option synthInstance.maxSize 145000

abbrev Factor := MainReachedFactorReturnCm.Port
abbrev Ledger := MainReachedFactorReturnCm.Base
abbrev Full := Tape ⊕ Factor
abbrev Shared := Compact.Stack ⊕ Unit

@[expose] def historyAt : Tape := .inr CofinalMainReceiptMountCm.historyAt
private def sourceAt : Factor := .inr (.inl CappedPrivateDescendantBatchCm.descendantPort)
private def answerAt : Factor := .inl (.inr .x)

private def sharedIn : Shared → Factor
  | .inl p => .inl (.inl p)
  | .inr _ => sourceAt

private def sharedOut : Shared → Tape
  | .inl p => .inl p
  | .inr _ => historyAt

private theorem sharedIn_inj : Function.Injective sharedIn := by
  rintro (x|⟨⟩) (y|⟨⟩) eq <;> cases eq <;> rfl

private theorem sharedOut_inj : Function.Injective sharedOut := by
  rintro (x|⟨⟩) (y|⟨⟩) eq <;> cases eq <;> rfl

private def port (p : Factor) : Full :=
  if shared : ∃ i, sharedIn i=p then .inl (sharedOut (Classical.choose shared)) else .inr p

private theorem port_inj : Function.Injective port := by
  intro a b eq
  unfold port at eq
  by_cases ha : ∃ i, sharedIn i=a <;> by_cases hb : ∃ i, sharedIn i=b
  · simp only [ha,hb,↓reduceDIte] at eq
    exact (Classical.choose_spec ha).symm.trans
      ((congrArg sharedIn (sharedOut_inj (Sum.inl.inj eq))).trans (Classical.choose_spec hb))
  · simp only [ha,hb,↓reduceDIte] at eq; cases eq
  · simp only [ha,hb,↓reduceDIte] at eq; cases eq
  · simp only [ha,hb,↓reduceDIte] at eq; exact Sum.inr.inj eq

private def wire := injection port port_inj
private def outer := injection (J:=Full) Sum.inl (fun _ _ eq=>Sum.inl.inj eq)

private theorem shared_wire (i : Shared) : port (sharedIn i) = .inl (sharedOut i) := by
  unfold port
  let existsWire : ∃ j, sharedIn j=sharedIn i := ⟨i,rfl⟩
  rw [dite_eq_left existsWire, sharedIn_inj (Classical.choose_spec existsWire)]

private theorem hidden_answer : port answerAt = .inr answerAt := by
  unfold port
  apply dite_eq_right
  rintro ⟨(p|⟨⟩),h⟩ <;> cases h

private def live (m : Store Tape Cell) (answer : T) : Store Full Cell :=
  Sum.elim m (fun p=>if p=answerAt then TreeIO.tape answer else [])

private def mainLedger (m : Store Tape Cell) : Store Ledger Cell :=
  fun p=>if p=CappedPrivateDescendantBatchCm.descendantPort then m historyAt else []

@[expose] def compactProjection (m : Store Tape Cell) : Store Compact.Stack Cell := fun p=>m (.inl p)
@[expose] def returned (m : Store Tape Cell) (state : Store Compact.Stack Cell) : Store Tape Cell :=
  Sum.elim state (fun i=>m (.inr i))

private theorem wire_input (m : Store Tape Cell) (answer : T) :
    ∀ p, bank (compactProjection m) (mainLedger m) (Walk.place [] answer []) [] p = live m answer (port p) := by
  intro p
  by_cases shared : ∃ i, sharedIn i=p
  · obtain ⟨i,rfl⟩ := shared
    rw [shared_wire]
    rcases i with (p|⟨⟩)
    · rfl
    · simp [sharedIn,sharedOut,sourceAt,mainLedger,bank,live]
  · rw [port,dite_eq_right shared]
    rcases p with ((p|p)|(p|b))
    · exact (shared ⟨.inl p,rfl⟩).elim
    · cases p <;> simp [bank,live,answerAt,Walk.place,Walk.bank]
    · have distinct : p≠CappedPrivateDescendantBatchCm.descendantPort := by
        intro h
        subst p
        exact shared ⟨.inr (),rfl⟩
      simp [mainLedger,bank,live,distinct,answerAt]
    · cases b <;> simp [bank,live,answerAt,Walk.place,Walk.bank]

private theorem ledger_same (m : Store Tape Cell) (s : Store Compact.Stack Cell) :
    mainLedger (returned m s)=mainLedger m := by
  funext p
  unfold mainLedger
  split <;> rfl

private def arm := Order.Control.one (fun (_ : View Full Cell) p=>
  if p=.inr answerAt then .push (.bit true) else .stay)

private def scan := wire.subcall MainReachedFactorReturnCm.block
private def hit (v : View Full Cell) := v (.inr answerAt) == some (.bit false)
private def idle := (Order.Control.one (fun (_ : View Full Cell) _=>.stay)).draw
private def clear := Block.clear (.inr answerAt : Full)

def inside (next : Draw.Block Tape) : Draw.Block Full :=
  (arm.seq scan).draw.seq ((Draw.Block.choose hit idle (outer.drawSub next)).seq clear.draw)

def block (next : Draw.Block Tape) : Draw.Block Tape := BitTape.Private.hide (inside next)

def continuation (prepare : Block Tape) (narrow : Draw.Block Tape) : Draw.Block Tape :=
  (receipt.subcall CofinalMainReceiptMountCm.block).draw.seq
    (block (prepare.draw.seq (CofinalWideFirstMixedCm.body narrow)))

private theorem armed (m : Store Tape Cell) : arm.Exec (Block.fill Factor m) (live m .nil) 1 := by
  apply Order.Control.exec
  rintro (p|a)
  · simp [arm,live,Block.fill,Cmd.act]
  · by_cases which : a=answerAt
    · subst a
      simp [arm,live,Block.fill,TreeIO.tape,TreeIO.word,bits,Cmd.act]
    · simp [arm,live,which,Block.fill,Cmd.act]

private theorem cleared (m : Store Tape Cell) (y : T) :
    clear.Exec (live m y) (Block.fill Factor m) ((TreeIO.tape y).length+2) := by
  apply Block.clear_exec (.inr answerAt : Full) (by simp [live]) rfl
  rintro (p|a) off
  · rfl
  · exact ite_eq_right (fun h=>off (congrArg Sum.inr h))

private theorem scanned {N : ℕ} (m : Store Tape Cell)
    (lo hi M : ℕ) (rows : List (Record N)) (fits : Fits lo hi M rows)
    (read : m historyAt=(batch (mainFrame lo hi) rows).reverse)
    (absent : first rows=Option.none) :
    scan.Exec (live m .nil) (live m .nil) (scanFee lo hi M rows+1+3) := by
  have named : mainLedger m CappedPrivateDescendantBatchCm.descendantPort =
      (batch (mainFrame lo hi) rows).reverse := by simpa [mainLedger] using read
  have localRun := MainReachedFactorReturnCm.none (compactProjection m) (mainLedger m) lo hi M rows fits named absent
  exact wire.subrun localRun (wire_input m .nil) (wire_input m .nil) (fun _ _=>rfl)

theorem none (next : Draw.Block Tape) {N : ℕ} (m out : Store Tape Cell)
    (lo hi M : ℕ) (rows : List (Record N)) (fits : Fits lo hi M rows)
    (read : m historyAt=(batch (mainFrame lo hi) rows).reverse)
    (absent : first rows=Option.none) {coins : List Bool} {work : ℕ} (ran : next.Exec m out coins work) :
    (block next).Exec m out coins
      ((1+1+(scanFee lo hi M rows+1+3))+1+((work+2)+1+((TreeIO.tape T.nil).length+2))) := by
  have beginRun := (armed m).seq (scanned m lo hi M rows fits read absent)
  have onward := outer.drawRun ran (m:=live m .nil) (s:=live out .nil) (fun _=>rfl) (fun _=>rfl) (by
    rintro (p|a) off
    · cases (off.symm.trans (outer.forward p (.inl p) rfl))
    · rfl)
  have test : hit (peek (live m .nil))=false := rfl
  have chosen := Draw.Block.choose_no (P:=idle) (cond:=hit) test onward
  have finished := beginRun.draw.seq (chosen.seq (cleared out .nil).draw)
  exact BitTape.Private.hide_exec (P:=inside next) (by simpa only [inside,List.nil_append,List.append_nil] using finished)

theorem factor (next : Draw.Block Tape) {N : ℕ} (m : Store Tape Cell) (j f clock : List Cell)
    (lo hi M : ℕ) (rows : List (Record N)) (fits : Fits lo hi M rows)
    (read : m historyAt=(batch (mainFrame lo hi) rows).reverse)
    (compact : compactProjection m=Compact.setup (Compact.bin N) j f clock [] [])
    (d : Proper N) (present : first rows=some d) :
    (block next).Exec m (returned m (Compact.output N (some d.val))) []
      ((1+1+(scanFee lo hi M rows+1+(ScheduledPrivateDivisorReturnCm.price N j f clock .nil d.val+2)))+
        1+((1+2)+1+((TreeIO.tape (saved (some d))).length+2))) ∧
      ∀ i, returned m (Compact.output N (some d.val)) (.inl i)=Compact.output N (some d.val) i := by
  let final := returned m (Compact.output N (some d.val))
  let result := saved (some d)
  have named : mainLedger m CappedPrivateDescendantBatchCm.descendantPort =
      (batch (mainFrame lo hi) rows).reverse := by simpa [mainLedger] using read
  have localRun := MainReachedFactorReturnCm.factor (mainLedger m) j f clock lo hi M rows fits named d present
  have enter := wire_input m .nil
  rw [compact] at enter
  have leave := wire_input final result
  rw [ledger_same m (Compact.output N (some d.val))] at leave
  have mounted := wire.subrun localRun (m:=live m .nil) (s:=live final result) enter leave (by
    rintro ((p|p)|a) off
    · cases (off.symm.trans (wire.forward (sharedIn (.inl p)) (.inl (.inl p)) (congrArg some (shared_wire (.inl p)))))
    · rfl
    · have apart : a≠answerAt := by
        intro h
        subst a
        cases (off.symm.trans (wire.forward answerAt (.inr answerAt) (congrArg some hidden_answer)))
      simp [live,apart])
  have beginRun := (armed m).seq mounted
  have test : hit (peek (live final result))=true := rfl
  have stop : idle.Exec (live final result) (live final result) [] 1 :=
    (Order.Control.exec _ _ _ (fun _=>rfl)).draw
  have chosen := Draw.Block.choose_yes (D:=outer.drawSub next) (cond:=hit) test stop
  have finished := beginRun.draw.seq (chosen.seq (cleared final result).draw)
  exact ⟨BitTape.Private.hide_exec (P:=inside next) (by simpa only [inside,scan,final,result,List.nil_append] using finished),fun _=>rfl⟩

/-- This scan runs immediately after publishing the Main receipts,
before either the preparer or the Wide callback can consume them. -/
theorem continuation_factor {N : ℕ} (prepare : Block Tape) (narrow : Draw.Block Tape)
    {before m : Store Tape Cell} {mountCost : ℕ}
    (mounted : (receipt.subcall CofinalMainReceiptMountCm.block).Exec before m mountCost)
    (j f clock : List Cell) (lo hi M : ℕ) (rows : List (Record N)) (fits : Fits lo hi M rows)
    (read : m historyAt=(batch (mainFrame lo hi) rows).reverse)
    (compact : compactProjection m=Compact.setup (Compact.bin N) j f clock [] [])
    (d : Proper N) (present : first rows=some d) :
    ∃ paid out, (continuation prepare narrow).Exec before out [] paid ∧
      ∀ i, out (.inl i)=Compact.output N (some d.val) i := by
  obtain ⟨ran,output⟩ := factor (prepare.draw.seq (CofinalWideFirstMixedCm.body narrow))
    m j f clock lo hi M rows fits read compact d present
  exact ⟨_,_,by simpa only [continuation,List.nil_append] using mounted.draw.seq ran,output⟩

theorem continuation_none {N : ℕ} (prepare : Block Tape) (narrow : Draw.Block Tape)
    {before m ready out : Store Tape Cell} {mountCost prepareCost work : ℕ} {coins : List Bool}
    (mounted : (receipt.subcall CofinalMainReceiptMountCm.block).Exec before m mountCost)
    (lo hi M : ℕ) (rows : List (Record N)) (fits : Fits lo hi M rows)
    (read : m historyAt=(batch (mainFrame lo hi) rows).reverse)
    (absent : first rows=Option.none)
    (prepared : prepare.Exec m ready prepareCost)
    (ran : (CofinalWideFirstMixedCm.body narrow).Exec ready out coins work) :
    ∃ paid, (continuation prepare narrow).Exec before out coins paid := by
  have next := prepared.draw.seq ran
  rw [List.nil_append] at next
  have searched := none (prepare.draw.seq (CofinalWideFirstMixedCm.body narrow))
    m out lo hi M rows fits read absent next
  exact ⟨_,by simpa only [continuation,List.nil_append] using mounted.draw.seq searched⟩

end CofinalWideFirstMainFactorMountCm

#print axioms CofinalWideFirstMainFactorMountCm.none
#print axioms CofinalWideFirstMainFactorMountCm.factor
#print axioms CofinalWideFirstMainFactorMountCm.continuation_factor
