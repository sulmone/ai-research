/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedSolveMirrorsCm
public import PrivateMixedLiveEchoCm
public import PrivateMixedRowOrderCm
public import Batteries.Tactic.OpenPrivate
public import CompactFactorReturnCm
import all CompactFactorReturnCm
public import PrivateMixedLedgersCm
import all PrivateMixedRecoveryTailCm
import all QualifiedRetainedMainCm
import all ReachedCRTOutcomeCloseCm
import all PostPeelSignedArchiveCm
import all PrivateRadixCompletionCm
import all CappedPrivateFirstBandCm
import all PrivateMixedLiveEchoCm
import all PrivateMixedSparsePortCm
import all PrivateMixedScalarRecoveryCm
import all PrivateMixedRationalRunCm

public section

/-! One driver from the retained private ledger to the original Compact
output. The quota and sparse reply physically decide the next branch. -/
noncomputable section
namespace PrivateMixedDriverTailCm

open BitTape BitXCode BitTape.Packing
open NativeMixedLedger (Family)
open InitialMainSignedLedgerCm (ReachedRow)
open PostPeelSignedArchiveCm (SignedRow)
open ExpandedLedgerSurveyCm (Record rows frame row cost)
open DescendantExpandedSparseCm (Sparse sparseCoins sparseAnswer)
open ExpandedRadixRecoveryCm (injection overlay overlay_at overlay_off sub)
open PrivateMixedRecoveryTailCm (Live Local)
open PrivateMixedSparsePortCm (Producer)
open private cleanup_exec from CompactFactorReturnCm
open PrivateMixedLedgersCm (work)

set_option maxRecDepth 38000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 100000

abbrev Tape := PrivateMixedRecoveryTailCm.Tape ⊕ Unit

@[expose] def bank (live : Store Live Cell) (s : Local) (tag : List Cell) : Store Tape Cell :=
  Sum.elim (PrivateMixedRecoveryTailCm.bank live s) (fun _=>tag)

@[expose] def compactAt (p : Compact.Stack) : Tape := .inl (PrivateMixedRecoveryTailCm.compactAt p)
@[expose] def liveAt (p : Live) : Tape := .inl (.inl p)
@[expose] def tagAt : Tape := .inr ()

inductive Exit
  | short
  | sparseFailed
  | recovered (answer : Option ℕ)

@[expose] def Exit.tag : Exit→Cell
  | .short=>.mark
  | .sparseFailed=>.sep
  | .recovered _=>.last

@[expose] def Exit.answer : Exit→Option ℕ
  | .recovered a=>a
  | _=>none

private def producerAt (p : Producer) : Tape := liveAt (.inl p)
private def producerLink := injection producerAt (fun _ _ h=>Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))
private def liveLink := injection liveAt (fun _ _ h=>Sum.inl.inj (Sum.inl.inj h))
private def tailLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def compactLink := injection compactAt (fun _ _ h=>Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))

@[expose] def mark (tag : Cell) := Order.Control.one (fun (_ : View Tape Cell) p=>
  match p with | .inr () => .push tag | _=>.stay)

private def failRule (_ : View Tape Cell) : Tape→Cmd Cell
  | .inl (.inr (.inl .flag))=>.push (.bit false)
  | _=>.stay

def reject := (Order.Control.one failRule).seq (compactLink.subcall CompactFactorReturnCm.cleanup)

private def quotaPassed (v : View Tape Cell) :=
  v (liveAt (.inr (.inr (.inr (.inr (.inl true)))))) == some (.bit true)

private def solverPassed (v : View Tape Cell) :=
  v (liveAt PrivateMixedSparsePortCm.statusPort) == some (.bit true)

def solvePrefix := ((producerLink.drawSub PrivateMixedLedgersCm.block).seq
  (liveLink.subcall PrivateMixedSolveMirrorsCm.block).draw).seq
    (liveLink.drawSub PrivateMixedSparsePortCm.block)

private def recovery {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  (tailLink.subcall PrivateMixedLiveEchoCm.block).seq (tailLink.subcall (PrivateMixedRecoveryTailCm.block
    (F:=F) (f:=f) big))

private def closed (recover : Block Tape) :=
  Rational.Branch.choose quotaPassed
    (Rational.Branch.choose solverPassed
      (recover.seq (mark (.last)))
      (reject.seq (mark (.sep))))
    (reject.seq (mark (.mark)))

private def finished {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  closed (recovery (F:=F) (f:=f) big)

def block {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :=
  solvePrefix.seq (finished (F:=F) (f:=f) big).draw

def fixedBlock := solvePrefix.seq (closed ((tailLink.subcall PrivateMixedLiveEchoCm.block).seq
  (tailLink.subcall PrivateMixedRecoveryTailCm.fixedBlock))).draw

theorem block_fixed {N k : ℕ} {F : Family N k} {f : T} (big : 1<N) :
    block (F:=F) (f:=f) big=fixedBlock := by rfl

private theorem mark_bank (live : Store Live Cell) (s : Local) (tag : Cell) :
    (mark tag).Exec (bank live s []) (bank live s [tag]) 1 := by
  apply Order.Control.exec
  rintro (_|u)
  · rfl
  · cases u; rfl

private theorem reject_exec (N : ℕ) (c : ReachedRecoverStageCm.Scratch)
    (live : Store Live Cell) (s : Local) (comp : s.compact=ReachedRecoverStageCm.initial N c) :
    ∃ paid, reject.Exec (bank live s []) (bank live {s with compact:=Compact.output N none} []) paid := by
  let mid := Compact.setup (Compact.bin N) c.index c.limit c.clock [] [.bit false]
  have first : (Order.Control.one failRule).Exec (bank live s []) (bank live {s with compact:=mid} []) 1 := by
    apply Order.Control.exec
    rintro ((_|(i|p))|u)
    · rfl
    · cases i <;> simp [bank, PrivateMixedRecoveryTailCm.bank, failRule, Cmd.act, comp, ReachedRecoverStageCm.initial, mid,
        Compact.setup]
    · rcases p with _|(_|(_|_)) <;> rfl
    · cases u; rfl
  have cleared := compactLink.subrun (cleanup_exec N c.index c.limit c.clock none)
    (m:=bank live {s with compact:=mid} []) (s:=bank live {s with compact:=Compact.output N none} [])
    (fun _=>rfl) (fun _=>rfl) (by
      rintro ((_|(i|p))|u) absent
      · rfl
      · have same := compactLink.forward i (compactAt i) rfl
        change compactLink.fromSlot (compactAt i)=none at absent
        rw [same] at absent
        cases absent
      · rcases p with _|(_|(_|_)) <;> rfl
      · cases u; rfl)
  exact ⟨_,first.seq cleared⟩

private theorem mountedProducer {entry prod : Store Producer Cell} {paid q : ℕ} (s : Local)
    (emitted : PrivateMixedLedgersCm.block.Exec entry prod [] paid) :
    ((producerLink.drawSub PrivateMixedLedgersCm.block).seq
      (liveLink.subcall PrivateMixedSolveMirrorsCm.block).draw).Exec
      (bank (PrivateMixedSolveMirrorsCm.pending entry (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s [])
      (bank (PrivateMixedSparsePortCm.state prod (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s [])
      [] (paid+1+PrivateMixedSolveMirrorsCm.price prod) := by
  let loaded := PrivateMixedSolveMirrorsCm.pending prod (ExpandedSparseCm.start [] 0) (Compact.bin q) []
  let ready := PrivateMixedSparsePortCm.state prod (ExpandedSparseCm.start [] 0) (Compact.bin q) []
  have a := producerLink.drawRun emitted
    (m:=bank (PrivateMixedSolveMirrorsCm.pending entry (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s [])
    (s:=bank loaded s []) (fun _=>rfl) (fun _=>rfl) (by
      rintro ((i|p)|u) off
      · rcases i with i|q
        · have same := producerLink.forward i (producerAt i) rfl
          change producerLink.fromSlot (producerAt i)=none at off
          rw [same] at off
          cases off
        · rcases q with _|(_|(_|(b|u)))
          · rfl
          · rfl
          · rfl
          · cases b <;> rfl
          · cases u; rfl
      · rcases p with _|(_|(_|(_|_))) <;> rfl
      · cases u; rfl)
  have b := liveLink.subrun (PrivateMixedSolveMirrorsCm.mounted prod (ExpandedSparseCm.start [] 0) (Compact.bin q) [])
    (m:=bank loaded s []) (s:=bank ready s []) (fun _=>rfl) (fun _=>rfl) (by
      rintro ((i|p)|u) off
      · have same := liveLink.forward i (liveAt i) rfl
        change liveLink.fromSlot (liveAt i)=none at off
        rw [same] at off
        cases off
      · rcases p with _|(_|(_|(_|_))) <;> rfl
      · cases u; rfl)
  exact a.seq b.draw

private theorem runSparse {a b : Store Live Cell} {coins : List Bool} {paid : ℕ} (s : Local)
    (ran : PrivateMixedSparsePortCm.block.Exec a b coins paid) :
    (liveLink.drawSub PrivateMixedSparsePortCm.block).Exec (bank a s []) (bank b s []) coins paid := by
  exact liveLink.drawRun ran (fun _=>rfl) (fun _=>rfl) (by
    rintro ((i|p)|u) off
    · have same := liveLink.forward i (liveAt i) rfl
      change liveLink.fromSlot (liveAt i)=none at off
      rw [same] at off
      cases off
    · rcases p with _|(_|(_|(_|_))) <;> rfl
    · cases u; rfl)

private theorem tailExec {live : Store Live Cell} {s : Local} {out : Store PrivateMixedRecoveryTailCm.Tape Cell}
    {paid : ℕ} {P : Block PrivateMixedRecoveryTailCm.Tape}
    (ran : P.Exec (PrivateMixedRecoveryTailCm.bank live s) out paid) :
    (tailLink.subcall P).Exec (bank live s []) (Sum.elim out (fun _=>[])) paid :=
  tailLink.subrun ran (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|u) off
    · rw [tailLink.forward i (.inl i) rfl] at off
      cases off
    · cases u; rfl)

private theorem witnessed {P : Draw.Block Tape} {s t : Store Tape Cell} {coins : List Bool} {paid : ℕ}
    (ran : P.Exec s t coins paid) : ∃ n, P.Exec s t coins n := ⟨paid,ran⟩

structure Ledger (N : ℕ) where
  resident : MixedMainFrameCallbackCm.Resident
  context : T
  windows : PrivateMixedRecoveryTailCm.Windows
  peelLimit : ℕ
  report : List Bool
  original : List (ReachedRow N)
  mask : List Bool
  retained : List (ReachedMixedLedgerCm.Ready (N:=N) resident windows.field report peelLimit)
  latch : resident.erasure WidePeelFromErasureCm.latchSource=
    LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report)
  signedTape : Store InitialMainSignedLedgerCm.Port Cell
  shape : original.length=mask.length
  actualMask : resident.erasure WideQualifiedMaskCm.maskPort=bits mask
  selected : retained.map ReachedMixedLedgerCm.Ready.source=
    DescendantExpandedSparseCm.selected original mask
  actualSigned : signedTape CappedPrivateDescendantBatchCm.descendantPort=
    (batch (ReachedRow.output windows.field windows.low windows.high) original).reverse

@[expose] def Ledger.input {N : ℕ} (l : Ledger N) : Store Producer Cell :=
  let initial := QualifiedRetainedMainCm.bank l.resident.erasure l.signedTape
    (CompletedPrivatePrefixCm.bank [] [] [] 0)
  FullExpandedFrameLedgerCm.bank initial (fun _=>[])
    (ExpandedFrameWalkCm.bank (BitTape.Packing.Queue.place l.context [] []) (work l.resident [])) []

@[expose] def Ledger.records {N : ℕ} (l : Ledger N) := l.retained.map ReachedMixedLedgerCm.Ready.expanded
@[expose] def Ledger.signed {N : ℕ} (l : Ledger N) := l.retained.map PrivateMixedLedgersCm.result
@[expose] def Ledger.origins {N : ℕ} (l : Ledger N) := l.retained.map ReachedMixedLedgerCm.Ready.source
@[expose] def Ledger.count {N : ℕ} (l : Ledger N) := l.mask.count true

theorem Ledger.countFits {N : ℕ} (l : Ledger N) : l.count≤(rows l.records).length :=
  (PrivateMixedRowOrderCm.exact_count l.original l.mask l.retained l.shape l.selected).2.ge

structure SolveFit {N : ℕ} (l : Ledger N) (limit : ℕ) : Prop where
  positive : 0<limit
  count : l.records.length.size≤limit
  records : ∀ r∈l.records, TreeIO.width (frame r)≤limit ∧ Survey.wr (row r)≤limit ∧ cost r≤limit

structure RecoverFit {N k : ℕ} {F : Family N k} {f : T}
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (big : 1<N) (M : ℕ) : Prop where
  rational : ∀ reply, reply.isSome=true → PrivateMixedRationalTailCm.Fit p F l.signed reply
  scalarRoom : N.size+2≤l.windows.limit
  scalarContext : TreeIO.width (num N.size)≤l.windows.limit
  scalar : ∀ r∈l.origins, TreeIO.width (r.output l.windows.field l.windows.low l.windows.high)≤l.windows.limit ∧
    (RetainedScalarViewCm.emitted ⟨N,Nat.zero_lt_of_lt big,l.windows.field,l.windows.low,l.windows.high,r⟩).length≤
      l.windows.limit
  recipes : PrivateMixedRecoveryTailCm.RecipeFit slots M

@[expose] def chosen {N k : ℕ} [NeZero N] {F : Family N k} {f : T}
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (A q : ℕ) (qPos : 0<q) (seed : ZMod N)
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) (fair : Stream) (cursor : ℕ) : Exit :=
  if h : q≤l.count then
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor
    if reply.isSome then
      .recovered (PrivateMixedRecoveryTailCm.result A
        (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply)
        (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply)
        (PrivateMixedRationalTailCm.eval p F l.signed reply).1)
    else .sparseFailed
  else .short

@[expose] def drawBits {N : ℕ} (l : Ledger N) (q : ℕ) (fair : Stream) (cursor : ℕ) :=
  if q≤l.count then sparseCoins l.records l.count fair cursor else []

theorem reached {N k C : ℕ} [NeZero N] (big : 1<N) (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (seed : ZMod N)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0<q) (fair : Stream) (cursor : ℕ)
    (ready : BitYFlag.Ready F f C) (solveFits : SolveFit l solverLimit) (recoverFits : RecoverFit l p slots big M) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let outcome := chosen l p A q qPos seed slots fair cursor
    let coins := drawBits l q fair cursor
    ∃ out paid, (block (F:=F) (f:=f) big).Exec
        (bank (PrivateMixedSolveMirrorsCm.pending l.input (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s [])
        out coins paid ∧
      Draw.Covers fair cursor coins ∧ out tagAt=[outcome.tag] ∧
      (∀ i,out (compactAt i)=Compact.output N outcome.answer i) ∧
      ∀ d,outcome.answer=some d → BitXHeap.Safe N d := by
  intro s outcome coins
  let entry := bank (PrivateMixedSolveMirrorsCm.pending l.input (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s []
  obtain ⟨prod,emitCost,emitted,archiveFrames,archiveSigned,natural,originalTape⟩ :=
    PrivateMixedLedgersCm.produced_with_origin l.resident l.context
      l.windows.low l.windows.high l.report l.original l.mask l.retained l.latch l.signedTape l.shape
      l.actualMask l.selected l.actualSigned
  have built := mountedProducer (q:=q) s emitted
  have measured : prod PrivateMixedLedgersCm.countPort = Compact.bin l.count := natural
  by_cases h : q≤l.count
  · obtain ⟨solver,scan,covers,replyTape,statusTape,kept⟩ := PrivateMixedSparsePortCm.solve prod l.records
      qPos h l.countFits measured archiveFrames solverLimit solveFits.positive solveFits.count solveFits.records fair cursor
    let live := PrivateMixedSparsePortCm.state prod solver [] [.bit true]
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor
    have b := runSparse s scan
    have gate : quotaPassed (peek (bank live s []))=true := rfl
    have storedStatus : live PrivateMixedSparsePortCm.statusPort=[.bit reply.isSome] := statusTape
    by_cases okay : reply.isSome=true
    · have gateSparse : solverPassed (peek (bank live s []))=true := by
        change ((live PrivateMixedSparsePortCm.statusPort).head? == some (.bit true)) = true
        simp [storedStatus,okay]
      let source : PrivateRecipeResetPortsCm.Context := ⟨prod,solver,(PostPeelSignedArchiveCm.stream l.signed).reverse⟩
      have echoed := PrivateMixedLiveEchoCm.mounted p c seed slots live
      have echo := tailExec echoed
      have scalarTape : prod (.inl (.inl QualifiedRetainedMainCm.outputPort))=
          (batch (ReachedRow.output l.windows.field l.windows.low l.windows.high) l.origins).reverse := by
        simpa only [Ledger.origins,ReachedMixedLedgerCm.Ready.raw,batch,List.flatMap_map] using originalTape
      obtain ⟨done,recoverCost,used,compactProof,stable,safe⟩ :=
        PrivateMixedRecoveryTailCm.reached big F f p l.windows seed A (MaterializedRecordEncoder.width (rows l.records)) M c
          source l.origins l.signed reply slots scalarTape archiveSigned rfl replyTape statusTape ready
          (recoverFits.rational reply okay) recoverFits.scalarRoom recoverFits.scalarContext recoverFits.scalar recoverFits.recipes
      have recover := tailLink.subrun used
        (m:=Sum.elim (PrivateMixedRecoveryTailCm.bank live (PrivateMixedLiveEchoCm.localState p c seed slots live live live))
          (fun _=>[])) (s:=Sum.elim done (fun _=>[]))
        (fun _=>rfl) (fun _=>rfl) (by
          rintro (i|u) off
          · rw [tailLink.forward i (.inl i) rfl] at off
            cases off
          · cases u; rfl)
      let last : Store Tape Cell := fun t=>match t with | .inr () => [.last] | .inl i => done i
      have markDone : (mark .last).Exec (Sum.elim done (fun _=>[])) last 1 := by
        apply Order.Control.exec
        rintro (_|u)
        · rfl
        · cases u; rfl
      have final := Rational.Branch.choose_yes (D:=reject.seq (mark .sep)) gateSparse ((echo.seq recover).seq markDone)
      have run := Rational.Branch.choose_yes (D:=reject.seq (mark .mark)) gate final
      obtain ⟨paid,actual⟩ : ∃ paid, (block (F:=F) (f:=f) big).Exec entry last coins paid := by
        simpa only [entry,Ledger.input,block,solvePrefix,finished,closed,recovery,coins,drawBits,ite_eq_left h,List.nil_append,List.append_nil]
          using witnessed ((built.seq b).seq run.draw)
      refine ⟨last,paid,actual,?_,?_,?_,?_⟩
      · simpa only [coins,drawBits,ite_eq_left h] using covers
      · simp only [last,tagAt,outcome,chosen,dite_eq_left h,reply,okay,ite_true,Exit.tag]
      · intro i
        simpa only [last,compactAt,outcome,chosen,dite_eq_left h,reply,okay,ite_true,Exit.answer] using compactProof i
      · simpa only [outcome,chosen,dite_eq_left h,reply,okay,ite_true,Exit.answer] using safe
    · have noReply : reply.isSome=false := Bool.eq_false_iff.mpr okay
      have gateSparse : solverPassed (peek (bank live s []))=false := by
        change ((live PrivateMixedSparsePortCm.statusPort).head? == some (.bit true))=false
        simp [storedStatus,noReply]
      obtain ⟨failCost,failed⟩ := reject_exec N c live s rfl
      let out := bank live {s with compact:=Compact.output N none} [.sep]
      have written : (mark .sep).Exec (bank live {s with compact:=Compact.output N none} []) out 1 := mark_bank _ _ _
      have rejectSparse := Rational.Branch.choose_no (P:=(recovery (F:=F) (f:=f) big).seq (mark .last))
        gateSparse (failed.seq written)
      have run := Rational.Branch.choose_yes (D:=reject.seq (mark .mark)) gate rejectSparse
      obtain ⟨paid,actual⟩ : ∃ paid, (block (F:=F) (f:=f) big).Exec entry out coins paid := by
        simpa only [entry,Ledger.input,block,solvePrefix,finished,closed,coins,drawBits,ite_eq_left h,List.nil_append,List.append_nil]
          using witnessed ((built.seq b).seq run.draw)
      refine ⟨out,paid,actual,?_,?_,?_,?_⟩
      · simpa only [coins,drawBits,ite_eq_left h] using covers
      · simp only [out,bank,tagAt,outcome,chosen,dite_eq_left h,reply,ite_eq_right okay,Exit.tag,Sum.elim_inr]
      · intro i
        simp only [out,compactAt,bank,PrivateMixedRecoveryTailCm.bank,PrivateMixedRecoveryTailCm.compactAt,
          outcome,chosen,dite_eq_left h,reply,ite_eq_right okay,Exit.answer,Sum.elim_inl]
      · intro d found
        simp only [outcome,chosen,dite_eq_left h,reply,ite_eq_right okay,Exit.answer] at found
        cases found
  · have below : l.count<q := Nat.lt_of_not_ge h
    have rejected := PrivateMixedSparsePortCm.short prod measured below
    let live := PrivateMixedSparsePortCm.state prod (ExpandedSparseCm.start [] l.count) [] []
    have b := runSparse s rejected
    have gate : quotaPassed (peek (bank live s []))=false := rfl
    obtain ⟨failCost,failed⟩ := reject_exec N c live s rfl
    let out := bank live {s with compact:=Compact.output N none} [.mark]
    have written : (mark .mark).Exec (bank live {s with compact:=Compact.output N none} []) out 1 := mark_bank _ _ _
    have run := Rational.Branch.choose_no (P:=Rational.Branch.choose solverPassed
      ((recovery (F:=F) (f:=f) big).seq (mark .last)) (reject.seq (mark .sep))) gate (failed.seq written)
    obtain ⟨paid,actual⟩ : ∃ paid, (block (F:=F) (f:=f) big).Exec entry out coins paid := by
      simpa only [entry,Ledger.input,block,solvePrefix,finished,closed,coins,drawBits,ite_eq_right h,List.nil_append,List.append_nil]
        using witnessed ((built.seq b).seq run.draw)
    refine ⟨out,paid,actual,?_,?_,?_,?_⟩
    · simpa only [coins,drawBits,ite_eq_right h] using (show Draw.Covers fair cursor [] from trivial)
    · simp only [out,bank,tagAt,outcome,chosen,dite_eq_right h,Exit.tag,Sum.elim_inr]
    · intro i
      simp only [out,compactAt,bank,PrivateMixedRecoveryTailCm.bank,PrivateMixedRecoveryTailCm.compactAt,
        outcome,chosen,dite_eq_right h,Exit.answer,Sum.elim_inl]
    · intro d found
      simp only [outcome,chosen,dite_eq_right h,Exit.answer] at found
      cases found

end PrivateMixedDriverTailCm

#print axioms PrivateMixedDriverTailCm.reached
