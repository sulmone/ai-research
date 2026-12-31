/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBulkTicketCostCm
public import NarrowHistoryDenseSearchCm
public import Batteries.Tactic.OpenPrivate
public import BulkMarkedBatchJoinCm
import all BulkMarkedBatchJoinCm

public section

/-! Mount the two reached shell archives and the current numerical
width on the original ordinary bulk join's exact input carrier. -/
noncomputable section
namespace NarrowBulkJoinInputCm

open BitTape BitXCode BitTape.Packing
open NarrowHistoryDensePortsCm (History)
open BandShellRequestsCm (Request labels)
open NarrowTicketMountCm (Join ids put)
open ExpandedRadixRecoveryCm (injection)
open TreeIO (tape)
open private ledger from BulkMarkedBatchJoinCm

set_option maxRecDepth 37500
set_option maxHeartbeats 7400000
set_option synthInstance.maxSize 130000

abbrev Ticket := NarrowTicketMountCm.Tape
abbrev Tape := History ⊕ Ticket

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (history : Store History Cell) (localState : Store Ticket Cell) : Store Tape Cell :=
  Sum.elim history localState

@[expose] def sourceAt : Tape := .inr NarrowTicketMountCm.sourceAt
@[expose] def ordinaryAt : Tape := .inr (.inl (.inl BulkMarkedBatchJoinCm.valuePort))
@[expose] def requestsAt : Tape := .inr NarrowTicketMountCm.requestsAt
@[expose] def widthSlot : Join := .inl (.inr (.inr false))
@[expose] def widthSource : Tape := .inr (.inl widthSlot)
private def ordinaryCtx : Tape := .inr (.inl (.inl (.inl .ctx)))
private def sourceCtx : Tape := .inr (.inl (.inr (.inl .ctx)))
private def ticketCtx : Tape := .inr (.inr (.inl .ctx))
private def clockAt : Tape := .inr (.inr (.inr .counter))
private def plainAt : Tape := .inr (.inr (.inl .src))

@[expose] def base (source ordinary prior bulkCtx sourceContext bulkWidth : List Cell) : Store Join Cell :=
  BulkMatchedOrdinaryCm.bank
    (BulkMarkedBatchJoinCm.bank (Walk.bank ordinary bulkCtx [] [] [])
      (BulkMarkedRadixCm.bank (fun _=>[]) bulkWidth []))
    (Walk.bank source sourceContext [] [] [])
    (NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] prior)

private def setup (history : Store History Cell) (source ordinary prior : List Cell)
    (bulkCtx sourceContext ticketContext clock bulkWidth : List Cell) : Store Tape Cell :=
  bank history (NarrowTicketMountCm.bank (base source ordinary prior bulkCtx sourceContext bulkWidth)
    (Walk.bank [] ticketContext [] [] []) (Tickets.setup [] clock []))

def start (history : Store History Cell) (source ordinary prior bulkWidth : List Cell) : Store Tape Cell :=
  setup history source ordinary prior [] [] [] [] bulkWidth

@[expose] def primed (source ordinary prior : List Cell) (w : ℕ) : Store Join Cell :=
  base source ordinary prior (tape (num w)) (tape (.pair (num 0) (num w))) []

def before (w : ℕ) (ordinary : List BulkMarkedReportBatchCm.Report) (source : List Request)
    (prior : List Cell) : Store Join Cell :=
  let ls := source.flatMap labels
  BulkMatchedOrdinaryCm.bank (BulkMarkedBatchJoinCm.start w ordinary ls)
    (Walk.place (batch BandShellRequestsCm.input source) (.pair (num 0) (num w)) [])
    (NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] prior)

private def copyToOrdinary := Block.copy widthSource ordinaryCtx (by nofun)
private def copyToSource := Block.copy widthSource sourceCtx (by nofun)
private def copyToTicket := Block.copy widthSource ticketCtx (by nofun)
private def prepend (b : Bool) := Order.Control.one (fun (_ : View Tape Cell) p=>match p with
  | .inr (.inl (.inr (.inl .ctx)))=>.push (.bit b)
  | _=>.stay)
private def armSource := (prepend true).seq (prepend false)
private def zeroPort : Once.Port→Tape
  | .x=>widthSource
  | .out=>clockAt
private def zeroLink := injection zeroPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def clock := zeroLink.subcall CascadeTerminalWireCm.widthBlock

private def clearBulkWidth := Block.clear widthSource
private def contexts := (((((copyToOrdinary.seq copyToSource).seq copyToTicket).seq armSource).seq clock).seq clearBulkWidth)

private def ticket := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)
private def openRequests := ticket.subcall NarrowTicketMountCm.prep
private def clearPlain := Block.clear plainAt
private def clearWidth := Block.clear ticketCtx

def block := (((contexts.seq openRequests).seq clearPlain).seq clearWidth)

def done (history : Store History Cell) (join : Store Join Cell) : Store Tape Cell :=
  bank history (NarrowTicketMountCm.bank join (Walk.bank [] [] [] [] []) (Tickets.setup [] [] []))

private def copyFee (w : ℕ) := 3*(tape (num w)).length+4
def contextFee (w : ℕ) := copyFee w+1+copyFee w+1+copyFee w+1+3+1+
  CascadeTerminalWireCm.widthPrice w+1+((tape (num w)).length+2)

def price (w M : ℕ) (rs : List NarrowSourceTicketBatchCm.Report) :=
  contextFee w+1+NarrowBulkTicketCostCm.price w M rs+1+
    ((Tickets.plain w (ids rs)).length+2)+1+((tape (num w)).length+2)

private theorem unlinked {I : Type} (l : Link I Tape) (p : Tape) (off : l.fromSlot p=none)
    (i : I) (on : l.toSlot i=some p) : False := by
  rw [l.forward i p on] at off
  cases off

private theorem width_contexts (h : Store History Cell) (source ordinary prior : List Cell) (w : ℕ) :
    contexts.Exec (start h source ordinary prior (tape (num w)))
      (bank h (NarrowTicketMountCm.start (primed source ordinary prior w) w)) (contextFee w) := by
  let width := tape (num w)
  let s (a b c d : List Cell) := setup h source ordinary prior a b c d width
  have a : copyToOrdinary.Exec (s [] [] [] []) (s width [] [] []) (copyFee w) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (i|(((i|j)|(i|j))|(i|j))) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl)
  have b : copyToSource.Exec (s width [] [] []) (s width width [] []) (copyFee w) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (i|((j|(i|k))|(i|j))) off
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl
      · rfl
      · rfl)
  have c : copyToTicket.Exec (s width width [] []) (s width width width []) (copyFee w) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (i|(j|(i|j))) off
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl)
  have push (flag : Bool) (data : List Cell) :
      (prepend flag).Exec (s width data width []) (s width (.bit flag::data) width []) 1 := by
    apply Order.Control.exec
    rintro (i|((j|(i|j))|(p|q)))
    · rfl
    · rfl
    · cases i <;> rfl
    · rfl
    · rfl
    · rfl
  let context := tape (.pair (num 0) (num w))
  have marked : armSource.Exec (s width width width []) (s width context width []) 3 :=
    (push true width).seq (push false (.bit true::width))
  have counter : Rank.zeros w=Tickets.template w := by simp [Rank.zeros,Tickets.template,bits]
  have putClock := CascadeTerminalWireCm.width_run w
  rw [counter] at putClock
  have zeros := zeroLink.subrun putClock
    (m:=s width context width []) (s:=s width context width (Tickets.template w))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i|(j|(k|q))) off
      · rfl
      · rfl
      · rfl
      · cases q <;> first | rfl | exact (unlinked zeroLink _ off .out rfl).elim)
  have erased : clearBulkWidth.Exec (s width context width (Tickets.template w))
      (bank h (NarrowTicketMountCm.start (primed source ordinary prior w) w)) (width.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (i|(((a|(x|b))|j)|(p|q))) off
      · rfl
      · rfl
      · rfl
      · cases b
        · exact (off rfl).elim
        · rfl
      · rfl
      · rfl
      · rfl)
  exact (((((a.seq b).seq c).seq marked).seq zeros).seq erased)

set_option linter.unusedSimpArgs false in
theorem prepared_before (w : ℕ) (ordinary : List BulkMarkedReportBatchCm.Report)
    (rs : List NarrowSourceTicketBatchCm.Report) (prior : List Cell) :
    put (primed (batch (fun r=>BandShellRequestsCm.input r.shell) rs)
      (batch BulkMarkedReportBatchCm.input ordinary) prior w)
      (Lookup.requests w (ids rs).zipIdx) = before w ordinary (rs.map NarrowSourceTicketBatchCm.Report.shell) prior := by
  funext p
  rcases p with ((x|(x|b))|(x|y))
  all_goals try first | cases x | cases b
  all_goals
    simp [put,primed,base,before,BulkMatchedOrdinaryCm.bank,BulkMarkedBatchJoinCm.start,
      BulkMarkedBatchJoinCm.requestPort,BulkMarkedBatchJoinCm.bank,ledger,NarrowTicketMountCm.ids,
      BulkMarkedRadixCm.bank,Lookup.store,Merge.setup,Merge.bank,Walk.place,Walk.bank,batch,List.flatMap_map]


theorem reached (h : Store History Cell) (w M : ℕ) (ordinary : List BulkMarkedReportBatchCm.Report)
    (rs : List NarrowSourceTicketBatchCm.Report) (prior : List Cell)
    (fits : ∀ r∈rs,r.w=w ∧ NarrowSourceTicketBatchCm.visits r≤M ∧
      TreeIO.width (BandShellRequestsCm.input r.shell)≤M ∧ TreeIO.width (num w)≤M ∧
      (NarrowSourceTicketBatchCm.output r).length≤M) :
    block.Exec (start h (batch (fun r=>BandShellRequestsCm.input r.shell) rs)
      (batch BulkMarkedReportBatchCm.input ordinary) prior (tape (num w)))
      (done h (before w ordinary (rs.map NarrowSourceTicketBatchCm.Report.shell) prior)) (price w M rs) := by
  let source := batch (fun r=>BandShellRequestsCm.input r.shell) rs
  let bulk := batch BulkMarkedReportBatchCm.input ordinary
  let native := primed source bulk prior w
  let made := put native (Lookup.requests w (ids rs).zipIdx)
  let plain := Tickets.plain w (ids rs)
  let after := bank h (NarrowTicketMountCm.prepared native w rs)
  let cleared := bank h (NarrowTicketMountCm.bank made (Walk.place [] (num w) []) (Tickets.setup [] [] []))
  have a := width_contexts h source bulk prior w
  have keys := NarrowBulkTicketCostCm.reached native w M rs rfl rfl fits
  have b := ticket.subrun keys (m:=bank h (NarrowTicketMountCm.start native w)) (s:=after)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|p) off
      · rfl
      · exact (unlinked ticket _ off p rfl).elim)
  have c : clearPlain.Exec after cleared (plain.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (i|(j|(i|j))) off
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl)
  have d : clearWidth.Exec cleared (done h made) ((tape (num w)).length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (i|(j|(i|j))) off
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim
      · rfl)
  have shape := prepared_before w ordinary rs prior
  change made=before w ordinary (rs.map NarrowSourceTicketBatchCm.Report.shell) prior at shape
  rw [←shape]
  exact ((a.seq b).seq c).seq d

theorem exact_inputs (h : Store History Cell) (source ordinary prior bulkWidth : List Cell) :
    start h source ordinary prior bulkWidth sourceAt=source ∧
      start h source ordinary prior bulkWidth ordinaryAt=ordinary ∧
      start h source ordinary prior bulkWidth widthSource=bulkWidth := ⟨rfl,rfl,rfl⟩

theorem preserved (h : Store History Cell) (j : Store Join Cell) (p : History) :
    done h j (.inl p)=h p := by rfl

end NarrowBulkJoinInputCm

#print axioms NarrowBulkJoinInputCm.reached
#print axioms NarrowBulkJoinInputCm.prepared_before
