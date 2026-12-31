/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSourceTicketBatchCm
public import BulkMatchedOrdinaryCm

public section

/-! Emit source tickets into the physical bulk join input while
retaining the original source request tape. -/
noncomputable section
namespace NarrowTicketMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open BandShellRequestsCm (labels)
open NarrowSourceTicketBatchCm (Report output visits)

set_option maxRecDepth 34000
set_option maxHeartbeats 5500000

abbrev Join := BulkMatchedOrdinaryCm.Tape
abbrev Tape := Join ⊕ (Walk.Port ⊕ Tickets.Stack)
local instance : DecidableEq Join := Classical.decEq _

@[expose] def bank (j : Store Join Cell) (w : Store Walk.Port Cell) (t : Store Tickets.Stack Cell) : Store Tape Cell :=
  Sum.elim j (Sum.elim w t)

@[expose] def sourceAt : Tape := .inl (.inr (.inl .src))
@[expose] def requestsAt : Tape := .inl (.inl BulkMarkedBatchJoinCm.requestPort)

private def walkPort (i : Walk.Port) : Tape := .inr (.inl i)
private def walk := injection walkPort (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))
private def front := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

private def ticketPort : Tickets.Stack → Tape
  | .src => walkPort .src
  | .dst => requestsAt
  | i => .inr (.inr i)

private def tickets := injection ticketPort
  (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def copy := Block.copy sourceAt (walkPort .src) (by nofun)
private def ordinary := tickets.call Tickets.rule Tickets.start Tickets.done Tickets.stopped

def prep := (copy.seq (walk.subcall NarrowSourceTicketBatchCm.block)).seq ordinary
def block := prep.seq (front.subcall BulkMatchedOrdinaryCm.block)

@[expose] def start (j : Store Join Cell) (w : ℕ) : Store Tape Cell :=
  bank j (Walk.place [] (num w) []) (Tickets.setup [] (Tickets.template w) [])

@[expose] def ids (rs : List Report) := BulkMarkedRadixCm.keys ((rs.map Report.shell).flatMap labels)

theorem emitted (rs : List Report) (w : ℕ) (same : ∀ r∈rs,r.w=w) :
    rs.flatMap output=Tickets.plain w (ids rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have current := same r List.mem_cons_self
    rw [List.flatMap_cons,ih (fun r mem=>same r (List.mem_cons_of_mem _ mem))]
    simp [NarrowSourceTicketBatchCm.output,ids,current,Tickets.plain,BulkMarkedRadixCm.keys,List.flatMap_append]

@[expose] def put (j : Store Join Cell) (q : List Cell) : Store Join Cell :=
  fun i=>if i=.inl BulkMarkedBatchJoinCm.requestPort then q else j i

@[expose] def prepared (j : Store Join Cell) (w : ℕ) (rs : List Report) : Store Tape Cell :=
  bank (put j (Lookup.requests w (ids rs).zipIdx))
    (Walk.place (Tickets.plain w (ids rs)) (num w) []) (Tickets.setup [] [] [])

theorem numerals (j : Store Join Cell) (w M : ℕ) (rs : List Report)
    (source : j (.inr (.inl .src))=batch (fun r=>BandShellRequestsCm.input r.shell) rs)
    (fresh : j (.inl BulkMarkedBatchJoinCm.requestPort)=[])
    (fits : ∀ r∈rs,r.w=w ∧ visits r≤M ∧ TreeIO.width (BandShellRequestsCm.input r.shell)≤M ∧
      TreeIO.width (num w)≤M ∧ (output r).length≤M) :
    ∃ work, prep.Exec (start j w) (prepared j w rs) work := by
  let ready := bank j (Walk.place (batch (fun r=>BandShellRequestsCm.input r.shell) rs) (num w) [])
    (Tickets.setup [] (Tickets.template w) [])
  let keys := bank j (Walk.place (Tickets.plain w (ids rs)) (num w) [])
    (Tickets.setup [] (Tickets.template w) [])
  have copyRun : copy.Exec (start j w) ready
      (3*(batch (fun r=>BandShellRequestsCm.input r.shell) rs).length+4) :=
    Block.copy_exec _ _ _ source rfl rfl (by
      rintro (i|(p|p)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have batchRun := NarrowSourceTicketBatchCm.reached rs w M fits
  rw [emitted _ _ (fun r h=>(fits r h).1)] at batchRun
  have a := walk.subrun batchRun (m:=ready) (s:=keys) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|(i|i)) off
    · rfl
    · have bad := off.symm.trans (walk.forward i (walkPort i) rfl)
      cases bad
    · rfl)
  have b := tickets.invoke Tickets.stopped (Tickets.run w (ids rs)) (m:=keys) (s:=prepared j w rs)
    (by intro i; cases i <;> first | rfl | exact fresh.symm)
    (by
      intro i
      cases i <;> try rfl
      change Lookup.requests w (ids rs).zipIdx =
        put j (Lookup.requests w (ids rs).zipIdx) (.inl BulkMarkedBatchJoinCm.requestPort)
      simp [put]) (by
      rintro (i|(i|i)) off
      · by_cases eq : i=.inl BulkMarkedBatchJoinCm.requestPort
        · subst i
          have bad := off.symm.trans (tickets.forward .dst requestsAt rfl)
          cases bad
        · simp [keys,prepared,bank,put,eq]
      · rfl
      · cases i <;> try rfl
        have bad := off.symm.trans (tickets.forward .counter (.inr (.inr .counter)) rfl)
        cases bad)
  exact ⟨_,(copyRun.seq a).seq b⟩

theorem continued (j done : Store Join Cell) (w M : ℕ) (rs : List Report)
    (source : j (.inr (.inl .src))=batch (fun r=>BandShellRequestsCm.input r.shell) rs)
    (fresh : j (.inl BulkMarkedBatchJoinCm.requestPort)=[])
    (fits : ∀ r∈rs,r.w=w ∧ visits r≤M ∧ TreeIO.width (BandShellRequestsCm.input r.shell)≤M ∧
      TreeIO.width (num w)≤M ∧ (output r).length≤M)
    {work : ℕ}
    (matched : BulkMatchedOrdinaryCm.block.Exec (put j (Lookup.requests w (ids rs).zipIdx)) done work) :
    ∃ cost, block.Exec (start j w)
      (bank done (Walk.place (Tickets.plain w (ids rs)) (num w) []) (Tickets.setup [] [] [])) cost := by
  obtain ⟨_,ready⟩ := numerals j w M rs source fresh fits
  have live := front.subrun matched (m:=prepared j w rs)
    (s:=bank done (Walk.place (Tickets.plain w (ids rs)) (num w) []) (Tickets.setup [] [] []))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · have bad := off.symm.trans (front.forward i (.inl i) rfl)
        cases bad
      · rfl)
  exact ⟨_,ready.seq live⟩

end NarrowTicketMountCm

#print axioms NarrowTicketMountCm.numerals
#print axioms NarrowTicketMountCm.continued
