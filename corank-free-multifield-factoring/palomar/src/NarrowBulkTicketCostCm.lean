/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowTicketMountCm
public import Batteries.Tactic.OpenPrivate
import all NarrowTicketMountCm

@[expose] public section

/-! Expose the measured bill of the existing label-to-ticket preparation. -/
noncomputable section
namespace NarrowBulkTicketCostCm

open BitTape BitXCode BitTape.Packing
open NarrowSourceTicketBatchCm (Report output visits)
open NarrowTicketMountCm (Tape Join bank start prepared ids emitted put requestsAt)
open private copy walk walkPort tickets ordinary from NarrowTicketMountCm

set_option maxRecDepth 36000
set_option maxHeartbeats 6000000
local instance : DecidableEq Join := Classical.decEq _

def price (w M : ℕ) (rs : List Report) :=
  3*(batch (fun r=>BandShellRequestsCm.input r.shell) rs).length+4+1+
    NarrowSourceTicketBatchCm.price M rs.length+1+Tickets.price w (ids rs).length

theorem reached (j : Store Join Cell) (w M : ℕ) (rs : List Report)
    (source : j (.inr (.inl .src))=batch (fun r=>BandShellRequestsCm.input r.shell) rs)
    (fresh : j (.inl BulkMarkedBatchJoinCm.requestPort)=[])
    (fits : ∀ r∈rs,r.w=w ∧ visits r≤M ∧ TreeIO.width (BandShellRequestsCm.input r.shell)≤M ∧
      TreeIO.width (num w)≤M ∧ (output r).length≤M) :
    NarrowTicketMountCm.prep.Exec (start j w) (prepared j w rs) (price w M rs) := by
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
  exact (copyRun.seq a).seq b

end NarrowBulkTicketCostCm

#print axioms NarrowBulkTicketCostCm.reached
