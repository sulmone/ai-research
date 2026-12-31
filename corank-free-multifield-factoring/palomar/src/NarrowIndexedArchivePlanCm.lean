/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactIndexedArchivePlanCm
public import AcceptedStrongArchiveCm
public import Batteries.Tactic.OpenPrivate
import all CompactIndexedArchivePlanCm

public section

/-! Mount requests on the selected coefficient record's address.
A grouped pool can contain different addresses. -/
noncomputable section
namespace NarrowIndexedArchivePlanCm

open BitTape BitXCode BitYCost
open BitYSetup (PricedRow nthBody)
open BitYSetup.Field (Strong OutcomeR)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open CompactSourceTemplateCm (Window)
open CompactSourceArchivePlanCm (savedHeader field)
open AcceptedFieldArchiveCm (accepted cells)
open BitYProbeCount (access)
open CompactIndexedArchivePlanCm (input result scanPrice)
open private closed finish finish_exec from CompactIndexedArchivePlanCm

set_option maxRecDepth 31500
set_option maxHeartbeats 4900000

private def choose : T :=
  let old := T.outer.fst
  let i := old.fst.fst
  let h := old.snd.fst.snd
  let row := T.app (.literal (.pair nthBody .nil)) (i.mk T.arg.snd)
  let entry := old.fst.snd.mk (h.snd.snd.fst.mk (h.snd.snd.snd.fst.mk
    (row.fst.mk (row.snd.fst.mk row.snd.snd.snd.fst))))
  let book := T.app (.literal CompactProbeSlotGuardCm.program) (i.mk old.snd.snd.fst)
  let canonical := T.app (T.app addCode i) (.literal (num 2))
  .branch (.app (.app ltCode i) T.arg.fst) closed
    (.app (.lam finish) (canonical.mk (entry.mk book)))

private def body : T :=
  .app (.lam choose) (.app (.literal AcceptedFieldArchiveCm.code) T.arg.snd.snd.snd)

def program : T := .pair body .nil
def block := TreeIO.body program

theorem selected {N n Q r cap : ℕ} (i : ℕ) (w : Window) (seed book : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (size : rows.length≤cap) (index : i<(accepted outs).length) :
    ∃ selectedTree, let a := (accepted outs)[i]'index
      let f := field w N n a.Q a.r selectedTree
      let received := if (CompactProbeSlotGuardCm.slot i book).isSome then result (i+2) f else .pair .nil (.bit false)
      PricedRow n (access (n+3)+20) a selectedTree ∧
      Call program (input i w (savedHeader N n Q r seed) book (cells rows)) received
        (scanPrice rows.length cap i+2*access i+15*i.size+320+CompactSourceTemplateCm.visits f) := by
  obtain ⟨payload,projected,related⟩ := AcceptedStrongArchiveCm.project_call rowMatch size
  obtain ⟨selectedTree,lookup,strong⟩ := BitYSetup.nth related i index
  refine ⟨selectedTree,strong.2,?_⟩
  apply Call.body
  let a := (accepted outs)[i]'index
  let h := savedHeader N n Q r seed
  let f := field w N n a.Q a.r selectedTree
  let env := TreeIO.frame body (input i w h book (cells rows)) .nil
  have original : Within .arg env (input i w h book (cells rows)) 2 := Within.arg
  have scanned := projected.run Within.literal original.right.right.right
  let inner := TreeIO.frame choose (.pair (num (accepted outs).length) payload) env
  have saved : Within T.outer.fst inner (input i w h book (cells rows)) 4 := Within.outer.left
  have rowsArg : Within .arg inner (.pair (num (accepted outs).length) payload) 2 := Within.arg
  have ix := saved.left.left
  have test := BitYPre.lt_apply ix rowsArg.left
  rw [decide_eq_true index] at test
  have picked := Within.app Within.literal (ix.mk rowsArg.right) (lookup .nil)
  have qAt : selectedTree.left=num a.Q := strong.1.1
  have rAt : selectedTree.right.left=num a.r := strong.1.2.1
  have q := picked.fst
  rw [qAt] at q
  have r := picked.snd.fst
  rw [rAt] at r
  let hdr := saved.right.left.right
  have config := saved.left.right.mk (hdr.right.right.left.mk (hdr.right.right.right.left.mk
    (q.mk (r.mk picked.snd.snd.snd.fst))))
  have bookRun := (CompactProbeSlotGuardCm.counted i book).run Within.literal (ix.mk saved.right.right.left)
  have canonical := BitYPre.add_apply ix (Within.literal (y:=num 2))
  have completed := finish_exec (i+2) f (CompactProbeSlotGuardCm.slot i book) inner
  have compiled := Within.app Within.lam scanned
    (test.yes (a:=closed) (Within.app Within.lam (canonical.mk (config.mk bookRun)) completed))
  have minimum := min_le_left i.size (accepted outs).length.size
  change Within body env _ (scanPrice rows.length cap i+2*access i+15*i.size+320+CompactSourceTemplateCm.visits f)
  have two : (2:ℕ).size=2 := by decide
  exact compiled.mono (by unfold scanPrice; omega)

end NarrowIndexedArchivePlanCm

#print axioms NarrowIndexedArchivePlanCm.selected
