/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AcceptedStrongArchiveCm
public import NarrowIndexedArchivePlanCm
public import Batteries.Tactic.OpenPrivate
import all NarrowIndexedArchivePlanCm
import all AcceptedFieldArchiveCm
import all CompactIndexedArchivePlanCm

@[expose] public section

/-! The physical accepted-row projector and ordinal selector retain
actual raw row widths. The selected node is a subtree of an original
serialized archive member. -/
noncomputable section
namespace NarrowSavedFieldWidthCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open AcceptedFieldArchiveCm (accepted cells code lapFee)
open BitTape.Private.Source (width_left width_right)
open private body add from AcceptedFieldArchiveCm

set_option autoImplicit false
set_option maxRecDepth 37000
set_option maxHeartbeats 6300000

theorem project_call {N n cap B : ℕ}
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (bound : rows.length ≤ cap)
    (room : ∀ y∈rows,TreeIO.width y≤B) :
    ∃ payload, Call code (cells rows) (.pair (num (accepted outs).length) payload)
        (rows.length * lapFee cap + 5) ∧
      RL (fun a y=>Strong n a y ∧ TreeIO.width y≤B) (accepted outs) payload := by
  induction valid with
  | nil =>
    refine ⟨.nil, Call.body ((Within.arg.no Within.literal).mono (by simp)), rfl⟩
  | @cons x y xs ys related later ih =>
    obtain ⟨payload, rest, data⟩ := ih (by simpa using Nat.le_of_succ_le bound)
      (fun y member=>room y (List.mem_cons_of_mem _ member))
    obtain ⟨p, closure, equal, run⟩ := rest
    cases equal
    let ρ := TreeIO.frame body (cells (y :: ys)) .nil
    have arg : Within .arg ρ (cells (y :: ys)) 2 := Within.arg
    have tag : Within T.arg.fst.fst.fst ρ y.left 5 := arg.left.left.fst
    have self : Within .self ρ code 2 := Within.self
    have recursed := Within.app self arg.right run
    cases x with
    | failed =>
      have label : y.left = .nil := related.1
      rw [label] at tag
      refine ⟨payload, Call.body ((arg.yes (tag.no recursed)).mono ?_), data⟩
      unfold lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | factor d proper =>
      have label : y.left = .tag 2 := related.1
      rw [label] at tag
      refine ⟨payload, Call.body ((arg.yes (tag.yes (tag.right.yes recursed))).mono ?_), data⟩
      unfold lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | row a =>
      have label : y.left = .tag 1 := related.1
      rw [label] at tag
      let ctx := TreeIO.frame add (.pair (num (accepted xs).length) payload) ρ
      have old : Within .outer ctx ρ 3 := Within.outer
      have row : Within T.outer.fst.fst.fst.snd.fst ctx y.right.left 8 :=
        old.left.left.left.snd.fst
      have count : Within T.arg.fst ctx (num (accepted xs).length) 3 := Within.arg.left
      have output := (BitYPre.succ_apply count).mk (row.mk Within.arg.right)
      have whole : Within body ρ (.pair (num (accepted (.row a :: xs)).length) (.pair y.right.left payload)) _ :=
        arg.yes (tag.yes (tag.right.no (Within.app Within.lam recursed output)))
      refine ⟨.pair y.right.left payload, Call.body (whole.mono ?_), y.right.left, payload, rfl,
        ⟨related.2.1,((width_left y.right).trans (width_right y)).trans (room y List.mem_cons_self)⟩, data⟩
      have aSize : (accepted xs).length ≤ cap :=
        (List.length_filterMap_le _ _).trans ((later.length_eq.trans_le (by simpa using Nat.le_of_succ_le bound)))
      have width := Nat.size_le_size aSize
      unfold lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega

end NarrowSavedFieldWidthCm

namespace NarrowSizedOrdinalProjectionCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open BitYSetup (PricedRow nthBody)
open BitYProbeCount (access)
open AcceptedFieldArchiveCm (accepted cells)
open CompactSourceTemplateCm (Window)
open CompactSourceArchivePlanCm (field savedHeader)
open AcceptedFieldArchiveCm (accepted cells)
open CompactIndexedArchivePlanCm (input result scanPrice)
open private closed finish finish_exec from CompactIndexedArchivePlanCm
open private body choose from NarrowIndexedArchivePlanCm

theorem selected {N n Q r cap B : ℕ} (i : ℕ) (w : Window) (seed book : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (size : rows.length≤cap) (room : ∀ y∈rows,TreeIO.width y≤B) (index : i<(accepted outs).length) :
    ∃ selectedTree, let a := (accepted outs)[i]'index
      let f := field w N n a.Q a.r selectedTree
      let received := if (CompactProbeSlotGuardCm.slot i book).isSome then result (i+2) f else .pair .nil (.bit false)
      TreeIO.width selectedTree≤B ∧ PricedRow n (access (n+3)+20) a selectedTree ∧
      Call NarrowIndexedArchivePlanCm.program (input i w (savedHeader N n Q r seed) book (cells rows)) received
        (scanPrice rows.length cap i+2*access i+15*i.size+320+CompactSourceTemplateCm.visits f) := by
  obtain ⟨payload,projected,related⟩ := NarrowSavedFieldWidthCm.project_call rowMatch size room
  obtain ⟨selectedTree,lookup,strong,bounded⟩ := BitYSetup.nth related i index
  refine ⟨selectedTree,bounded,strong.2,?_⟩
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

end NarrowSizedOrdinalProjectionCm

#print axioms NarrowSavedFieldWidthCm.project_call
#print axioms NarrowSizedOrdinalProjectionCm.selected
