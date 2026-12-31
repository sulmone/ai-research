/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactSourceArchivePlanCm
public import CompactProbeSlotGuardCm
public import BitYSetupRecords
import all BitYSetupRecords
import all CompactSourceTemplateCm
import all LedgerSelectedRowsCm

public section

/-! Check one runtime ordinal in both the accepted archive and the
compact book before writing its source and bulk templates. -/
noncomputable section
namespace CompactIndexedArchivePlanCm

open BitTape BitXCode BitYCost
open CompactSourceTemplateCm (Window Field)
open CompactSourceArchivePlanCm (savedHeader field)
open AcceptedFieldArchiveCm (accepted cells)
open BitYProbeCount (access)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup (PricedRow nthBody)
open BitYSetup.Field (Strong OutcomeR)
open TreeIO (state)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

@[expose] def indexWindow (i : ℕ) (w : Window) : T := .pair (num i) w.tree

@[expose] def input (i : ℕ) (w : Window) (header book raw : T) : T :=
  .pair (indexWindow i w) (.pair header (.pair book raw))

@[expose] noncomputable def frame (i : ℕ) (bulk : Bool) (f : Field) : T :=
  .pair (.pair (num i) f.code) (CompactSourceTemplateCm.frame bulk f).right

@[expose] noncomputable def packet (i : ℕ) (f : Field) : T :=
  .pair (frame i false f) (.pair (BandLowerDependenciesCm.bounds f.window.lower f.window.upper)
    (frame i true f))

@[expose] noncomputable def result (i : ℕ) (f : Field) : T :=
  if CompactSourceTemplateCm.allowed f then .pair (packet i f) (.bit true) else .pair .nil (.bit false)

theorem frame_eq (i : ℕ) (bulk : Bool) (f : Field) (F : FieldIncidences.Form (f.n+2))
    (W K : ℕ) (coeff : ∀ j, Call f.code (num j.val) (integer (F j)) K)
    (lim : ∀ j, (F j).natAbs.size ≤ W) :
    frame i bulk f = Trial.request (.pair (num i) f.code)
      (CompactSourceTemplateCm.request bulk f F W K coeff lim) := by rfl

theorem entry_call (i : ℕ) (f : Field) :
    Call CompactSourceTemplateCm.entry (.pair (num i) f.code) f.code 3 :=
  Call.body Within.arg.right

private def closed : T := .literal (.pair .nil (.bit false))

private def retag : T :=
  let i := T.outer.fst.fst
  let t := T.arg.fst
  let tag (r : T) := T.mk (.mk i r.fst.snd) r.snd
  .branch T.arg.snd closed
    (.mk (.mk (tag t.fst) (.mk t.snd.fst (tag t.snd.snd))) (.literal (.bit true)))

private noncomputable def finish : T :=
  .branch T.arg.snd.snd.snd closed
    (.app (.lam retag) (.app (.literal CompactSourceTemplateCm.program) T.arg.snd.fst))

private noncomputable def choose : T :=
  let old := T.outer.fst
  let i := old.fst.fst
  let h := old.snd.fst.snd
  let head := h.snd.snd.snd.snd.snd.snd.fst
  let selected := T.app (.literal (.pair nthBody .nil)) (.mk i T.arg.snd)
  let f := selected.snd.snd.snd.fst
  let entry := T.mk old.fst.snd (.mk h.snd.snd.fst (.mk h.snd.snd.snd.fst
    (.mk head.fst (.mk head.snd f))))
  let book := T.app (.literal CompactProbeSlotGuardCm.program) (.mk i old.snd.snd.fst)
  .branch (.app (.app ltCode i) T.arg.fst) closed
    (.app (.lam finish) (.mk i (.mk entry book)))

private noncomputable def body : T :=
  .app (.lam choose) (.app (.literal AcceptedFieldArchiveCm.code) T.arg.snd.snd.snd)

noncomputable def program : T := .pair body .nil
noncomputable def block := TreeIO.body program

@[expose] def scanPrice (rows cap i : ℕ) :=
  rows * AcceptedFieldArchiveCm.lapFee cap + access i + CompactProbeSlotGuardCm.fee i +
    38 * i.size + 700

private theorem retag_exec (i : ℕ) (f : Field) (book : T) (outer : T) :
    Within retag (TreeIO.frame retag (CompactSourceTemplateCm.output f)
      (TreeIO.frame finish (.pair (num i) (.pair (CompactSourceTemplateCm.input f) book)) outer))
      (result i f) 100 := by
  let env := TreeIO.frame retag (CompactSourceTemplateCm.output f)
    (TreeIO.frame finish (.pair (num i) (.pair (CompactSourceTemplateCm.input f) book)) outer)
  have ix : Within T.outer.fst.fst env (num i) 5 := Within.outer.left.left
  have orig : Within .arg env (CompactSourceTemplateCm.output f) 2 := Within.arg
  by_cases good : CompactSourceTemplateCm.allowed f
  · have root := orig
    rw [CompactSourceTemplateCm.output, ite_eq_left good] at root
    have src := root.left.left
    have bulk := root.left.right.right
    have repl := (ix.mk src.left.snd).mk src.right
    have repb := (ix.mk bulk.left.snd).mk bulk.right
    change Within retag env (result i f) 100
    rw [result, ite_eq_left good]
    exact (root.right.yes ((repl.mk (root.left.right.left.mk repb)).mk Within.literal)).mono (by decide)
  · have root := orig
    rw [CompactSourceTemplateCm.output, ite_eq_right good] at root
    change Within retag env (result i f) 100
    rw [result, ite_eq_right good]
    exact (root.right.no Within.literal).mono (by decide)

private theorem finish_exec (i : ℕ) (f : Field) (probe : Option T) (outer : T) :
    Within finish (TreeIO.frame finish
      (.pair (num i) (.pair (CompactSourceTemplateCm.input f) (CompactProbeSlotGuardCm.packed probe))) outer)
      (if probe.isSome then result i f else .pair .nil (.bit false))
      (CompactSourceTemplateCm.visits f + 140) := by
  cases probe with
  | none => exact (Within.arg.right.right.right.no Within.literal).mono (by omega)
  | some v =>
    let env := TreeIO.frame finish
      (.pair (num i) (.pair (CompactSourceTemplateCm.input f) (CompactProbeSlotGuardCm.packed (some v)))) outer
    have arg : Within .arg env
        (.pair (num i) (.pair (CompactSourceTemplateCm.input f) (CompactProbeSlotGuardCm.packed (some v)))) 2 :=
      Within.arg
    have computed := (CompactSourceTemplateCm.counted f).run Within.literal arg.right.left
    exact (arg.right.right.right.yes (a := closed)
      (Within.app Within.lam computed (retag_exec i f (CompactProbeSlotGuardCm.packed (some v)) outer))).mono
        (by omega)

/-- Select the actual accepted occurrence at this runtime index.
The matching book slot is checked before the templates can be emitted. -/
theorem selected {N n Q r cap : ℕ} (i : ℕ) (w : Window) (seed book : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (size : rows.length ≤ cap) (index : i < (accepted outs).length) :
    ∃ selectedTree, let a := (accepted outs)[i]'index
      let f := field w N n Q r selectedTree
      let received := if (CompactProbeSlotGuardCm.slot i book).isSome then result i f else .pair .nil (.bit false)
      PricedRow n (access (n + 3) + 20) a selectedTree ∧
      Call program (input i w (savedHeader N n Q r seed) book (cells rows)) received
        (scanPrice rows.length cap i + CompactSourceTemplateCm.visits f) := by
  obtain ⟨payload, projected, related⟩ := AcceptedFieldArchiveCm.project_call rowMatch size
  obtain ⟨selectedTree, lookup, priced⟩ := BitYSetup.nth related i index
  refine ⟨selectedTree, priced, ?_⟩
  apply Call.body
  let header := savedHeader N n Q r seed
  let f := field w N n Q r selectedTree
  let env := TreeIO.frame body (input i w header book (cells rows)) .nil
  have original : Within .arg env (input i w header book (cells rows)) 2 := Within.arg
  have scanned := projected.run Within.literal original.right.right.right
  let inner := TreeIO.frame choose (.pair (num (accepted outs).length) payload) env
  have saved : Within T.outer.fst inner (input i w header book (cells rows)) 4 := Within.outer.left
  have rowsArg : Within .arg inner (.pair (num (accepted outs).length) payload) 2 := Within.arg
  have ix := saved.left.left
  have test := BitYPre.lt_apply ix rowsArg.left
  rw [decide_eq_true index] at test
  have picked := Within.app Within.literal (ix.mk rowsArg.right) (lookup .nil)
  have h := saved.right.left.right
  have root := h.right.right.right.right.right.right.left
  have config := saved.left.right.mk (h.right.right.left.mk (h.right.right.right.left.mk
    (root.left.mk (root.right.mk picked.snd.snd.snd.fst))))
  have bookRun := (CompactProbeSlotGuardCm.counted i book).run Within.literal
    (ix.mk saved.right.right.left)
  have finishRun := finish_exec i f (CompactProbeSlotGuardCm.slot i book) inner
  have step := test.yes (a := closed) (Within.app Within.lam (ix.mk (config.mk bookRun)) finishRun)
  have measured := Within.app Within.lam scanned step
  have minimum := min_le_left i.size (accepted outs).length.size
  change Within body env _ (scanPrice rows.length cap i + CompactSourceTemplateCm.visits f)
  exact measured.mono (by unfold scanPrice; omega)

theorem out_of_range {N n cap : ℕ} (i : ℕ) (w : Window) (header book : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (size : rows.length ≤ cap) (outside : (accepted outs).length ≤ i) :
    Call program (input i w header book (cells rows)) (.pair .nil (.bit false))
      (scanPrice rows.length cap i) := by
  obtain ⟨payload, projected, _⟩ := AcceptedFieldArchiveCm.project_call rowMatch size
  apply Call.body
  let env := TreeIO.frame body (input i w header book (cells rows)) .nil
  have original : Within .arg env (input i w header book (cells rows)) 2 := Within.arg
  have scanned := projected.run Within.literal original.right.right.right
  let inner := TreeIO.frame choose (.pair (num (accepted outs).length) payload) env
  have saved : Within T.outer.fst inner (input i w header book (cells rows)) 4 := Within.outer.left
  have rowsArg : Within .arg inner (.pair (num (accepted outs).length) payload) 2 := Within.arg
  have test := BitYPre.lt_apply saved.left.left rowsArg.left
  rw [decide_eq_false (not_lt_of_ge outside)] at test
  have minimum := min_le_left i.size (accepted outs).length.size
  exact (Within.app Within.lam scanned (test.no Within.literal)).mono (by unfold scanPrice; omega)

end CompactIndexedArchivePlanCm

#print axioms CompactIndexedArchivePlanCm.selected
#print axioms CompactIndexedArchivePlanCm.out_of_range
