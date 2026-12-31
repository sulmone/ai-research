/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactSourceTemplateCm
public import AcceptedFieldArchiveCm
public import SharedSlotTapeCm
public import Wave3GCompactProbeMount
import all CompactSourceTemplateCm
import all LedgerSelectedRowsCm

public section

/-! Use the stored opening and decoded field archive to build the
first field's source and bulk templates. A missing book or exhausted
accepted-field archive keeps the request flag closed. -/
noncomputable section
namespace CompactSourceArchivePlanCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR)
open BitYProbeCount (access)
open CompactSourceTemplateCm (Window Field)

set_option maxHeartbeats 2200000
set_option maxRecDepth 27000

@[expose] def input (w : Window) (header book rows : T) :=
  T.pair w.tree (.pair header (.pair book rows))

@[expose] def savedHeader (N n Q r : ℕ) (seed : T) :=
  ScanReader.buffer (SharedSlotTapeCm.header N n Q r seed) []

@[expose] def usable (book : T) : Prop := book.right = .nil ∧ book.left.right = .nil ∧ book.left.left ≠ .nil

@[expose] noncomputable def field (w : Window) (N n Q r : ℕ) (selected : T) : Field :=
  ⟨w, N, n, Q, r, selected.right.right.right.left⟩

private def stop : T := .literal (.pair .nil (.bit false))

private def finish : T :=
  let old := T.outer.fst
  let h := old.snd.fst.snd
  let head := h.snd.snd.snd.snd.snd.snd.fst
  let closure := T.arg.snd.fst.snd.snd.snd.fst
  let numbers := T.mk h.snd.snd.fst
    (.mk h.snd.snd.snd.fst (.mk head.fst (.mk head.snd closure)))
  .branch T.arg.fst stop
    (.app (.literal CompactSourceTemplateCm.program) (.mk old.fst numbers))

private def enter : T :=
  .app (.lam finish) (.app (.literal AcceptedFieldArchiveCm.code) T.arg.snd.snd.snd)

private def body : T :=
  let book := T.arg.snd.snd.fst
  .branch book.snd
    (.branch book.fst.snd (.branch book.fst.fst stop enter) stop) stop

def program : T := .pair body .nil
def block := TreeIO.body program

private theorem book_accept (w : Window) (h book rows out : T) (fee : ℕ)
    (valid : usable book) (ran : Within enter (TreeIO.frame body (input w h book rows) .nil) out fee) :
    Within body (TreeIO.frame body (input w h book rows) .nil) out (fee + 30) := by
  let env := TreeIO.frame body (input w h book rows) .nil
  have all : Within .arg env (input w h book rows) 2 := Within.arg
  have b := all.right.right.left
  have r := b.snd
  have s := b.fst.snd
  rw [valid.1] at r
  rw [valid.2.1] at s
  have x := b.fst.fst
  cases eq : book.left.left with
  | nil => exact (valid.2.2 eq).elim
  | pair p q =>
    rw [eq] at x
    exact (r.no (s.no (x.yes ran))).mono (by omega)

theorem missing_book (w : Window) (h book rows : T) (bad : ¬usable book) :
    block.Exec (TreeIO.state (input w h book rows) true) (TreeIO.state .nil false)
      (TreeIO.bill program (input w h book rows) .nil false 35) := by
  apply TreeIO.one
  apply Call.body
  let env := TreeIO.frame body (input w h book rows) .nil
  have all : Within .arg env (input w h book rows) 2 := Within.arg
  have b := all.right.right.left
  have r := b.snd
  have s := b.fst.snd
  have x := b.fst.fst
  cases hr : book.right with
  | pair l r' =>
    rw [hr] at r
    exact (r.yes Within.literal).mono (by decide)
  | nil =>
    rw [hr] at r
    cases hs : book.left.right with
    | pair l r' =>
      rw [hs] at s
      exact (r.no (s.yes Within.literal)).mono (by decide)
    | nil =>
      rw [hs] at s
      have eq : book.left.left = .nil := by
        by_contra g
        exact bad ⟨hr, hs, g⟩
      rw [eq] at x
      exact (r.no (s.no (x.no Within.literal))).mono (by decide)

open AcceptedFieldArchiveCm (accepted cells lapFee)

@[expose] def scanFee (size cap : ℕ) := size * lapFee cap + 180

theorem exhausted {N n cap : ℕ} (w : Window) (header book : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (usableBook : usable book)
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (empty : accepted outs = []) :
    block.Exec (TreeIO.state (input w header book (cells rows)) true) (TreeIO.state .nil false)
      (TreeIO.bill program (input w header book (cells rows)) .nil false (scanFee rows.length cap)) := by
  obtain ⟨payload, projected, _⟩ := AcceptedFieldArchiveCm.project_call rowMatch size
  rw [empty] at projected
  let env := TreeIO.frame body (input w header book (cells rows)) .nil
  have all : Within .arg env (input w header book (cells rows)) 2 := Within.arg
  have scanned := projected.run Within.literal all.right.right.right
  have close : Within finish (TreeIO.frame finish (.pair (num 0) payload) env)
      (.pair .nil (.bit false)) 5 :=
    Within.no Within.arg.left Within.literal
  have entered := Within.app Within.lam scanned close
  exact TreeIO.one (Call.body ((book_accept w header book _ _ _ usableBook entered).mono (by
    unfold scanFee
    omega)))

/-- A live archive uses its first actual accepted field. The returned
coefficient callback and request are paired in the same receipt. -/
theorem selected {N n Q r cap : ℕ} (w : Window) (seed book : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    {a : Accepted n} {tail : List (Accepted n)}
    (usableBook : usable book)
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (nonempty : accepted outs = a :: tail) :
    ∃ selectedTree, let f := field w N n Q r selectedTree
      PricedRow n (access (n + 3) + 20) a selectedTree ∧
      block.Exec
        (TreeIO.state (input w (savedHeader N n Q r seed) book (cells rows)) true)
        (TreeIO.state (CompactSourceTemplateCm.output f).left (decide (CompactSourceTemplateCm.allowed f)))
        (TreeIO.bill program (input w (savedHeader N n Q r seed) book (cells rows))
          (CompactSourceTemplateCm.output f).left (decide (CompactSourceTemplateCm.allowed f))
          (scanFee rows.length cap + CompactSourceTemplateCm.visits f)) := by
  obtain ⟨payload, projected, related⟩ := AcceptedFieldArchiveCm.project_call rowMatch size
  rw [nonempty] at projected related
  obtain ⟨selectedTree, remainder, rfl, priced, _⟩ := related
  refine ⟨selectedTree, priced, ?_⟩
  let header := savedHeader N n Q r seed
  let f := field w N n Q r selectedTree
  let env := TreeIO.frame body (input w header book (cells rows)) .nil
  have all : Within .arg env (input w header book (cells rows)) 2 := Within.arg
  have scanned := projected.run Within.literal all.right.right.right
  let inner := TreeIO.frame finish (.pair (num (tail.length + 1)) (.pair selectedTree remainder)) env
  have saved : Within T.outer.fst inner (input w header book (cells rows)) 4 := Within.outer.left
  have payload : Within .arg inner
      (.pair (num (tail.length + 1)) (.pair selectedTree remainder)) 2 := Within.arg
  have h := saved.right.left.right
  have head := h.right.right.right.right.right.right.left
  have closure := payload.right.left.snd.snd.snd.fst
  have argument := saved.left.mk (h.right.right.left.mk (h.right.right.right.left.mk
    (head.left.mk (head.right.mk closure))))
  have run := (CompactSourceTemplateCm.counted f).run Within.literal argument
  have close : Within finish inner (CompactSourceTemplateCm.output f) (CompactSourceTemplateCm.visits f + 110) :=
    (Within.positive payload.left (Nat.succ_pos _) run).mono (by omega)
  have entered := Within.app Within.lam scanned close
  have measured := (book_accept w header book _ _ _ usableBook entered).mono
    (show _ ≤ scanFee rows.length cap + CompactSourceTemplateCm.visits f from by unfold scanFee; omega)
  change block.Exec (TreeIO.state (input w header book (cells rows)) true)
    (TreeIO.state (CompactSourceTemplateCm.output f).left (decide (CompactSourceTemplateCm.allowed f)))
    (TreeIO.bill program (input w header book (cells rows)) (CompactSourceTemplateCm.output f).left
      (decide (CompactSourceTemplateCm.allowed f)) (scanFee rows.length cap + CompactSourceTemplateCm.visits f))
  by_cases good : CompactSourceTemplateCm.allowed f
  · rw [CompactSourceTemplateCm.output, ite_eq_left good] at measured ⊢
    rw [decide_eq_true good]
    exact TreeIO.one (Call.body measured)
  · rw [CompactSourceTemplateCm.output, ite_eq_right good] at measured ⊢
    rw [decide_eq_false good]
    exact TreeIO.one (Call.body measured)

end CompactSourceArchivePlanCm

#print axioms CompactSourceArchivePlanCm.missing_book
#print axioms CompactSourceArchivePlanCm.exhausted
#print axioms CompactSourceArchivePlanCm.selected
