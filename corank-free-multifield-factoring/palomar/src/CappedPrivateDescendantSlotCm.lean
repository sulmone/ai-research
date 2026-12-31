/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenVerifiedDescendantCm
public import PrivateCompletionMaskCm
import all FullPrivateParityCm

public section

/-! Open the full factor list in an augmented private archive row
on the resident Main callback and verify the descendant reply. -/
noncomputable section
namespace CappedPrivateDescendantSlotCm

open BitTape BitXCode BitYCost BitTape.Private
open TreeIO (state width)
open MainInternalChildLoop (Outcome)
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Window scan)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open BitYPrivate (rowTree factorsTree)

set_option autoImplicit false
set_option maxRecDepth 24800
set_option maxHeartbeats 2200000

structure Row (N : ℕ) where
  original : PrivateChronological.Row N
  factors : SmallPart.Factors
  legal : ∀ p ∈ factors, p.1.Prime ∧ 0 < p.2
  norm : SmallPart.value factors = original.endpoint.a

@[expose] def Row.retained {N : ℕ} (r : Row N) : TenScreenPrivateParityCm.Row :=
  ⟨rowTree r.original, r.factors⟩

@[expose] def Row.archive {N : ℕ} (r : Row N) : T := PrivateCompletionMaskCm.record r.retained

@[expose] def Row.fromScreen {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (row : PrivateChronological.Row N) {s first : State row.endpoint.a} {windows : List Window}
    {coins tail : List Bool} (read : scan rh grh N windows first coins = some (some s, tail)) : Row N :=
  ⟨row, s.factors, s.valid, (TenScreenShortDescentCm.full_factors rh grh read).2⟩

variable {N : ℕ}

@[expose] def input (ctx : T) (i : ℕ) (r : Row N) : T :=
  .pair (num N) (.pair (.pair (num i) ctx) r.archive)

@[expose] def accepted (Q r : ℕ) (row : Row N) (rs : Records) : Bool :=
  BitPrivateRowVerify.passes N Q r row.original.endpoint.a row.factors rs

@[expose] def result (Q r : ℕ) (row : Row N) : Outcome N Records → Outcome N Records
  | .row rs => if accepted Q r row rs then .row rs else .failed
  | .failed => .failed
  | .factor d proper => .factor d proper

@[expose] def output (i : ℕ) (o : Outcome N Records) : T := .pair (num i) (FactorScan.tree o)

private theorem factors_eq (fs : SmallPart.Factors) : factorsTree fs = Log.factorsTree fs := by
  induction fs with
  | nil => rfl
  | cons pe ps ih =>
    change T.pair (T.pair (num pe.1) (num pe.2)) (factorsTree ps) =
      T.pair (T.pair (num pe.1) (num pe.2)) (Log.factorsTree ps)
    rw [ih]

private def prepare : T :=
  .pair ((T.arg.snd.fst.snd.mk T.arg.snd.snd.snd.fst.snd).mk (.literal (.bit true))) .nil

private theorem prepare_run (ctx : T) (i : ℕ) (r : Row N) :
    Call prepare (input ctx i r) (.pair (FactorScan.input ctx r.factors) (.bit true)) 35 := by
  apply Call.body
  unfold FactorScan.input
  rw [← factors_eq r.factors]
  exact ((Within.arg.right.left.right.mk Within.arg.right.right.right.left.right).mk
    (Within.literal (y := T.bit true))).mono (show _ ≤ 35 by decide)

private def retain (id o : T) : T := (id.mk o).mk (.literal (.bit false))
private def rejected := T.literal (.pair .nil .nil)

private def verifyBody : T :=
  let old := T.outer.fst.snd
  let o := T.outer.fst.fst
  let id := old.snd.fst.fst
  let a := old.snd.snd.snd.fst.fst.fst.fst
  let data := old.fst.mk (T.arg.fst.mk (T.arg.snd.mk (a.mk o.snd)))
  T.branch (T.app (.literal FactorScan.testCode) data) (retain id rejected) (retain id o)

private def commitBody (field : T) : T :=
  let o := T.arg.fst
  let context :=  T.arg.snd.snd.fst
  let keep := retain context.fst o
  .branch o.fst keep
    (.branch o.fst.snd (.app (.lam verifyBody) (.app (.literal field) context.snd)) keep)

def commit (field : T) : T := .pair (commitBody field) .nil

@[expose] def verifyPrice (N Q r a C W : ℕ) : ℕ := C + FactorScan.testPrice N Q r a W + 160

theorem commit_row (field ctx : T) (Q r C W i : ℕ) (row : Row N) (rs : Records)
    (pos : 0 < N) (read : Call field ctx (.pair (num Q) (num r)) C)
    (labels : rs.map Prod.fst = row.factors) (fit : width (Log.recordsTree rs) ≤ W) :
    Call (commit field) (.pair (FactorScan.tree (.row rs : Outcome N Records)) (input ctx i row))
      (.pair (output i (result Q r row (.row rs))) (.bit false))
      (verifyPrice N Q r row.original.endpoint.a C W) := by
  apply Call.body
  let data := T.pair (FactorScan.tree (.row rs : Outcome N Records)) (input ctx i row)
  let e := TreeIO.frame (commitBody field) data .nil
  have x : Within T.arg e data 2 := .arg
  have mounted := read.run Within.literal x.right.right.left.right
  let env := TreeIO.frame verifyBody (.pair (num Q) (num r)) e
  have pair : Within T.arg env (.pair (num Q) (num r)) 2 := .arg
  have prev : Within T.outer env e 3 := .outer
  have old := prev.left.right
  have answer := prev.left.left
  have a := old.right.right.right.left.left.left.left
  have id := old.right.left.left
  have req := old.left.mk (pair.left.mk (pair.right.mk (a.mk answer.right)))
  have test := (FactorScan.test_call pos labels fit).run Within.literal req
  cases passed : accepted Q r row rs
  · change BitPrivateRowVerify.passes N Q r row.original.endpoint.a row.factors rs = false at passed
    rw [passed] at test
    have discard := (id.mk (Within.literal (y := FactorScan.tree (.failed : Outcome N Records)))).mk
      (Within.literal (y := T.bit false))
    have branch : Within verifyBody env (.pair (output i (.failed : Outcome N Records)) (.bit false)) _ :=
      test.no discard
    have step : Within (commitBody field) e (.pair (output i (.failed : Outcome N Records)) (.bit false)) _ :=
      x.left.left.yes (x.left.left.right.no (Within.app Within.lam mounted branch))
    simpa only [result, accepted, passed, Bool.false_eq_true, ite_false] using
      step.mono (show _ ≤ verifyPrice N Q r row.original.endpoint.a C W by unfold verifyPrice; omega)
  · change BitPrivateRowVerify.passes N Q r row.original.endpoint.a row.factors rs = true at passed
    rw [passed] at test
    have keep := (id.mk answer).mk (Within.literal (y := T.bit false))
    have branch : Within verifyBody env (.pair (output i (.row rs : Outcome N Records)) (.bit false)) _ :=
      test.yes keep
    have step : Within (commitBody field) e (.pair (output i (.row rs : Outcome N Records)) (.bit false)) _ :=
      x.left.left.yes (x.left.left.right.no (Within.app Within.lam mounted branch))
    simpa only [result, accepted, passed, ite_true] using
      step.mono (show _ ≤ verifyPrice N Q r row.original.endpoint.a C W by unfold verifyPrice; omega)

private theorem commit_other (field ctx : T) (Q r C W i : ℕ) (row : Row N)
    (o : Outcome N Records) (noRow : ∀ rs, o ≠ .row rs) :
    Call (commit field) (.pair (FactorScan.tree o) (input ctx i row))
      (.pair (output i (result Q r row o)) (.bit false)) (verifyPrice N Q r row.original.endpoint.a C W) := by
  apply Call.body
  let datum := T.pair (FactorScan.tree o) (input ctx i row)
  let e := TreeIO.frame (commitBody field) datum .nil
  have x : Within T.arg e datum 2 := .arg
  have forward := (x.right.right.left.left.mk x.left).mk (Within.literal (y := T.bit false))
  cases o with
  | failed => exact (x.left.left.no forward).mono (show _ ≤ verifyPrice N Q r row.original.endpoint.a C W by unfold verifyPrice; omega)
  | row rs => exact (noRow rs rfl).elim
  | factor d proper =>
    exact (x.left.left.yes (x.left.left.right.yes forward)).mono
      (show _ ≤ verifyPrice N Q r row.original.endpoint.a C W by unfold verifyPrice; omega)

def block (P : Draw.Block Pair.Port) (field : T) := Suspend.step prepare (commit field) (FactorScan.block P)

def price (ctx field : T) (Q r C W i : ℕ) (row : Row N) (o : Outcome N Records) : ℕ :=
  Suspend.roundFee prepare (commit field) (input ctx i row) (FactorScan.input ctx row.factors)
    (FactorScan.tree o) (output i (result Q r row o)) true false 35
    (verifyPrice N Q r row.original.endpoint.a C (FactorScan.bound N W))
    (FactorScan.price N W (width ctx) row.factors.length)

/-- Open the full stored factor list and verify the returned words.
The row ordinal survives even if the callback rejects the row. -/
theorem run {P : Draw.Block Pair.Port} {src : Trial N}
    (field ctx : T) (Q r C W i : ℕ) (row : Row N) (pos : 0 < N) (fits : row.original.endpoint.a ≤ N)
    (read : Call field ctx (.pair (num Q) (num r)) C) (serve : Entry.Served P ctx N W src)
    {coins tail : List Bool} {o : Outcome N Records}
    (reached : primes src row.factors coins = some (o, tail)) :
    ∃ used, coins = used ++ tail ∧
      (block P field).Exec (state (input ctx i row) true) (state (output i (result Q r row o)) false)
        used (price ctx field Q r C W i row o) := by
  have prod : SmallPart.value row.factors ≤ N := row.norm.symm ▸ fits
  obtain ⟨used, suffix, small, called⟩ := FactorScan.exec serve row.legal prod reached
  have commitOK : Call (commit field)
      (.pair (FactorScan.tree o) (input ctx i row)) (.pair (output i (result Q r row o)) (.bit false))
      (verifyPrice N Q r row.original.endpoint.a C (FactorScan.bound N W)) := by
    cases o with
    | failed => exact commit_other field ctx Q r C _ i row .failed (by nofun)
    | factor d proper => exact commit_other field ctx Q r C _ i row (.factor d proper) (by nofun)
    | row rs =>
      have labels := (BitYSparse.primes_origin src row.factors coins tail rs reached).1
      have width := (Private.Source.width_right (FactorScan.tree (.row rs : Outcome N Records))).trans small
      exact commit_row field ctx Q r C _ i row rs pos read labels width
  exact ⟨used, suffix, Suspend.go (prepare_run ctx i row) called commitOK⟩

end CappedPrivateDescendantSlotCm

#print axioms CappedPrivateDescendantSlotCm.run
