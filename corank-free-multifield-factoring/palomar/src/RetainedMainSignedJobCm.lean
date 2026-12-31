/- SPDX-License-Identifier: Apache-2.0 -/
module

public import InitialMainSignedLedgerCm

public section

/-! Project the original row identity and exact signed word from an
already retained Main callback frame. -/
noncomputable section
namespace RetainedMainSignedJobCm

open BitTape BitXCode BitYCost
open InitialMainSignedLedgerCm (ReachedRow)
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open TreeIO (state)

set_option maxRecDepth 26000
set_option maxHeartbeats 1700000

@[expose] def identity {N : ℕ} (r : ReachedRow N) :=
  T.pair (num r.index) (BitYPrivate.rowTree r.row.original)

@[expose] def job {N : ℕ} (r : ReachedRow N) (signed : Row StampedAtom) :=
  T.pair (identity r) (signed.tree atomTree)

private def body : T :=
  let row := T.arg.fst.fst
  let ordinal := T.arg.fst.snd.fst.fst
  let signed := T.arg.snd.fst
  ((ordinal.mk row).mk signed).mk (.literal (.bit true))

def program : T := .pair body .nil
def block := TreeIO.body program

theorem counted {N : ℕ} (field lo hi : ℕ) (r : ReachedRow N) (signed : Row StampedAtom)
    (valid : r.sparse field = some signed) :
    Call program (r.output field lo hi) (.pair (job r signed) (.bit true)) 20 := by
  apply Call.body
  let env := TreeIO.frame body (r.output field lo hi) .nil
  have x : Within .arg env (r.output field lo hi) 2 := .arg
  have row : Within T.arg.fst.fst env (BitYPrivate.rowTree r.row.original) 4 := x.left.left
  have ordinal : Within T.arg.fst.snd.fst.fst env (num r.index) 6 := x.left.right.left.left
  have taken : Within T.arg.snd.fst env (signed.tree atomTree) 4 := by
    have a := x.right
    cases same : r.answer with
    | failed => simp [ReachedRow.sparse, same] at valid
    | factor d proper => simp [ReachedRow.sparse, same] at valid
    | row entries =>
      have e : InitialMainSignedRowCm.signedRow field r.index entries = signed := by
        simpa [ReachedRow.sparse, same] using valid
      simp only [same, InitialMainSignedRowCm.signed, e] at a
      exact a.left
  exact (((ordinal.mk row).mk taken).mk Within.literal).mono (by decide)

theorem reached {N : ℕ} (field lo hi : ℕ) (r : ReachedRow N) (signed : Row StampedAtom)
    (valid : r.sparse field = some signed) :
    block.Exec (state (r.output field lo hi) true) (state (job r signed) true)
      (TreeIO.bill program (r.output field lo hi) (job r signed) true 20) :=
  TreeIO.one (counted field lo hi r signed valid)

end RetainedMainSignedJobCm

#print axioms RetainedMainSignedJobCm.reached
