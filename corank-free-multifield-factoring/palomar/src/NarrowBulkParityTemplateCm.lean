/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandBulkRequestCm
public import NarrowBulkCensusCoverageCm

public section

/-! Open each unmarked bulk parity strip at the upper algebraic
cutoff, keeping the reached field closure and address. -/
noncomputable section
namespace NarrowBulkParityTemplateCm

open BitTape BitXCode BitYCost
open BitYSource.Rank (Request)

set_option maxRecDepth 28000
set_option maxHeartbeats 4200000

@[expose] def request {N : ℕ} (R : Request N) (upper : ℕ) (odd : Bool) : Request N :=
  let strip := { R.s with q := 2, slope := odd.toNat }
  let cfg := { R.params with p := 2, Y := upper, fast := false }
  { R with s := strip, params := cfg }

@[expose] def input {N : ℕ} (R : Request N) (ctx : T) (upper : ℕ) : T :=
  .pair (Trial.request ctx R) (num upper)

private def body (odd : Bool) : T :=
  let old := T.arg.fst
  let strip := old.snd.fst
  let afterSpan := strip.snd.snd.snd
  let p := old.snd.snd.snd
  let base := p.snd.snd.snd.snd
  let numeric := (T.literal (num 2)).mk
    (strip.snd.fst.mk (strip.snd.snd.fst.mk
      (afterSpan.fst.mk (afterSpan.snd.fst.mk (.literal (num odd.toNat))))))
  let config := p.fst.mk ((T.literal (num 2)).mk
    (p.snd.snd.fst.mk (T.arg.snd.mk (base.fst.mk
      (base.snd.fst.mk ((T.literal (.bit false)).mk base.snd.snd.snd))))))
  let raw := old.fst.mk (numeric.mk (old.snd.snd.fst.mk config))
  raw.mk (.literal (.bit true))

def program (odd : Bool) : T := .pair (body odd) .nil
def block (odd : Bool) := TreeIO.body (program odd)

theorem counted {N : ℕ} (R : Request N) (ctx : T) (upper : ℕ) (odd : Bool) :
    Call (program odd) (input R ctx upper)
      (.pair (Trial.request ctx (request R upper odd)) (.bit true)) 140 := by
  apply Call.body
  let ρ := TreeIO.frame (body odd) (input R ctx upper) .nil
  have a : Within .arg ρ (input R ctx upper) 2 := Within.arg
  let old := a.left
  let strip := old.right.left
  let afterSpan := strip.right.right.right
  let p := old.right.right.right
  let base := p.right.right.right.right
  have numeric := (Within.literal (y:=num 2)).mk
    (strip.right.left.mk (strip.right.right.left.mk
      (afterSpan.left.mk (afterSpan.right.left.mk (Within.literal (y:=num odd.toNat))))))
  have config := p.left.mk ((Within.literal (y:=num 2)).mk
    (p.right.right.left.mk (a.right.mk (base.left.mk
      (base.right.left.mk ((Within.literal (y:=T.bit false)).mk base.right.right.right))))))
  exact ((old.left.mk (numeric.mk (old.right.right.left.mk config))).mk Within.literal).mono (j:=140) (by decide)

theorem reached {N : ℕ} (R : Request N) (ctx : T) (upper : ℕ) (odd : Bool) :
    (block odd).Exec (TreeIO.state (input R ctx upper) true)
      (TreeIO.state (Trial.request ctx (request R upper odd)) true)
      (TreeIO.bill (program odd) (input R ctx upper) (Trial.request ctx (request R upper odd)) true 140) :=
  TreeIO.one (counted R ctx upper odd)

end NarrowBulkParityTemplateCm

#print axioms NarrowBulkParityTemplateCm.reached
