/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandSurveyCm

public section

/-! Reuse the actual wide word as a demand receipt. The narrow
filter excludes the restored original parent above its top. -/
noncomputable section
namespace WideNarrowReceiptCm

open BitTape BitXCode BitYCost
open BandLowerDependenciesCm (bounds)
open TreeIO (state)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open BitTape.Private.Source (outTree)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame)

set_option maxRecDepth 31000
set_option maxHeartbeats 3600000

structure Receipt (N : ℕ) where
  field : ℕ
  ordinal : ℕ
  prime : ℕ
  outcome : Outcome N Word
  replacement : T

@[expose] def Receipt.raw {N : ℕ} (r : Receipt N) :=
  T.pair (.pair (num r.ordinal) (.pair (num r.prime) (num r.field))) (outTree r.outcome)

@[expose] def Receipt.signed {N : ℕ} (r : Receipt N) := T.pair r.raw r.replacement

@[expose] def group {N : ℕ} (p : ℕ) : Outcome N Word → Outcome N Records
  | .failed => .failed
  | .factor d h => .factor d h
  | .row w => .row [((p,1),w)]

@[expose] def Receipt.record {N : ℕ} (r : Receipt N) : Record N := (r.ordinal,group r.prime r.outcome)

private def receipt := T.arg.snd.fst
private def old := receipt.snd
private def tag := old.fst
private def grouped : T :=
  let key := receipt.fst.snd.fst
  ((key.mk (.literal (num 1))).mk old.snd).mk (.literal .nil)
private def replace : T := (T.literal (.tag 1)).mk grouped

private def reframe : T :=
  let id := receipt.fst.fst
  let new := T.branch tag old (T.branch tag.snd replace old)
  T.arg.fst.mk (id.mk new)

def body : T := (T.app (.literal PrivateDescendantTagsCm.program) reframe).fst

@[expose] def input {N : ℕ} (lo hi : ℕ) (r : Receipt N) := T.pair (bounds lo hi) r.signed

@[expose] def fee {N : ℕ} (lo hi : ℕ) (r : Receipt N) := PrivateDescendantTagsCm.cost lo hi r.record.2+100

set_option linter.unusedSimpArgs false in
private theorem frame_arg {N : ℕ} (lo hi : ℕ) (r : Receipt N) (cap : T) :
    Within reframe (.pair (input lo hi r) cap)
      (PrivateDescendantTagsCm.input lo hi r.ordinal (group r.prime r.outcome)) 75 := by
  let ρ := T.pair (input lo hi r) cap
  have x : Within .arg ρ (input lo hi r) 2 := .arg
  have data : Within receipt ρ r.raw 4 := x.right.left
  have id : Within receipt.fst.fst ρ (num r.ordinal) 6 := data.left.left
  have key : Within receipt.fst.snd.fst ρ (num r.prime) 7 := data.left.right.left
  have full : Within old ρ (outTree r.outcome) 5 := data.right
  cases h : r.outcome with
  | failed =>
    rw [h] at full
    have v := full.left.no (b:=.branch tag.snd replace old) full
    simpa only [h, group, reframe, replace, grouped, tag, PrivateDescendantTagsCm.input, CappedPrivateDescendantSlotCm.output,
      outTree, BitTape.Private.FactorScan.tree, BitTape.Private.Log.recordsTree,
      BitTape.Private.Log.recordTree, BitTape.Private.Log.pointTree, BitYPrivate.listTree, BitYPrivate.pairTree,
      List.foldr_cons, List.foldr_nil] using (x.left.mk (id.mk v)).mono (show _ ≤ 75 by omega)
  | factor d good =>
    rw [h] at full
    have v := full.left.yes (a:=old) (full.left.right.yes (a:=replace) full)
    simpa only [h, group, reframe, replace, grouped, tag, PrivateDescendantTagsCm.input, CappedPrivateDescendantSlotCm.output,
      outTree, BitTape.Private.FactorScan.tree, BitTape.Private.Log.recordsTree,
      BitTape.Private.Log.recordTree, BitTape.Private.Log.pointTree, BitYPrivate.listTree, BitYPrivate.pairTree,
      List.foldr_cons, List.foldr_nil] using (x.left.mk (id.mk v)).mono (show _ ≤ 75 by omega)
  | row w =>
    rw [h] at full
    have wBits : Within old.snd ρ (BitTape.Private.Log.wordTree w) 6 := full.right
    have packed := ((key.mk (Within.literal (y:=num 1))).mk wBits).mk (Within.literal (y:=T.nil))
    have v := full.left.yes (a:=old) (full.left.right.no (b:=old)
      ((Within.literal (y:=T.tag 1)).mk packed))
    simpa only [h, group, reframe, replace, grouped, tag, PrivateDescendantTagsCm.input, CappedPrivateDescendantSlotCm.output,
      outTree, BitTape.Private.FactorScan.tree, BitTape.Private.Log.recordsTree,
      BitTape.Private.Log.recordTree, BitTape.Private.Log.pointTree, BitYPrivate.listTree, BitYPrivate.pairTree,
      List.foldr_cons, List.foldr_nil] using (x.left.mk (id.mk v)).mono (show _ ≤ 75 by omega)

theorem counted {N : ℕ} (lo hi : ℕ) (r : Receipt N) (cap : T) :
    Within body (.pair (input lo hi r) cap) (mainFrame lo hi r.record) (fee lo hi r) := by
  have produced := (PrivateDescendantTagsCm.counted lo hi r.ordinal r.record.2).run
    Within.literal (frame_arg lo hi r cap)
  exact produced.left.mono (show _ ≤ fee lo hi r by unfold fee; omega)

def program : T := .pair (body.mk (.literal (.bit false))) .nil
def block := TreeIO.body program

theorem projected {N : ℕ} (lo hi : ℕ) (r : Receipt N) :
    Call program (input lo hi r) (.pair (mainFrame lo hi r.record) (.bit false)) (fee lo hi r+2) :=
  Call.body ((counted lo hi r program).mk Within.literal)

theorem restored_parent_absent (lo hi p : ℕ) (above : hi<p) (rat : SmallPart.Factors) :
    BandLowerDependenciesCm.primes lo hi ((p,1)::rat) = BandLowerDependenciesCm.primes lo hi rat := by
  have outside : BandLowerDependenciesCm.within lo hi p = false := by
    simp [BandLowerDependenciesCm.within, Nat.not_le_of_lt above]
  simp [BandLowerDependenciesCm.primes, outside]

end WideNarrowReceiptCm

#print axioms WideNarrowReceiptCm.projected
