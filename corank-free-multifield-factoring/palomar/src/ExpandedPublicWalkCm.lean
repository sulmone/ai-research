/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedFrameWalkCm
public import ExpandedPublicFrameCm
import all ExpandedSignedParityCm
import all ExpandedFrameWalkCm
import all ExpandedPublicFrameCm

public section

/-! Append actual public corrected frames after the private expanded
prefix on the same chronological ledger. -/
noncomputable section
namespace ExpandedPublicWalkCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state)
open CorrectedPrivateSurveyCm (Public)
open ExpandedFrameWalkCm (callState)
open ExpandedPublicFrameCm (raw columns record)

set_option maxRecDepth 29000
set_option maxHeartbeats 2900000

private def project : T :=
  .pair (.mk ((T.app (.literal ExpandedPublicFrameCm.program) T.arg.snd).fst) (.literal (.bit false))) .nil

private def pairLink {Work : Type} : Link Pair.Port (Pair.Port ⊕ Work) where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

def callback (Work : Type) := (pairLink (Work:=Work)).subcall (TreeIO.body project)

structure Row where
  raw : Public
  bound : ℕ
  fits : ∀ k∈columns raw, k.size≤bound

@[expose] def Row.expanded (r : Row) := record r.raw r.bound r.fits

def cost (ctx : T) (r : Row) :=
  TreeIO.bill project (.pair ctx (raw r.raw)) (ExpandedLedgerSurveyCm.frame r.expanded) false
    (ExpandedPublicFrameCm.fee r.raw+9)

theorem one {Work : Type} (ctx : T) (r : Row) (work : Store Work Cell) :
    (callback Work).Exec (callState (state (.pair ctx (raw r.raw)) true) work)
      (callState (state (ExpandedLedgerSurveyCm.frame r.expanded) false) work) (cost ctx r) := by
  have counted : Call project (.pair ctx (raw r.raw))
      (.pair (ExpandedLedgerSurveyCm.frame r.expanded) (.bit false)) (ExpandedPublicFrameCm.fee r.raw+9) := by
    apply Call.body
    let env := TreeIO.frame project.left (.pair ctx (raw r.raw)) .nil
    have x : Within .arg env (.pair ctx (raw r.raw)) 2 := .arg
    have ran := (ExpandedPublicFrameCm.counted r.raw).run Within.literal x.right
    exact (ran.left.mk Within.literal).mono (by omega)
  exact pairLink.subrun (TreeIO.one counted) (fun _=>rfl) (fun _=>rfl)
    (by rintro (_|_) h; cases h; rfl)

def fee (ctx : T) (rs : List Row) :=
  (rs.map (fun r=>ExpandedFrameWalkCm.fee ctx (raw r.raw) r.expanded (cost ctx r)+2)).sum

theorem trace {Work : Type} [Fintype Work] (ctx : T) (rs : List Row) (work : Store Work Cell) :
    ExpandedFrameWalkCm.Trace (callback Work) ctx (rs.map (fun r=>raw r.raw)) (rs.map Row.expanded)
      work work (fee ctx rs) := by
  induction rs with
  | nil => exact .done work
  | cons r tail ih => exact .next (one ctx r work) ih

def block (Work : Type) [Fintype Work] := ExpandedFrameWalkCm.block (callback Work)

theorem reached {Work : Type} [Fintype Work] (ctx : T) (rs : List Row) (work : Store Work Cell) (ledger : List Cell) :
    (block Work).Exec
      (ExpandedFrameWalkCm.bank (BitTape.Packing.Queue.place ctx (batch raw (rs.map Row.raw)) ledger) work)
      (ExpandedFrameWalkCm.bank
        (BitTape.Packing.Queue.place ctx [] ((ExpandedSignedLedgerAppendCm.stream (rs.map Row.expanded)).reverse++ledger))
        work) (fee ctx rs+1) := by
  have pass := ExpandedFrameWalkCm.reached (trace ctx rs work) ledger
  simpa only [block, batch, List.flatMap_map, Function.comp_def, id_eq] using pass

end ExpandedPublicWalkCm

#print axioms ExpandedPublicWalkCm.reached
