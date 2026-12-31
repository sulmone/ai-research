/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetainedMainSignedJobCm
public import WidePeelFromErasureCm

public section

/-! Move the signed word from an actual retained Main callback to
the physical mixed peel. Keep its original identity on a sibling
tape for the subsequent expanded frame. -/
noncomputable section
namespace RetainedMainPeelCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state tape width)
open InitialMainSignedLedgerCm (ReachedRow)
open PhysicalSignedPeelingCm (StampedAtom Row atomTree)
open OrderedPhysicalPeelCm (Rule frames peeled)
open WideCompletionGateCm (eligible)
open LaterBandTargetLatchCm (latch missed)

set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 100000

abbrev Base := WidePeelFromErasureCm.Port
abbrev Port := Base ⊕ (Pair.Port ⊕ Unit)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (wide : Store Base Cell) (pair : Store Pair.Port Cell) (raw : List Cell) : Store Port Cell :=
  Sum.elim wide (Sum.elim pair (fun _=>raw))

@[expose] def original : Port := .inr (.inr ())
@[expose] def signed : Port := .inl (.inr (.inl (.inr .ctx)))
private def pairWire : Port := .inr (.inl .x)

private def pairLink : Link Pair.Port Port where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def baseLink : Link Base Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def keep := Block.copy pairWire original (by nofun)

private def projection : T := .pair (.mk T.arg.snd (.literal (.bit false))) .nil

private def extract := pairLink.subcall (TreeIO.body projection)
private def decode := pairLink.subcall RetainedMainSignedJobCm.block
private def move := Block.move pairWire signed (by nofun)
private def peel := baseLink.subcall WidePeelFromErasureCm.block

def block := (((decode.seq keep).seq extract).seq move).seq peel

@[expose] def initial (erasure : Store WideQualifiedMaskCm.Port Cell) (wide narrow : List (Rule StampedAtom))
    (aux : T) (row : List Cell) : Store Base Cell :=
  WidePeelFromErasureCm.bank erasure
    (WideNarrowPeelGateCm.bank (WideNarrowRuleWireCm.bank (Walk.place [] aux [])
      (Walk.bank (frames atomTree narrow) row [] [] [])) (frames atomTree wide) [])

@[expose] def finished (erasure : Store WideQualifiedMaskCm.Port Cell) (wide : List (Rule StampedAtom))
    (report : List Bool) (aux out : T) : Store Base Cell :=
  WidePeelFromErasureCm.bank erasure
    (WideNarrowPeelGateCm.bank (WideNarrowRuleWireCm.bank (Walk.place [] aux [])
      (Walk.place [] out [])) (frames atomTree wide) (latch (missed report)))

def fee {N : ℕ} (field lo hi limit : ℕ) (source : ReachedRow N)
    (row : Row StampedAtom) (wide narrow : List (Rule StampedAtom)) (report : List Bool) :=
  let job := RetainedMainSignedJobCm.job source row
  let value := row.tree atomTree
  (((TreeIO.bill RetainedMainSignedJobCm.program (source.output field lo hi) job true 20 + 1 + (3*width job+4)) + 1 +
      TreeIO.bill projection job value false 5) + 1 + (4*width value+7)) + 1 +
      (3*(latch (missed report)).length+4+1+WideNarrowPeelGateCm.fee wide narrow report limit)

private theorem select (a b : T) : Call projection (.pair a b) (.pair b (.bit false)) 5 :=
  Call.body (Within.arg.right.mk Within.literal)

theorem run {N limit : ℕ} (field lo hi : ℕ) (source : ReachedRow N) (row : Row StampedAtom)
    (valid : source.sparse field = some row) (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wide narrow : List (Rule StampedAtom)) (report : List Bool) (aux : T)
    (guard : erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (fits : OrderedPhysicalPeelCm.Fits atomTree limit (eligible report wide++narrow) row) :
    let result := peeled row (eligible report wide++narrow)
    block.Exec (bank (initial erasure wide narrow aux []) (state (source.output field lo hi) true) [])
      (bank (finished erasure wide report aux (result.tree atomTree)) (Pair.setup [] [] [] [])
        (tape (RetainedMainSignedJobCm.job source row))) (fee field lo hi limit source row wide narrow report) := by
  intro result
  let ready := initial erasure wide narrow aux []
  let payload := RetainedMainSignedJobCm.job source row
  let encoded := tape payload
  let raw := bank ready (state (source.output field lo hi) true) []
  let formatted := bank ready (state payload true) []
  let kept := bank ready (state payload true) encoded
  let chosen := bank ready (state (row.tree atomTree) false) encoded
  let loaded := bank (initial erasure wide narrow aux (tape (row.tree atomTree))) (Pair.setup [] [] [] []) encoded
  have a := pairLink.subrun (RetainedMainSignedJobCm.reached field lo hi source row valid)
    (m:=raw) (s:=formatted) (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|u)) h; rfl; cases h; cases u; rfl)
  have copied := Block.copy_exec pairWire original (by nofun)
    (m:=formatted) (s:=kept) (a:=encoded) rfl rfl rfl (by
      rintro (_|(_|u)) h
      · rfl
      · rfl
      · cases u
        exact (h rfl).elim)
  have c := pairLink.subrun (TreeIO.one (select (RetainedMainSignedJobCm.identity source) (row.tree atomTree)))
    (m:=kept) (s:=chosen) (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|u)) h; rfl; cases h; cases u; rfl)
  have moved := Block.move_exec pairWire signed (by nofun)
    (m:=chosen) (s:=loaded) (a:=tape (row.tree atomTree)) rfl rfl rfl rfl (by
      rintro (((_|((p|q)|b))| (k|u))) h no
      · rfl
      · rfl
      · cases q <;> first | rfl | exact (no rfl).elim
      · cases b <;> rfl
      · cases k <;> first | rfl | exact (h rfl).elim
      · cases u
        rfl)
  have applied := WidePeelFromErasureCm.mounted erasure wide narrow report row aux guard fits
  have d := baseLink.subrun applied (m:=loaded)
    (s:=bank (finished erasure wide report aux (result.tree atomTree)) (Pair.setup [] [] [] []) encoded)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|u)) h; cases h; rfl; cases u; rfl)
  simpa only [block, decode, keep, extract, move, peel, fee, payload, encoded, raw, RetainedMainSignedJobCm.job, TreeIO.tape_len] using
    (((a.seq copied).seq c).seq moved).seq d

end RetainedMainPeelCm

#print axioms RetainedMainPeelCm.run
