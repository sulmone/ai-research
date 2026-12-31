/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MixedMainFramePhasesCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm

public section

/-! The same paid peel supplies the opaque parity frame and a complete
signed row for recovery. The signed archive shares the callback order. -/
noncomputable section
namespace ArchivedMixedMainCm

open BitTape BitXCode BitTape.Packing
open TreeIO (state tape)
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open OrderedPhysicalPeelCm (peeled)
open ExpandedLedgerSurveyCm (Record frame)
open LaterBandTargetLatchCm (latch missed)
open WideCompletionGateCm (eligible)
open InitialMainSignedLedgerCm (ReachedRow)
open private transfer transferExec from PrivateRowChronologyCm

set_option maxRecDepth 35000
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 100000

abbrev Work := MixedMainFrameCallbackCm.Work ⊕ Bool
abbrev Port := Pair.Port ⊕ Work

local instance : DecidableEq Port := Classical.decEq _

@[expose] def signedArchive : Work := .inr true
private def scratch : Port := .inr (.inr false)
private def source : Port := .inr (.inl (.inl (.inl RetainedMainPeelCm.signed)))

private def baseLink : Link MixedMainFrameCallbackCm.Port Port where
  toSlot | .inl p => some (.inl p) | .inr p => some (.inr (.inl p))
  fromSlot | .inl p => some (.inl p) | .inr (.inl p) => some (.inr p) | _ => none
  forward := by rintro (_|_) _ h <;> cases h <;> rfl
  backward := by rintro (_|(_|_)) _ h <;> cases h <;> rfl

private def archiveLink : Link Bool Port where
  toSlot b := some (.inr (.inr b))
  fromSlot | .inr (.inr b) => some b | _ => none
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro (_|(_|_)) _ h <;> cases h; rfl

private def capture := Block.copy source scratch (by nofun)
private def append := archiveLink.subcall (transfer (some .last))

def block := (((baseLink.subcall MixedMainFramePhasesCm.peelPhase).seq capture).seq append).seq
  (baseLink.subcall MixedMainFramePhasesCm.suffix)

def work (old : Store MixedMainFrameCallbackCm.Work Cell) (scratch archive : List Cell) :
    Store Work Cell := Sum.elim old (fun b=>if b then archive else scratch)

private def bank (s : Store MixedMainFrameCallbackCm.Port Cell) (scratch archive : List Cell) :
    Store Port Cell
  | .inl p => s (.inl p)
  | .inr (.inl p) => s (.inr p)
  | .inr (.inr b) => if b then archive else scratch

theorem run {N limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T) (field lo hi : ℕ)
    (receipt : ReachedRow N) (row : Row StampedAtom)
    (valid : receipt.sparse field = some row) (report : List Bool)
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (fits : OrderedPhysicalPeelCm.Fits atomTree limit (eligible report c.wide++c.narrow) row)
    {es : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)} {flagWork : ℕ}
    (seen : MixedExpandedFlagsCm.Trace c.probes
      (ExpandedSignedSplitCm.atomPart (peeled row (eligible report c.wide++c.narrow)).entries) es flagWork)
    (bound : ℕ) (codesFit : ∀ e ∈ (ExpandedSignedParityCm.expanded (peeled row (eligible report c.wide++c.narrow))
      (RetainedMainSignedJobCm.identity receipt) true (MainExpandedFlagsCm.terms es)
      (fun _ h=>MainExpandedFlagsCm.terms_positive _ h)).terms, e.1.size≤bound)
    (prior : List Cell) :
    let signed := peeled row (eligible report c.wide++c.narrow)
    let expanded : Record := ⟨ExpandedSignedParityCm.expanded signed
      (RetainedMainSignedJobCm.identity receipt) true (MainExpandedFlagsCm.terms es)
      (fun _ h=>MainExpandedFlagsCm.terms_positive _ h),bound,codesFit⟩
    let output := (segment (PostPeelSignedArchiveCm.frame signed)).reverse++prior
    ∃ spent, block.Exec
      (ExpandedFrameWalkCm.callState (state (.pair ctx (receipt.output field lo hi)) true)
        (work (MixedMainFrameCallbackCm.work c) [] prior))
      (ExpandedFrameWalkCm.callState (state (frame expanded) false)
        (work (MixedMainFrameCallbackCm.work c) [] output)) spent := by
  intro signed expanded output
  obtain ⟨mid, beforeFee, afterFee, head, actual, tail⟩ :=
    MixedMainFramePhasesCm.run c ctx field lo hi receipt row valid report guard fits seen bound codesFit
  let before := ExpandedFrameWalkCm.callState (state (.pair ctx (receipt.output field lo hi)) true)
    (MixedMainFrameCallbackCm.work c)
  let after := ExpandedFrameWalkCm.callState (state (frame expanded) false) (MixedMainFrameCallbackCm.work c)
  let payload := tape (PostPeelSignedArchiveCm.frame signed)
  have a := baseLink.subrun head (m:=bank before [] prior) (s:=bank mid [] prior)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by rintro (_|(_|b)) h; cases h; cases h; cases b <;> rfl)
  have b := Block.copy_exec source scratch (by nofun)
    (m:=bank mid [] prior) (s:=bank mid payload prior) (a:=payload)
    actual rfl rfl (by
      rintro (_|(_|z)) h
      · rfl
      · rfl
      · cases z
        · exact (h rfl).elim
        · rfl)
  have c := archiveLink.subrun (transferExec (some .last) payload prior)
    (m:=bank mid payload prior) (s:=bank mid [] output)
    (by intro q; cases q <;> rfl) (by
      intro q
      cases q
      · rfl
      · change Cell.last :: (payload.reverse++prior) = output
        simp [output, payload, Packing.segment])
    (by rintro (_|(_|z)) h; rfl; rfl; cases z <;> cases h)
  have d := baseLink.subrun tail (m:=bank mid [] output) (s:=bank after [] output)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by rintro (_|(_|z)) h; cases h; cases h; cases z <;> rfl)
  have endpoint (p : Store Pair.Port Cell) (w : Store MixedMainFrameCallbackCm.Work Cell) (rows : List Cell) :
      bank (ExpandedFrameWalkCm.callState p w) [] rows =
        ExpandedFrameWalkCm.callState p (work w [] rows) := by
    funext i
    rcases i with q|q
    · rfl
    · cases q <;> rfl
  have ran := ((a.seq b).seq c).seq d
  change block.Exec (bank before [] prior) (bank after [] output) _ at ran
  dsimp only [before,after] at ran
  rw [endpoint,endpoint] at ran
  exact ⟨_,ran⟩

end ArchivedMixedMainCm

#print axioms ArchivedMixedMainCm.run
