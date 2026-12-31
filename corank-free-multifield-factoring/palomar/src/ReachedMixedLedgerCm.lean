/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FullExpandedFrameLedgerCm
public import MixedMainFrameRunCm
public import DescendantSparseUseCm
import all ExpandedPublicFrameCm
import all FullExpandedFrameLedgerCm
import all MixedMainFrameCallbackCm
import all DescendantExpandedSparseCm
import all ExpandedSignedParityCm
import all RetainedMainSignedJobCm

public section

/-! The complete expanded output consists of frames emitted by the
actual mixed row callbacks, followed by the actual public callbacks. -/
noncomputable section
namespace ReachedMixedLedgerCm

open BitTape BitXCode BitTape.Packing
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open OrderedPhysicalPeelCm (peeled)
open WideCompletionGateCm (eligible)
open LaterBandTargetLatchCm (latch missed)
open InitialMainSignedLedgerCm (ReachedRow)
open ExpandedLedgerSurveyCm (Record)
open ExpandedSignedLedgerAppendCm (stream)

set_option maxRecDepth 35000
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 100000

structure Ready {N : ℕ} (c : MixedMainFrameCallbackCm.Resident) (field : ℕ) (report : List Bool) (limit : ℕ) where
  source : ReachedRow N
  signed : Row StampedAtom
  valid : source.sparse field = some signed
  fits : OrderedPhysicalPeelCm.Fits atomTree limit (eligible report c.wide++c.narrow) signed
  terms : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)
  visits : ℕ
  reached : MixedExpandedFlagsCm.Trace c.probes
    (ExpandedSignedSplitCm.atomPart (peeled signed (eligible report c.wide++c.narrow)).entries) terms visits
  width : ℕ
  bounded : ∀ e ∈ (ExpandedSignedParityCm.expanded (peeled signed (eligible report c.wide++c.narrow))
    (RetainedMainSignedJobCm.identity source) true (MainExpandedFlagsCm.terms terms)
    (fun _ h=>MainExpandedFlagsCm.terms_positive _ h)).terms, e.1.size≤width

@[expose] def Ready.expanded {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) : Record :=
  ⟨ExpandedSignedParityCm.expanded (peeled r.signed (eligible report c.wide++c.narrow))
    (RetainedMainSignedJobCm.identity r.source) true (MainExpandedFlagsCm.terms r.terms)
    (fun _ h=>MainExpandedFlagsCm.terms_positive _ h),r.width,r.bounded⟩

@[expose] def Ready.raw {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (lo hi : ℕ) (r : Ready (N:=N) c field report limit) := r.source.output field lo hi

theorem trace {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (rows : List (Ready (N:=N) c field report limit))
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report)) :
    ∃ paid, ExpandedFrameWalkCm.Trace MixedMainFrameCallbackCm.block ctx
      (rows.map (Ready.raw lo hi)) (rows.map Ready.expanded)
      (MixedMainFrameCallbackCm.work c) (MixedMainFrameCallbackCm.work c) paid := by
  induction rows with
  | nil => exact ⟨0,.done _⟩
  | cons r rest ih =>
    obtain ⟨work,ran⟩ := MixedMainFrameRunCm.run c ctx field lo hi r.source r.signed r.valid report
      guard r.fits r.reached r.width r.bounded
    obtain ⟨later,tail⟩ := ih
    exact ⟨_,.next ran tail⟩

structure FinalPublic where
  row : ExpandedPublicWalkCm.Row
  terminal : ∃ r bound, ∃ fit : ∀ e ∈ Wave3GCRTTerminalParity.entries r,
    (Wave3GCRTParityLabels.code e.1).size ≤ bound, row.raw = .terminal r bound fit

@[expose] def FinalPublic.raw (r : FinalPublic) := r.row.raw
@[expose] def FinalPublic.expanded (r : FinalPublic) := r.row.expanded

theorem reached {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (rows : List (Ready (N:=N) c field report limit))
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (retainedMain : Store QualifiedRetainedMainCm.Port Cell)
    (publicTape : Store Once.Port Cell) (past front : List FinalPublic)
    (signed : retainedMain QualifiedRetainedMainCm.outputPort = (batch (Ready.raw lo hi) rows).reverse)
    (archive : publicTape .x = (batch ExpandedPublicFrameCm.raw (past.map FinalPublic.raw)).reverse)
    (frontier : publicTape .out = (batch ExpandedPublicFrameCm.raw (front.map FinalPublic.raw)).reverse) :
    let w := MixedMainFrameCallbackCm.work c
    let output := rows.map Ready.expanded++(past++front).map FinalPublic.expanded
    ∃ paid, (FullExpandedFrameLedgerCm.block MixedMainFrameCallbackCm.block).Exec
      (FullExpandedFrameLedgerCm.bank retainedMain publicTape
        (ExpandedFrameWalkCm.bank (BitTape.Packing.Queue.place ctx [] []) w) [])
      (FullExpandedFrameLedgerCm.bank retainedMain publicTape
        (ExpandedFrameWalkCm.bank (BitTape.Packing.Queue.place ctx [] (stream output).reverse) w) []) paid := by
  intro w output
  obtain ⟨paid, reached⟩ := trace c ctx lo hi report rows guard
  have actual : retainedMain QualifiedRetainedMainCm.outputPort = (batch id (rows.map (Ready.raw lo hi))).reverse := by
    simpa [batch,List.flatMap_map,Function.comp_def] using signed
  unfold FinalPublic.raw at archive frontier
  have emitted := FullExpandedFrameLedgerCm.reached _ retainedMain publicTape ctx w _ _
    (past.map FinalPublic.row) (front.map FinalPublic.row) actual
    (by simpa only [List.map_map, Function.comp_def] using archive)
    (by simpa only [List.map_map, Function.comp_def] using frontier) reached
  have same : (past.map FinalPublic.row ++ front.map FinalPublic.row).map ExpandedPublicWalkCm.Row.expanded =
      (past++front).map FinalPublic.expanded := by
    rw [← List.map_append,List.map_map]
    rfl
  dsimp only at emitted
  rw [same] at emitted
  exact ⟨_,emitted⟩

private theorem selected_map {A B : Type} (f : A→B) (rs : List A) (mask : List Bool) :
    DescendantExpandedSparseCm.selected (rs.map f) mask =
      (DescendantExpandedSparseCm.selected rs mask).map f := by
  induction rs generalizing mask with
  | nil => rfl
  | cons r rs ih =>
    cases mask with
    | nil => rfl
    | cons b bs =>
      cases b with
      | false =>
        simpa only [DescendantExpandedSparseCm.selected, List.map_cons, List.zip_cons_cons,
          List.filter_cons, Prod.snd, Bool.false_eq_true, ite_false] using ih bs
      | true =>
        simpa only [DescendantExpandedSparseCm.selected, List.map_cons, List.zip_cons_cons,
          List.filter_cons, Prod.snd, ite_true, Prod.fst] using congrArg (f r :: ·) (ih bs)

def order {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (original : List (ReachedRow N)) (clean : List Bool) (rows : List (Ready (N:=N) c field report limit))
    (terminals : List FinalPublic)
    (aligned : rows.map Ready.source = DescendantExpandedSparseCm.selected original clean) :
    DescendantSparseUseCm.Order (original.map RetainedMainSignedJobCm.identity) clean where
  privateFrames := rows.map Ready.expanded
  publicFrames := terminals.map FinalPublic.expanded
  origin := id
  aligned := by
    rw [selected_map, ← aligned, List.map_map, List.map_map]
    rfl
  marked := fun r h => by
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp h
    rfl
  unmarked := fun r h => by
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp h
    rfl

theorem ordered_frames {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (original : List (ReachedRow N)) (clean : List Bool) (rows : List (Ready (N:=N) c field report limit))
    (past front : List FinalPublic)
    (aligned : rows.map Ready.source = DescendantExpandedSparseCm.selected original clean) :
    (order original clean rows (past++front) aligned).frames =
      rows.map Ready.expanded++(past++front).map FinalPublic.expanded := by rfl

private def selectionLink : Link QualifiedRetainedMainCm.Port
    (FullExpandedFrameLedgerCm.Port MixedMainFrameCallbackCm.Work) where
  toSlot p := some (.inl (.inl p))
  fromSlot | .inl (.inl p) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro ((_|_)|_) i h <;> cases h; rfl

def produce := (selectionLink.drawSub QualifiedRetainedMainCm.block).seq
  (FullExpandedFrameLedgerCm.block MixedMainFrameCallbackCm.block).draw

set_option synthInstance.maxSize 100000 in
theorem produced {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (original : List (ReachedRow N)) (clean : List Bool)
    (rows : List (Ready (N:=N) c field report limit))
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (signedTape : Store InitialMainSignedLedgerCm.Port Cell)
    (publicTape : Store Once.Port Cell) (past front : List FinalPublic)
    (size : original.length=clean.length)
    (measured : c.erasure WideQualifiedMaskCm.maskPort = bits clean)
    (kept : rows.map Ready.source = DescendantExpandedSparseCm.selected original clean)
    (signed : signedTape CappedPrivateDescendantBatchCm.descendantPort =
      (batch (ReachedRow.output field lo hi) original).reverse)
    (archive : publicTape .x = (batch ExpandedPublicFrameCm.raw (past.map FinalPublic.raw)).reverse)
    (frontier : publicTape .out = (batch ExpandedPublicFrameCm.raw (front.map FinalPublic.raw)).reverse) :
    let w := MixedMainFrameCallbackCm.work c
    let output := rows.map Ready.expanded++(past++front).map FinalPublic.expanded
    let machine := ExpandedFrameWalkCm.bank (BitTape.Packing.Queue.place ctx [] []) w
    let initial := QualifiedRetainedMainCm.bank c.erasure signedTape (CompletedPrivatePrefixCm.bank [] [] [] 0)
    ∃ (done : Store (FullExpandedFrameLedgerCm.Port MixedMainFrameCallbackCm.Work) Cell) (spent : ℕ),
      produce.Exec (FullExpandedFrameLedgerCm.bank initial publicTape machine []) done [] spent ∧
      done FullExpandedFrameLedgerCm.expandedPort = (stream output).reverse ∧
      done (.inl (.inl QualifiedRetainedMainCm.countPort)) = Compact.bin (clean.count true) := by
  intro w output machine initial
  obtain ⟨selection, tape, count⟩ := QualifiedRetainedMainCm.mounted c.erasure signedTape original clean
    field lo hi size signed measured
  let entries := (original.map (ReachedRow.output field lo hi)).zip clean
  let retained := QualifiedRetainedMainCm.bank c.erasure signedTape (RetainedSignedMainFramesCm.output entries)
  have filtered : RetainedSignedMainFramesCm.retained entries = rows.map (Ready.raw lo hi) := by
    change DescendantExpandedSparseCm.selected (original.map (ReachedRow.output field lo hi)) clean = _
    rw [selected_map, ← kept, List.map_map]
    rfl
  have selected : retained QualifiedRetainedMainCm.outputPort =
      (batch (Ready.raw lo hi) rows).reverse := by
    change retained QualifiedRetainedMainCm.outputPort =
      (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.retained entries)).reverse at tape
    rw [tape, filtered]
    simp [RetainedSignedMainFramesCm.framed, batch, List.flatMap_map]
  obtain ⟨spent, built⟩ := reached c ctx lo hi report rows guard retained publicTape past front selected archive frontier
  have selectedTape := selectionLink.drawRun selection
    (m:=FullExpandedFrameLedgerCm.bank initial publicTape machine [])
    (s:=FullExpandedFrameLedgerCm.bank retained publicTape machine [])
    (fun _=>rfl) (fun _=>rfl) (by rintro ((_|_)|(_|u)) h; cases h; rfl; rfl; cases u; rfl)
  exact ⟨_,_,selectedTape.seq built.draw,rfl,count⟩

end ReachedMixedLedgerCm

#print axioms ReachedMixedLedgerCm.reached

#print axioms ReachedMixedLedgerCm.produced
