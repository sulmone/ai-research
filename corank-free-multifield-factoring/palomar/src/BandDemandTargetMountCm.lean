/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandTargetWindowFramesCm
public import CascadeTerminalWireCm
public import CorrectedBandAllLabelsCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedBandTargetQueueCm
import all CorrectedBandTargetQueueCm

public section

/-! Form the next completed-target input from the actual demand tape
and the numerical parameters resident for this band. Keep the original
tagged demand stream while its copy is deduplicated and sorted. -/
noncomputable section
namespace BandDemandTargetMountCm

open BitTape BitXCode
open BitTape.Packing
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open BandTargetWindowFramesCm (windows suffix)
open private targets live mark from CorrectedBandTargetQueueCm

set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

inductive Extra where
  | band | demandCopy | keys
  deriving DecidableEq

@[expose] instance : Fintype Extra := ⟨{.band, .demandCopy, .keys}, by intro i; cases i <;> simp⟩

abbrev Cascade := BandLowerDependenciesCm.Tape
abbrev Target := CorrectedBandTargetQueueCm.Port
abbrev Port := Cascade ⊕ (Target ⊕ Extra)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (c : Store Cascade Cell) (q : Store Target Cell) (band copy keys : List Cell) : Store Port Cell
  | .inl i => c i
  | .inr (.inl i) => q i
  | .inr (.inr .band) => band
  | .inr (.inr .demandCopy) => copy
  | .inr (.inr .keys) => keys

private def incoming : Port := .inl CascadeTerminalWireCm.resultRequests
private def copied : Port := .inr (.inr .demandCopy)
private def keyTape : Port := .inr (.inr .keys)
private def targetTape : Port := .inr (.inl targets)

private def copyDemand := Block.copy incoming copied (by nofun)

private def widthLink : Link Once.Port Port where
  toSlot | .x => some (.inl CascadeTerminalWireCm.resultWidth) | .out => some keyTape
  fromSlot | .inl (.inl (.inr _)) => some .x | .inr (.inr .keys) => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((p | u) | v) | (q | e)) i h
    · cases h
    · cases u; cases h; rfl
    · cases h
    · cases h
    · cases e <;> cases h; rfl

private def keyLink : Link Once.Port Port where
  toSlot | .x => some keyTape | .out => some copied
  fromSlot | .inr (.inr .keys) => some .x | .inr (.inr .demandCopy) => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i | (q | e)) j h
    · cases h
    · cases h
    · cases e <;> cases h <;> rfl

private def frameLink : Link BandTargetWindowFramesCm.Port Port where
  toSlot
    | .source => some keyTape
    | .band => some (.inr (.inr .band))
    | .output => some targetTape
    | _ => none
  fromSlot
    | .inr (.inr .keys) => some .source
    | .inr (.inr .band) => some .band
    | .inr (.inl (.inr .targets)) => some .output
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i | ((q | e) | p)) j h
    · cases h
    · cases h
    · cases e <;> cases h; rfl
    · cases p <;> cases h <;> rfl

private def targetLink : Link Target Port where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | (_ | _)) j h <;> cases h; rfl

private def initStep (v : View Port Cell) : Port → Cmd Cell
  | .inr (.inl (.inr .live)) => if (v targetTape).isSome then .push .mark else .stay
  | _ => .stay

private def startTargets := Order.Control.one initStep

private def dictionary := keyLink.subcall (Demand.Dictionary.program.seq TerminalKeyFramesCm.block)
private def mountWidth := widthLink.subcall CascadeTerminalWireCm.widthBlock
private def windowFrames := frameLink.subcall BandTargetWindowFramesCm.block

def prepare := (((copyDemand.seq mountWidth).seq dictionary).seq windowFrames).seq startTargets

@[expose] def keys (requests : List (List ℕ)) := AnchorBandBody.keys requests

theorem key_mem (requests : List (List ℕ)) (p : ℕ) :
    p ∈ keys requests ↔ ∃ row ∈ requests, p ∈ row := by
  rw [keys, AnchorBandBody.keys, SparseOrderedColumns.mem_ordered id Function.injective_id]
  exact List.mem_flatten

theorem key_order (requests : List (List ℕ)) : (keys requests).Pairwise (· < ·) :=
  SparseOrderedColumns.sorted_ordered id requests.flatten

@[expose] def price (band : Window) (requests : List (List ℕ)) : ℕ :=
  let w := AnchorBandBody.codeWidth requests
  3 * (Emit.stream w requests 0).length + 4 + 1 +
    CascadeTerminalWireCm.widthPrice w + 1 +
    (Demand.Dictionary.cost w (Emit.pairs requests 0).length + 1 + TerminalKeyFramesCm.price w (keys requests).length) +
    1 + BandTargetWindowFramesCm.fee band w (keys requests) + 1 + 1

theorem prepare_run (c : Store Cascade Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (band : Window) (requests : List (List ℕ)) (ledger : List Cell)
    (source : c CascadeTerminalWireCm.resultRequests =
      Emit.stream (AnchorBandBody.codeWidth requests) requests 0)
    (codedWidth : c CascadeTerminalWireCm.resultWidth = tape (num (AnchorBandBody.codeWidth requests))) :
    prepare.Exec (bank c (CorrectedBandTargetQueueCm.input s is [] ledger) (suffix band) [] [])
      (bank c (CorrectedBandTargetQueueCm.input s is (windows band (keys requests)) ledger) (suffix band) [] [])
      (price band requests) := by
  let w := AnchorBandBody.codeWidth requests
  let ps := keys requests
  let ts := windows band ps
  let raw := Emit.stream w requests 0
  let q := CorrectedBandTargetQueueCm.input s is [] ledger
  let waiting := CorrectedBandTargetQueueCm.store
    (CorrectedBandTargetQueueCm.scratch s ledger [] [] [] [])
    (CorrectedBandTargetQueueCm.queue ts) (CompactIndexedSourceScanCm.records is) []
  let home (x y : List Cell) := bank c q (suffix band) x y
  have a : copyDemand.Exec (home [] []) (home raw []) (3 * raw.length + 4) :=
    Block.copy_exec incoming copied (by nofun) source rfl rfl (by
      rintro (_ | (_ | e)) h
      · rfl
      · rfl
      · cases e <;> first | rfl | exact (h rfl).elim)
  have b := widthLink.subrun (CascadeTerminalWireCm.width_run w) (m := home raw []) (s := home raw (Rank.zeros w))
    (by intro i; cases i; exact codedWidth.symm; rfl)
    (by intro i; cases i; exact codedWidth.symm; rfl)
    (by rintro (_ | (_ | e)) h <;> first | rfl | cases e <;> first | rfl | cases h)
  have d := keyLink.subrun (TerminalKeyFramesCm.from_requests requests)
    (m := home raw (Rank.zeros w)) (s := home [] (RelaxedTerminalQueueCm.records w ps))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | (_ | e)) h
      · rfl
      · rfl
      · cases e <;> first | rfl | cases h)
  have e := frameLink.subrun (BandTargetWindowFramesCm.run band w ps)
    (m := home [] (RelaxedTerminalQueueCm.records w ps)) (s := bank c waiting (suffix band) [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | ((q | e) | p)) h
      · rfl
      · rfl
      · cases e <;> first | rfl | cases h
      · cases p <;> first | rfl | cases h)
  have armed : startTargets.Exec (bank c waiting (suffix band) [] [])
      (bank c (CorrectedBandTargetQueueCm.input s is ts ledger) (suffix band) [] []) 1 := by
    apply Order.Control.exec
    rintro (_ | ((_ | e) | spare))
    · rfl
    · rfl
    · cases e with
      | targets => rfl
      | fields => rfl
      | live =>
        change (if (CorrectedBandTargetQueueCm.queue ts).head?.isSome then Cmd.push Cell.mark else Cmd.stay).act [] =
          mark ts
        cases ts <;> simp [CorrectedBandTargetQueueCm.queue, Packing.batch, Packing.segment, mark, Cmd.act]
    · cases spare <;> rfl
  exact ((((a.seq b).seq d).seq e).seq armed)

def block := prepare.draw.seq (targetLink.drawSub CorrectedBandAllLabelsCm.block)

/-- The actual demand tape drives the completed all-label band. The
ordered keys and numeric job frames are produced before any fair draw
from the target scan. -/
theorem run (c : Store Cascade Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (band : Window) (requests : List (List ℕ))
    (source : c CascadeTerminalWireCm.resultRequests =
      Emit.stream (AnchorBandBody.codeWidth requests) requests 0)
    (codedWidth : c CascadeTerminalWireCm.resultWidth = tape (num (AnchorBandBody.codeWidth requests)))
    {stream : Stream} {old new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : CorrectedBandAllLabelsCm.Trace s is stream (windows band (keys requests)) old new report coins work) :
    report.length = (keys requests).length ∧ Draw.Covers stream 0 coins ∧
      block.Exec (bank c (CorrectedBandTargetQueueCm.input s is []
        (CorrectedArchiveLedgerAppendCm.stream old).reverse) (suffix band) [] [])
        (bank c (CorrectedBandTargetQueueCm.input s is []
          (CorrectedArchiveLedgerAppendCm.stream new).reverse) (suffix band) [] [])
        coins (price band requests + 1 + (work + 1)) := by
  let oldTape := (CorrectedArchiveLedgerAppendCm.stream old).reverse
  let newTape := (CorrectedArchiveLedgerAppendCm.stream new).reverse
  let ts := windows band (keys requests)
  have mounted := prepare_run c s is band requests oldTape source codedWidth
  obtain ⟨seenAll, fair, searched⟩ := CorrectedBandAllLabelsCm.reached s is trace
  have ran := targetLink.drawRun searched
    (m := bank c (CorrectedBandTargetQueueCm.input s is ts oldTape) (suffix band) [] [])
    (s := bank c (CorrectedBandTargetQueueCm.input s is [] newTape) (suffix band) [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | e)) h
      · rfl
      · cases h
      · cases e <;> rfl)
  exact ⟨by simpa only [windows, List.length_map] using seenAll, fair,
    by simpa only [block, List.nil_append] using mounted.draw.seq ran⟩

end BandDemandTargetMountCm

#print axioms BandDemandTargetMountCm.prepare_run
#print axioms BandDemandTargetMountCm.run
