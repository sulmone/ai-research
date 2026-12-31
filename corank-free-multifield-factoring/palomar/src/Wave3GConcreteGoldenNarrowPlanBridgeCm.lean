/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenAdaptiveNarrowCm
public import Wave3GConcreteGoldenStage1BridgeCm
public import NarrowFieldPlanWalkCm
public import NarrowGroupedStripIndexedCm
public import NarrowGroupedTrialRoomCm
public import NarrowOrderedPlanInstallCm
public import NarrowLiveGroupedPacketReaderCm
public import NarrowGroupedStripOriginCm
public import BulkJoinRadixWidthCm
public import NarrowOddSourceQueueCm
public import CofinalOddSelectedArchiveReceiptCm
public import Batteries.Tactic.OpenPrivate
import all NarrowGroupedStripIndexedCm
public import AcceptedFieldArchiveCm
import all AcceptedFieldArchiveCm
public import CompactIndexedArchivePlanCm
import all CompactIndexedArchivePlanCm
public import NarrowIndexedArchivePlanCm
import all NarrowIndexedArchivePlanCm
public import NarrowFieldPacketRequestsCm
import all NarrowFieldPacketRequestsCm
public import NarrowOddBulkDictionaryCm
import all NarrowOddBulkDictionaryCm
public import Wave3GConcreteGoldenOddNarrowBandExecCm
import all Wave3GConcreteGoldenOddNarrowBandExecCm
import all NarrowFieldPlanWalkCm
import all NarrowOddHitSelectCm
import all CompactSourceTemplateCm
import all NarrowIndexedSourcePlanCm
import all PrivateThenSetupCm
import all LedgerSelectedRowsCm
import all CorrectedRuntimeBandQueueCm
import all NumericPrivateOversampleEntryCm
import all RelaxedTerminalReaderCm
import all CompactFactorReturnCm
import all BoundedBatchCm
import all CofinalFreshAuxCm
import all PrivateRadixCompletionCm
import all NarrowBandShellsCm
import all CofinalNarrowWideStageCm
import all AuxiliaryFromPlanCm

public section

/-! Shifted `i.val + 2` Narrow Grouped Plan Bridge (`Wave3GConcreteGoldenNarrowPlanBridgeCm`):

1. **Shifted `i.val + 2` Sized Field Plan & `List Plan` Builder (`packets_ready_shifted`,
   `install_shifted_plans`)**:
   - Replaces `NarrowReadyGroupedPlanCm.packets_ready` (which relied on an older `result i f`
     `NarrowSavedFieldWidthCm.olean`) using `AcceptedStrongArchiveCm` + `NarrowIndexedArchivePlanCm`
     (`result (i + 2) f`) + `NarrowFieldPlanWalkCm` + `NarrowGroupedStripIndexedCm`, tracking
     `TreeIO.width (nodes i) ≤ U` AND `2 ≤ f.id ∧ f.id ≤ m + 2` directly!
2. **Typed Decoding of `NarrowPaidGroupCensusCm.Actual` & `NarrowShellWindowQueueCm.lapKind.Exec`**:
   - Proves `decode_actual_requests`: every `out : List Cell` emitted by
     `NarrowOrderedGroupReaderCm.reader rh cg bulk plans` is literally
     `FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw)` for a typed
     `rs : List (Option BandShellRequestsCm.Request)` carrying `r.lower = lo`, `r.upper = hi`,
     `2 ≤ r.archive.field ≤ m + 2`, and rational/algebraic factor bounds!
   - Proves `lapKind_exec_of_shifted_plan` and `sourceWindows_trace_of_shifted_plans`, wiring
     `NarrowOrderedGroupReaderCm.reader` directly into `NarrowShellWindowQueueCm.lapKind.Exec`
     and `NarrowShellWindowQueueCm.Trace`!
3. **2-Slot-Shifted Probe Book `NarrowOddHistoryEvidenceCm.Ready` Constructor**:
   - Constructs `paddedGrpProposal` / `paddedGrpBook`, proves `shiftedBook_eq_padded_encoded`,
     and constructs `NarrowOddHistoryEvidenceCm.Ready (shiftedBook (encoded P (some book))) c`
     for every certificate whose source and bulk archives have `2 ≤ a.field ≤ m + 2`!
4. **Concrete Single-Band Execution & `SingleBandAdaptiveExec` Builder**:
   - Connects `SingleBandPlanSpec` + `singleBandShellReader` + `buildSingleBandProducerExec` +
     `NarrowOddSourceQueueCm.traces` + `buildSingleBandOddCallbackInputs` + `singleBand_exec_and_band`
     directly into `Wave3GConcreteGoldenAdaptiveNarrowCm.SingleBandAdaptiveExec` (feeding
     `Wave3GConcreteGoldenAdaptiveNarrowCm.buildTwoPass_of_adaptiveNarrowRead`)! -/
noncomputable section
namespace Wave3GConcreteGoldenNarrowPlanBridgeCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FairStoppedSuffix FairStoppedSuffix.Reader
open NativeMixedLedger (FieldSlot slotID)
open NativeInitializedField (Proposal)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup (PricedRow)
open BitYSetup.Field (OutcomeR Strong)
open BitYProbeCount (access)
open AcceptedFieldArchiveCm (accepted cells lapFee)
open CompactSourceTemplateCm (Window entry)
open NarrowFieldPacketRequestsCm (Kind)
open NarrowAddressRequestCm (Address address)
open NarrowAddressRunsCm (Group Valid joined)
open NarrowGroupedStripIndexedCm (Shares job reachedRequest node_address)
open NarrowCensusFieldsScreenCm (Field Carrier)
open NarrowUniformPaidScanCm (FieldRoom)
open NarrowOrderedGroupReaderCm (Plan)
open NarrowOrderedPlanInstallCm (raw counters)
open NarrowGroupedStripTranscriptCm (scheduledCap)
open NarrowReadyGroupedPlanCm (span parent)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request)
open PrivateCompletionMaskCm (Certificate)
open ReachedNarrowMultiRuleFramesCm (Multi certificates)
open LaterBandTargetLatchCm (missed)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedRuntimeBandQueueCm (Job)
open NarrowOddHistoryCallbackCm (shiftedBook)
open Wave3GConcreteGoldenOddNarrowReachCm (BandReadOut)
open Wave3GConcreteGoldenOddNarrowLossCm
  (SingleBandPlanSpec singleBandShellReader singleBandShellReader_read_iff
   sourceWindowsReader commitQueue_missed_eq_latch_missed)
open Wave3GConcreteGoldenOddNarrowBandExecCm
  (SingleBandConcreteInput buildSingleBandProducerExec buildSingleBandOddCallbackInputs
   singleBand_exec_and_band)
open Wave3GConcreteGoldenAdaptiveNarrowCm
  (SingleBandAdaptiveExec reader_read_exact_prefix covers_split_drop)
open private add from AcceptedFieldArchiveCm
open private closed finish finish_exec from CompactIndexedArchivePlanCm
open private choose body from NarrowIndexedArchivePlanCm
open private index_map member_address from NarrowGroupedStripIndexedCm
open private stepState from NarrowFieldPacketRequestsCm
open private entry_origin from NarrowOddBulkDictionaryCm
open private sourceLink_fromSlot_none fenceLink_fromSlot_none denseLink_fromSlot_none
  densePort_fenceAt densePort_outputAt queueLink_fromSlot_none_history beforeShift_history_eq
  from Wave3GConcreteGoldenOddNarrowBandExecCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 1. Shifted `i.val + 2` Sized Field Plan & `List Plan` Builder -/

/-- Shifted trial-room limit accounting for canonical slot index `i.val + 2` (`(i.val + 2).size ≤ (m + 3).size`). -/
@[expose] def shiftedLimit (n m B U W : ℕ) : ℕ :=
  200 * (W + (m + 3).size + U + 1) + n + B + (access (n + 3) + 20) + 30

theorem shiftedLimit_rate {X : ℕ → Type} {n m B U W : Cost X} {η : ℝ}
    (degree : Rate 0 n) (count : Rate η m) (coefficient : Rate 0 B)
    (closure : Rate 0 U) (numeric : Rate 0 W) :
    Rate 0 (fun N x => shiftedLimit (n N x) (m N x) (B N x) (U N x) (W N x)) := by
  let c := Rate.c (X := X)
  have indexed := (count.add ((c 3).widen count.sign)).size
  have acc := (Wave3GCompactProbeRate.access_rate (degree.add (c 3))).add (c 20)
  exact (((((c 200).left (((numeric.add indexed).add closure).add (c 1))).add degree).add
    coefficient).add acc).add (c 30)

private theorem width_left_le (t : T) : width t.left ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => change width a ≤ width (.pair a b); rw [TreeIO.pair_width]; omega

private theorem width_right_le (t : T) : width t.right ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => change width b ≤ width (.pair a b); rw [TreeIO.pair_width]; omega

/-- `AcceptedStrongArchiveCm.project_call` augmented with `width t ≤ U` on every projected row node. -/
theorem project_call_sized {N n cap U : ℕ}
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (bound : rows.length ≤ cap)
    (widths : ∀ y ∈ rows, width y ≤ U) :
    ∃ payload, Call AcceptedFieldArchiveCm.code (cells rows)
        (.pair (num (accepted outs).length) payload) (rows.length * lapFee cap + 5) ∧
      RL (fun a t => width t ≤ U ∧ Strong n a t) (accepted outs) payload := by
  induction valid with
  | nil =>
    refine ⟨.nil, Call.body ((Within.arg.no Within.literal).mono (by simp)), rfl⟩
  | @cons x y xs ys related later ih =>
    obtain ⟨payload, rest, data⟩ := ih (by simpa using Nat.le_of_succ_le bound)
      (fun z hz => widths z (List.mem_cons_of_mem _ hz))
    obtain ⟨p, closure, equal, run⟩ := rest
    cases equal
    let ρ := TreeIO.frame AcceptedFieldArchiveCm.code.left (cells (y :: ys)) .nil
    have arg : Within .arg ρ (cells (y :: ys)) 2 := Within.arg
    have tag : Within T.arg.fst.fst.fst ρ y.left 5 := arg.left.left.fst
    have self : Within .self ρ AcceptedFieldArchiveCm.code 2 := Within.self
    have recursed := Within.app self arg.right run
    cases x with
    | failed =>
      have label : y.left = .nil := related.1
      rw [label] at tag
      refine ⟨payload, Call.body ((arg.yes (tag.no recursed)).mono ?_), data⟩
      unfold lapFee; simp only [List.length_cons, Nat.succ_mul]; omega
    | factor d proper =>
      have label : y.left = .tag 2 := related.1
      rw [label] at tag
      refine ⟨payload, Call.body ((arg.yes (tag.yes (tag.right.yes recursed))).mono ?_), data⟩
      unfold lapFee; simp only [List.length_cons, Nat.succ_mul]; omega
    | row a =>
      have label : y.left = .tag 1 := related.1
      rw [label] at tag
      let ctx := TreeIO.frame add (.pair (num (accepted xs).length) payload) ρ
      have old : Within .outer ctx ρ 3 := Within.outer
      have row : Within T.outer.fst.fst.fst.snd.fst ctx y.right.left 8 :=
        old.left.left.left.snd.fst
      have count : Within T.arg.fst ctx (num (accepted xs).length) 3 := Within.arg.left
      have output := (BitYPre.succ_apply count).mk (row.mk Within.arg.right)
      have whole : Within AcceptedFieldArchiveCm.code.left ρ
          (.pair (num (accepted (.row a :: xs)).length) (.pair y.right.left payload)) _ :=
        arg.yes (tag.yes (tag.right.no (Within.app Within.lam recursed output)))
      have hw : width y.right.left ≤ U :=
        (width_left_le y.right).trans ((width_right_le y).trans (widths y List.mem_cons_self))
      refine ⟨.pair y.right.left payload, Call.body (whole.mono ?_), y.right.left, payload, rfl,
        ⟨hw, related.2.1⟩, data⟩
      have aSize : (accepted xs).length ≤ cap :=
        (List.length_filterMap_le _ _).trans (later.length_eq.trans_le (by simpa using Nat.le_of_succ_le bound))
      have wSize := Nat.size_le_size aSize
      unfold lapFee; simp only [List.length_cons, Nat.succ_mul]; omega

/-- Shifted `i + 2` version of `NarrowIndexedArchivePlanCm.selected` retaining `width selectedTree ≤ U`. -/
theorem selected_shifted_sized {N n Q r cap U : ℕ} (i : ℕ) (w : Window) (seed book : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (size : rows.length ≤ cap)
    (widths : ∀ y ∈ rows, width y ≤ U)
    (index : i < (accepted outs).length) :
    ∃ selectedTree, let a := (accepted outs)[i]'index
      let f := CompactSourceArchivePlanCm.field w N n a.Q a.r selectedTree
      let received := if (CompactProbeSlotGuardCm.slot i book).isSome then
        CompactIndexedArchivePlanCm.result (i + 2) f else .pair .nil (.bit false)
      width selectedTree ≤ U ∧
      PricedRow n (access (n + 3) + 20) a selectedTree ∧
      Call NarrowIndexedArchivePlanCm.program
        (CompactIndexedArchivePlanCm.input i w (CompactSourceArchivePlanCm.savedHeader N n Q r seed) book (cells rows))
        received
        (CompactIndexedArchivePlanCm.scanPrice rows.length cap i + 2 * access i + 15 * i.size + 320 +
          CompactSourceTemplateCm.visits f) := by
  obtain ⟨payload, projected, related⟩ := project_call_sized rowMatch size widths
  obtain ⟨selectedTree, lookup, hW, strong⟩ := BitYSetup.nth related i index
  refine ⟨selectedTree, hW, strong.2, ?_⟩
  apply Call.body
  let a := (accepted outs)[i]'index
  let h := CompactSourceArchivePlanCm.savedHeader N n Q r seed
  let f := CompactSourceArchivePlanCm.field w N n a.Q a.r selectedTree
  let env := TreeIO.frame body (CompactIndexedArchivePlanCm.input i w h book (cells rows)) .nil
  have original : Within .arg env (CompactIndexedArchivePlanCm.input i w h book (cells rows)) 2 := Within.arg
  have scanned := projected.run Within.literal original.right.right.right
  let inner := TreeIO.frame choose (.pair (num (accepted outs).length) payload) env
  have saved : Within T.outer.fst inner (CompactIndexedArchivePlanCm.input i w h book (cells rows)) 4 := Within.outer.left
  have rowsArg : Within .arg inner (.pair (num (accepted outs).length) payload) 2 := Within.arg
  have ix := saved.left.left
  have test := BitYPre.lt_apply ix rowsArg.left
  rw [decide_eq_true index] at test
  have picked := Within.app Within.literal (ix.mk rowsArg.right) (lookup .nil)
  have qAt : selectedTree.left = num a.Q := strong.1.1
  have rAt : selectedTree.right.left = num a.r := strong.1.2.1
  have q := picked.fst
  rw [qAt] at q
  have r := picked.snd.fst
  rw [rAt] at r
  let hdr := saved.right.left.right
  have config := saved.left.right.mk (hdr.right.right.left.mk (hdr.right.right.right.left.mk
    (q.mk (r.mk picked.snd.snd.snd.fst))))
  have bookRun := (CompactProbeSlotGuardCm.counted i book).run Within.literal (ix.mk saved.right.right.left)
  have canonical := BitYPre.add_apply ix (Within.literal (y := num 2))
  have completed := finish_exec (i + 2) f (CompactProbeSlotGuardCm.slot i book) inner
  have compiled := Within.app Within.lam scanned
    (test.yes (a := closed) (Within.app Within.lam (canonical.mk (config.mk bookRun)) completed))
  have minimum := min_le_left i.size (accepted outs).length.size
  change Within body env _ (CompactIndexedArchivePlanCm.scanPrice rows.length cap i + 2 * access i +
    15 * i.size + 320 + CompactSourceTemplateCm.visits f)
  have two : (2 : ℕ).size = 2 := by decide
  exact compiled.mono (by unfold CompactIndexedArchivePlanCm.scanPrice; omega)

/-- Shifted `i.val + 2` version of `NarrowFieldPlanWalkCm.allFields` retaining `width (nodes i) ≤ U`. -/
theorem allFields_shifted_sized {N n m Q r cap U : ℕ} (P : FieldSlot m → Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (w : Window) {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (room : (accepted outs).length = m + 1)
    (widths : ∀ y ∈ rows, width y ≤ U)
    (rawArch : s CompactSourcePlanCm.archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (head : s CompactSourcePlanCm.headerPort = tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (live : s CompactSourcePlanCm.bookPort = tape (Wave3GCompactProbeMount.encoded P (some book)))
    (prime : NativeLiteralPrimeTest.test w.prime = true)
    (unit : ∀ a ∈ accepted outs, a.Q.Coprime w.prime) :
    let acc (i : Fin (m + 1)) := (accepted outs)[i.val]'(room.symm ▸ i.isLt)
    let pkt (i : Fin (m + 1)) (node : T) :=
      CompactIndexedArchivePlanCm.packet (i.val + 2)
        (CompactSourceArchivePlanCm.field w N n (acc i).Q (acc i).r node)
    ∃ (nodes : Fin (m + 1) → T) (rs : List NarrowFieldPlanWalkCm.Outcome),
      (∀ i, width (nodes i) ≤ U ∧ PricedRow n (access (n + 3) + 20) (acc i) (nodes i)) ∧
      NarrowFieldPlanWalkCm.ordinals rs = CompactIndexedSourceScanCm.poolOrdinals m ∧
      NarrowFieldPlanWalkCm.stream rs = batch (fun i => pkt i (nodes i)) (List.finRange (m + 1)) ∧
      NarrowFieldPlanWalkCm.block.Exec
        (NarrowFieldPlanWalkCm.start s w (CompactIndexedSourceScanCm.poolOrdinals m))
        (NarrowFieldPlanWalkCm.done s w rs) (NarrowFieldPlanWalkCm.price w rs) := by
  intro acc pkt
  have per (i : Fin (m + 1)) :
      ∃ (node : T) (work : ℕ),
        (width node ≤ U ∧ PricedRow n (access (n + 3) + 20) (acc i) node) ∧
        NarrowFieldPlanWalkCm.plan s w ⟨i.val, tape (pkt i node), true, work⟩ := by
    let encoded := Wave3GCompactProbeMount.encoded P (some book)
    let header := CompactSourceArchivePlanCm.savedHeader N n Q r seed
    have inside : i.val < (accepted outs).length := room.symm ▸ i.isLt
    have fullBook : CompactProbeSlotGuardCm.slot i.val encoded =
        some (BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (book (NarrowFieldPlanWalkCm.fieldSlot i) j))) := by
      rw [← NarrowFieldPlanWalkCm.slot_exact i]
      exact CompactProbeSlotGuardCm.slot_bank
        (fun k => BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (book k j)))
        (NarrowFieldPlanWalkCm.fieldSlot i)
    obtain ⟨node, hW, priced, projected⟩ := selected_shifted_sized (Q := Q) (r := r)
      i.val w seed encoded rowsMatch size widths inside
    let f := CompactSourceArchivePlanCm.field w N n (acc i).Q (acc i).r node
    have allow : CompactSourceTemplateCm.allowed f := ⟨prime, unit _ (List.getElem_mem inside)⟩
    change Call NarrowIndexedArchivePlanCm.program
      (CompactIndexedArchivePlanCm.input i.val w header encoded (cells rows))
      (if (CompactProbeSlotGuardCm.slot i.val encoded).isSome then CompactIndexedArchivePlanCm.result (i.val + 2) f
        else .pair .nil (.bit false)) _ at projected
    rw [fullBook, Option.isSome_some, ite_eq_left rfl, CompactIndexedArchivePlanCm.result, ite_eq_left allow] at projected
    exact ⟨node, _, ⟨hW, priced⟩, NarrowIndexedSourcePlanCm.valid_archive s i.val w header encoded
      (rows.map fun y => T.pair y .nil) rawArch head live (TreeIO.one projected)⟩
  let node i := (per i).choose
  let item (i : Fin (m + 1)) : NarrowFieldPlanWalkCm.Outcome :=
    ⟨i.val, tape (pkt i (node i)), true, (per i).choose_spec.choose⟩
  let rs := (List.finRange (m + 1)).map item
  have plans (x : NarrowFieldPlanWalkCm.Outcome) (mem : x ∈ rs) : NarrowFieldPlanWalkCm.plan s w x := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact (per i).choose_spec.choose_spec.2
  have order : NarrowFieldPlanWalkCm.ordinals rs = CompactIndexedSourceScanCm.poolOrdinals m := by
    simp only [NarrowFieldPlanWalkCm.ordinals, rs, List.map_map]
    change (List.finRange (m + 1)).map Fin.val = List.range (m + 1)
    exact BitXCode.finRange_values (m + 1)
  have out : NarrowFieldPlanWalkCm.stream rs = batch (fun i => pkt i (node i)) (List.finRange (m + 1)) := by
    simp only [NarrowFieldPlanWalkCm.stream, rs, List.flatMap_map, item, NarrowFieldPlanWalkCm.frame,
      ite_true, Packing.segment, batch]
  have ran := NarrowFieldPlanWalkCm.reached s w rs plans
  rw [order] at ran
  exact ⟨node, rs, fun i => (per i).choose_spec.choose_spec.1, order, out, ran⟩

/-- Corrected `i.val + 2` replacement for `NarrowReadyGroupedPlanCm.packets_ready`, producing
verified `Trial.Ok`, `FieldRoom`, and exact field-ID bounds `2 ≤ f.id ∧ f.id ≤ m + 2` matching
`NarrowOddHistoryCallbackCm.shiftedBook` and `base_oleans/NarrowIndexedArchivePlanCm.olean`! -/
theorem packets_ready_shifted {N M n m Q r cap count : ℕ} [NeZero N] (P : FieldSlot m → Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (w : Window) (kind : Kind) (B U W : ℕ) (rawGroups : List (List (Outcome N (Accepted n))))
    (draws : ∀ os ∈ rawGroups, NarrowGroupedStripRawArchiveCm.RawGroup N M n count os)
    {rows : List T} (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) rawGroups.flatten.reverse rows)
    (size : rows.length ≤ cap) (room : (accepted rawGroups.flatten.reverse).length = m + 1)
    (widths : ∀ row ∈ rows, width row ≤ U)
    (numeric : ∀ a ∈ accepted rawGroups.flatten.reverse,
      w.width + N.size + n.size + a.Q.size + a.r.size ≤ W)
    (stockBase : w.base ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (stockCut : w.upper ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (rawArch : s CompactSourcePlanCm.archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (head : s CompactSourcePlanCm.headerPort = tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (live : s CompactSourcePlanCm.bookPort = tape (Wave3GCompactProbeMount.encoded P (some book)))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (prime : NativeLiteralPrimeTest.test w.prime = true)
    (unit : ∀ a ∈ accepted rawGroups.flatten.reverse, a.Q.Coprime w.prime)
    (fits : ∀ a ∈ accepted rawGroups.flatten.reverse, ∀ i, (a.field i).natAbs.size ≤ B) :
    ∃ (rs : List NarrowFieldPlanWalkCm.Outcome) (js : List NarrowFieldPacketRequestsCm.Job) (gs : List (Group N)),
      NarrowFieldPlanWalkCm.block.Exec (NarrowFieldPlanWalkCm.start s w (CompactIndexedSourceScanCm.poolOrdinals m))
        (NarrowFieldPlanWalkCm.done s w rs) (NarrowFieldPlanWalkCm.price w rs) ∧
      NarrowFieldPlanWalkCm.stream rs = NarrowFieldPacketRequestsCm.input js ∧
      NarrowFieldPacketRequestsCm.requests kind js = batch NarrowGroupFramesCm.template (joined gs) ∧
      Valid none gs ∧ (∀ g ∈ gs, ∀ j ∈ g.jobs, Shares kind g.head j) ∧
      gs.length ≤ rawGroups.length ∧ (joined gs).length ≤ rawGroups.length * count ∧
      ∀ g ∈ gs,
        (g.head.request.s.V = span w kind ∧ g.head.request.s.q = parent w kind ∧
          g.head.request.params.y = w.rational) ∧
        (∃ field ctx, g.head.ctx = .pair (num field) ctx ∧
          Trial.Ok entry (.pair (num field) ctx) g.head.request (shiftedLimit n m B U W)) ∧
        ∃ fs : List (Field entry g.head.request),
          fs.map Field.template = g.raw ∧
          (∀ f ∈ fs, FieldRoom (shiftedLimit n m B U W) f) ∧
          (∀ f ∈ fs, 2 ≤ f.id ∧ f.id ≤ m + 2 ∧
            f.request.params.y = w.rational ∧ f.request.params.Y = w.upper ∧
            f.request.s.M = w.height ∧ f.request.s.q = parent w kind ∧ f.request.s.V = span w kind ∧
            0 < f.request.s.q ∧ f.request.s.slope < f.request.s.q ∧
            ∃ (hIdx : f.id - 2 < (accepted rawGroups.flatten.reverse).length),
              f.request.s.Q = ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).Q ∧
              f.request.s.r = ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).r ∧
              ∀ v, FieldIncidences.norm f.request.F v =
                FieldIncidences.norm ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).field v) := by
  obtain ⟨nodes, rs, costed, _, stream, ran⟩ :=
    allFields_shifted_sized P s seed book w rowsMatch size room widths rawArch head live prime unit
  let a (i : Fin (m + 1)) := (accepted rawGroups.flatten.reverse)[i.val]'(room.symm ▸ i.isLt)
  let jobAt (i : Fin (m + 1)) :=
    job N n w (a i) (nodes i) B (i.val + 2) (costed i).2 (fits (a i) (List.getElem_mem _))
  let requestAt (i : Fin (m + 1)) :=
    reachedRequest N n w (a i) (nodes i) B (i.val + 2) (costed i).2 (fits (a i) (List.getElem_mem _)) kind
  let js := (List.finRange (m + 1)).map jobAt
  let qs := (List.finRange (m + 1)).map requestAt
  obtain ⟨gs, joinedEq, valid⟩ := NarrowAddressRunsCm.exists_valid qs
  have actual : qs.map (fun j => address j.request) =
      NarrowGroupedStripRawArchiveCm.addresses rawGroups.flatten.reverse := by
    unfold qs
    rw [List.map_map]
    change (List.finRange (m + 1)).map (fun i => address (requestAt i).request) = _
    simp only [requestAt, node_address]
    exact index_map (accepted rawGroups.flatten.reverse) (m + 1) room (fun a => (a.Q, a.r))
  have subseq : ((joined gs).map (fun j => address j.request)).Sublist
      (NarrowGroupedStripRawArchiveCm.addresses rawGroups.flatten.reverse) := by
    rw [joinedEq, actual]
  obtain ⟨groupCount, fieldCount⟩ := NarrowGroupedStripRawArchiveCm.kept_reverse valid rawGroups draws subseq
  have shared : ∀ g ∈ gs, ∀ j ∈ g.jobs, Shares kind g.head j := by
    intro g hg j hj
    have first : g.head ∈ joined gs := List.mem_flatMap.mpr ⟨g, hg, List.mem_cons_self⟩
    have other : j ∈ joined gs := List.mem_flatMap.mpr ⟨g, hg, hj⟩
    have equal : address g.head.request = address j.request := (member_address valid hg hj).symm
    rw [joinedEq] at first other
    obtain ⟨i, _, hi⟩ := List.mem_map.mp first
    obtain ⟨k, _, hk⟩ := List.mem_map.mp other
    rw [← hi, ← hk] at equal ⊢
    change address (NarrowGroupedStripCm.request (jobAt i) kind) =
      address (NarrowGroupedStripCm.request (jobAt k) kind) at equal
    have win : (jobAt i).field.window = (jobAt k).field.window := rfl
    have strip := NarrowGroupedStripCm.strip (jobAt i) (jobAt k) kind win equal
    exact ⟨strip, fun p => ⟨(NarrowGroupedStripCm.point strip p).2,
      NarrowGroupedStripCm.rational_request (jobAt i) (jobAt k) kind rfl win equal p⟩⟩
  refine ⟨rs, js, gs, ran, ?_, ?_, valid, shared, groupCount, fieldCount, ?_⟩
  · rw [stream]
    simp only [js, jobAt, job, NarrowFieldPacketRequestsCm.input, batch, List.flatMap_map, a,
      NarrowFieldPacketRequestsCm.Job.packet]
  · rw [joinedEq]
    simp only [NarrowFieldPacketRequestsCm.requests, js, qs, batch, List.flatMap_map]
    congr 1
    funext i
    exact congrArg segment (NarrowGroupedStripCm.encoded (jobAt i) kind).symm
  · intro g hg
    have positive : 0 < w.prime := ((NativeLiteralPrimeTest.correct rh grh w.prime).mp prime).pos
    have fit (i : Fin (m + 1)) : NarrowGroupedTrialRoomCm.limit (jobAt i) ≤ shiftedLimit n m B U W := by
      have iw : (i.val + 2).size ≤ (m + 3).size := Nat.size_le_size (by omega)
      have nw : CompactSourceTemplateCm.room (jobAt i).field ≤ W := numeric (a i) (List.getElem_mem _)
      have cw : width (jobAt i).field.code ≤ U :=
        (width_left_le (nodes i).right.right.right).trans
          ((width_right_le (nodes i).right.right).trans
            ((width_right_le (nodes i).right).trans
              ((width_right_le (nodes i)).trans (costed i).1)))
      change NarrowFieldPacketWidthCm.packetRoom (i.val + 2) (jobAt i).field + n + B +
        (access (n + 3) + 20) + 30 ≤ _
      unfold NarrowFieldPacketWidthCm.packetRoom shiftedLimit
      omega
    have occurrence (j : NarrowGroupFramesCm.Job N) (inside : j ∈ g.jobs) :
        ∃ i : Fin (m + 1), requestAt i = j := by
      have there : j ∈ joined gs := List.mem_flatMap.mpr ⟨g, hg, inside⟩
      rw [joinedEq] at there
      obtain ⟨i, _, eq⟩ := List.mem_map.mp there
      exact ⟨i, eq⟩
    have geometry : g.head.request.s.V = span w kind ∧ g.head.request.s.q = parent w kind ∧
        g.head.request.params.y = w.rational := by
      obtain ⟨i, eq⟩ := occurrence g.head List.mem_cons_self
      rw [← eq]
      cases kind <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨geometry, ?_, ?_⟩
    · obtain ⟨i, eq⟩ := occurrence g.head List.mem_cons_self
      refine ⟨i.val + 2, (jobAt i).field.code, ?_, ?_⟩
      · exact congrArg NarrowGroupFramesCm.Job.ctx eq.symm
      · rw [← eq]
        have ready := NarrowGroupedTrialRoomCm.ready (jobAt i) kind positive
        exact ⟨ready.1.mono (fit i), ready.2.1.trans (fit i),
          ⟨ready.2.2.1.1.trans (fit i), ready.2.2.1.2.1.trans (fit i),
            ready.2.2.1.2.2.1.trans (fit i), ready.2.2.1.2.2.2.trans (fit i)⟩, ready.2.2.2⟩
    · have each (j : NarrowGroupFramesCm.Job N) (inside : j ∈ g.jobs) :
          ∃ f : Field entry g.head.request,
            f.template = NarrowGroupFramesCm.template j ∧
            FieldRoom (shiftedLimit n m B U W) f ∧
            2 ≤ f.id ∧ f.id ≤ m + 2 ∧
            f.request.params.y = w.rational ∧ f.request.params.Y = w.upper ∧
            f.request.s.M = w.height ∧ f.request.s.q = parent w kind ∧ f.request.s.V = span w kind ∧
            0 < f.request.s.q ∧ f.request.s.slope < f.request.s.q ∧
            ∃ (hIdx : f.id - 2 < (accepted rawGroups.flatten.reverse).length),
              f.request.s.Q = ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).Q ∧
              f.request.s.r = ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).r ∧
              ∀ v, FieldIncidences.norm f.request.F v =
                FieldIncidences.norm ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).field v := by
        obtain ⟨i, eq⟩ := occurrence j inside
        have sharedAt : Shares kind g.head (requestAt i) := eq ▸ shared g hg j inside
        have same : Shares kind g.head (NarrowGroupedTrialRoomCm.groupJob (jobAt i) kind) := sharedAt
        let f := NarrowGroupedTrialRoomCm.member (jobAt i) kind g positive same
        have stored : f.template = NarrowGroupFramesCm.template j := by
          rw [← eq]
          exact (NarrowGroupedTrialRoomCm.member_template (jobAt i) kind g positive same).trans
            (NarrowGroupedTrialRoomCm.emitted (jobAt i) kind).symm
        have hIdx : f.id - 2 < (accepted rawGroups.flatten.reverse).length := by
          change (i.val + 2) - 2 < _; rw [Nat.add_sub_cancel]; exact room.symm ▸ i.isLt
        have hSub : (i.val + 2) - 2 = i.val := Nat.add_sub_cancel i.val 2
        have hResLt : ∀ (p : ℕ) (hp : 0 < p) (x : ZMod p), RetainedColumnCodes.residue p x < p := by
          intro p hp x
          cases p with
          | zero => cases hp
          | succ k => exact ZMod.val_lt x
        have hQPos : 0 < f.request.s.q := by
          cases kind with
          | source => exact positive
          | evenBulk => exact Nat.zero_lt_two
          | oddBulk => exact Nat.zero_lt_two
        have hSlLt : f.request.s.slope < f.request.s.q := by
          cases kind with
          | source => exact hResLt w.prime positive _
          | evenBulk => change 0 < 2; decide
          | oddBulk => change 1 < 2; decide
        refine ⟨f, stored, ⟨fit i, by cases kind <;> exact stockBase, by cases kind <;> exact stockCut⟩,
          by change 2 ≤ i.val + 2; omega, by change i.val + 2 ≤ m + 2; omega,
          by cases kind <;> rfl, by cases kind <;> rfl, by cases kind <;> rfl,
          by cases kind <;> rfl, by cases kind <;> rfl, hQPos, hSlLt,
          hIdx, ?_, ?_, ?_⟩
        · change f.request.s.Q = ((accepted rawGroups.flatten.reverse)[(i.val + 2) - 2]'_).Q
          simp only [hSub]; cases kind <;> rfl
        · change f.request.s.r = ((accepted rawGroups.flatten.reverse)[(i.val + 2) - 2]'_).r
          simp only [hSub]; cases kind <;> rfl
        · intro v
          change FieldIncidences.norm f.request.F v =
            FieldIncidences.norm ((accepted rawGroups.flatten.reverse)[(i.val + 2) - 2]'_).field v
          simp only [hSub]; cases kind <;> rfl
      let fs := g.jobs.attach.map fun j => (each j.val j.property).choose
      refine ⟨fs, ?_, ?_, ?_⟩
      · calc
          fs.map Field.template = g.jobs.attach.map (fun j => NarrowGroupFramesCm.template j.val) := by
            unfold fs; rw [List.map_map]
            exact List.map_congr_left fun j _ => (each j.val j.property).choose_spec.1
          _ = g.raw := List.attach_map_val (f := NarrowGroupFramesCm.template) (l := g.jobs)
      · intro f hf
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
        exact (each j.val j.property).choose_spec.2.1
      · intro f hf
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
        exact (each j.val j.property).choose_spec.2.2

/-- Widen a `NarrowOrderedGroupReaderCm.Plan`'s counter and raw-budget upper bounds `(C₁, raw₁)`
to common bounds `(C₂, raw₂)` (preserving `group`, `ready.fields`, and all field invariants). -/
@[expose] def widenPlan {N cap L C₁ C₂ raw₁ raw₂ : ℕ} (hC : C₁ ≤ C₂) (hR : raw₁ ≤ raw₂)
    (p : @Plan N entry cap L C₁ raw₁) : @Plan N entry cap L C₂ raw₂ :=
  ⟨p.group, ⟨p.ready.context, p.ready.field, p.ready.same, p.ready.ready, p.ready.stock,
    p.ready.counts.trans hC, p.ready.slots.trans hC, p.ready.fields, p.ready.templates,
    p.ready.widths⟩, p.raw.trans hR⟩

/-- Common prime-independent raw budget for `.source` windows on `band`. -/
@[expose] def commonSourceRaw (band : Window) : ℕ :=
  NarrowCarrierRankWalkCm.rawBudget band.sourceSpan 1

/-- Common prime-independent counter width for `.source` windows on `band`. -/
@[expose] def commonSourceCounters (N : ℕ) (band : Window) : ℕ :=
  (scheduledCap N .source).size + (commonSourceRaw band).size

theorem raw_atKey_source_le (band : Window) (p : ℕ) (hp : 1 ≤ p) :
    raw (BandTargetWindowFramesCm.atKey band p) .source ≤ commonSourceRaw band := by
  change 4 * (band.sourceSpan ^ 2 / p) + 2 ≤ 4 * (band.sourceSpan ^ 2 / 1) + 2
  have hDiv : band.sourceSpan ^ 2 / p ≤ band.sourceSpan ^ 2 / 1 := Nat.div_le_div_left hp (by decide)
  omega

theorem counters_atKey_source_le (N : ℕ) (band : Window) (p : ℕ) (hp : 1 ≤ p) :
    counters N (BandTargetWindowFramesCm.atKey band p) .source ≤ commonSourceCounters N band := by
  unfold counters commonSourceCounters
  have h1 : (raw (BandTargetWindowFramesCm.atKey band p) .source).size ≤ (commonSourceRaw band).size :=
    Nat.size_le_size (raw_atKey_source_le band p hp)
  omega

/-- Bundled shifted plan data for one `(w, kind)` pass parameterized by common bounds `(Cbound, rawBound)`,
holding `List (@Plan N entry (scheduledCap N kind) L Cbound rawBound)` plus field-ID, cutoff,
and `Accepted n` origin invariants. -/
structure ShiftedWindowPlan {n : ℕ} (N m : ℕ) (acc : List (Accepted n))
    (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (kind : Kind)
    (L Cbound rawBound : ℕ) where
  rs : List NarrowFieldPlanWalkCm.Outcome
  js : List NarrowFieldPacketRequestsCm.Job
  ps : List (@Plan N entry (scheduledCap N kind) L Cbound rawBound)
  hSlots : (scheduledCap N kind).size ≤ Cbound
  walkExec : NarrowFieldPlanWalkCm.block.Exec
    (NarrowFieldPlanWalkCm.start s w (CompactIndexedSourceScanCm.poolOrdinals m))
    (NarrowFieldPlanWalkCm.done s w rs) (NarrowFieldPlanWalkCm.price w rs)
  streamEq : NarrowFieldPlanWalkCm.stream rs = NarrowFieldPacketRequestsCm.input js
  requestsEq : NarrowFieldPacketRequestsCm.requests kind js =
    batch NarrowGroupFramesCm.template (joined (ps.map Plan.group))
  validGroups : Valid none (ps.map Plan.group)
  fieldProps : ∀ p ∈ ps, ∀ f ∈ p.ready.fields,
    2 ≤ f.id ∧ f.id ≤ m + 2 ∧ f.request.params.y = w.rational ∧ f.request.params.Y = w.upper ∧
    f.request.s.M = w.height ∧ f.request.s.q = parent w kind ∧ f.request.s.V = span w kind ∧
    0 < f.request.s.q ∧ f.request.s.slope < f.request.s.q ∧
    ∃ (hIdx : f.id - 2 < acc.length),
      f.request.s.Q = (acc[f.id - 2]'hIdx).Q ∧
      f.request.s.r = (acc[f.id - 2]'hIdx).r ∧
      ∀ v, FieldIncidences.norm f.request.F v = FieldIncidences.norm (acc[f.id - 2]'hIdx).field v
  headRatEq : ∀ p ∈ ps, p.group.head.request.params.y = w.rational
  wPrime : w.prime.Prime

/-- Widen a `ShiftedWindowPlan`'s `(Cbound, rawBound)` to any larger `(C₂, raw₂)`! -/
@[expose] def ShiftedWindowPlan.widen {n N m L C₁ C₂ raw₁ raw₂ : ℕ} {acc : List (Accepted n)}
    {s : Store FreshSetupEntryCm.Tape Cell} {w : Window} {kind : Kind}
    (pl : ShiftedWindowPlan N m acc s w kind L C₁ raw₁) (hC : C₁ ≤ C₂) (hR : raw₁ ≤ raw₂) :
    ShiftedWindowPlan N m acc s w kind L C₂ raw₂ where
  rs := pl.rs
  js := pl.js
  ps := pl.ps.map (widenPlan hC hR)
  hSlots := pl.hSlots.trans hC
  walkExec := pl.walkExec
  streamEq := pl.streamEq
  requestsEq := by simpa only [List.map_map, Function.comp_def, widenPlan] using pl.requestsEq
  validGroups := by simpa only [List.map_map, Function.comp_def, widenPlan] using pl.validGroups
  fieldProps := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact pl.fieldProps q hq
  headRatEq := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact pl.headRatEq q hq
  wPrime := pl.wPrime

/-- Construct a complete `ShiftedWindowPlan` at `(counters N w kind, raw w kind)` from `packets_ready_shifted`. -/
theorem install_shifted_plans {N M n m Q r cap count : ℕ} [NeZero N] (P : FieldSlot m → Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (w : Window) (kind : Kind) (B U W : ℕ) (rawGroups : List (List (Outcome N (Accepted n))))
    (draws : ∀ os ∈ rawGroups, NarrowGroupedStripRawArchiveCm.RawGroup N M n count os)
    {rows : List T} (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) rawGroups.flatten.reverse rows)
    (size : rows.length ≤ cap) (room : (accepted rawGroups.flatten.reverse).length = m + 1)
    (widths : ∀ row ∈ rows, width row ≤ U)
    (numeric : ∀ a ∈ accepted rawGroups.flatten.reverse,
      w.width + N.size + n.size + a.Q.size + a.r.size ≤ W)
    (stockRat : w.rational ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (stockBase : w.base ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (stockCut : w.upper ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (rawArch : s CompactSourcePlanCm.archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (head : s CompactSourcePlanCm.headerPort = tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (live : s CompactSourcePlanCm.bookPort = tape (Wave3GCompactProbeMount.encoded P (some book)))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (prime : NativeLiteralPrimeTest.test w.prime = true)
    (unit : ∀ a ∈ accepted rawGroups.flatten.reverse, a.Q.Coprime w.prime)
    (fits : ∀ a ∈ accepted rawGroups.flatten.reverse, ∀ i, (a.field i).natAbs.size ≤ B) :
    ∃ pl : ShiftedWindowPlan N m (accepted rawGroups.flatten.reverse) s w kind
        (shiftedLimit n m B U W) (counters N w kind) (raw w kind),
      pl.ps.length ≤ rawGroups.length ∧
      (joined (pl.ps.map Plan.group)).length ≤ rawGroups.length * count := by
  obtain ⟨rs, js, gs, walkExec, streamEq, requestsEq, valid, _, gLen, fLen, rooms⟩ :=
    packets_ready_shifted P s seed book w kind B U W rawGroups draws rowsMatch size room widths
      numeric stockBase stockCut rawArch head live rh grh prime unit fits
  have each (g : Group N) (hg : g ∈ gs) :
      ∃ p : @Plan N entry (scheduledCap N kind) (shiftedLimit n m B U W) (counters N w kind) (raw w kind),
        p.group = g ∧
        (∀ f ∈ p.ready.fields, 2 ≤ f.id ∧ f.id ≤ m + 2 ∧
          f.request.params.y = w.rational ∧ f.request.params.Y = w.upper ∧
          f.request.s.M = w.height ∧ f.request.s.q = parent w kind ∧ f.request.s.V = span w kind ∧
          0 < f.request.s.q ∧ f.request.s.slope < f.request.s.q ∧
          ∃ (hIdx : f.id - 2 < (accepted rawGroups.flatten.reverse).length),
            f.request.s.Q = ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).Q ∧
            f.request.s.r = ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).r ∧
            ∀ v, FieldIncidences.norm f.request.F v =
              FieldIncidences.norm ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).field v) ∧
        p.group.head.request.params.y = w.rational := by
    obtain ⟨⟨v, q, y⟩, ⟨field, ctx, tag, ready⟩, fs, templates, fRooms, fProps⟩ := rooms g hg
    have rawEq : NarrowCarrierRankWalkCm.rawBudget g.head.request.s.V g.head.request.s.q = raw w kind := by
      rw [v, q, raw]
    have fuelFit : NarrowCarrierRankWalkCm.fuel g.head.request.s ≤ raw w kind :=
      (min_le_right _ _).trans rawEq.le
    have countSz : (NarrowCarrierRankWalkCm.fuel g.head.request.s).size ≤ counters N w kind :=
      (Nat.size_le_size fuelFit).trans (Nat.le_add_right _ _)
    have slotsSz : (scheduledCap N kind).size ≤ counters N w kind := Nat.le_add_left _ _
    have cut := y.trans_le stockRat
    exact ⟨⟨g, ⟨ctx, field, tag, ready, cut, countSz, slotsSz, fs, templates, fRooms⟩, rawEq.le⟩,
      rfl, fProps, y⟩
  let ps := gs.attach.map fun g => (each g.val g.property).choose
  have hMap : ps.map Plan.group = gs := by
    calc ps.map Plan.group = gs.attach.map Subtype.val := by
          unfold ps; rw [List.map_map]
          exact List.map_congr_left fun g _ => (each g.val g.property).choose_spec.1
      _ = gs := by simpa only [id_eq, List.map_id] using List.attach_map_val (f := id) (l := gs)
  have hFProps : ∀ p ∈ ps, ∀ f ∈ p.ready.fields,
      2 ≤ f.id ∧ f.id ≤ m + 2 ∧ f.request.params.y = w.rational ∧ f.request.params.Y = w.upper ∧
      f.request.s.M = w.height ∧ f.request.s.q = parent w kind ∧ f.request.s.V = span w kind ∧
      0 < f.request.s.q ∧ f.request.s.slope < f.request.s.q ∧
      ∃ (hIdx : f.id - 2 < (accepted rawGroups.flatten.reverse).length),
        f.request.s.Q = ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).Q ∧
        f.request.s.r = ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).r ∧
        ∀ v, FieldIncidences.norm f.request.F v =
          FieldIncidences.norm ((accepted rawGroups.flatten.reverse)[f.id - 2]'hIdx).field v := by
    intro p hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
    exact (each g.val g.property).choose_spec.2.1
  have hHeadY : ∀ p ∈ ps, p.group.head.request.params.y = w.rational := by
    intro p hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
    exact (each g.val g.property).choose_spec.2.2
  refine ⟨⟨rs, js, ps, Nat.le_add_left _ _, walkExec, streamEq, hMap.symm ▸ requestsEq, hMap.symm ▸ valid,
    hFProps, hHeadY, (NativeLiteralPrimeTest.correct rh grh w.prime).mp prime⟩, ?_, ?_⟩
  · simpa only [ps, List.length_map, List.length_attach] using gLen
  · simpa only [hMap] using fLen

/-- Construct a `ShiftedWindowPlan` widened to any common `(Cbound, rawBound)` (`counters ≤ Cbound`, `raw ≤ rawBound`). -/
theorem install_shifted_plans_at {N M n m Q r cap count : ℕ} [NeZero N] (P : FieldSlot m → Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (w : Window) (kind : Kind) (B U W Cbound rawBound : ℕ)
    (hC : counters N w kind ≤ Cbound) (hR : raw w kind ≤ rawBound)
    (rawGroups : List (List (Outcome N (Accepted n))))
    (draws : ∀ os ∈ rawGroups, NarrowGroupedStripRawArchiveCm.RawGroup N M n count os)
    {rows : List T} (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) rawGroups.flatten.reverse rows)
    (size : rows.length ≤ cap) (room : (accepted rawGroups.flatten.reverse).length = m + 1)
    (widths : ∀ row ∈ rows, width row ≤ U)
    (numeric : ∀ a ∈ accepted rawGroups.flatten.reverse,
      w.width + N.size + n.size + a.Q.size + a.r.size ≤ W)
    (stockRat : w.rational ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (stockBase : w.base ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (stockCut : w.upper ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (rawArch : s CompactSourcePlanCm.archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (head : s CompactSourcePlanCm.headerPort = tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (live : s CompactSourcePlanCm.bookPort = tape (Wave3GCompactProbeMount.encoded P (some book)))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (prime : NativeLiteralPrimeTest.test w.prime = true)
    (unit : ∀ a ∈ accepted rawGroups.flatten.reverse, a.Q.Coprime w.prime)
    (fits : ∀ a ∈ accepted rawGroups.flatten.reverse, ∀ i, (a.field i).natAbs.size ≤ B) :
    ∃ pl : ShiftedWindowPlan N m (accepted rawGroups.flatten.reverse) s w kind
        (shiftedLimit n m B U W) Cbound rawBound,
      pl.ps.length ≤ rawGroups.length ∧
      (joined (pl.ps.map Plan.group)).length ≤ rawGroups.length * count := by
  obtain ⟨pl, hLen, hJoin⟩ := install_shifted_plans P s seed book w kind B U W rawGroups draws rowsMatch
    size room widths numeric stockRat stockBase stockCut rawArch head live rh grh prime unit fits
  exact ⟨pl.widen hC hR, by simpa only [ShiftedWindowPlan.widen, List.length_map] using hLen,
    by simpa only [ShiftedWindowPlan.widen, List.map_map, Function.comp_def, widenPlan] using hJoin⟩

/-! ### Section 2. Typed Decoding of `NarrowOrderedGroupReaderCm.reader` & `NarrowShellWindowQueueCm` -/

private theorem factorsTree_inj : Function.Injective BitYPrivate.factorsTree := by
  intro a
  induction a with
  | nil => intro b h; cases b with | nil => rfl | cons _ _ => cases h
  | cons e a ih =>
    intro b h
    cases b with
    | nil => cases h
    | cons f b =>
      change T.pair (.pair (num e.1) (num e.2)) (BitYPrivate.factorsTree a) =
        T.pair (.pair (num f.1) (num f.2)) (BitYPrivate.factorsTree b) at h
      obtain ⟨hd, tl⟩ := T.pair.inj h
      obtain ⟨p, n⟩ := T.pair.inj hd
      exact congrArg₂ List.cons (Prod.ext (BitYLocal.num_inj p) (BitYLocal.num_inj n)) (ih tl)

private theorem mem_entries_of_clip :
    ∀ (k cap : ℕ) (answers : List (Option (T × T))) (x : T),
      x ∈ NarrowCensusFieldMountCm.entries k (NarrowGroupedStripClipCm.clip cap answers) →
      x ∈ NarrowCensusFieldMountCm.entries k answers
  | _, _, [], _, hx => hx
  | k, cap, a :: rest, x, hx => by
    simp only [NarrowGroupedStripClipCm.clip, NarrowCensusFieldMountCm.entries,
      List.mem_append] at hx ⊢
    rcases hx with hRest | hHead
    · exact Or.inl (mem_entries_of_clip (k + 1) _ rest x hRest)
    · right
      cases cap with
      | zero => simp [NarrowGroupedStripClipCm.reply] at hHead
      | succ cap => simpa [NarrowGroupedStripClipCm.reply] using hHead

/-- Extract rational report, `Trial.got = true`, `valid = true`, and `BandScreenCm.result` from `CertifiedPaid`. -/
private theorem carrier_got {N : ℕ} {R : BitYSource.Rank.Request N} {bulk : Bool} {field i : ℕ}
    {answers : List (Option (T × T))}
    (checked : NarrowGroupedStripRationalSoundCm.CertifiedPaid R bulk field i answers)
    (c : Carrier R) (found : c.tree ∈ NarrowCensusFieldMountCm.entries i answers) :
    ∃ r : FifthPrintedGateWiring.Report,
      ScreenReport.output c.rational = ScreenReport.output r ∧
      Trial.got R c.ordinal = true ∧
      (NarrowGroupedStripRationalSoundCm.job R bulk c.ordinal).valid = true ∧
      BandScreenCm.result (NarrowGroupedStripRationalSoundCm.job R bulk c.ordinal).quotient r =
        BandCandidateArchiveCm.reply true r := by
  induction checked with
  | done => cases found
  | miss _ ih => exact ih (by simpa [NarrowCensusFieldMountCm.entries] using found)
  | @hit i rest rat _ got valid report _ ih =>
    have seen : c.tree ∈ NarrowCensusFieldMountCm.entries (i + 1) rest ∨ c.tree =
        .pair (num i) (.pair (BandCandidateCm.metadata bulk field R i) (ScreenReport.output rat)) := by
      simpa [NarrowCensusFieldMountCm.entries] using found
    rcases seen with older | same
    · exact ih older
    · have ix : c.ordinal = i := BitYLocal.num_inj (congrArg T.left same)
      have rational : ScreenReport.output c.rational = ScreenReport.output rat :=
        congrArg (fun t => t.right.right) same
      exact ⟨rat, rational, ix.symm ▸ got, ix.symm ▸ valid, ix.symm ▸ report⟩

/-- Rich invariants satisfied by every non-`none` shell request decoded from a shifted window pass:
carries bounds, field-ID (`2 ≤ field ≤ m + 2`), `rawChecks`, `PhysicalStripRank.decode`,
`ReachedNarrowCRTGroupedReportsCm.ReportAt`, `Accepted` `(Q, r, field)` origin, and algebraic norm acceptance! -/
structure ValidShellReq {N nGrp : ℕ} (acc : List (Accepted nGrp)) (m lo hi yCut YCut par vSpan : ℕ)
    (bulk : Bool) (r : Request) : Prop where
  loEq : r.lower = lo
  hiEq : r.upper = hi
  fieldLo : 2 ≤ r.archive.field
  fieldHi : r.archive.field ≤ m + 2
  parentEq : r.archive.parent = par
  ratSmooth : ∀ pe ∈ r.archive.rational.factors, pe.1 ≤ yCut
  algVer : SmallPart.verified YCut r.archive.algebraic.factors
  rawChk : FifthPrintedGateWiring.rawChecks r.archive.point
  origin : ∃ (R fReq : BitYSource.Rank.Request N) (ord : ℕ),
    R.s = fReq.s ∧
    R.s.V = vSpan ∧ R.s.q = par ∧ R.params.y = yCut ∧ fReq.params.Y = YCut ∧
    (∃ (hIdx : r.archive.field - 2 < acc.length),
      R.s.Q = (acc[r.archive.field - 2]'hIdx).Q ∧
      R.s.r = (acc[r.archive.field - 2]'hIdx).r ∧
      ∀ v, FieldIncidences.norm fReq.F v = FieldIncidences.norm (acc[r.archive.field - 2]'hIdx).field v) ∧
    Trial.got R ord = true ∧
    (R.job ord).v = r.archive.point ∧
    PhysicalStripRank.decode R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope ord = some r.archive.point ∧
    ReachedNarrowCRTGroupedReportsCm.ReportAt R bulk r.archive ∧
    FifthPrintedGateWiring.accepts YCut (FieldIncidences.norm fReq.F r.archive.point)
      r.archive.algebraic.factors

/-- Recover `NativeReturnedBox.Box vSpan r.archive.point` from `ValidShellReq.origin` under standard strip hypotheses. -/
theorem box_of_validShellReq {N nGrp m lo hi yCut YCut par vSpan : ℕ} {acc : List (Accepted nGrp)}
    {bulk : Bool} {r : Request}
    (hv : ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan bulk r)
    (hStrip : ∀ R : BitYSource.Rank.Request N, R.s.q = par → R.s.V = vSpan →
      (∃ hIdx : r.archive.field - 2 < acc.length,
        R.s.Q = (acc[r.archive.field - 2]'hIdx).Q ∧ R.s.r = (acc[r.archive.field - 2]'hIdx).r) →
      0 < R.s.q ∧ R.s.Q ∈ FifthIncoming.fieldPrimes R.s.M ∧ R.s.r ∈ FifthIncoming.offsets R.s.M ∧
      16 ≤ R.s.M * R.s.V ∧ R.s.slope < R.s.q) :
    NativeReturnedBox.Box vSpan r.archive.point := by
  obtain ⟨R, _, ord, _, hV, hq, _, _, ⟨hIdx, hQ, hR, _⟩, _, _, hDec, _, _⟩ := hv.origin
  obtain ⟨hPos, hQp, hRp, hRoom, hSl⟩ := hStrip R hq hV ⟨hIdx, hQ, hR⟩
  haveI : NeZero R.s.q := ⟨Nat.ne_of_gt hPos⟩
  let s : ZMod R.s.q := (R.s.slope : ZMod R.s.q)
  have hSVal : s.val = R.s.slope := by
    change ((R.s.slope : ZMod R.s.q).val) = R.s.slope
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hSl]
  rw [← hSVal] at hDec
  unfold PhysicalStripRank.decode at hDec
  split at hDec
  · rename_i hLive
    have hFits := PhysicalStripRank.stripFits hRoom
    rw [PhysicalStripRank.fullCount s hPos hQp hRp hFits] at hLive
    have hEq := Option.some.inj hDec
    have hMem := PhysicalStripRank.pointMem s hPos hQp hRp hFits hLive
    rw [hEq] at hMem
    simpa only [hV] using NativeReturnedBox.raw_box hMem
  · cases hDec

/-- Recover `ReachedNarrowCRTGroupedReportsCm.ReportAt RBlk true (BulkMarkedArchiveCm.marked r.archive tag)`
by setting `RBlk.s.q := tag.prime` (preserving `Q, r, params.y`). -/
theorem reportAt_marked_of_validShellReq {N nGrp m lo hi yCut YCut par vSpan : ℕ}
    {acc : List (Accepted nGrp)} {r : Request}
    (hv : ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan true r)
    (tag : BandShellRequestsCm.Label) :
    ∃ RBlk : BitYSource.Rank.Request N,
      ReachedNarrowCRTGroupedReportsCm.ReportAt RBlk true (BulkMarkedArchiveCm.marked r.archive tag) ∧
      (∃ hIdx : r.archive.field - 2 < acc.length,
        RBlk.s.Q = (acc[r.archive.field - 2]'hIdx).Q ∧
        RBlk.s.r = (acc[r.archive.field - 2]'hIdx).r) ∧
      RBlk.params.y = yCut := by
  obtain ⟨R, _, _, _, _, _, hY, _, ⟨hIdx, hQ, hR, _⟩, _, _, _, hRep, _⟩ := hv.origin
  let RBlk : BitYSource.Rank.Request N := { R with s := { R.s with q := tag.prime } }
  refine ⟨RBlk, ⟨rfl, one_dvd _, ?_⟩, ⟨hIdx, hQ, hR⟩, hY⟩
  have hChk := hRep.checked
  simpa only [RBlk, NarrowGroupedStripRationalSoundCm.divisor, ite_true, Nat.div_one,
    ReachedNarrowCRTArchiveRulesCm.magnitude, BulkMarkedArchiveCm.marked] using hChk

/-- Recover `MainReturnedNormFactors.ValidNorm` for a source archive (`bulk = false`) directly from `ValidShellReq`. -/
theorem validNorm_of_validShellReq_source {N nGrp m lo hi yCut YCut par vSpan : ℕ}
    {acc : List (Accepted nGrp)} {r : Request}
    (hv : ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan false r)
    (j : CorrectedArchiveFrameCm.Request) (hArch : j.archive = r.archive)
    (hIdx : r.archive.field - 2 < acc.length) :
    MainReturnedNormFactors.ValidNorm (acc[r.archive.field - 2]'hIdx).field
      (CofinalNarrowIdealCoverCm.fullAtom j) := by
  obtain ⟨_, fReq, _, _, _, _, _, _, ⟨_, _, _, hNormEq⟩, _, _, _, _, hAlgAcc⟩ := hv.origin
  have hRaw := hv.rawChk
  refine ⟨?_, ?_, YCut, ?_⟩
  · simpa only [CofinalNarrowIdealCoverCm.fullAtom, Wave3GCRTArchiveCorrection.atom, hArch] using hRaw.2
  · simpa only [CofinalNarrowIdealCoverCm.fullAtom, Wave3GCRTArchiveCorrection.atom, hArch] using hRaw.1.pos
  · have hEq : BandArchiveIdealParityCm.factors j.archive = r.archive.algebraic.factors := by
      rw [hArch, BandArchiveIdealParityCm.factors, r.source]; rfl
    change FifthPrintedGateWiring.accepts YCut
      (FieldIncidences.norm (acc[r.archive.field - 2]'hIdx).field j.archive.point)
      (BandArchiveIdealParityCm.factors j.archive)
    rw [hEq, hArch, ← hNormEq]
    exact hAlgAcc

/-- Recover `MainReturnedNormFactors.ValidNorm` for a marked bulk archive `BulkMarkedArchiveCm.marked r.archive tag`
directly from `ValidShellReq`! -/
theorem validNorm_of_validShellReq_marked {N nGrp m lo hi yCut YCut par vSpan : ℕ}
    {acc : List (Accepted nGrp)} {r : Request}
    (hv : ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan true r)
    (tag : BandShellRequestsCm.Label) (hTag : tag ∈ BandShellRequestsCm.labels r)
    (j : CorrectedArchiveFrameCm.Request) (hArch : j.archive = BulkMarkedArchiveCm.marked r.archive tag)
    (hIdx : r.archive.field - 2 < acc.length) :
    MainReturnedNormFactors.ValidNorm (acc[r.archive.field - 2]'hIdx).field
      (CofinalNarrowIdealCoverCm.fullAtom j) := by
  obtain ⟨_, fReq, _, _, _, _, _, _, ⟨_, _, _, hNormEq⟩, _, _, _, _, hAlgAcc⟩ := hv.origin
  have hRaw := hv.rawChk
  obtain ⟨p, hpMem, hTagEq⟩ := List.mem_map.mp hTag
  have hPPrimeEq : tag.prime = p := by rw [← hTagEq]; rfl
  obtain ⟨_, _, hExistsE⟩ := (BandLowerDependenciesCm.prime_mem r.lower r.upper p r.archive.algebraic.factors).mp hpMem
  obtain ⟨e, heMem⟩ := hExistsE
  have hVer := hAlgAcc.2.1
  have hPPrime : p.Prime := (hVer (p, e) heMem).1
  have hPLe : p ≤ YCut := (hVer (p, e) heMem).2.1
  have hRemVal : ∀ (xs : SmallPart.Factors), (∀ x ∈ xs, 0 < x.2) → (∃ e', (p, e') ∈ xs) →
      SmallPart.value xs = p * SmallPart.value (BulkReportPeelCm.remove p xs) := by
    intro xs; induction xs with
    | nil => intro _ ⟨_, h⟩; cases h
    | cons a rest ih =>
      intro hPos hPres
      rcases a with ⟨q, eq⟩
      by_cases hEq : p = q
      · subst hEq
        have heq : 0 < eq := hPos (p, eq) List.mem_cons_self
        by_cases hu : eq = 1
        · subst hu; simp [BulkReportPeelCm.remove, SmallPart.value]
        · have hs : eq - 1 + 1 = eq := by omega
          simp only [BulkReportPeelCm.remove, ite_true, ite_eq_right hu, SmallPart.value]
          rw [← mul_assoc, mul_comm p _, ← pow_succ, hs]
      · have hLat : ∃ e', (p, e') ∈ rest := by
          obtain ⟨e', h'⟩ := hPres
          exact ⟨e', (List.mem_cons.mp h').resolve_left (fun hx => hEq (congrArg Prod.fst hx))⟩
        simp only [BulkReportPeelCm.remove, ite_eq_right hEq, SmallPart.value]
        rw [← mul_assoc, mul_comm p _, mul_assoc, ← ih (fun x hx => hPos x (List.mem_cons_of_mem _ hx)) hLat]
  have hRemVer : ∀ (xs : SmallPart.Factors), (∀ x ∈ xs, Nat.Prime x.1 ∧ x.1 ≤ YCut ∧ 0 < x.2) →
      ∀ x ∈ BulkReportPeelCm.remove p xs, Nat.Prime x.1 ∧ x.1 ≤ YCut ∧ 0 < x.2 := by
    intro xs; induction xs with
    | nil => intro _ x hx; cases hx
    | cons a rest ih =>
      intro hV x hx
      rcases a with ⟨q, eq⟩
      have hHead := hV (q, eq) List.mem_cons_self
      have hTail := fun y hy => hV y (List.mem_cons_of_mem _ hy)
      by_cases hEq : p = q
      · by_cases hu : eq = 1
        · simp only [BulkReportPeelCm.remove, ite_eq_left hEq, ite_eq_left hu] at hx
          exact hTail x hx
        · simp only [BulkReportPeelCm.remove, ite_eq_left hEq, ite_eq_right hu, List.mem_cons] at hx
          rcases hx with rfl | htl
          · exact ⟨hHead.1, hHead.2.1, by have := hHead.2.2; omega⟩
          · exact hTail x htl
      · simp only [BulkReportPeelCm.remove, ite_eq_right hEq, List.mem_cons] at hx
        rcases hx with rfl | htl
        · exact hHead
        · exact ih hTail x htl
  refine ⟨?_, ?_, YCut, ?_⟩
  · simpa only [CofinalNarrowIdealCoverCm.fullAtom, Wave3GCRTArchiveCorrection.atom, hArch,
      BulkMarkedArchiveCm.marked] using hRaw.2
  · simpa only [CofinalNarrowIdealCoverCm.fullAtom, Wave3GCRTArchiveCorrection.atom, hArch,
      BulkMarkedArchiveCm.marked] using hRaw.1.pos
  · change FifthPrintedGateWiring.accepts YCut
      (FieldIncidences.norm (acc[r.archive.field - 2]'hIdx).field j.archive.point)
      (BandArchiveIdealParityCm.factors j.archive)
    rw [hArch]
    simp only [BulkMarkedArchiveCm.marked, BandArchiveIdealParityCm.factors, ite_true,
      BulkReportPeelCm.report, hPPrimeEq]
    rw [← hNormEq]
    refine ⟨hAlgAcc.1, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨hPPrime, hPLe, Nat.zero_lt_one⟩
      · exact hRemVer _ hVer x htl
    · change p ^ 1 * SmallPart.value (BulkReportPeelCm.remove p r.archive.algebraic.factors) = _
      rw [pow_one, ← hRemVal r.archive.algebraic.factors (fun x hx => (hVer x hx).2.2) ⟨e, heMem⟩]
      exact hAlgAcc.2.2

/-- Canonical deterministic decoder of a shell archive tape into `List (Option Request)` carrying
all `ValidShellReq` invariants AND the exact length bound `(rs.filterMap id).length ≤ maxLen`. -/
def canonShellList {N nGrp : ℕ} (acc : List (Accepted nGrp))
    (m lo hi yCut YCut par vSpan maxLen : ℕ) (bulk : Bool) (cells : List Cell) :
    List (Option Request) :=
  if h : ∃ rs : List (Option Request),
      cells = FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw) ∧
      (rs.filterMap id).length ≤ maxLen ∧
      ∀ r ∈ rs.filterMap id, ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan bulk r
  then Classical.choose h
  else []

/-- Exact strip-height / slope / decode origin for an archive's `(field, point)` pair,
transferred across `FieldArchiveDecodeCm.archive` injectivity without changing `ValidShellReq`. -/
@[expose] def StripOrigin {N nGrp : ℕ} (acc : List (Accepted nGrp)) (hHeight par vSpan : ℕ) (a : Archive) : Prop :=
  ∃ (R : BitYSource.Rank.Request N) (ord : ℕ),
    R.s.M = hHeight ∧ R.s.V = vSpan ∧ R.s.q = par ∧
    0 < R.s.q ∧ R.s.slope < R.s.q ∧
    (∃ hIdx : a.field - 2 < acc.length,
      R.s.Q = (acc[a.field - 2]'hIdx).Q ∧ R.s.r = (acc[a.field - 2]'hIdx).r) ∧
    PhysicalStripRank.decode R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope ord = some a.point

private theorem tape_prefix_inj : ∀ (x y : T) (xs ys : List Cell),
    TreeIO.tape x ++ xs = TreeIO.tape y ++ ys → x = y ∧ xs = ys
  | .nil, .nil, xs, ys, h => by simpa [TreeIO.tape, TreeIO.word, bits] using h
  | .nil, .pair _ _, _, _, h => by simp [TreeIO.tape, TreeIO.word, bits] at h
  | .pair _ _, .nil, _, _, h => by simp [TreeIO.tape, TreeIO.word, bits] at h
  | .pair a b, .pair c d, xs, ys, h => by
    simp only [TreeIO.tape, TreeIO.word, bits, List.map_cons, List.map_append, List.cons_append,
      List.append_assoc, List.cons.injEq] at h
    obtain ⟨rfl, h1⟩ := tape_prefix_inj a c _ _ h.2
    obtain ⟨rfl, h2⟩ := tape_prefix_inj b d _ _ h1
    exact ⟨rfl, h2⟩

private theorem archive_inj : ∀ (xs ys : List T),
    FieldArchiveDecodeCm.archive xs = FieldArchiveDecodeCm.archive ys → xs = ys
  | [], [], _ => rfl
  | [], y :: _, h => by cases y <;> simp [FieldArchiveDecodeCm.archive, TreeIO.tape, TreeIO.word, bits] at h
  | x :: _, [], h => by cases x <;> simp [FieldArchiveDecodeCm.archive, TreeIO.tape, TreeIO.word, bits] at h
  | x :: xs, y :: ys, h => by
    simp only [FieldArchiveDecodeCm.archive, List.flatMap_cons] at h
    obtain ⟨rfl, hTail⟩ := tape_prefix_inj x y _ _ h
    exact congrArg (x :: ·) (archive_inj xs ys hTail)

private theorem archive_tree_field_point {a b : Archive} (h : a.tree = b.tree) :
    a.field = b.field ∧ a.point = b.point := by
  have hMeta : a.metadata = b.metadata := congrArg T.left h
  have hFld : num a.field = num b.field := congrArg T.left hMeta
  have hPt : BitYPublic.Floor.Rank.encode a.point = BitYPublic.Floor.Rank.encode b.point :=
    congrArg (fun t => t.right.left) hMeta
  exact ⟨BitYLocal.num_inj hFld,
    Prod.ext (BitYLocal.num_inj (congrArg T.left hPt)) (BitYLocal.num_inj (congrArg T.right hPt))⟩

private theorem stripOrigin_of_archive_eq {N nGrp : ℕ} {acc : List (Accepted nGrp)}
    {hHeight par vSpan : ℕ} {rs₁ rs₂ : List (Option Request)}
    (hEq : FieldArchiveDecodeCm.archive (rs₁.map NarrowShellRequestFramesCm.raw) =
      FieldArchiveDecodeCm.archive (rs₂.map NarrowShellRequestFramesCm.raw))
    (hOrig : ∀ r ∈ rs₂.filterMap id, StripOrigin (N := N) acc hHeight par vSpan r.archive) :
    ∀ r ∈ rs₁.filterMap id, StripOrigin (N := N) acc hHeight par vSpan r.archive := by
  have hMapEq := archive_inj _ _ hEq
  intro r₁ hr₁
  obtain ⟨o₁, ho₁, hId₁⟩ := List.mem_filterMap.mp hr₁
  cases o₁ with
  | none => simp at hId₁
  | some r₁' =>
    simp only [id_eq, Option.some.injEq] at hId₁; subst r₁'
    have hMemT : NarrowShellRequestFramesCm.raw (some r₁) ∈ rs₂.map NarrowShellRequestFramesCm.raw := by
      rw [← hMapEq]; exact List.mem_map_of_mem ho₁
    obtain ⟨o₂, ho₂, hRawEq⟩ := List.mem_map.mp hMemT
    cases o₂ with
    | none => simp [NarrowShellRequestFramesCm.raw, BandArchiveRationalParityCm.Archive.tree,
        BandCandidateArchiveCm.row] at hRawEq
    | some r₂ =>
      have hTreeEq : r₁.archive.tree = r₂.archive.tree := hRawEq.symm
      obtain ⟨hFldEq, hPtEq⟩ := archive_tree_field_point hTreeEq
      have hr₂ : r₂ ∈ rs₂.filterMap id := List.mem_filterMap.mpr ⟨some r₂, ho₂, rfl⟩
      obtain ⟨R, ord, hM, hV, hq, hqPos, hSlLt, ⟨hIdx, hQ, hR⟩, hDec⟩ := hOrig r₂ hr₂
      exact ⟨R, ord, hM, hV, hq, hqPos, hSlLt, ⟨hFldEq ▸ hIdx, by simpa only [hFldEq] using hQ,
        by simpa only [hFldEq] using hR⟩, by rwa [hPtEq]⟩

private theorem decode_scan_trees {N nGrp m lo hi yCut YCut hHeight par vSpan cap : ℕ}
    {acc : List (Accepted nGrp)} {e : T} {R : BitYSource.Rank.Request N} {bulk : Bool}
    {field : ℕ} {answers : List (Option (T × T))} {rs : List (Carrier R)} {f : Field e R}
    {ys : List T} {w : Stream} {bits : List Bool} {rh : RiemannHypothesis} {cg : CharacterAbel.GRH}
    (checked : NarrowGroupedStripRationalSoundCm.CertifiedPaid R bulk field 0 answers)
    (hMem : ∀ c ∈ rs, c.tree ∈ NarrowCensusFieldMountCm.entries 0 (NarrowGroupedStripClipCm.clip cap answers))
    (hFid : 2 ≤ f.id ∧ f.id ≤ m + 2) (hYRat : R.params.y = yCut)
    (hYAlg : f.request.params.Y = YCut) (hM : f.request.s.M = hHeight)
    (hPar : f.request.s.q = par) (hSpan : f.request.s.V = vSpan)
    (hQPos : 0 < f.request.s.q) (hSlLt : f.request.s.slope < f.request.s.q)
    (hAccMatch : ∃ hIdx : f.id - 2 < acc.length,
      f.request.s.Q = (acc[f.id - 2]'hIdx).Q ∧
      f.request.s.r = (acc[f.id - 2]'hIdx).r ∧
      ∀ v, FieldIncidences.norm f.request.F v = FieldIncidences.norm (acc[f.id - 2]'hIdx).field v)
    (scan : NarrowGroupedStripAlgebraicTranscriptCm.Scan f rh cg rs ys w bits) :
    ∃ reqs : List (Option Request),
      reqs.map NarrowShellRequestFramesCm.raw = ys ∧
      (reqs.filterMap id).length ≤ rs.length ∧
      ∀ r ∈ reqs.filterMap id,
        ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan bulk r ∧
        StripOrigin (N := N) acc hHeight par vSpan r.archive := by
  induction scan with
  | done _ => exact ⟨[], rfl, Nat.zero_le _, by intro r hr; simp at hr⟩
  | @next c cs tailYs a w' used left after read cov rest ih =>
    have hInAns : c.tree ∈ NarrowCensusFieldMountCm.entries 0 answers :=
      mem_entries_of_clip 0 cap answers c.tree (hMem c List.mem_cons_self)
    obtain ⟨ratOrig, hRatOutEq, hGot, hValid, hRatReply⟩ := carrier_got checked c hInAns
    have hRatAccTest := NarrowGroupedStripRationalSoundCm.accepted R bulk c.ordinal ratOrig hRatReply
    have hRatVer := (BitPrivatePointInput.accept_test rh cg _ _ _).mp hRatAccTest
    have hFac : c.rational.factors = ratOrig.factors := factorsTree_inj (congrArg T.left hRatOutEq)
    have hRatSmooth : ∀ pe ∈ c.rational.factors, pe.1 ≤ yCut := by
      rw [hFac, ← hYRat]
      exact fun pe hpe => (hRatVer.2.1 pe hpe).2.1
    obtain ⟨tailReqs, hTailMap, hTailLen, hTailProps⟩ := ih (fun d hd => hMem d (List.mem_cons_of_mem _ hd))
    cases hAcc : NarrowGroupedStripAlgebraicTranscriptCm.accepted f c a with
    | false =>
      refine ⟨none :: tailReqs, ?_, by simp only [List.filterMap_cons]; exact Nat.le_succ_of_le hTailLen, ?_⟩
      · simp only [List.map_cons, NarrowShellRequestFramesCm.raw, Option.elim_none,
          NarrowCensusFieldsScreenCm.reply, Bool.false_eq_true, ite_false, hTailMap]
      · intro r hr
        simp only [List.filterMap_cons, id_eq] at hr
        exact hTailProps r hr
    | true =>
      let req : Request := ⟨BandArchiveRationalParityCm.fromCandidate false f.id f.request c.ordinal c.rational a, lo, hi, rfl⟩
      have hAlgAcc := (BitPrivatePointInput.accept_test rh cg _ _ _).mp hAcc
      have hVer : SmallPart.verified YCut a.factors := by
        intro pe hpe
        have hP := hAlgAcc.2.1 pe hpe
        change Nat.Prime pe.1 ∧ pe.1 ≤ f.request.params.Y ∧ 0 < pe.2 at hP
        rw [hYAlg] at hP
        exact ⟨⟨hP.1.two_le, fun _ _ hd => hP.1.dvd_mul.mp hd⟩, hP.2.1, hP.2.2⟩
      have hSamePt : (f.request.job c.ordinal).v = (R.job c.ordinal).v := by
        simp only [BitYSource.Rank.Job.v, BitYSource.Rank.Request.job, BitYSource.Rank.Request.point, f.sameStrip]
      have hGotSplit : (BitYPublic.Floor.Rank.decoded (R.job c.ordinal).p).1.isSome = true ∧
          BitPrivatePointInput.rawTest (R.job c.ordinal).v = true := by
        simpa only [Trial.got, Bool.and_eq_true] using hGot
      have hRawChk : FifthPrintedGateWiring.rawChecks req.archive.point := by
        change FifthPrintedGateWiring.rawChecks (f.request.job c.ordinal).v
        rw [hSamePt]
        exact (BitPrivatePointInput.raw_test rh cg _).mp hGotSplit.2
      have hDecodeSome : PhysicalStripRank.decode R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope c.ordinal =
          some req.archive.point := by
        change _ = some (f.request.job c.ordinal).v
        rw [hSamePt, ← R.decode_eq c.ordinal]
        cases hD : (BitYPublic.Floor.Rank.decoded (R.job c.ordinal).p).1 with
        | none => simp [hD] at hGotSplit
        | some v =>
          have hV : (R.job c.ordinal).v = v := by
            change (BitYPublic.Floor.Rank.decoded (R.job c.ordinal).p).1.getD (0, 0) = v
            rw [hD]; rfl
          rw [hV]
          exact hD
      have hRepAt : ReachedNarrowCRTGroupedReportsCm.ReportAt R bulk req.archive := by
        have hValidJob := (((NarrowGroupedStripRationalSoundCm.job R bulk c.ordinal).valid_iff).mp hValid).2
        refine ⟨congrArg BitPrivateBudgetedRank.Strip.q f.sameStrip, ?_, ?_⟩
        · change NarrowGroupedStripRationalSoundCm.divisor R bulk ∣
            BandCandidateCm.rational R.s.Q R.s.r (f.request.job c.ordinal).v
          rwa [hSamePt]
        · change FifthPrintedGateWiring.accepts R.params.y
            (BandCandidateCm.rational R.s.Q R.s.r (f.request.job c.ordinal).v /
              NarrowGroupedStripRationalSoundCm.divisor R bulk) c.rational.factors
          rw [hSamePt, hFac]
          exact hRatVer
      have hAlgNorm : FifthPrintedGateWiring.accepts YCut
          (FieldIncidences.norm f.request.F req.archive.point) req.archive.algebraic.factors := by
        change FifthPrintedGateWiring.accepts YCut
          (FieldIncidences.norm f.request.F (f.request.job c.ordinal).v) a.factors
        rw [← BitPrivateInternalInput.norm_eq, ← hYAlg]
        exact hAlgAcc
      obtain ⟨hIdx, hQ, hR, hNormEq⟩ := hAccMatch
      have hS := f.sameStrip
      refine ⟨some req :: tailReqs, ?_, by simp only [List.filterMap_cons]; exact Nat.succ_le_succ hTailLen, ?_⟩
      · simp only [List.map_cons, NarrowShellRequestFramesCm.raw, Option.elim_some,
          NarrowCensusFieldsScreenCm.reply, ite_true, hTailMap]
        rfl
      · intro r hr
        simp only [List.filterMap_cons, id_eq, List.mem_cons] at hr
        rcases hr with rfl | hrTail
        · exact ⟨⟨rfl, rfl, hFid.1, hFid.2, hPar, hRatSmooth, hVer, hRawChk,
              ⟨R, f.request, c.ordinal, hS.symm, hS ▸ hSpan, hS ▸ hPar, hYRat, hYAlg,
                ⟨hIdx, hS ▸ hQ, hS ▸ hR, hNormEq⟩, hGot, hSamePt.symm, hDecodeSome, hRepAt, hAlgNorm⟩⟩,
            ⟨R, c.ordinal, hS ▸ hM, hS ▸ hSpan, hS ▸ hPar, hS ▸ hQPos, hS ▸ hSlLt,
              ⟨hIdx, hS ▸ hQ, hS ▸ hR⟩, hDecodeSome⟩⟩
        · exact hTailProps r hrTail

private theorem decode_batch_trees {N nGrp m lo hi yCut YCut hHeight par vSpan cap : ℕ}
    {acc : List (Accepted nGrp)} {e : T} {R : BitYSource.Rank.Request N} {bulk : Bool}
    {field : ℕ} {answers : List (Option (T × T))} {rs : List (Carrier R)} {fs : List (Field e R)}
    {yss : List (List T)} {w : Stream} {bits : List Bool} {rh : RiemannHypothesis} {cg : CharacterAbel.GRH}
    (checked : NarrowGroupedStripRationalSoundCm.CertifiedPaid R bulk field 0 answers)
    (hMem : ∀ c ∈ rs, c.tree ∈ NarrowCensusFieldMountCm.entries 0 (NarrowGroupedStripClipCm.clip cap answers))
    (hYRat : R.params.y = yCut)
    (hFProps : ∀ f ∈ fs, 2 ≤ f.id ∧ f.id ≤ m + 2 ∧ f.request.params.Y = YCut ∧
      f.request.s.M = hHeight ∧ f.request.s.q = par ∧ f.request.s.V = vSpan ∧
      0 < f.request.s.q ∧ f.request.s.slope < f.request.s.q ∧
      ∃ hIdx : f.id - 2 < acc.length,
        f.request.s.Q = (acc[f.id - 2]'hIdx).Q ∧
        f.request.s.r = (acc[f.id - 2]'hIdx).r ∧
        ∀ v, FieldIncidences.norm f.request.F v = FieldIncidences.norm (acc[f.id - 2]'hIdx).field v)
    (batchRead : NarrowGroupedStripBatchCm.Read e R rs rh cg fs yss w bits) :
    ∃ reqs : List (Option Request),
      reqs.map NarrowShellRequestFramesCm.raw = yss.flatten.reverse ∧
      (reqs.filterMap id).length ≤ fs.length * rs.length ∧
      ∀ r ∈ reqs.filterMap id,
        ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan bulk r ∧
        StripOrigin (N := N) acc hHeight par vSpan r.archive := by
  have go : ∃ reqs : List (Option Request),
      reqs.map NarrowShellRequestFramesCm.raw = yss.flatten ∧
      (reqs.filterMap id).length ≤ fs.length * rs.length ∧
      ∀ r ∈ reqs.filterMap id,
        ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan bulk r ∧
        StripOrigin (N := N) acc hHeight par vSpan r.archive := by
    induction batchRead with
    | done _ => exact ⟨[], rfl, Nat.zero_le _, by intro r hr; simp at hr⟩
    | @next f rest ys groups w' used later pass tail ih =>
      have hf := hFProps f List.mem_cons_self
      obtain ⟨hdReqs, hHdMap, hHdLen, hHdProps⟩ :=
        decode_scan_trees (lo := lo) (hi := hi) (acc := acc) checked hMem
          ⟨hf.1, hf.2.1⟩ hYRat hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
          hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2 pass
      obtain ⟨tlReqs, hTlMap, hTlLen, hTlProps⟩ := ih (fun g hg => hFProps g (List.mem_cons_of_mem _ hg))
      refine ⟨hdReqs ++ tlReqs, ?_, ?_, ?_⟩
      · simp only [List.map_append, List.flatten_cons, hHdMap, hTlMap]
      · rw [List.filterMap_append, List.length_append, List.length_cons, Nat.succ_mul]
        omega
      · intro r hr
        rw [List.filterMap_append, List.mem_append] at hr
        rcases hr with h1 | h2
        · exact hHdProps r h1
        · exact hTlProps r h2
  obtain ⟨reqs, hMap, hLen, hProps⟩ := go
  refine ⟨reqs.reverse, by rw [List.map_reverse, hMap], by rwa [List.filterMap_reverse, List.length_reverse], ?_⟩
  intro r hr
  rw [List.filterMap_reverse, List.mem_reverse] at hr
  exact hProps r hr

/-- Every `out : List Cell` returned by `NarrowOrderedGroupReaderCm.reader` on a shifted plan list
decodes cleanly into `FieldArchiveDecodeCm.archive (rs.map raw)` with ALL `ValidShellReq` invariants
AND exact length bound `(rs.filterMap id).length ≤ maxFields * cap`! -/
theorem decode_ordered_reader {N nGrp m lo hi yCut YCut hHeight par vSpan cap L C rawRoom maxFields : ℕ}
    {acc : List (Accepted nGrp)} {bulk : Bool} {rh : RiemannHypothesis} {cg : CharacterAbel.GRH}
    (plans : List (@Plan N entry cap L C rawRoom))
    (hFieldsLe : (joined (plans.map Plan.group)).length ≤ maxFields)
    (hFProps : ∀ p ∈ plans, ∀ f ∈ p.ready.fields,
      2 ≤ f.id ∧ f.id ≤ m + 2 ∧ f.request.params.y = yCut ∧ f.request.params.Y = YCut ∧
      f.request.s.M = hHeight ∧ f.request.s.q = par ∧ f.request.s.V = vSpan ∧
      0 < f.request.s.q ∧ f.request.s.slope < f.request.s.q ∧
      ∃ hIdx : f.id - 2 < acc.length,
        f.request.s.Q = (acc[f.id - 2]'hIdx).Q ∧
        f.request.s.r = (acc[f.id - 2]'hIdx).r ∧
        ∀ v, FieldIncidences.norm f.request.F v = FieldIncidences.norm (acc[f.id - 2]'hIdx).field v)
    (hHeadY : ∀ p ∈ plans, p.group.head.request.params.y = yCut)
    {fair : Stream} {word tail : List Bool} {out : List Cell}
    (hCov : Draw.Covers fair 0 word)
    (hRead : (NarrowOrderedGroupReaderCm.reader rh cg bulk plans).read word = some (out, tail)) :
    let rs := canonShellList (N := N) acc m lo hi yCut YCut par vSpan (maxFields * cap) bulk out
    out = FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw) ∧
    (rs.filterMap id).length ≤ maxFields * cap ∧
    ∀ r ∈ rs.filterMap id,
      ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan bulk r ∧
      StripOrigin (N := N) acc hHeight par vSpan r.archive := by
  suffices hEx : ∃ rs : List (Option Request),
      out = FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw) ∧
      (rs.filterMap id).length ≤ (joined (plans.map Plan.group)).length * cap ∧
      ∀ r ∈ rs.filterMap id,
        ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan bulk r ∧
        StripOrigin (N := N) acc hHeight par vSpan r.archive by
    obtain ⟨rs₀, hOut₀, hLen₀, hProps₀⟩ := hEx
    have hEx' : ∃ rs : List (Option Request),
        out = FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw) ∧
        (rs.filterMap id).length ≤ maxFields * cap ∧
        ∀ r ∈ rs.filterMap id, ValidShellReq (N := N) acc m lo hi yCut YCut par vSpan bulk r :=
      ⟨rs₀, hOut₀, hLen₀.trans (Nat.mul_le_mul_right cap hFieldsLe), fun r hr => (hProps₀ r hr).1⟩
    have hSpec := Classical.choose_spec hEx'
    have hCanonEq : canonShellList (N := N) acc m lo hi yCut YCut par vSpan (maxFields * cap) bulk out =
        Classical.choose hEx' := by
      simp only [canonShellList, dite_eq_left hEx']
    rw [hCanonEq]
    refine ⟨hSpec.1, hSpec.2.1, fun r hr => ⟨hSpec.2.2 r hr, ?_⟩⟩
    exact stripOrigin_of_archive_eq (hSpec.1.symm.trans hOut₀) (fun r' hr' => (hProps₀ r' hr').2) r hr
  clear hFieldsLe
  induction plans generalizing fair word tail out with
  | nil =>
    simp only [NarrowOrderedGroupReaderCm.reader, Reader.read, Option.some.injEq,
      Prod.mk.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    exact ⟨[], rfl, Nat.zero_le _, by intro r hr; simp at hr⟩
  | cons a rest ih =>
    simp only [NarrowOrderedGroupReaderCm.reader, FairCursorLaw.mapped, Reader.execute_bind] at hRead
    cases hOne : (NarrowOneGroupReaderCm.reader a.ready rh cg bulk).read word with
    | none => simp [hOne] at hRead
    | some p1 =>
      obtain ⟨ys, next⟩ := p1
      simp only [hOne] at hRead
      cases hRest : (NarrowOrderedGroupReaderCm.reader rh cg bulk rest).read next with
      | none => simp [hRest] at hRead
      | some p2 =>
        obtain ⟨tailOut, finish⟩ := p2
        simp only [hRest, Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
        obtain ⟨rfl, rfl⟩ := hRead
        have hOne' := hOne
        simp only [NarrowOneGroupReaderCm.reader, Reader.execute_bind] at hOne'
        cases hRat : (NarrowRationalReaderReachedCm.census rh cg a.group.head.request bulk
            a.ready.field 0 (NarrowCarrierRankWalkCm.fuel a.group.head.request.s)).read word with
        | none => simp [hRat] at hOne'
        | some pRat =>
          obtain ⟨answers, afterRat⟩ := pRat
          simp only [hRat] at hOne'
          obtain ⟨first, hWordEq, hLen, hActual⟩ := NarrowRationalReaderReachedCm.observed (by simp) hRat
          rw [hWordEq] at hCov
          obtain ⟨hCov1, hCov2⟩ := Draw.covers_append.mp hCov
          have hAfterRat : Draw.Covers (Fair.drop first.length fair) 0 afterRat :=
            (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero, Nat.zero_add] using hCov2)
          have hScan := NarrowPaidRationalCensusCm.full a.ready.ready a.ready.stock a.ready.counts
            a.ready.slots hLen hActual
          have hChecked := (NarrowGroupedStripRationalTranscriptCm.Scan.project a.ready.ready hScan).2
          simp only [NarrowOneGroupReaderCm.finish, dite_eq_left hChecked] at hOne'
          obtain ⟨last, hNextEq, hBatch⟩ := NarrowAlgebraicReaderReachedCm.batch_reached hAfterRat hOne'
          have hRecSpec := (NarrowGroupedStripCarriersCm.receipt
            (NarrowGroupedStripClipCm.typed
              (NarrowGroupedStripRationalSoundCm.encoded hChecked) cap)).choose_spec
          have hCarriersEq : (NarrowOneGroupReaderCm.carriers hChecked cap).map Carrier.tree =
              NarrowCensusFieldMountCm.entries 0 (NarrowGroupedStripClipCm.clip cap answers) := hRecSpec.1
          have hCarLenLe : (NarrowOneGroupReaderCm.carriers hChecked cap).length ≤ cap := by
            unfold NarrowOneGroupReaderCm.carriers
            rw [hRecSpec.2, NarrowGroupedStripClipCm.count]
            exact min_le_left _ _
          have hFieldsLenEq : a.ready.fields.length = a.group.jobs.length := by
            have h := congrArg List.length a.ready.templates
            simpa only [List.length_map, NarrowAddressRunsCm.Group.raw] using h
          have hCarMem : ∀ c ∈ NarrowOneGroupReaderCm.carriers hChecked cap,
              c.tree ∈ NarrowCensusFieldMountCm.entries 0 (NarrowGroupedStripClipCm.clip cap answers) := by
            intro c hc; rw [← hCarriersEq]; exact List.mem_map_of_mem hc
          obtain ⟨hdReqs, hHdMap, hHdLen, hHdProps⟩ := decode_batch_trees (lo := lo) (hi := hi)
            (cap := cap) (acc := acc) hChecked hCarMem (hHeadY a List.mem_cons_self)
            (fun f hf => by
              have hp := hFProps a List.mem_cons_self f hf
              exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
                hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2⟩) hBatch
          have hNextCov : Draw.Covers (Fair.drop (first ++ last).length fair) 0 next := by
            rw [hNextEq] at hAfterRat
            have h2 := (Draw.covers_append.mp hAfterRat).2
            rw [List.length_append]
            exact (Fair.covers_drop _ _ _ _).mpr (by
              have h3 := (Fair.covers_drop _ _ _ _).mp h2
              simpa only [Nat.add_zero, Nat.zero_add, Nat.add_assoc] using h3)
          obtain ⟨tlReqs, hTlEq, hTlLen, hTlProps⟩ := ih
            (fun p hp => hFProps p (List.mem_cons_of_mem _ hp))
            (fun p hp => hHeadY p (List.mem_cons_of_mem _ hp)) hNextCov hRest
          refine ⟨tlReqs ++ hdReqs, ?_, ?_, ?_⟩
          · rw [hTlEq]
            change FieldArchiveDecodeCm.archive (tlReqs.map NarrowShellRequestFramesCm.raw) ++
                FieldArchiveDecodeCm.archive ys.flatten.reverse =
              FieldArchiveDecodeCm.archive ((tlReqs ++ hdReqs).map NarrowShellRequestFramesCm.raw)
            rw [← hHdMap, List.map_append]
            simp only [FieldArchiveDecodeCm.archive, List.flatMap_append]
          · rw [List.filterMap_append, List.length_append]
            have hHdCap : (hdReqs.filterMap id).length ≤ a.group.jobs.length * cap :=
              hHdLen.trans (hFieldsLenEq ▸ Nat.mul_le_mul_left _ hCarLenLe)
            dsimp only [joined] at hTlLen
            simp only [List.map_cons, joined, List.flatMap_cons, List.length_append, Nat.add_mul]
            omega
          · intro r hr
            rw [List.filterMap_append, List.mem_append] at hr
            rcases hr with h1 | h2
            · exact hTlProps r h1
            · exact hHdProps r h2

private theorem le_foldr_max {α : Type*} (f : α → ℕ) :
    ∀ (base : ℕ) (xs : List α) (x : α), x ∈ xs → f x ≤ xs.foldr (fun a acc => max acc (f a)) base
  | _, [], _, h => nomatch h
  | base, a :: xs, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hx
    · exact le_max_right _ _
    · exact (le_foldr_max f base xs x hx).trans (le_max_left _ _)

private theorem base_le_foldr_max {α : Type*} (f : α → ℕ) (base : ℕ) :
    ∀ xs : List α, base ≤ xs.foldr (fun a acc => max acc (f a)) base
  | [] => le_rfl
  | _ :: xs => (base_le_foldr_max f base xs).trans (le_max_left _ _)

/-- Automatic `NarrowOrdinalPlanMountCm.fits` bound for any `rowsGrp` and `count`. -/
private theorem exists_ord_fits (count : ℕ) (rows : List T) :
    ∃ M, NarrowOrdinalPlanMountCm.fits M count rows := by
  let fRow (r : T) := TreeIO.width (NarrowAcceptedOrdinalCm.raw r)
  let fNum (j : ℕ) := max (NarrowAcceptedOrdinalCm.visits j)
    (max (TreeIO.width (num j)) (max (TreeIO.width (num (j + 1))) (segment (num j)).length))
  let M1 := rows.foldr (fun r acc => max acc (fRow r)) 0
  let M2 := (List.range (count + 1)).foldr (fun j acc => max acc (fNum j)) 0
  refine ⟨max M1 M2, fun r hr => (le_foldr_max fRow 0 rows r hr).trans (le_max_left _ _), ?_⟩
  intro j hj
  have hMem : j ∈ List.range (count + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hJ := (le_foldr_max fNum 0 (List.range (count + 1)) j hMem).trans (le_max_right M1 M2)
  exact ⟨(le_max_left _ _).trans hJ,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hJ,
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hJ,
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hJ⟩

/-- Automatic `NarrowPacketShellPassCm.fits` bound for any decoded `rs`. -/
private theorem exists_shell_fits (lo hi : ℕ) (rs : List (Option Request))
    (hBounds : ∀ r ∈ rs.filterMap id, r.lower = lo ∧ r.upper = hi) :
    ∃ M, NarrowPacketShellPassCm.fits lo hi M rs := by
  let f (r : Option Request) :=
    max (NarrowShellRequestFramesCm.visits r)
      (max (TreeIO.width (NarrowShellRequestFramesCm.raw r))
        (NarrowShellRequestFramesCm.kept r).length)
  let M := rs.foldr (fun r acc => max acc (f r)) (TreeIO.width (NarrowShellRequestFramesCm.bounds lo hi))
  refine ⟨M, fun r hr => ?_⟩
  have h1 := le_foldr_max f (TreeIO.width (NarrowShellRequestFramesCm.bounds lo hi)) rs r hr
  have h2 := base_le_foldr_max f (TreeIO.width (NarrowShellRequestFramesCm.bounds lo hi)) rs
  refine ⟨(le_max_left _ _).trans h1,
    ((le_max_left _ _).trans (le_max_right _ _)).trans h1, h2,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h1, ?_⟩
  intro a ha
  cases r with
  | none => simp at ha
  | some q =>
    simp only [Option.toList_some, List.mem_singleton] at ha
    subst ha
    exact hBounds a (List.mem_filterMap.mpr ⟨some a, hr, rfl⟩)

/-- Direct `(NarrowFieldShellPassCm.block k).Exec` from a `ShiftedWindowPlan` and exact coin read
`(NarrowOrderedGroupReaderCm.reader rh cg (bulk k) pl.ps).read word = some (out, tail)`. -/
theorem fieldShellPass_of_read
    {N nGrp m L Cbound rawBound lo hi maxFields : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (k : Kind) (s : Store FreshSetupEntryCm.Tape Cell) (win : Window)
    (outsGrp : List (Outcome N (Accepted nGrp))) (rowsGrp : List T)
    (hTypedGrp : List.Forall₂ (OutcomeR N (Strong nGrp)) outsGrp rowsGrp)
    (hAccLen : (accepted outsGrp).length = m + 1)
    (hArchive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rowsGrp.map NarrowAcceptedOrdinalCm.raw))
    (pl : ShiftedWindowPlan N m (accepted outsGrp) s win k L Cbound rawBound)
    (hFieldsLe : (joined (pl.ps.map Plan.group)).length ≤ maxFields)
    {fair : Stream} {word tail : List Bool} {out : List Cell}
    (hCov : Draw.Covers fair 0 word)
    (hRead : (NarrowOrderedGroupReaderCm.reader rh cg (NarrowPacketGroupedPassCm.bulk k) pl.ps).read word =
      some (out, tail)) :
    let cap := scheduledCap N k
    let b := BandLowerDependenciesCm.bounds lo hi
    let rs := canonShellList (N := N) (accepted outsGrp) m lo hi win.rational win.upper
      (parent win k) (span win k) (maxFields * cap) (NarrowPacketGroupedPassCm.bulk k) out
    ∃ (used : List Bool) (work : ℕ) (finished : Store NarrowShellWindowQueueCm.Worker Cell),
      word = used ++ tail ∧
      Draw.Covers fair 0 used ∧
      (NarrowFieldShellPassCm.block k).Exec
        (NarrowShellWindowQueueCm.readyWorker s win b cap) finished used work ∧
      finished NarrowFieldShellPassCm.output = batch BandShellRequestsCm.input (rs.filterMap id) ∧
      (∀ p, finished (.inl (.inl (.inl (.inl (.inl p))))) = s p) ∧
      finished (.inr (.inr (.inr .ctx))) = tape b ∧
      NarrowShellWindowQueueCm.cleanup finished
        (Wave3GConcreteGoldenOddNarrowBandExecCm.workerCleanCap finished) ∧
      (rs.filterMap id).length ≤ maxFields * cap ∧
      ∀ r ∈ rs.filterMap id,
        ValidShellReq (N := N) (accepted outsGrp) m lo hi win.rational win.upper
          (parent win k) (span win k) (NarrowPacketGroupedPassCm.bulk k) r ∧
        StripOrigin (N := N) (accepted outsGrp) win.height (parent win k) (span win k) r.archive := by
  intro cap b rs
  have ⟨hOutEq, hRsLen, hRsValid⟩ :=
    decode_ordered_reader (lo := lo) (hi := hi) pl.ps hFieldsLe pl.fieldProps pl.headRatEq hCov hRead
  obtain ⟨used, wire, hWordEq, hActual⟩ := NarrowOrderedGroupReaderCm.reached hCov hRead
  obtain ⟨_, hTrace, _⟩ := NarrowPaidGroupCensusCm.projected hActual
  obtain ⟨_, hPaid, _⟩ := NarrowUniformGroupWorkCm.projected hTrace
  have hWidths := NarrowChronologicalGroupFramesCm.flat_width pl.ps
  have hReady := NarrowChronologicalGroupFramesCm.fits (cap := cap)
    (joined (pl.ps.map Plan.group)) pl.hSlots hWidths
  have hInit := NarrowChronologicalGroupFramesCm.initial cap L Cbound pl.hSlots
  have hFrames : batch id (pl.js.map (fun j => j.request k)) =
      batch NarrowGroupFramesCm.template (joined (pl.ps.map Plan.group)) := by
    rw [batch, List.flatMap_map]
    exact pl.requestsEq
  obtain ⟨hPass, hFair⟩ := NarrowChronologicalPacketMountCm.reached k pl.js []
    hFrames pl.validGroups hReady hInit hPaid
  have hData : NarrowPacketGroupedPassCm.bank
      (NarrowPacketGroupedPassCm.drain (NarrowFieldPacketRequestsCm.finished pl.js) k)
      (NarrowGroupedPassCm.finished (NarrowGroupFramesCm.last none (joined (pl.ps.map Plan.group)))
        cap (out ++ [])) NarrowPacketGroupedPassCm.output =
      FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw) := by
    change out ++ [] = _
    rw [List.append_nil]
    exact hOutEq
  obtain ⟨MShell, hShellFit⟩ := exists_shell_fits lo hi rs (fun r hr => ⟨(hRsValid r hr).1.loEq, (hRsValid r hr).1.hiEq⟩)
  have hShell := NarrowPacketShellPassCm.continued hPass lo hi MShell rs hData hShellFit
  obtain ⟨MOrd, hOrdFit⟩ := exists_ord_fits (accepted outsGrp).length rowsGrp
  have hWalk' : NarrowFieldPlanWalkCm.block.Exec
      (NarrowFieldPlanWalkCm.start s win (List.range (accepted outsGrp).length))
      (NarrowFieldPlanWalkCm.done s win pl.rs) (NarrowFieldPlanWalkCm.price win pl.rs) := by
    simpa only [hAccLen, CompactIndexedSourceScanCm.poolOrdinals] using pl.walkExec
  obtain ⟨_, hOrd⟩ := NarrowOrdinalPlanMountCm.reached s win MOrd hTypedGrp hArchive hOrdFit pl.rs hWalk'
  have hPut : NarrowFieldShellPassCm.put
      (NarrowPacketShellPassCm.bank
        (NarrowPacketGroupedPassCm.bank (NarrowFieldPacketRequestsCm.unopened []) (NarrowGroupedPassCm.start [] cap []))
        (NarrowArchiveShellMountCm.bank (fun _ => []) (Walk.place [] b [])))
      (NarrowFieldPacketRequestsCm.unopened pl.js NarrowFieldPacketRequestsCm.pendingAt) =
      NarrowPacketShellPassCm.bank
        (NarrowPacketGroupedPassCm.bank (NarrowFieldPacketRequestsCm.unopened pl.js) (NarrowGroupedPassCm.start [] cap []))
        (NarrowArchiveShellMountCm.start lo hi []) := by
    funext p
    rcases p with ((p | p) | (p | p))
    · rcases p with (p | p)
      · cases p <;>
          simp [NarrowFieldShellPassCm.put, NarrowFieldShellPassCm.packetAt,
            NarrowPacketShellPassCm.bank, NarrowPacketGroupedPassCm.bank,
            NarrowFieldPacketRequestsCm.unopened, NarrowFieldPacketRequestsCm.pendingAt,
            stepState, NarrowFieldPacketRequestsCm.bank, Walk.bank]
      · have hne : (Sum.inl (Sum.inl (Sum.inr p)) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
        simp only [NarrowFieldShellPassCm.put, hne, ite_false]
        rcases p with (⟨⟩ | (p | p)) <;> rfl
    · have hne : (Sum.inl (Sum.inr p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]; rfl
    · have hne : (Sum.inr (Sum.inl p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]; cases p <;> rfl
    · have hne : (Sum.inr (Sum.inr p) : NarrowFieldShellPassCm.Shell) ≠ NarrowFieldShellPassCm.packetAt := by nofun
      simp only [NarrowFieldShellPassCm.put, hne, ite_false]; rfl
  have hPlanMatches : NarrowOrdinalPlanMountCm.done s win pl.rs NarrowOrdinalPlanMountCm.resultAt =
      NarrowFieldPacketRequestsCm.unopened pl.js NarrowFieldPacketRequestsCm.pendingAt := pl.streamEq
  have hFieldPass := NarrowFieldShellPassCm.mounted hOrd hPlanMatches rfl (hPut ▸ hShell)
  exact ⟨used, _, _, hWordEq, hFair, hFieldPass, rfl, fun _ => rfl, rfl,
    Wave3GConcreteGoldenOddNarrowBandExecCm.workerCleanCap_fits _, hRsLen, hRsValid⟩

/-- Single-pass `NarrowShellWindowQueueCm.lapKind k` execution from `fieldShellPass_of_read`. -/
theorem lapKind_exec_of_read
    {N nGrp m L Cbound rawBound lo hi maxFields : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (k : Kind) (s : Store FreshSetupEntryCm.Tape Cell) (win : Window)
    (ws : List Window) (prior : List Cell)
    (outsGrp : List (Outcome N (Accepted nGrp))) (rowsGrp : List T)
    (hTypedGrp : List.Forall₂ (OutcomeR N (Strong nGrp)) outsGrp rowsGrp)
    (hAccLen : (accepted outsGrp).length = m + 1)
    (hArchive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rowsGrp.map NarrowAcceptedOrdinalCm.raw))
    (pl : ShiftedWindowPlan N m (accepted outsGrp) s win k L Cbound rawBound)
    (hFieldsLe : (joined (pl.ps.map Plan.group)).length ≤ maxFields)
    {fair : Stream} {word tail : List Bool} {out : List Cell}
    (hCov : Draw.Covers fair 0 word)
    (hRead : (NarrowOrderedGroupReaderCm.reader rh cg (NarrowPacketGroupedPassCm.bulk k) pl.ps).read word =
      some (out, tail)) :
    let cap := scheduledCap N k
    let b := BandLowerDependenciesCm.bounds lo hi
    let rs := canonShellList (N := N) (accepted outsGrp) m lo hi win.rational win.upper
      (parent win k) (span win k) (maxFields * cap) (NarrowPacketGroupedPassCm.bulk k) out
    ∃ (used : List Bool) (work : ℕ),
      word = used ++ tail ∧
      Draw.Covers fair 0 used ∧
      (NarrowShellWindowQueueCm.lapKind k).Exec
        (NarrowShellWindowQueueCm.place s b cap (win :: ws) prior)
        (NarrowShellWindowQueueCm.place s b cap ws (batch BandShellRequestsCm.input (rs.filterMap id) ++ prior))
        used work ∧
      (rs.filterMap id).length ≤ maxFields * cap ∧
      ∀ r ∈ rs.filterMap id,
        ValidShellReq (N := N) (accepted outsGrp) m lo hi win.rational win.upper
          (parent win k) (span win k) (NarrowPacketGroupedPassCm.bulk k) r ∧
        StripOrigin (N := N) (accepted outsGrp) win.height (parent win k) (span win k) r.archive := by
  intro cap b rs
  obtain ⟨used, _, finished, hWordEq, hFair, hPass, hOut, hSetup, hLim, hClean, hLen, hValid⟩ :=
    fieldShellPass_of_read (lo := lo) (hi := hi) rh cg k s win outsGrp rowsGrp hTypedGrp hAccLen
      hArchive pl hFieldsLe hCov hRead
  obtain ⟨work, hLap⟩ := NarrowShellWindowQueueCm.next k ws prior
    (batch BandShellRequestsCm.input (rs.filterMap id)) hPass hOut hSetup hLim hClean
  exact ⟨used, work, hWordEq, hFair, hLap, hLen, hValid⟩

/-- Canonical reverse-accumulated source requests across `ws` / `srcLists` (matching `NarrowShellWindowQueueCm.Trace`). -/
def decodeSourceWindowsReqs {N nGrp : ℕ} (acc : List (Accepted nGrp)) (m lo hi maxFields : ℕ) :
    List Window → List (List Cell) → List Request
  | w :: ws, hd :: tl =>
      decodeSourceWindowsReqs (N := N) acc m lo hi maxFields ws tl ++
        (canonShellList (N := N) acc m lo hi w.rational w.upper (parent w .source) (span w .source)
          (maxFields * scheduledCap N .source) false hd).filterMap id
  | _, _ => []

/-- Inductive list of shifted source-window plans sharing common prime-independent `(Csrc, rawSrc)` across `ws`! -/
inductive ShiftedSourcePlans {nGrp : ℕ} (N m : ℕ) (acc : List (Accepted nGrp))
    (s : Store FreshSetupEntryCm.Tape Cell) (L Csrc rawSrc maxFields : ℕ) :
    List Window → List (List (@Plan N entry (scheduledCap N .source) L Csrc rawSrc)) → Type
  | nil : ShiftedSourcePlans N m acc s L Csrc rawSrc maxFields [] []
  | cons {w : Window} {ws : List Window}
      {rest : List (List (@Plan N entry (scheduledCap N .source) L Csrc rawSrc))}
      (pl : ShiftedWindowPlan N m acc s w .source L Csrc rawSrc)
      (hFieldsLe : (joined (pl.ps.map Plan.group)).length ≤ maxFields)
      (tail : ShiftedSourcePlans N m acc s L Csrc rawSrc maxFields ws rest) :
      ShiftedSourcePlans N m acc s L Csrc rawSrc maxFields (w :: ws) (pl.ps :: rest)

/-- Multi-window `NarrowShellWindowQueueCm.Trace` directly from `sourceWindowsReader` and `ShiftedSourcePlans`,
with exact total length bound `allReqs.length ≤ ws.length * maxFields * scheduledCap N .source`! -/
theorem sourceWindows_trace_of_shifted
    {N nGrp m L Csrc rawSrc lo hi maxFields : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (outsGrp : List (Outcome N (Accepted nGrp))) (rowsGrp : List T)
    (hTypedGrp : List.Forall₂ (OutcomeR N (Strong nGrp)) outsGrp rowsGrp)
    (hAccLen : (accepted outsGrp).length = m + 1)
    (hArchive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rowsGrp.map NarrowAcceptedOrdinalCm.raw))
    {ws : List Window}
    {srcPlans : List (List (@Plan N entry (scheduledCap N .source) L Csrc rawSrc))}
    (spls : ShiftedSourcePlans N m (accepted outsGrp) s L Csrc rawSrc maxFields ws srcPlans)
    {fair : Stream} {word tail : List Bool} {srcLists : List (List Cell)}
    (hCov : Draw.Covers fair 0 word)
    (hRead : (sourceWindowsReader rh cg srcPlans).read word = some (srcLists, tail)) :
    let allReqs := decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws srcLists
    ∃ used : List Bool,
      word = used ++ tail ∧
      Draw.Covers fair 0 used ∧
      NarrowShellWindowQueueCm.Trace s (BandLowerDependenciesCm.bounds lo hi)
        (scheduledCap N .source) ws (batch BandShellRequestsCm.input allReqs) fair used ∧
      allReqs.length ≤ ws.length * maxFields * scheduledCap N .source ∧
      ∀ r ∈ allReqs, ∃ w ∈ ws,
        w.prime.Prime ∧
        ValidShellReq (N := N) (accepted outsGrp) m lo hi w.rational w.upper w.prime w.sourceSpan false r ∧
        StripOrigin (N := N) (accepted outsGrp) w.height w.prime w.sourceSpan r.archive := by
  induction spls generalizing fair word tail srcLists with
  | nil =>
    simp only [sourceWindowsReader, Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    exact ⟨[], rfl, trivial, .done fair, Nat.zero_le _, by intro r hr; simp [decodeSourceWindowsReqs] at hr⟩
  | @cons w ws rest pl hFieldsLe splTail ih =>
    simp only [sourceWindowsReader, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨hdOut, mid1, hHdRead, tlOuts, mid2, hTlRead, hDone⟩ := hRead
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    obtain ⟨rfl, rfl⟩ := hDone
    obtain ⟨used1, _, finished1, hWordEq1, hFair1, hPass1, hOut1, hSetup1, hLim1, hClean1, hLen1, hValid1⟩ :=
      fieldShellPass_of_read (lo := lo) (hi := hi) rh cg .source s w outsGrp rowsGrp
        hTypedGrp hAccLen hArchive pl hFieldsLe hCov hHdRead
    have hCovMid : Draw.Covers (Fair.drop used1.length fair) 0 mid1 := by
      rw [hWordEq1] at hCov
      exact (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero, Nat.zero_add] using (Draw.covers_append.mp hCov).2)
    obtain ⟨used2, hMidEq, hFair2, hTrace2, hLen2, hValid2⟩ := ih hCovMid hTlRead
    refine ⟨used1 ++ used2, by rw [hWordEq1, hMidEq, List.append_assoc], ?_, ?_, ?_, ?_⟩
    · refine Draw.covers_append.mpr ⟨hFair1, ?_⟩
      simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp hFair2
    · change NarrowShellWindowQueueCm.Trace s (BandLowerDependenciesCm.bounds lo hi) (scheduledCap N .source)
        (w :: ws) (batch BandShellRequestsCm.input
          (decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts ++
            (canonShellList (N := N) (accepted outsGrp) m lo hi w.rational w.upper (parent w .source)
              (span w .source) (maxFields * scheduledCap N .source) false hdOut).filterMap id))
        fair (used1 ++ used2)
      rw [batch, List.flatMap_append]
      exact .next hPass1 hOut1 hSetup1 hLim1 hClean1 hFair1 hTrace2
    · change (decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts ++
          (canonShellList (N := N) (accepted outsGrp) m lo hi w.rational w.upper (parent w .source)
            (span w .source) (maxFields * scheduledCap N .source) false hdOut).filterMap id).length ≤
        (w :: ws).length * maxFields * scheduledCap N .source
      rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_mul]
      dsimp only [NarrowPacketGroupedPassCm.bulk] at hLen1
      omega
    · intro r hr
      change r ∈ decodeSourceWindowsReqs (N := N) (accepted outsGrp) m lo hi maxFields ws tlOuts ++
        (canonShellList (N := N) (accepted outsGrp) m lo hi w.rational w.upper (parent w .source)
          (span w .source) (maxFields * scheduledCap N .source) false hdOut).filterMap id at hr
      rcases List.mem_append.mp hr with hTl | hHd
      · obtain ⟨w', hw', hp', hv, ho⟩ := hValid2 r hTl
        exact ⟨w', List.mem_cons_of_mem _ hw', hp', hv, ho⟩
      · exact ⟨w, List.mem_cons_self, pl.wPrime, hValid1 r hHd⟩

/-! ### Section 3. 2-Slot-Shifted Probe Book `NarrowOddHistoryEvidenceCm.Ready` & Deterministic `stream` Match -/

/-- Padded `(m + 2)`-slot proposal repeating GroupedAux slot `0` (`none`) on slots `0, 1, 2`
and shifting `some j` to `some j.succ.succ` (matching `NarrowOddHistoryCallbackCm.shiftedBook`). -/
@[expose] def paddedGrpProposal {N n m : ℕ} (P : FieldSlot m → Proposal N n) :
    FieldSlot (m + 2) → Proposal N n
  | none => P none
  | some i => Fin.cases (P none) (fun j => Fin.cases (P none) (fun k => P (some k)) j) i

/-- Padded `(m + 2)`-slot probe book corresponding to `paddedGrpProposal P`. -/
@[expose] def paddedGrpBook {N n m : ℕ} {P : FieldSlot m → Proposal N n}
    (book : LateUniformProbeFamily.Tuple P) :
    LateUniformProbeFamily.Tuple (paddedGrpProposal P)
  | none => book none
  | some i => Fin.cases (book none) (fun j => Fin.cases (book none) (fun k => book (some k)) j) i

/-- Exact `Wave3GCompactProbeMount.encoded` identity for `shiftedBook (encoded P (some book))`. -/
theorem shiftedBook_eq_padded_encoded {N n m : ℕ} (P : FieldSlot m → Proposal N n)
    (book : LateUniformProbeFamily.Tuple P) :
    shiftedBook (Wave3GCompactProbeMount.encoded P (some book)) =
      Wave3GCompactProbeMount.encoded (paddedGrpProposal P) (some (paddedGrpBook book)) := by
  let first := BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (book none j))
  let tail : Fin m → T := fun k => BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (book (some k) j))
  have hEnc : Wave3GCompactProbeMount.encoded P (some book) =
      MixedProbeBooksCm.packet (BitTape.Probe.Cache.bank fun i => i.elim first tail) := by
    unfold Wave3GCompactProbeMount.encoded Wave3GCompactProbeBook.packed MixedProbeBooksCm.packet
    congr 3
  rw [hEnc]
  exact NarrowOddHistoryCallbackCm.shiftedBook_eq_encoded (paddedGrpProposal P) (paddedGrpBook book)
    first tail rfl rfl rfl (fun _ => rfl)

/-- Deterministic `NarrowOddCertificateSurveyCm.Item` for any archive `a` with `2 ≤ a.field ≤ m + 2`
against `paddedGrpProposal P` and `paddedGrpBook book`. -/
def shiftedItemOfArchive {N n m : ℕ} (P : FieldSlot m → Proposal N n)
    (book : LateUniformProbeFamily.Tuple P) (a : Archive) (hLo : 2 ≤ a.field) (hHi : a.field ≤ m + 2) :
    NarrowOddCertificateSurveyCm.Item :=
  let slot : FieldSlot (m + 2) := some ⟨a.field - 1, by omega⟩
  let job : CorrectedArchiveFrameCm.Request :=
    ⟨N, m + 2, fun _ => n, paddedGrpProposal P, paddedGrpBook book, a, slot, by
      change a.field = (a.field - 1) + 1; omega⟩
  let bnd := (Wave3GCRTParityRow.entries (CorrectedArchiveFrameCm.request job)).foldr
    (fun pe acc => max acc (Wave3GCRTParityLabels.code pe.1).size) 0
  ⟨job, bnd, fun pe hpe =>
    le_foldr_max (fun pe => (Wave3GCRTParityLabels.code pe.1).size) 0 _ pe hpe⟩

theorem shiftedItemOfArchive_raw {N n m : ℕ} (P : FieldSlot m → Proposal N n)
    (book : LateUniformProbeFamily.Tuple P) (a : Archive) (hLo : 2 ≤ a.field) (hHi : a.field ≤ m + 2) :
    (shiftedItemOfArchive P book a hLo hHi).raw = a := by rfl

theorem shiftedItemOfArchive_savedBook {N n m : ℕ} (P : FieldSlot m → Proposal N n)
    (book : LateUniformProbeFamily.Tuple P) (a : Archive) (hLo : 2 ≤ a.field) (hHi : a.field ≤ m + 2) :
    CorrectedArchiveBookMountCm.savedBook (shiftedItemOfArchive P book a hLo hHi).job =
      shiftedBook (Wave3GCompactProbeMount.encoded P (some book)) :=
  (shiftedBook_eq_padded_encoded P book).symm

/-- Construct `NarrowOddHistoryEvidenceCm.Ready (shiftedBook (encoded P (some book)))` for every
certificate `NarrowOddCertificateCommitCm.certificate src bulk` whose archives have `2 ≤ a.field ≤ m + 2`. -/
def shiftedBook_ready_of_field_bounds {N n m : ℕ} (P : FieldSlot m → Proposal N n)
    (book : LateUniformProbeFamily.Tuple P) (src : Archive) (bulk : List Archive)
    (hFields : ∀ a ∈ src :: bulk, 2 ≤ a.field ∧ a.field ≤ m + 2) :
    NarrowOddHistoryEvidenceCm.Ready
      (shiftedBook (Wave3GCompactProbeMount.encoded P (some book)))
      (NarrowOddCertificateCommitCm.certificate src bulk) := by
  let items : List NarrowOddCertificateSurveyCm.Item :=
    (src :: bulk).attach.map fun a =>
      shiftedItemOfArchive P book a.val (hFields a.val a.property).1 (hFields a.val a.property).2
  refine ⟨src, bulk, items, rfl, ?_, ?_⟩
  · unfold NarrowOddCertificateSurveyCm.archives items
    rw [List.map_map]
    simpa only [Function.comp_def, shiftedItemOfArchive_raw, id_eq, List.map_id] using
      List.attach_map_val (f := id) (l := src :: bulk)
  · intro it hit
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hit
    exact (shiftedItemOfArchive_savedBook P book a.val _ _).symm

/-! ### Section 4. Concrete Single-Band Execution & `ShiftedAdaptiveExec` → `TwoPassOddNarrowData` -/

theorem witnesses_from_es {w i : ℕ} {es : List BulkMarkedRadixCm.Entry} {r : Request} :
    ∃ hs : List Archive,
      (NarrowSourceRepliesCm.localReplies w es i r).map Prod.snd = hs.map (word ∘ Archive.tree) ∧
      (∀ a ∈ hs, PairedBandShellCm.Match r a) ∧
      (∀ a ∈ hs, ∃ e ∈ es, e.tag ∈ BandShellRequestsCm.labels r ∧ a = e.witness) := by
  let tickets := NarrowSourceRepliesCm.localReplies w es i r
  have build (ps : List BitTape.Row) (inside : ∀ p ∈ ps, p ∈ tickets) :
      ∃ hs : List Archive, ps.map Prod.snd = hs.map (word ∘ Archive.tree) ∧
        (∀ a ∈ hs, PairedBandShellCm.Match r a) ∧
        (∀ a ∈ hs, ∃ e ∈ es, e.tag ∈ BandShellRequestsCm.labels r ∧ a = e.witness) := by
    induction ps with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | cons p ps ih =>
      obtain ⟨e, he, tag, wordExact, matched⟩ := NarrowSourceRepliesCm.reply_entry (inside p List.mem_cons_self)
      obtain ⟨hs, out, good, fromEs⟩ := ih (fun q h => inside q (List.mem_cons_of_mem _ h))
      refine ⟨e.witness :: hs, congrArg₂ List.cons wordExact out, ?_, ?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with rfl | ht; exact matched; exact good a ht
      · intro a ha; rcases List.mem_cons.mp ha with rfl | ht; exact ⟨e, he, tag, rfl⟩; exact fromEs a ht
  exact build tickets (fun _ h => h)

/-- Deterministic per-source witness archive lists matching `NarrowSourceRepliesCm.localReplies`. -/
def canonWitnesses (w : ℕ) (es : List BulkMarkedRadixCm.Entry) :
    ℕ → List Request → List (List Archive)
  | _, [] => []
  | i, s :: ss =>
      (Classical.choose (witnesses_from_es (w := w) (i := i) (es := es) (r := s))) ::
        canonWitnesses w es (NarrowSourceRepliesFencesCm.lastTicket i s) ss

private theorem canonWitnesses_paired (w : ℕ) (es : List BulkMarkedRadixCm.Entry) :
    ∀ (i : ℕ) (ss : List Request) (idx : ℕ) (h1 : idx < ss.length)
      (h2 : idx < (canonWitnesses w es i ss).length),
      ∀ a ∈ (canonWitnesses w es i ss)[idx]'h2,
        ∃ e ∈ es, e.tag ∈ BandShellRequestsCm.labels (ss[idx]'h1) ∧ a = e.witness
  | _, [], _, h1, _, _, _ => nomatch h1
  | i, s :: _ss, 0, _, _, a, ha =>
      (Classical.choose_spec (witnesses_from_es (w := w) (i := i) (es := es) (r := s))).2.2 a ha
  | i, s :: ss, idx + 1, h1, h2, a, ha =>
      canonWitnesses_paired w es (NarrowSourceRepliesFencesCm.lastTicket i s) ss idx
        (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) a ha

private theorem exact_archive_paired (ss : List Request) (hs : List (List Archive)) (c : Certificate)
    (seen : some c ∈ NarrowOddHistoryEvidenceCm.options ss hs) :
    ∃ (idx : ℕ) (h1 : idx < ss.length) (h2 : idx < hs.length),
      NarrowOddLiveCommitCm.wanted (ss[idx]'h1) = NarrowOddLiveCommitCm.found (ss[idx]'h1) (hs[idx]'h2) ∧
      c = NarrowOddCertificateCommitCm.certificate (ss[idx]'h1).archive
        (NarrowOddLiveCommitCm.chosen (ss[idx]'h1) (hs[idx]'h2)) := by
  induction ss generalizing hs with
  | nil => cases seen
  | cons s tail ih =>
    cases hs with
    | nil => cases seen
    | cons hits rest =>
      rcases List.mem_cons.mp seen with head | later
      · by_cases enough : NarrowOddLiveCommitCm.wanted s = NarrowOddLiveCommitCm.found s hits
        · have same : c = NarrowOddCertificateCommitCm.certificate s.archive
              (NarrowOddLiveCommitCm.chosen s hits) := by
            simpa [NarrowOddHistoryEvidenceCm.options, NarrowOddHistoryEvidenceCm.proposal, enough] using head
          exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, enough, same⟩
        · simp [NarrowOddHistoryEvidenceCm.proposal, enough] at head
      · obtain ⟨idx, h1, h2, ready, same⟩ := ih rest later
        exact ⟨idx + 1, Nat.succ_lt_succ h1, Nat.succ_lt_succ h2, ready, same⟩

private theorem scanFits_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (source : Archive) (wanted : ℕ) :
    ∀ (s : NarrowOddHitSelectCm.Context) (hits : List Archive),
      NarrowOddLiveCommitCm.ScanFits M₁ source wanted s hits →
      NarrowOddLiveCommitCm.ScanFits M₂ source wanted s hits
  | _, [], _ => trivial
  | _, _ :: tl, ⟨h1, h2, h3, h4, h5, hRest⟩ =>
      ⟨h1.trans h, h2.trans h, h3.trans h, h4.trans h, h5.trans h, scanFits_mono h source wanted _ tl hRest⟩

private theorem collectFits_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (source : Archive) (wanted received : ℕ) :
    ∀ (rev sel : List Archive),
      NarrowOddCertificateCommitCm.CollectFits M₁ source wanted received rev sel →
      NarrowOddCertificateCommitCm.CollectFits M₂ source wanted received rev sel
  | _, [], _ => trivial
  | _, _ :: tl, ⟨h1, h2, h3, h4, hRest⟩ =>
      ⟨h1.trans h, h2.trans h, h3.trans h, h4.trans h, collectFits_mono h source wanted received _ tl hRest⟩

private theorem exists_scanFits (source : Archive) (wanted : ℕ) :
    ∀ (s : NarrowOddHitSelectCm.Context) (hits : List Archive),
      ∃ M, NarrowOddLiveCommitCm.ScanFits M source wanted s hits
  | _, [] => ⟨0, trivial⟩
  | s, a :: tl => by
    obtain ⟨M0, h0⟩ := exists_scanFits source wanted (NarrowOddHitSelectCm.after s a) tl
    let M := max M0 (max (NarrowOddLiveCommitCm.scanVisits ⟨a, s⟩)
      (max (width a.tree) (max (width (NarrowOddLiveCommitCm.header source wanted s))
        (max (width (NarrowOddLiveCommitCm.header source wanted (NarrowOddHitSelectCm.after s a)))
          (NarrowOddHitSelectCm.selected s a).length))))
    refine ⟨M, ?_, ?_, ?_, ?_, ?_, scanFits_mono (le_max_left _ _) _ _ _ _ h0⟩
    all_goals omega

private theorem exists_collectFits (source : Archive) (wanted received : ℕ) :
    ∀ (rev sel : List Archive),
      ∃ M, NarrowOddCertificateCommitCm.CollectFits M source wanted received rev sel
  | _, [] => ⟨0, trivial⟩
  | rev, a :: tl => by
    obtain ⟨M0, h0⟩ := exists_collectFits source wanted received (a :: rev) tl
    let M := max M0 (max 80 (max (width a.tree)
      (max (width (NarrowOddCertificateCommitCm.context source wanted received rev))
        (width (NarrowOddCertificateCommitCm.context source wanted received (a :: rev))))))
    refine ⟨M, ?_, ?_, ?_, ?_, collectFits_mono (le_max_left _ _) _ _ _ _ _ h0⟩
    all_goals omega

private theorem fits_mono {s : Request} {hs : List Archive} {M₁ M₂ W₁ W₂ S₁ S₂ B₁ B₂ : ℕ}
    (hM : M₁ ≤ M₂) (hW : W₁ ≤ W₂) (hS : S₁ ≤ S₂) (hB : B₁ ≤ B₂)
    (hf : NarrowOddSourceQueueCm.Fits s hs M₁ W₁ S₁ B₁) :
    NarrowOddSourceQueueCm.Fits s hs M₂ W₂ S₂ B₂ :=
  ⟨fun a ha => (hf.order a ha).trans hM,
   fun e he => (hf.prime e he).trans hW,
   scanFits_mono hS _ _ _ _ hf.scan,
   collectFits_mono hB _ _ _ _ _ hf.commit⟩

private theorem trace_mono {w b M₁ M₂ W₁ W₂ S₁ S₂ B₁ B₂ : ℕ} {es : List BulkMarkedRadixCm.Entry}
    (hM : M₁ ≤ M₂) (hW : W₁ ≤ W₂) (hS : S₁ ≤ S₂) (hB : B₁ ≤ B₂)
    {i : ℕ} {ss : List Request} {hss : List (List Archive)} {work : ℕ}
    (tr : NarrowOddSourceQueueCm.Trace w b M₁ W₁ S₁ B₁ es i ss hss work) :
    ∃ work', NarrowOddSourceQueueCm.Trace w b M₂ W₂ S₂ B₂ es i ss hss work' := by
  induction tr with
  | stop i => exact ⟨1, .stop i⟩
  | @step i s ss hs hss later exactHits fits tail ih =>
    obtain ⟨work', tr'⟩ := ih
    exact ⟨_, .step exactHits (fits_mono hM hW hS hB fits) tr'⟩

/-- Every `(w, b, es, ss)` admits an exact `NarrowOddSourceQueueCm.Trace` using `canonWitnesses`
with `1 ≤ OOrd` and every witness archive coming from `es`! -/
theorem exists_canon_sourceQueue_trace (w b : ℕ) (es : List BulkMarkedRadixCm.Entry) :
    ∀ (i : ℕ) (ss : List Request),
      ∃ OOrd WOrd SOrd BOrd work,
        1 ≤ OOrd ∧
        NarrowOddSourceQueueCm.Trace w b OOrd WOrd SOrd BOrd es i ss (canonWitnesses w es i ss) work ∧
        (∀ hs ∈ canonWitnesses w es i ss, ∀ a ∈ hs, ∃ e ∈ es, a = e.witness)
  | i, [] => ⟨1, 0, 0, 0, 1, le_rfl, .stop i, by simp [canonWitnesses]⟩
  | i, s :: ss => by
    let hs := Classical.choose (witnesses_from_es (w := w) (i := i) (es := es) (r := s))
    have hSpec := Classical.choose_spec (witnesses_from_es (w := w) (i := i) (es := es) (r := s))
    obtain ⟨O2, W2, S2, B2, _, hO2, hTr2, hFrom2⟩ :=
      exists_canon_sourceQueue_trace w b es (NarrowSourceRepliesFencesCm.lastTicket i s) ss
    let O1 := hs.foldr (fun a acc => max acc (NarrowAllHitChronologyCm.room a.tree)) 1
    let W1 := (NarrowOddSourceNeedCm.terms s).foldr (fun e acc => max acc e.1.size) 0
    obtain ⟨S1, hS1⟩ := exists_scanFits s.archive (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.start s) hs
    obtain ⟨B1, hB1⟩ := exists_collectFits s.archive (NarrowOddLiveCommitCm.wanted s)
      (NarrowOddLiveCommitCm.found s hs) [] (NarrowOddLiveCommitCm.chosen s hs)
    let O := max O1 O2; let W := max W1 W2; let S := max S1 S2; let B := max B1 B2
    have hFits1 : NarrowOddSourceQueueCm.Fits s hs O W S B :=
      ⟨fun a ha => (le_foldr_max (fun a : Archive => NarrowAllHitChronologyCm.room a.tree) 1 hs a ha).trans (le_max_left _ _),
       fun e he => (le_foldr_max (fun e : SparseParityRuns.Entry ℕ => e.1.size) 0 _ e he).trans (le_max_left _ _),
       scanFits_mono (le_max_left _ _) _ _ _ _ hS1,
       collectFits_mono (le_max_left _ _) _ _ _ _ _ hB1⟩
    obtain ⟨_, hTr2'⟩ := trace_mono (le_max_right O1 O2) (le_max_right W1 W2)
      (le_max_right S1 S2) (le_max_right B1 B2) hTr2
    refine ⟨O, W, S, B, _, hO2.trans (le_max_right _ _), .step hSpec.1 hFits1 hTr2', ?_⟩
    intro h hh a ha
    rcases List.mem_cons.mp hh with rfl | htl
    · exact let ⟨e, he, _, hEq⟩ := hSpec.2.2 a ha; ⟨e, he, hEq⟩
    · exact hFrom2 h htl a ha

/-- Extract `(source, bulk)` from `NarrowOddHistoryEvidenceCm.options srcReqs hs` deterministically. -/
private def slotMulti (srcReqs : List Request) (hs : List (List Archive)) : Option Certificate → List Multi
  | none => []
  | some c =>
      if h : some c ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs then
        let ex := exact_archive_paired srcReqs hs c h
        let idx := ex.choose
        let h1 := ex.choose_spec.choose
        let h2 := ex.choose_spec.choose_spec.choose
        let s := srcReqs[idx]'h1
        let hits := hs[idx]'h2
        [⟨s.archive, NarrowOddLiveCommitCm.chosen s hits⟩]
      else []

private def slotItems {N n m : ℕ} (P : FieldSlot m → Proposal N n)
    (book : LateUniformProbeFamily.Tuple P)
    (srcReqs : List Request) (hs : List (List Archive)) (opt : Option Certificate) :
    List NarrowOddCertificateSurveyCm.Item :=
  (slotMulti srcReqs hs opt).flatMap fun mu =>
    if h : ∀ a ∈ mu.archives, 2 ≤ a.field ∧ a.field ≤ m + 2 then
      (shiftedBook_ready_of_field_bounds P book mu.source mu.bulk h).selected
    else []

private def mkSourceJobs {w fields upper : ℕ} (src : List Request)
    (field : ∀ r ∈ src, r.archive.field ≤ fields) (range : ∀ r ∈ src, r.upper ≤ upper)
    (fit : BulkJoinRadixWidthCm.keyBits fields upper ≤ w) : List NarrowSourceTicketBatchCm.Report :=
  src.attach.map (fun r => BulkJoinRadixWidthCm.sourceReport r.val fields upper w
    (field r.val r.property) (range r.val r.property) fit)

private def mkBulkJobs {w fields upper : ℕ} (bulk : List Request)
    (field : ∀ r ∈ bulk, r.archive.field ≤ fields) (range : ∀ r ∈ bulk, r.upper ≤ upper)
    (fit : BulkJoinRadixWidthCm.keyBits fields upper ≤ w) : List BulkMarkedReportBatchCm.Report :=
  bulk.attach.map (fun r => BulkJoinRadixWidthCm.bulkReport r.val fields upper w
    (field r.val r.property) (range r.val r.property) fit)

private theorem mkSourceJobs_frames {w fields upper : ℕ} (src : List Request)
    (field : ∀ r ∈ src, r.archive.field ≤ fields) (range : ∀ r ∈ src, r.upper ≤ upper)
    (fit : BulkJoinRadixWidthCm.keyBits fields upper ≤ w) :
    batch (fun r => BandShellRequestsCm.input r.shell) (mkSourceJobs src field range fit) =
      batch BandShellRequestsCm.input src := by
  simp [mkSourceJobs, BulkJoinRadixWidthCm.sourceReport, batch, List.flatMap_map]

private theorem mkBulkJobs_frames {w fields upper : ℕ} (bulk : List Request)
    (field : ∀ r ∈ bulk, r.archive.field ≤ fields) (range : ∀ r ∈ bulk, r.upper ≤ upper)
    (fit : BulkJoinRadixWidthCm.keyBits fields upper ≤ w) :
    batch BulkMarkedReportBatchCm.input (mkBulkJobs bulk field range fit) =
      batch BandShellRequestsCm.input bulk := by
  simp [mkBulkJobs, BulkJoinRadixWidthCm.bulkReport, BulkMarkedReportBatchCm.input, batch,
    List.flatMap_map]

/-- Canonical deterministic post-shell `BandReadOut` assembler matching `SingleBandConcreteInput`! -/
def assembleShiftedBandReadOut {N nGrp m : ℕ}
    (P : FieldSlot m → Proposal N nGrp) (book : LateUniformProbeFamily.Tuple P)
    (acc : List (Accepted nGrp)) (bandJob : Job) (main : List (Record N)) (past front : List Public)
    (maxSrcFields maxEvFields maxOdFields : ℕ)
    (hKeyFit : BulkJoinRadixWidthCm.keyBits (m + 2) bandJob.band.upper ≤ NarrowHistoryWidthMountCm.width N)
    (srcLists : List (List Cell)) (evCells odCells : List Cell) : BandReadOut :=
  let req := HistoryOpenedBandCm.requests bandJob main past front
  let ps := BandDemandTargetMountCm.keys req
  let ws := BandTargetWindowFramesCm.windows bandJob.band ps
  let wNum := NarrowHistoryWidthMountCm.width N
  let lo := bandJob.band.lower; let hi := bandJob.band.upper
  let blk := NarrowBandContextWireCm.bulk bandJob.band
  let srcReqs := decodeSourceWindowsReqs (N := N) acc m lo hi maxSrcFields ws srcLists
  let evReqs := (canonShellList (N := N) acc m lo hi blk.rational blk.upper
    (parent blk .evenBulk) (span blk .evenBulk) (maxEvFields * scheduledCap N .evenBulk) true evCells).filterMap id
  let odReqs := (canonShellList (N := N) acc m lo hi blk.rational blk.upper
    (parent blk .oddBulk) (span blk .oddBulk) (maxOdFields * scheduledCap N .oddBulk) true odCells).filterMap id
  let ordReqs := odReqs ++ evReqs
  let ordReports : List BulkMarkedReportBatchCm.Report :=
    if h : (∀ r ∈ ordReqs, r.archive.field ≤ m + 2) ∧ (∀ r ∈ ordReqs, r.upper ≤ hi) then
      mkBulkJobs (w := wNum) ordReqs h.1 h.2 hKeyFit
    else []
  let hs := canonWitnesses wNum (BulkMarkedBatchJoinCm.entries ordReports) 0 srcReqs
  let cs := NarrowOddHistoryEvidenceCm.options srcReqs hs
  let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
  { certs := NarrowOddHistoryEvidenceCm.readable slots
    bandReport := slots.map Option.isSome
    multis := slots.flatMap (slotMulti srcReqs hs)
    items := slots.flatMap (slotItems P book srcReqs hs) }

/-- Exact commit-queue trace writing `(rows (slots.flatMap slotItems))` and `(certificates (slots.flatMap slotMulti))`! -/
private theorem trace_of_slots_items {N nGrp m : ℕ}
    (P : FieldSlot m → Proposal N nGrp) (book : LateUniformProbeFamily.Tuple P)
    (srcReqs : List Request) (hs : List (List Archive)) :
    ∀ (slots : List (Option Certificate)) (old : List Public) (keys : List Cell),
      (∀ c, some c ∈ slots → some c ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs) →
      (∀ o ∈ slots, ∀ mu ∈ slotMulti srcReqs hs o, ∀ a ∈ mu.archives, 2 ≤ a.field ∧ a.field ≤ m + 2) →
      ∃ work, NarrowOddTargetCommitQueueCm.Trace
        (shiftedBook (Wave3GCompactProbeMount.encoded P (some book)))
        (NarrowOddHistoryEvidenceCm.readable slots)
        (CorrectedArchiveLedgerAppendCm.stream old).reverse
        (CorrectedArchiveLedgerAppendCm.stream (old ++ NarrowOddCertificateSurveyCm.rows
          (slots.flatMap (slotItems P book srcReqs hs)))).reverse
        keys
        ((certificates (slots.flatMap (slotMulti srcReqs hs))).reverse ++ keys)
        work
  | [], old, keys, _, _ =>
      ⟨0, by
        simp only [NarrowOddHistoryEvidenceCm.readable, List.map_nil, List.flatMap_nil,
          NarrowOddCertificateSurveyCm.rows, List.append_nil, certificates,
          PrivateCompletionDictionaryCm.frames, batch, List.reverse_nil, List.nil_append]
        exact .done _ _⟩
  | none :: rest, old, keys, hInCs, hFields => by
      obtain ⟨wRest, hRest⟩ := trace_of_slots_items P book srcReqs hs rest old keys
        (fun c hc => hInCs c (List.mem_cons_of_mem _ hc))
        (fun o ho => hFields o (List.mem_cons_of_mem _ ho))
      refine ⟨NarrowOddTargetCommitQueueCm.fee T.nil 5 + 2 + wRest, ?_⟩
      simpa only [NarrowOddHistoryEvidenceCm.readable, List.map_cons, NarrowOddTargetRowsCm.raw,
        Option.map_none, Option.getD_none, List.flatMap_cons, slotItems, slotMulti, List.flatMap_nil,
        List.nil_append] using NarrowOddTargetCommitQueueCm.Trace.next (.miss _ _) hRest
  | some c :: rest, old, keys, hInCs, hFields => by
      have hcIn := hInCs c List.mem_cons_self
      let ex := exact_archive_paired srcReqs hs c hcIn
      let idx := ex.choose
      let h1 := ex.choose_spec.choose
      let h2 := ex.choose_spec.choose_spec.choose
      let sReq := srcReqs[idx]'h1
      let hits := hs[idx]'h2
      let mu : Multi := ⟨sReq.archive, NarrowOddLiveCommitCm.chosen sReq hits⟩
      have hMuMem : mu ∈ slotMulti srcReqs hs (some c) := by
        simp only [slotMulti, dite_eq_left hcIn, List.mem_singleton]; rfl
      have hMuCert : c = NarrowOddCertificateCommitCm.certificate mu.source mu.bulk :=
        ex.choose_spec.choose_spec.choose_spec.2
      have hF : ∀ a ∈ mu.archives, 2 ≤ a.field ∧ a.field ≤ m + 2 :=
        hFields (some c) List.mem_cons_self mu hMuMem
      let r := shiftedBook_ready_of_field_bounds P book mu.source mu.bulk hF
      have hHit : NarrowOddTargetCommitQueueCm.Commits
          (shiftedBook (Wave3GCompactProbeMount.encoded P (some book)))
          (NarrowOddTargetRowsCm.raw (some c))
          (CorrectedArchiveLedgerAppendCm.stream old).reverse
          (CorrectedArchiveLedgerAppendCm.stream (old ++ NarrowOddCertificateSurveyCm.rows r.selected)).reverse
          keys ((segment (PrivateCompletionDictionaryCm.record c)).reverse ++ keys)
          (NarrowOddLedgerCommitCm.price c (shiftedBook (Wave3GCompactProbeMount.encoded P (some book))) r.selected) := by
        have one := NarrowOddTargetCommitQueueCm.Commits.hit r.source r.bulk r.selected old keys
          r.exactArchives r.resident
        change NarrowOddTargetCommitQueueCm.Commits _ (PrivateCompletionDictionaryCm.record c) _ _ _ _ _
        rw [hMuCert]
        exact one
      obtain ⟨wRest, hRest⟩ := trace_of_slots_items P book srcReqs hs rest
        (old ++ NarrowOddCertificateSurveyCm.rows r.selected)
        ((segment (PrivateCompletionDictionaryCm.record c)).reverse ++ keys)
        (fun c' hc' => hInCs c' (List.mem_cons_of_mem _ hc'))
        (fun o ho => hFields o (List.mem_cons_of_mem _ ho))
      have hSlotItemsEq : slotItems P book srcReqs hs (some c) = r.selected := by
        simp only [slotItems, slotMulti, dite_eq_left hcIn, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        exact dite_eq_left hF
      have hSlotMultiEq : slotMulti srcReqs hs (some c) = [mu] := by
        simp only [slotMulti, dite_eq_left hcIn]; rfl
      have hRowsAssoc : old ++ NarrowOddCertificateSurveyCm.rows r.selected ++
            NarrowOddCertificateSurveyCm.rows (rest.flatMap (slotItems P book srcReqs hs)) =
          old ++ NarrowOddCertificateSurveyCm.rows ((some c :: rest).flatMap (slotItems P book srcReqs hs)) := by
        simp only [List.flatMap_cons, hSlotItemsEq, NarrowOddCertificateSurveyCm.rows, List.map_append,
          List.append_assoc]
      have hKeysAssoc : (certificates (rest.flatMap (slotMulti srcReqs hs))).reverse ++
            ((segment (PrivateCompletionDictionaryCm.record c)).reverse ++ keys) =
          (certificates ((some c :: rest).flatMap (slotMulti srcReqs hs))).reverse ++ keys := by
        simp only [List.flatMap_cons, hSlotMultiEq, List.singleton_append, certificates,
          PrivateCompletionDictionaryCm.frames, List.map_cons, batch, List.flatMap_cons,
          List.reverse_append, List.append_assoc]
        have hMC : mu.certificate = c := hMuCert.symm
        rw [hMC]
      rw [hRowsAssoc, hKeysAssoc] at hRest
      exact ⟨_, .next hHit hRest⟩

/-- Execute `NarrowOddHistoryCallbackCm.fixed true` directly from a `SingleBandConcreteInput`
and an explicit `NarrowOddTargetCommitQueueCm.Trace` writing `newPub` and `nextKeys`! -/
private theorem callback_exec_of_commit_trace {N : ℕ}
    (b : SingleBandConcreteInput N)
    (newPub : List Public) (nextKeys : List Cell) (commitWork : ℕ)
    (hCommitTrace :
      let req := HistoryOpenedBandCm.requests b.bandJob b.main b.past b.front
      let ps := BandDemandTargetMountCm.keys req
      let cs := NarrowOddHistoryEvidenceCm.options (b.srcReports.map NarrowSourceTicketBatchCm.Report.shell) b.hs
      let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
      NarrowOddTargetCommitQueueCm.Trace (shiftedBook b.grpBook) (NarrowOddHistoryEvidenceCm.readable slots)
        (CorrectedArchiveLedgerAppendCm.stream []).reverse
        (CorrectedArchiveLedgerAppendCm.stream newPub).reverse b.laterKeys nextKeys commitWork) :
    let raw := HistoryOpenedBandCm.state b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
      b.firstKeys b.laterKeys b.provenance b.beforeMiss
    let before := HistoryDemandEmitCm.surveyState raw [] []
    let info := HistoryOpenedBandCm.metadata b.bandJob b.main b.past b.front
    let req := HistoryOpenedBandCm.requests b.bandJob b.main b.past b.front
    let ps := BandDemandTargetMountCm.keys req
    let cs := NarrowOddHistoryEvidenceCm.options (b.srcReports.map NarrowSourceTicketBatchCm.Report.shell) b.hs
    let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
    ∃ work,
      (NarrowOddHistoryCallbackCm.fixed true).Exec before
        (HistoryDemandEmitCm.surveyState
          (HistoryBandRollCm.returned b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
            newPub b.firstKeys nextKeys b.provenance (tape (num info.u)) (Emit.stream info.u req 0)
            (b.beforeMiss || NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots)))
          [] [])
        b.coins work := by
  intro raw before info req ps cs slots
  let w := AnchorBandBody.codeWidth req
  let wNum := NarrowHistoryWidthMountCm.width N
  let sourceReqs := b.srcReports.map NarrowSourceTicketBatchCm.Report.shell
  let latest := HistoryDemandEmitCm.install raw (tape (num info.u)) (Emit.stream info.u req 0)
  let q := BandDemandTargetMountCm.bank (HistoryOpenedBandCm.cascade b.c b.bandJob b.main b.past b.front)
    (CorrectedBandTargetQueueCm.input b.s b.is (BandTargetWindowFramesCm.windows b.bandJob.band ps) [])
    (BandTargetWindowFramesCm.suffix b.bandJob.band) [] []
  let hAfterHist := HistoryBandTargetsCm.withQueue (HistoryDemandEmitCm.surveyState latest [] []) q
  let fullBulk := NarrowBulkJoinInputCm.before wNum b.ordReports sourceReqs []
  let armed := NarrowHistoryDenseSearchCm.armed hAfterHist b.s fullBulk w ps [] b.laterKeys b.beforeMiss
  let UOrd := Wave3GConcreteGoldenOddNarrowBandExecCm.sourceFencesCap wNum sourceReqs b.hSpanFit
  let MOrd := Wave3GConcreteGoldenOddNarrowBandExecCm.ordReportCap wNum b.ordReports
  obtain ⟨d₁, hSources⟩ := NarrowOddOrdinarySupplyCm.reached wNum b.bOrd MOrd UOrd
    b.OOrd b.WOrd b.SOrd b.BOrd b.ordReports sourceReqs [] b.hSrcTrace b.hSpanFit
    (Wave3GConcreteGoldenOddNarrowBandExecCm.sourceFencesCap_fits wNum sourceReqs b.hSpanFit)
    (Wave3GConcreteGoldenOddNarrowBandExecCm.ordReportCap_fits wNum b.ordReports b.hOrdWidth)
    b.hQueryFitOrd b.hEntryFitOrd b.hONonzero
  let x₁ := NarrowOddOrdinarySupplyCm.initial fullBulk []
  let done₁ := NarrowOddOrdinarySupplyCm.stopped
    (NarrowOddOrdinarySupplyCm.nativeState
      (BulkMarkedBatchJoinCm.done wNum b.ordReports (sourceReqs.flatMap BandShellRequestsCm.labels))
      (Walk.place [] (.pair (num (NarrowSourceRepliesFencesCm.span sourceReqs)) (num wNum)) []) [])
  let y₁ := NarrowOddOrdinarySupplyCm.initial done₁ ((batch id (NarrowOddSourceQueueCm.certs sourceReqs b.hs)).reverse ++ [])
  let hIssued := NarrowBandTargetFencesCm.reached w ps
  let x₂ := NarrowBandTargetFencesCm.start w ps
  let y₂ := NarrowBandTargetFencesCm.done w ps
  let denseJobs := Wave3GConcreteGoldenOddNarrowBandExecCm.mkDenseJobs w cs b.hCertKeysFit
  let bDense := Wave3GConcreteGoldenOddNarrowBandExecCm.denseByteCap cs ps
  let MDense := Wave3GConcreteGoldenOddNarrowBandExecCm.denseRowCap denseJobs
  have hDenseFrames : NarrowOddSourceQueueCm.certs sourceReqs b.hs = denseJobs.map NarrowOddTargetRowsCm.input := by
    rw [Wave3GConcreteGoldenOddNarrowBandExecCm.mkDenseJobs_map_input, NarrowOddHistoryEvidenceCm.source_frames]
  have hDemFits := NarrowBandWindowRequestsCm.demand_fits req
  have hDenseCerts : denseJobs.map NarrowOddTargetRowsCm.Job.certificate = cs :=
    Wave3GConcreteGoldenOddNarrowBandExecCm.mkDenseJobs_map_cert w cs b.hCertKeysFit
  have hEntryDense : ∀ r ∈ NarrowOddTargetRowsCm.rows (denseJobs.map NarrowOddTargetRowsCm.Job.certificate),
      r.1 < 2 ^ w ∧ r.2.length ≤ bDense := by
    rw [hDenseCerts]; intro r hr
    refine ⟨?_, (Wave3GConcreteGoldenOddNarrowBandExecCm.denseByteCap_fits cs ps).1 r hr⟩
    obtain ⟨cOpt, hcMem, hcNum⟩ := List.mem_filterMap.mp hr
    cases cOpt with
    | none => simp [NarrowOddTargetRowsCm.numbered] at hcNum
    | some cert =>
      simp only [NarrowOddTargetRowsCm.numbered, Option.map_some, Option.some.injEq] at hcNum
      subst hcNum; exact b.hCertKeysFit (some cert) hcMem
  have hDenseFit : ∀ t ∈ NarrowOddTargetLookupCm.slots (denseJobs.map NarrowOddTargetRowsCm.Job.certificate) ps,
      width (t.getD .nil) ≤ bDense := by
    rw [hDenseCerts]; exact (Wave3GConcreteGoldenOddNarrowBandExecCm.denseByteCap_fits cs ps).2
  obtain ⟨d₃, hDenseRaw⟩ := NarrowOddTargetDenseSupplyCm.reached w bDense MDense denseJobs
    (NarrowOddSourceQueueCm.certs sourceReqs b.hs) ps hDenseFrames
    (Wave3GConcreteGoldenOddNarrowBandExecCm.denseRowCap_fits w denseJobs
      (Wave3GConcreteGoldenOddNarrowBandExecCm.mkDenseJobs_width w cs b.hCertKeysFit))
    hDemFits.2 hDemFits.1 hEntryDense hDenseFit
  have hDense : NarrowOddTargetDenseSupplyCm.block.Exec
      (NarrowOddTargetDenseSupplyCm.initial w ps (NarrowOddSourceQueueCm.certs sourceReqs b.hs))
      (NarrowOddTargetDenseSupplyCm.final w cs ps) d₃ := by rwa [hDenseCerts] at hDenseRaw
  let x₃ := NarrowOddTargetDenseSupplyCm.initial w ps (NarrowOddSourceQueueCm.certs sourceReqs b.hs)
  let y₃ := NarrowOddTargetDenseSupplyCm.final w cs ps
  obtain ⟨hWrites, _⟩ := Wave3GConcreteGoldenOddNarrowReachCm.singleBand_commit_trace_exec
    b.grpBook slots b.beforeMiss hCommitTrace
  let x₄ := NarrowOddTargetCommitQueueCm.state (shiftedBook b.grpBook)
    (batch id (NarrowOddHistoryEvidenceCm.readable slots))
    (CorrectedArchiveLedgerAppendCm.stream []).reverse b.laterKeys b.beforeMiss
  let y₄ := NarrowOddTargetCommitQueueCm.state (shiftedBook b.grpBook) []
    (CorrectedArchiveLedgerAppendCm.stream newPub).reverse nextKeys
    (b.beforeMiss || (true && NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots)))
  let m₀ := Block.fill NarrowOddHistoryCallbackCm.Extra armed
  let m₁ := NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.sourceLink
    (NarrowOddHistoryCallbackCm.setSeed m₀) y₁
  let m₂ := NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.fenceLink m₁ y₂
  let m₃ := NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.denseLink m₂ y₃
  let m₃' := NarrowOddHistoryCallbackCm.setShiftedBook m₃ b.grpBook
  let settled := NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.queueLink m₃' y₄
  have hSourceState : ∀ i, x₁ i = NarrowOddHistoryCallbackCm.sourceLink.get
      (NarrowOddHistoryCallbackCm.setSeed m₀) i := by
    intro i
    cases i with
    | inl p =>
      have hne : NarrowOddHistoryCallbackCm.sourcePort (.inl p) ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
      simp only [Link.get, NarrowOddHistoryCallbackCm.sourceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.setSeed, m₀, Block.fill, hne, ite_false]
      rfl
    | inr p =>
      simp only [Link.get, NarrowOddHistoryCallbackCm.sourceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.sourcePort, NarrowOddHistoryCallbackCm.setSeed,
        NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
      rcases p with (p | (p | (p | u)))
      · rcases p with (p | p)
        · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
            NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, BulkMatchedSelectCm.bank, Merge.setup, Merge.bank]
        · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
            NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, BulkMatchedSelectCm.bank, Merge.setup]
      · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
          NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, Walk.place, Walk.bank, TreeIO.tape, TreeIO.word, BitTape.bits]
      · cases p <;> simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
          NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank, Walk.bank]
      · cases u; simp [x₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
          NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank]
  have hOldReqM₁ : m₁ NarrowOddHistoryCallbackCm.oldRequests = Lookup.requests w ps.zipIdx := by
    have hS : NarrowOddHistoryCallbackCm.sourceLink.fromSlot NarrowOddHistoryCallbackCm.oldRequests = none :=
      sourceLink_fromSlot_none
        (fun q h => by
          have h1 := Sum.inl.inj h
          simp [NarrowHistoryBulkInputCm.bulkAt, NarrowBandWindowRequestMountCm.queryAt,
            NarrowBandPairSupplyReadyCm.queryAt] at h1)
        (fun _ => by nofun)
    have hSeed : NarrowOddHistoryCallbackCm.oldRequests ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
    simp only [m₁, NarrowOddHistoryCallbackCm.install, hS, NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false]; rfl
  have hFencesState : ∀ i, x₂ i = NarrowOddHistoryCallbackCm.fenceLink.get m₁ i := by
    intro i
    cases i with
    | requests => exact hOldReqM₁.symm
    | source =>
      have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inr (.inr (.inl .source))))) (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get,
        NarrowOddHistoryCallbackCm.fenceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.fencePort, m₁, NarrowOddHistoryCallbackCm.install, hS,
        NarrowOddHistoryCallbackCm.setSeed, NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
    | scratch =>
      have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inr (.inr (.inl .scratch))))) (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get,
        NarrowOddHistoryCallbackCm.fenceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.fencePort, m₁, NarrowOddHistoryCallbackCm.install, hS,
        NarrowOddHistoryCallbackCm.setSeed, NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
    | reversed =>
      have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inr (.inr (.inl .reversed))))) (fun _ => by nofun) (fun _ => by nofun)
      simp [x₂, NarrowBandTargetFencesCm.start, NarrowBandTargetFencesCm.bank, Link.get,
        NarrowOddHistoryCallbackCm.fenceLink, ExpandedRadixRecoveryCm.injection,
        NarrowOddHistoryCallbackCm.fencePort, m₁, NarrowOddHistoryCallbackCm.install, hS,
        NarrowOddHistoryCallbackCm.setSeed, NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
    | output =>
      have hS := sourceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
        (fun _ => by rw [densePort_fenceAt]; nofun) (fun _ => by rw [densePort_fenceAt]; nofun)
      change [] = m₁ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
      dsimp only [m₁]; rw [NarrowOddHistoryCallbackCm.install, hS]
      simp only [NarrowOddHistoryCallbackCm.setSeed, densePort_fenceAt,
        NarrowOddHistoryCallbackCm.chronoContext, m₀, Block.fill]
      rw [ite_eq_right (by nofun)]
  have hDenseState : ∀ i, x₃ i = NarrowOddHistoryCallbackCm.denseLink.get m₂ i := by
    intro i
    by_cases hJ : i = NarrowOddTargetDenseSupplyCm.journalAt
    · subst hJ
      have hF := fenceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.sourceLog)
        (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
      have hS := NarrowOddHistoryCallbackCm.sourceLink.forward NarrowOddOrdinarySupplyCm.certificateAt
        NarrowOddHistoryCallbackCm.sourceLog rfl
      change (batch id (NarrowOddSourceQueueCm.certs sourceReqs b.hs)).reverse =
        m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.journalAt)
      simp only [NarrowOddHistoryCallbackCm.densePort, ite_true, m₂, NarrowOddHistoryCallbackCm.install,
        hF, m₁, hS, y₁, NarrowOddOrdinarySupplyCm.initial, NarrowOddOrdinarySupplyCm.bank,
        NarrowOddOrdinarySupplyCm.certificateAt, NarrowOddSourceLapCm.state, NarrowOddSourceLapCm.bank,
        NarrowOddSourceLapCm.journalAt, Sum.elim_inr, List.append_nil]
    · by_cases hR : i = NarrowOddTargetDenseSupplyCm.requestAt
      · subst hR
        have hF := NarrowOddHistoryCallbackCm.fenceLink.forward .requests NarrowOddHistoryCallbackCm.oldRequests rfl
        have hne1 : NarrowOddTargetDenseSupplyCm.requestAt ≠ NarrowOddTargetDenseSupplyCm.journalAt := by nofun
        change Lookup.requests w ps.zipIdx = m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.requestAt)
        simp only [NarrowOddHistoryCallbackCm.densePort, hne1, ite_false, ite_true, m₂,
          NarrowOddHistoryCallbackCm.install, hF, y₂, NarrowBandTargetFencesCm.done, NarrowBandTargetFencesCm.bank]
      · by_cases hW : i = NarrowOddTargetDenseSupplyCm.widthAt
        · subst hW
          have hF := fenceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.oldWidth)
            (by simp [NarrowOddHistoryCallbackCm.oldWidth, NarrowOddHistoryCallbackCm.oldRequests,
              NarrowHistoryDensePortsCm.pairCtxAt, NarrowHistoryDensePortsCm.pairCtx,
              NarrowBandWindowRequestMountCm.queryAt, NarrowBandPairSupplyReadyCm.queryAt])
            (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
          have hS := sourceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.oldWidth)
            (fun q h => by
              have h1 := Sum.inl.inj h
              simp [NarrowHistoryDensePortsCm.pairCtxAt, NarrowHistoryDensePortsCm.pairCtx,
                NarrowHistoryBulkInputCm.bulkAt] at h1) (fun _ => by nofun)
          have hSeed : NarrowOddHistoryCallbackCm.oldWidth ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
          have hne1 : NarrowOddTargetDenseSupplyCm.widthAt ≠ NarrowOddTargetDenseSupplyCm.journalAt := by nofun
          have hne2 : NarrowOddTargetDenseSupplyCm.widthAt ≠ NarrowOddTargetDenseSupplyCm.requestAt := by nofun
          change tape (num w) = m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.widthAt)
          simp only [NarrowOddHistoryCallbackCm.densePort, hne1, hne2, ite_false, ite_true, m₂,
            NarrowOddHistoryCallbackCm.install, hF, m₁, hS, NarrowOddHistoryCallbackCm.setSeed, hSeed]; rfl
        · by_cases hFe : i = NarrowOddTargetDenseSupplyCm.fenceAt
          · subst hFe
            have hF := NarrowOddHistoryCallbackCm.fenceLink.forward .output
              (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt) rfl
            change NarrowBandTargetDenseMountCm.targetFences w ps =
              m₂ (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.fenceAt)
            simp only [m₂, NarrowOddHistoryCallbackCm.install, hF, y₂,
              NarrowBandTargetFencesCm.done, NarrowBandTargetFencesCm.bank]
          · have hPort : NarrowOddHistoryCallbackCm.densePort i = .inr (.inr (.inl i)) := by
              simp [NarrowOddHistoryCallbackCm.densePort, hJ, hR, hW]
            have hF := fenceLink_fromSlot_none (p := .inr (.inr (.inl i))) (by nofun)
              (fun h => by rw [densePort_fenceAt] at h; exact hFe (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))
              (fun _ => by nofun)
            have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inl i))) (fun _ => by nofun) (fun _ => by nofun)
            have hSeed : (.inr (.inr (.inl i)) : NarrowOddHistoryCallbackCm.Tape) ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
            change x₃ i = m₂ (NarrowOddHistoryCallbackCm.densePort i)
            rw [hPort]
            simp only [m₂, NarrowOddHistoryCallbackCm.install, hF, m₁, hS,
              NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false, m₀, Block.fill]
            rcases i with (i | ((i | i) | ((i | i) | i) | u))
            · cases i <;> first | rfl | exact (hW rfl).elim
            · cases i <;> first | rfl | exact (hR rfl).elim
            · cases i <;> rfl
            · cases i <;> first | rfl | exact (hFe rfl).elim
            · cases i <;> rfl
            · cases i <;> rfl
            · cases u; exact (hJ rfl).elim
  have hBookRead : m₃ (.inl (.inl (NarrowHistoryDensePortsCm.historySetup CompactSourcePlanCm.bookPort))) =
      tape b.grpBook := by
    dsimp only [m₃, m₂, m₁, m₀]; rw [beforeShift_history_eq]; exact b.hBookPort
  have hShiftBlank : ∀ i : Pair.Port, m₃ (NarrowOddHistoryCallbackCm.shiftPort i) = [] := by
    intro i
    have hD := denseLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.shiftPort i) (by nofun) (by nofun) (by nofun) (fun _ => by nofun)
    have hF := fenceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.shiftPort i) (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
    have hS := sourceLink_fromSlot_none (p := NarrowOddHistoryCallbackCm.shiftPort i) (fun _ => by nofun) (fun _ => by nofun)
    have hSeed : NarrowOddHistoryCallbackCm.shiftPort i ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
    dsimp only [m₃, m₂, m₁]
    rw [NarrowOddHistoryCallbackCm.install, hD, NarrowOddHistoryCallbackCm.install, hF,
      NarrowOddHistoryCallbackCm.install, hS]
    simp only [NarrowOddHistoryCallbackCm.setSeed, hSeed, ite_false]; rfl
  have hQueueState : ∀ i, x₄ i = NarrowOddHistoryCallbackCm.queueLink.get m₃' i := by
    intro i
    by_cases hIn : i = NarrowOddTargetCommitQueueCm.inputPort
    · subst hIn
      have hShiftNone : NarrowOddHistoryCallbackCm.shiftLink.fromSlot
          (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.outputAt) = none := by
        cases h : NarrowOddHistoryCallbackCm.shiftLink.fromSlot _ with
        | none => rfl
        | some j =>
          have hb := Option.some.inj (NarrowOddHistoryCallbackCm.shiftLink.backward _ j h)
          rw [densePort_outputAt] at hb; cases hb
      have hD := NarrowOddHistoryCallbackCm.denseLink.forward NarrowOddTargetDenseSupplyCm.outputAt
        (NarrowOddHistoryCallbackCm.densePort NarrowOddTargetDenseSupplyCm.outputAt) rfl
      change batch id (NarrowOddHistoryEvidenceCm.readable slots) =
        m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.inputPort)
      simp only [NarrowOddHistoryCallbackCm.queuePort, ite_true, m₃', NarrowOddHistoryCallbackCm.setShiftedBook,
        hShiftNone, m₃, NarrowOddHistoryCallbackCm.install, hD]
      exact (NarrowOddHistoryEvidenceCm.target_frames w cs ps).symm
    · by_cases hBk : i = NarrowOddTargetCommitQueueCm.bookPort
      · subst hBk
        have hne : NarrowOddTargetCommitQueueCm.bookPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
        change tape (shiftedBook b.grpBook) =
          m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.bookPort)
        simp only [NarrowOddHistoryCallbackCm.queuePort, hne, ite_false, ite_true]
        exact (NarrowOddHistoryCallbackCm.setShiftedBook_bookScratch m₃ b.grpBook).symm
      · by_cases hLg : i = NarrowOddTargetCommitQueueCm.ledgerPort
        · subst hLg
          have hne1 : NarrowOddTargetCommitQueueCm.ledgerPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
          have hne2 : NarrowOddTargetCommitQueueCm.ledgerPort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
          change (CorrectedArchiveLedgerAppendCm.stream []).reverse =
            m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.ledgerPort)
          simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, ite_false, ite_true, m₃',
            NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]; rfl
        · by_cases hKy : i = NarrowOddTargetCommitQueueCm.keyPort
          · subst hKy
            have hne1 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
            have hne2 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
            have hne3 : NarrowOddTargetCommitQueueCm.keyPort ≠ NarrowOddTargetCommitQueueCm.ledgerPort := by nofun
            change b.laterKeys = m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.keyPort)
            simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, hne3, ite_false, ite_true, m₃',
              NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]
            change b.laterKeys = hAfterHist NarrowHistoryDensePortsCm.historyKeys
            simp [hAfterHist, HistoryBandTargetsCm.withQueue, HistoryBandTargetsCm.queueLink,
              HistoryDemandEmitCm.surveyState, HistoryDemandLiveInputCm.bank, latest,
              HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
              raw, HistoryOpenedBandCm.state, PrivateSeededPairedBandsCm.bank,
              NarrowHistoryDensePortsCm.historyKeys, PrivateSeededPairedBandsCm.laterKeyPort]
          · by_cases hFl : i = NarrowOddTargetCommitQueueCm.failurePort
            · subst hFl
              have hne1 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.inputPort := by nofun
              have hne2 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.bookPort := by nofun
              have hne3 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.ledgerPort := by nofun
              have hne4 : NarrowOddTargetCommitQueueCm.failurePort ≠ NarrowOddTargetCommitQueueCm.keyPort := by nofun
              change LaterBandTargetLatchCm.latch b.beforeMiss =
                m₃' (NarrowOddHistoryCallbackCm.queuePort NarrowOddTargetCommitQueueCm.failurePort)
              simp only [NarrowOddHistoryCallbackCm.queuePort, hne1, hne2, hne3, hne4, ite_false, ite_true, m₃',
                NarrowOddHistoryCallbackCm.setShiftedBook_base, m₃, m₂, m₁, m₀, beforeShift_history_eq]
              change LaterBandTargetLatchCm.latch b.beforeMiss = hAfterHist NarrowHistoryDensePortsCm.historyFailure
              simp [hAfterHist, HistoryBandTargetsCm.withQueue, HistoryBandTargetsCm.queueLink,
                HistoryDemandEmitCm.surveyState, HistoryDemandLiveInputCm.bank, latest,
                HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
                raw, HistoryOpenedBandCm.state, PrivateSeededPairedBandsCm.bank,
                NarrowHistoryDensePortsCm.historyFailure, PrivateSeededPairedBandsCm.failurePort]
            · have hQPort : NarrowOddHistoryCallbackCm.queuePort i = .inr (.inr (.inr (.inl i))) := by
                simp [NarrowOddHistoryCallbackCm.queuePort, hIn, hBk, hLg, hKy, hFl]
              have hShiftNone : NarrowOddHistoryCallbackCm.shiftLink.fromSlot (.inr (.inr (.inr (.inl i)))) = none := by
                cases h : NarrowOddHistoryCallbackCm.shiftLink.fromSlot _ with
                | none => rfl
                | some j => have hb := Option.some.inj (NarrowOddHistoryCallbackCm.shiftLink.backward _ j h); cases hb
              have hD := denseLink_fromSlot_none (p := .inr (.inr (.inr (.inl i)))) (by nofun) (by nofun) (by nofun) (fun _ => by nofun)
              have hF := fenceLink_fromSlot_none (p := .inr (.inr (.inr (.inl i)))) (by nofun) (by rw [densePort_fenceAt]; nofun) (fun _ => by nofun)
              have hS := sourceLink_fromSlot_none (p := .inr (.inr (.inr (.inl i)))) (fun _ => by nofun) (fun _ => by nofun)
              have hSeed : (.inr (.inr (.inr (.inl i))) : NarrowOddHistoryCallbackCm.Tape) ≠ NarrowOddHistoryCallbackCm.chronoContext := by nofun
              change x₄ i = m₃' (NarrowOddHistoryCallbackCm.queuePort i)
              rw [hQPort]
              simp only [m₃', NarrowOddHistoryCallbackCm.setShiftedBook, hShiftNone, m₃, m₂, m₁,
                NarrowOddHistoryCallbackCm.install, hD, hF, hS, NarrowOddHistoryCallbackCm.setSeed, hSeed,
                ite_false, m₀, Block.fill]
              rcases i with ((i | i) | (i | u))
              · cases i <;> rfl
              · cases i <;> first | rfl | exact (hBk rfl).elim | exact (hKy rfl).elim
              · cases i <;> first | rfl | exact (hIn rfl).elim
              · cases u; exact (hFl rfl).elim
  let inp : Wave3GConcreteGoldenOddNarrowReachCm.SingleBandOddCallbackInputs before := {
    armed := armed, book := b.grpBook, coins := b.coins, prefixWork := b.prefixWork,
    prepared := b.hPrefixExec, x₁ := x₁, y₁ := y₁, d₁ := d₁, x₂ := x₂, y₂ := y₂,
    d₂ := NarrowBandTargetFencesCm.price w ps, x₃ := x₃, y₃ := y₃, d₃ := d₃,
    x₄ := x₄, y₄ := y₄, d₄ := commitWork + 1, blank := rfl, bookRead := hBookRead,
    shiftBlank := hShiftBlank, sources := hSources, issued := hIssued, dense := hDense,
    writes := hWrites, sourceState := hSourceState, fencesState := hFencesState,
    denseState := hDenseState, queueState := hQueueState,
    cap := Wave3GConcreteGoldenOddNarrowBandExecCm.extraSpaceCap settled,
    space := Wave3GConcreteGoldenOddNarrowBandExecCm.extraSpaceCap_le settled }
  have hExec := Wave3GConcreteGoldenOddNarrowReachCm.singleBand_callback_exec inp
  have hFinalEq : inp.finalStore = HistoryDemandEmitCm.surveyState
      (HistoryBandRollCm.returned b.seed b.c b.s b.is b.bandJob b.remJobs b.past b.front
        newPub b.firstKeys nextKeys b.provenance (tape (num info.u)) (Emit.stream info.u req 0)
        (b.beforeMiss || NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots)))
      [] [] := by
    funext p
    unfold Wave3GConcreteGoldenOddNarrowReachCm.SingleBandOddCallbackInputs.finalStore NarrowHistoryDenseCleanCm.result
    by_cases hWin : p = NarrowHistoryDensePortsCm.historyWindows
    · subst hWin; simp only [true_or, ite_true]; rfl
    · by_cases hLiv : p = NarrowHistoryDensePortsCm.historyLive
      · subst hLiv; simp only [or_true, ite_true]; rfl
      · simp only [hWin, hLiv, or_self, ite_false]
        by_cases hLg : p = NarrowHistoryDensePortsCm.historyLedger
        · subst hLg; exact hExec.2.1
        · by_cases hKy : p = NarrowHistoryDensePortsCm.historyKeys
          · subst hKy; exact hExec.2.2.1
          · by_cases hFl : p = NarrowHistoryDensePortsCm.historyFailure
            · subst hFl
              have h1 := hExec.2.2.2
              change inp.settled (.inl (.inl NarrowHistoryDensePortsCm.historyFailure)) = _
              rw [h1]
              change LaterBandTargetLatchCm.latch (b.beforeMiss || (true && NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots))) = _
              simp only [Bool.true_and]; rfl
            · have hQNone := queueLink_fromSlot_none_history hLg hKy hFl
              change (NarrowOddHistoryCallbackCm.install NarrowOddHistoryCallbackCm.queueLink m₃' y₄) (.inl (.inl p)) = _
              rw [NarrowOddHistoryCallbackCm.install, hQNone]
              dsimp only [m₃']; rw [NarrowOddHistoryCallbackCm.setShiftedBook_base]
              dsimp only [m₃, m₂, m₁, m₀]; rw [beforeShift_history_eq]
              have hInstallEq : ∀ (x : HistoryDemandLiveInputCm.Live),
                  x ≠ HistoryDemandEmitCm.widthWire → x ≠ HistoryDemandEmitCm.demandWire →
                  latest x = raw x := fun x h1 h2 => by
                simp only [latest, HistoryDemandEmitCm.install, h1, h2, ite_false]
              change hAfterHist p = _
              rcases p with (((pS | pRt) | pEx) | (pSurv | pUnit))
              · change latest (.inl (.inl pS)) = _
                rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
              · rcases pRt with ((pCore | (pDem | pUnit2)) | pRest)
                · change latest (.inl (.inr (.inl (.inl pCore)))) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
                · rcases pDem with (pLow | (pCur | pBand))
                  · rcases pLow with ((pA | pA) | pU)
                    · cases pA <;> rfl
                    · cases pA; rfl
                    · cases pU; rfl
                  · rcases pCur with ((pSub | ⟨⟩) | pSub3)
                    · rfl
                    · exact (hLg rfl).elim
                    · cases pSub3 with
                      | targets => exact (hWin rfl).elim
                      | live => exact (hLiv rfl).elim
                      | _ => rfl
                  · cases pBand <;> rfl
                · cases pUnit2
                  change latest (.inl (.inr (.inl (.inr (.inr ()))))) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
                · change latest (.inl (.inr (.inr pRest))) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]
                  cases pRest <;> rfl
              · cases pEx with
                | spare =>
                  change latest (.inr .spare) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
                | firstKeys =>
                  change latest (.inr .firstKeys) = _
                  rw [hInstallEq _ (by intro h; cases h) (by intro h; cases h)]; rfl
                | laterKeys => exact (hKy rfl).elim
                | failure => exact (hFl rfl).elim
              · cases pSurv <;> rfl
              · cases pUnit; rfl
  exact ⟨inp.work, hFinalEq ▸ hExec.1⟩

private theorem key_bounds_of_requests {N : ℕ} (bandJob : Job)
    (main : List (Record N)) (past front : List Public) {p : ℕ}
    (hp : p ∈ BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob main past front)) :
    bandJob.lower < p ∧ p ≤ bandJob.upper := by
  obtain ⟨row, hRow, hpRow⟩ := (BandDemandTargetMountCm.key_mem _ p).mp hp
  rcases List.mem_append.mp hRow with hMain | hPub
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hMain
    cases hOut : r.2 with
    | failed => simp [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hOut] at hpRow
    | factor _ _ => simp [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hOut] at hpRow
    | row recs =>
      simp only [HistoryDemandSurveyCm.mainKeys, PrivateDescendantTagsCm.keys, hOut,
        PrivateDescendantTagsCm.recordKeys, PrivateDescendantTagsCm.wordKeys, List.mem_flatMap] at hpRow
      obtain ⟨_, _, _, _, hMem⟩ := hpRow
      have h := (BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p _).mp hMem
      exact ⟨h.1, h.2.1⟩
  · obtain ⟨pub, _, rfl⟩ := List.mem_map.mp hPub
    cases pub with
    | terminal _ _ _ => simp [CorrectedPublicLowerDemandCm.labels] at hpRow
    | archive r _ _ =>
      have h := (BandLowerDependenciesCm.prime_mem bandJob.lower bandJob.upper p _).mp hpRow
      exact ⟨h.1, h.2.1⟩

/-- Full per-band certificate & item origin evidence feeding `concreteNarrowMultiCert_of_twoPass`
and `binding_of_buildStage4ConcreteLedger`! -/
structure BandCertEvidence {N nGrp m : ℕ} (acc : List (Accepted nGrp))
    (book : T) (bandJob : Job) (bOut : BandReadOut) : Prop where
  itemsRawEq : bOut.items.map NarrowOddCertificateSurveyCm.Item.raw = bOut.multis.flatMap Multi.archives
  items : ∀ it ∈ bOut.items,
    2 ≤ it.job.archive.field ∧ it.job.archive.field ≤ m + 2 ∧
    CorrectedArchiveBookMountCm.savedBook it.job = shiftedBook book ∧
    (∃ (hIdx : it.job.archive.field - 2 < acc.length),
      MainReturnedNormFactors.ValidNorm (acc[it.job.archive.field - 2]'hIdx).field
        (CofinalNarrowIdealCoverCm.fullAtom it.job)) ∧
    (∃ (R : BitYSource.Rank.Request N) (ord : ℕ),
      R.s.M = bandJob.band.height ∧
      (R.s.V = bandJob.band.sourceSpan ∨ R.s.V = bandJob.band.bulkSpan) ∧
      (R.s.q = it.job.archive.parent ∨ R.s.q = 2) ∧
      0 < R.s.q ∧ R.s.slope < R.s.q ∧
      (∃ (hIdx : it.job.archive.field - 2 < acc.length),
        R.s.Q = (acc[it.job.archive.field - 2]'hIdx).Q ∧
        R.s.r = (acc[it.job.archive.field - 2]'hIdx).r) ∧
      PhysicalStripRank.decode R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope ord = some it.job.archive.point)
  reports : ∀ mRule ∈ bOut.multis,
    2 ≤ mRule.source.field ∧ mRule.source.field ≤ m + 2 ∧
    mRule.source.bulk = false ∧
    (∃ (RSrc : BitYSource.Rank.Request N),
      ReachedNarrowCRTGroupedReportsCm.ReportAt RSrc false mRule.source ∧
      (∃ (hIdx : mRule.source.field - 2 < acc.length),
        RSrc.s.Q = (acc[mRule.source.field - 2]'hIdx).Q ∧
        RSrc.s.r = (acc[mRule.source.field - 2]'hIdx).r) ∧
      RSrc.params.y = bandJob.lower) ∧
    (∀ a ∈ mRule.bulk,
      2 ≤ a.field ∧ a.field ≤ m + 2 ∧
      a.bulk = true ∧
      ∃ (RBlk : BitYSource.Rank.Request N),
        ReachedNarrowCRTGroupedReportsCm.ReportAt RBlk true a ∧
        (∃ (hIdx : a.field - 2 < acc.length),
          RBlk.s.Q = (acc[a.field - 2]'hIdx).Q ∧
          RBlk.s.r = (acc[a.field - 2]'hIdx).r) ∧
        RBlk.params.y = bandJob.lower)
  raw : ∀ mRule ∈ bOut.multis, CofinalOddIndexedColumnRunCm.Raw bandJob.band.lower mRule
  parentPrime : ∀ mRule ∈ bOut.multis,
    mRule.source.parent.Prime ∧ bandJob.lower < mRule.source.parent ∧ mRule.source.parent ≤ bandJob.upper

/-- Direct 1-call `NativeReturnedBox.Box (max bandJob.band.sourceSpan bandJob.band.bulkSpan)`
recovery for any item in `BandCertEvidence`! -/
theorem BandCertEvidence.item_box {N nGrp m : ℕ} {acc : List (Accepted nGrp)}
    {book : T} {bandJob : Job} {bOut : BandReadOut}
    (hEv : BandCertEvidence (N := N) (m := m) acc book bandJob bOut)
    (hAddr : ∀ a ∈ acc, a.Q ∈ FifthIncoming.fieldPrimes bandJob.band.height ∧
      a.r ∈ FifthIncoming.offsets bandJob.band.height)
    (hSrcRoom : 16 ≤ bandJob.band.height * bandJob.band.sourceSpan)
    (hBlkRoom : 16 ≤ bandJob.band.height * bandJob.band.bulkSpan)
    (it : NarrowOddCertificateSurveyCm.Item) (hit : it ∈ bOut.items) :
    NativeReturnedBox.Box (max bandJob.band.sourceSpan bandJob.band.bulkSpan) it.job.archive.point := by
  obtain ⟨_, _, _, _, R, ord, hM, hV, _, hPos, hSl, ⟨hIdx, hQ, hR⟩, hDec⟩ := hEv.items it hit
  have hAccMem := hAddr (acc[it.job.archive.field - 2]'hIdx) (List.getElem_mem _)
  have hQp : R.s.Q ∈ FifthIncoming.fieldPrimes R.s.M := by rw [hM, hQ]; exact hAccMem.1
  have hRp : R.s.r ∈ FifthIncoming.offsets R.s.M := by rw [hM, hR]; exact hAccMem.2
  have hRoom : 16 ≤ R.s.M * R.s.V := by
    rcases hV with hVs | hVb
    · rw [hM, hVs]; exact hSrcRoom
    · rw [hM, hVb]; exact hBlkRoom
  haveI : NeZero R.s.q := ⟨Nat.ne_of_gt hPos⟩
  let s : ZMod R.s.q := (R.s.slope : ZMod R.s.q)
  have hSVal : s.val = R.s.slope := by
    change ((R.s.slope : ZMod R.s.q).val) = R.s.slope
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hSl]
  rw [← hSVal] at hDec
  unfold PhysicalStripRank.decode at hDec
  split at hDec
  · rename_i hLive
    have hFits := PhysicalStripRank.stripFits hRoom
    rw [PhysicalStripRank.fullCount s hPos hQp hRp hFits] at hLive
    have hEq := Option.some.inj hDec
    have hMem := PhysicalStripRank.pointMem s hPos hQp hRp hFits hLive
    rw [hEq] at hMem
    have hBox := NativeReturnedBox.raw_box hMem
    rcases hV with hVs | hVb
    · exact ⟨hBox.1.trans (hVs ▸ le_max_left _ _), hBox.2.trans (hVs ▸ le_max_left _ _)⟩
    · exact ⟨hBox.1.trans (hVb ▸ le_max_right _ _), hBox.2.trans (hVb ▸ le_max_right _ _)⟩
  · cases hDec

/-- Complete concrete single-band shifted plan bundle ready to execute `(NarrowOddHistoryCallbackCm.fixed true).Exec`. -/
structure ShiftedBandPlanBundle {N nGrp m : ℕ}
    (P : FieldSlot m → Proposal N nGrp) (book : LateUniformProbeFamily.Tuple P)
    (s : Store FreshSetupEntryCm.Tape Cell) (bandJob : Job)
    (main : List (Record N)) (past front : List Public) where
  pos : 0 < N
  QGrp : ℕ
  rGrp : ℕ
  seedGrp : T
  outsGrp : List (Outcome N (Accepted nGrp))
  rowsGrp : List T
  hTypedGrp : List.Forall₂ (OutcomeR N (Strong nGrp)) outsGrp rowsGrp
  hAccLen : (accepted outsGrp).length = m + 1
  hArchive : s CompactSourcePlanCm.archivePort =
    FieldArchiveDecodeCm.archive (rowsGrp.map NarrowAcceptedOrdinalCm.raw)
  hHeader : s CompactSourcePlanCm.headerPort =
    tape (CompactSourceArchivePlanCm.savedHeader N nGrp QGrp rGrp seedGrp)
  hBook : s CompactSourcePlanCm.bookPort = tape (Wave3GCompactProbeMount.encoded P (some book))
  hBandBounds : bandJob.band.rational = bandJob.lower
  hKeyFit : BulkJoinRadixWidthCm.keyBits (m + 2) bandJob.band.upper ≤ NarrowHistoryWidthMountCm.width N
  Lsrc : ℕ
  Csrc : ℕ
  rawSrc : ℕ
  maxSrcFields : ℕ
  srcPlans : List (List (@Plan N entry (scheduledCap N .source) Lsrc Csrc rawSrc))
  srcShifted : ShiftedSourcePlans N m (accepted outsGrp) s Lsrc Csrc rawSrc maxSrcFields
    (BandTargetWindowFramesCm.windows bandJob.band
      (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob main past front)))
    srcPlans
  Lev : ℕ
  Cev : ℕ
  rawEv : ℕ
  maxEvFields : ℕ
  evenPlan : ShiftedWindowPlan N m (accepted outsGrp) s (NarrowBandContextWireCm.bulk bandJob.band)
    .evenBulk Lev Cev rawEv
  hEvFieldsLe : (joined (evenPlan.ps.map Plan.group)).length ≤ maxEvFields
  Lod : ℕ
  Cod : ℕ
  rawOd : ℕ
  maxOdFields : ℕ
  oddPlan : ShiftedWindowPlan N m (accepted outsGrp) s (NarrowBandContextWireCm.bulk bandJob.band)
    .oddBulk Lod Cod rawOd
  hOdFieldsLe : (joined (oddPlan.ps.map Plan.group)).length ≤ maxOdFields
  hSpanFit : ∀ srcReqs : List Request,
    srcReqs.length ≤
      (BandTargetWindowFramesCm.windows bandJob.band
        (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob main past front))).length *
        maxSrcFields * scheduledCap N .source →
    (∀ r ∈ srcReqs, ∃ w ∈ BandTargetWindowFramesCm.windows bandJob.band
      (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob main past front)),
      ValidShellReq (N := N) (accepted outsGrp) m bandJob.band.lower bandJob.band.upper
        w.rational w.upper w.prime w.sourceSpan false r) →
    NarrowSourceRepliesFencesCm.span srcReqs < 2 ^ NarrowHistoryWidthMountCm.width N

/-- Extract `SingleBandPlanSpec N` with canonical `assembleShiftedBandReadOut` from a `ShiftedBandPlanBundle`. -/
def ShiftedBandPlanBundle.spec {N nGrp m : ℕ}
    {P : FieldSlot m → Proposal N nGrp} {book : LateUniformProbeFamily.Tuple P}
    {s : Store FreshSetupEntryCm.Tape Cell} {bandJob : Job}
    {main : List (Record N)} {past front : List Public}
    (b : ShiftedBandPlanBundle P book s bandJob main past front) : SingleBandPlanSpec N where
  Lsrc := b.Lsrc
  Csrc := b.Csrc
  rawSrc := b.rawSrc
  srcPlans := b.srcPlans
  Lev := b.Lev
  Cev := b.Cev
  rawEv := b.rawEv
  evenPlans := b.evenPlan.ps
  Lod := b.Lod
  Cod := b.Cod
  rawOd := b.rawOd
  oddPlans := b.oddPlan.ps
  assemble := assembleShiftedBandReadOut P book (accepted b.outsGrp) bandJob main past front
    b.maxSrcFields b.maxEvFields b.maxOdFields b.hKeyFit

/-- Core concrete single-band execution theorem: given an exact coin read of `singleBandShellReader`
with `missed bOut.bandReport = false`, runs `sourceWindows_trace_of_shifted` + `.evenBulk` + `.oddBulk`
+ `buildSingleBandProducerExec` + `exists_canon_sourceQueue_trace` + `callback_exec_of_commit_trace`,
returning `CofinalOddLiveRationalOrderCm.Band`, `BandCertEvidence` (for `concreteNarrowMultiCert_of_twoPass`),
and `(NarrowOddHistoryCallbackCm.fixed true).Exec` with exact `bOut.items` and `bOut.multis`! -/
theorem singleBand_exec_of_shifted_bundle
    {N nGrp m : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {P : FieldSlot m → Proposal N nGrp} {book : LateUniformProbeFamily.Tuple P}
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (bandJob : Job) (remJobs : List Job)
    (main : List (Record N)) (past front : List Public)
    (firstKeys laterKeys provenance : List Cell) (beforeMiss : Bool)
    (firstLo firstHi : ℕ)
    (hMainRead : seed CappedPrivateFirstBandCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (b : ShiftedBandPlanBundle P book s bandJob main past front)
    (fair : Stream) (bOut : BandReadOut) (coins : List Bool)
    (hRead : (singleBandShellReader rh cg b.spec).read coins = some (bOut, []))
    (hCov : Draw.Covers fair 0 coins)
    (hNoMiss : missed bOut.bandReport = false) :
    ∃ (size demands : List Cell) (work : ℕ),
      CofinalOddLiveRationalOrderCm.Band main bandJob (past ++ front)
        (NarrowOddCertificateSurveyCm.rows bOut.items) bOut.multis ∧
      BandCertEvidence (N := N) (m := m) (accepted b.outsGrp)
        (Wave3GCompactProbeMount.encoded P (some book)) bandJob bOut ∧
      (NarrowOddHistoryCallbackCm.fixed true).Exec
        (HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state seed c s is bandJob remJobs past front
            firstKeys laterKeys provenance beforeMiss) [] [])
        (HistoryDemandEmitCm.surveyState
          (HistoryBandRollCm.returned seed c s is bandJob remJobs past front
            (NarrowOddCertificateSurveyCm.rows bOut.items)
            firstKeys ((certificates bOut.multis).reverse ++ laterKeys)
            provenance size demands (beforeMiss || missed bOut.bandReport)) [] [])
        coins work := by
  let req := HistoryOpenedBandCm.requests bandJob main past front
  let ps := BandDemandTargetMountCm.keys req
  let ws := BandTargetWindowFramesCm.windows bandJob.band ps
  let wNum := NarrowHistoryWidthMountCm.width N
  let grpBook := Wave3GCompactProbeMount.encoded P (some book)
  let acc := accepted b.outsGrp
  let blk := NarrowBandContextWireCm.bulk bandJob.band
  have hBRat : bandJob.band.rational = bandJob.lower := b.hBandBounds
  have hLimEq : NarrowBandContextWireCm.limits bandJob.band =
      BandLowerDependenciesCm.bounds bandJob.band.lower bandJob.band.upper := rfl
  -- 1. Unpack `singleBandShellReader` into `cSrc ++ (cEv ++ cOd)`
  obtain ⟨srcLists, mid1, evCells, mid2, odCells, hSrcRead, hEvRead, hOdRead, hAsm⟩ :=
    (singleBandShellReader_read_iff rh cg b.spec coins [] bOut).mp hRead
  obtain ⟨cSrc, hCoins1, hCovSrc, hSrcTraceRaw, hSrcLenLe, hSrcValid⟩ :=
    sourceWindows_trace_of_shifted (lo := bandJob.band.lower) (hi := bandJob.band.upper) rh cg s
      b.outsGrp b.rowsGrp b.hTypedGrp b.hAccLen b.hArchive b.srcShifted hCov hSrcRead
  have hCovMid1 : Draw.Covers (Fair.drop cSrc.length fair) 0 mid1 := by
    rw [hCoins1] at hCov
    exact (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero, Nat.zero_add] using (Draw.covers_append.mp hCov).2)
  obtain ⟨cEv, workEv, hMid1Eq, hCovEv, hEvExecRaw, _, hEvValid⟩ :=
    lapKind_exec_of_read (lo := bandJob.band.lower) (hi := bandJob.band.upper) rh cg .evenBulk s
      blk [] [] b.outsGrp b.rowsGrp b.hTypedGrp b.hAccLen b.hArchive b.evenPlan b.hEvFieldsLe hCovMid1 hEvRead
  have hCovMid2 : Draw.Covers (Fair.drop (cSrc ++ cEv).length fair) 0 mid2 := by
    rw [hMid1Eq] at hCovMid1
    have h2 := (Draw.covers_append.mp hCovMid1).2
    rw [List.length_append]
    exact (Fair.covers_drop _ _ _ _).mpr (by
      have h3 := (Fair.covers_drop _ _ _ _).mp h2
      simpa only [Nat.add_zero, Nat.zero_add, Nat.add_assoc] using h3)
  let evReqs := (canonShellList (N := N) acc m bandJob.band.lower bandJob.band.upper
    blk.rational blk.upper (parent blk .evenBulk) (span blk .evenBulk)
    (b.maxEvFields * scheduledCap N .evenBulk) true evCells).filterMap id
  let odReqs := (canonShellList (N := N) acc m bandJob.band.lower bandJob.band.upper
    blk.rational blk.upper (parent blk .oddBulk) (span blk .oddBulk)
    (b.maxOdFields * scheduledCap N .oddBulk) true odCells).filterMap id
  let ev := batch BandShellRequestsCm.input evReqs
  let od := batch BandShellRequestsCm.input odReqs
  obtain ⟨cOd, workOd, hMid2Eq, hCovOd, hOdExecRaw, _, hOdValid⟩ :=
    lapKind_exec_of_read (lo := bandJob.band.lower) (hi := bandJob.band.upper) rh cg .oddBulk s
      blk [] (ev ++ []) b.outsGrp b.rowsGrp b.hTypedGrp b.hAccLen b.hArchive b.oddPlan b.hOdFieldsLe hCovMid2 hOdRead
  have hCoinsEq : coins = cSrc ++ (cEv ++ cOd) := by
    rw [hCoins1, hMid1Eq, hMid2Eq, List.append_nil]
  -- 2. Build `srcReports`, `ordReports`, and `buildSingleBandProducerExec`
  let srcReqs := decodeSourceWindowsReqs (N := N) acc m bandJob.band.lower bandJob.band.upper b.maxSrcFields ws srcLists
  have hSrcFields : ∀ r ∈ srcReqs, r.archive.field ≤ m + 2 := fun r hr =>
    let ⟨_, _, _, hv, _⟩ := hSrcValid r hr; hv.fieldHi
  have hSrcUpper : ∀ r ∈ srcReqs, r.upper ≤ bandJob.band.upper := fun r hr =>
    let ⟨_, _, _, hv, _⟩ := hSrcValid r hr; hv.hiEq.le
  let srcReports := mkSourceJobs (w := wNum) srcReqs hSrcFields hSrcUpper b.hKeyFit
  have hSrcMapShell : srcReports.map NarrowSourceTicketBatchCm.Report.shell = srcReqs := by
    simp [srcReports, mkSourceJobs, BulkJoinRadixWidthCm.sourceReport,
      List.map_map, Function.comp_def]
  let ordReqs := odReqs ++ evReqs
  have hOrdValid : ∀ r ∈ ordReqs,
      ValidShellReq (N := N) acc m bandJob.band.lower bandJob.band.upper blk.rational blk.upper
        2 bandJob.band.bulkSpan true r ∧
      StripOrigin (N := N) acc blk.height 2 bandJob.band.bulkSpan r.archive := by
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hOdValid r h1
    · exact hEvValid r h2
  have hOrdFields : ∀ r ∈ ordReqs, r.archive.field ≤ m + 2 := fun r hr => (hOrdValid r hr).1.fieldHi
  have hOrdUpper : ∀ r ∈ ordReqs, r.upper ≤ bandJob.band.upper := fun r hr => (hOrdValid r hr).1.hiEq.le
  let ordReports := mkBulkJobs (w := wNum) ordReqs hOrdFields hOrdUpper b.hKeyFit
  have hOdEv : od ++ ev = batch BulkMarkedReportBatchCm.input ordReports := by
    rw [mkBulkJobs_frames]
    simp [od, ev, ordReqs, batch, List.flatMap_append]
  have hSrcTrace' : NarrowShellWindowQueueCm.Trace s (NarrowBandContextWireCm.limits bandJob.band)
      (NarrowScheduledCapsCm.sourceCap N) ws
      (batch (fun r => BandShellRequestsCm.input r.shell) srcReports) fair cSrc := by
    rw [hLimEq, mkSourceJobs_frames]
    exact hSrcTraceRaw
  have hEvExec' : (NarrowShellWindowQueueCm.lapKind .evenBulk).Exec
      (NarrowShellWindowQueueCm.place s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.bulkCap N) [blk] [])
      (NarrowShellWindowQueueCm.place s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.bulkCap N) [] (ev ++ [])) cEv workEv := by
    rw [hLimEq]; exact hEvExecRaw
  have hOdExec' : (NarrowShellWindowQueueCm.lapKind .oddBulk).Exec
      (NarrowShellWindowQueueCm.place s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.bulkCap N) [blk] (ev ++ []))
      (NarrowShellWindowQueueCm.place s (NarrowBandContextWireCm.limits bandJob.band)
        (NarrowScheduledCapsCm.bulkCap N) [] (od ++ (ev ++ []))) cOd workOd := by
    rw [hLimEq]; exact hOdExecRaw
  let MOrdT := srcReports.foldr (fun r acc =>
    max acc (max (NarrowSourceTicketBatchCm.visits r)
      (max (width (BandShellRequestsCm.input r.shell))
        (NarrowSourceTicketBatchCm.output r).length))) (width (num wNum))
  have hSrcTicketFits : ∀ r ∈ srcReports,
      r.w = wNum ∧ NarrowSourceTicketBatchCm.visits r ≤ MOrdT ∧
      width (BandShellRequestsCm.input r.shell) ≤ MOrdT ∧
      width (num wNum) ≤ MOrdT ∧ (NarrowSourceTicketBatchCm.output r).length ≤ MOrdT := by
    intro r hr
    have hW : r.w = wNum := by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; rfl
    have h1 := le_foldr_max (fun r : NarrowSourceTicketBatchCm.Report =>
      max (NarrowSourceTicketBatchCm.visits r)
        (max (width (BandShellRequestsCm.input r.shell))
          (NarrowSourceTicketBatchCm.output r).length)) (width (num wNum)) srcReports r hr
    have h2 := base_le_foldr_max (fun r : NarrowSourceTicketBatchCm.Report =>
      max (NarrowSourceTicketBatchCm.visits r)
        (max (width (BandShellRequestsCm.input r.shell))
          (NarrowSourceTicketBatchCm.output r).length)) (width (num wNum)) srcReports
    exact ⟨hW, (le_max_left _ _).trans h1,
      ((le_max_left _ _).trans (le_max_right _ _)).trans h1, h2,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h1⟩
  obtain ⟨prefixWork, hPrefixExec, _⟩ :=
    Wave3GConcreteGoldenOddNarrowBandExecCm.buildSingleBandProducerExec
      b.pos b.seedGrp seed c s is bandJob remJobs main past front firstKeys laterKeys provenance
      beforeMiss firstLo firstHi hMainRead b.hHeader ordReports srcReports MOrdT hSrcTicketFits
      hOdEv hSrcTrace' hEvExec' hOdExec' hCovEv hCovOd
  -- 3. Ordinary queue trace + width bounds + `hSlotsReady` + origin tracking
  let es := BulkMarkedBatchJoinCm.entries ordReports
  let bOrd := es.foldr (fun e acc => max acc (word e.witness.tree).length) 0
  let hs := canonWitnesses wNum es 0 srcReqs
  obtain ⟨OOrd, WOrd, SOrd, BOrd, srcWork, hONonzero, hQueueTrace, hFromEs⟩ :=
    exists_canon_sourceQueue_trace wNum bOrd es 0 srcReqs
  have hOrdWidth : ∀ r ∈ ordReports, r.width = wNum := by
    intro r hr; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr; rfl
  have hEntryOrigin : ∀ e ∈ es,
      BulkMarkedDictionaryCm.key e.tag < 2 ^ wNum ∧
      (word e.witness.tree).length ≤ bOrd ∧
      ∃ (q : Request) (tag : BandShellRequestsCm.Label),
        q ∈ ordReqs ∧ tag ∈ BandShellRequestsCm.labels q ∧
        e.witness = BulkMarkedArchiveCm.marked q.archive tag ∧
        tag.field = q.archive.field := by
    intro e he
    obtain ⟨rep, hRepMem, hAct⟩ := List.mem_flatMap.mp he
    obtain ⟨j, hJMem, rfl⟩ := List.mem_map.mp hAct
    have hJIn := (List.mem_filter.mp hJMem).1
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hRepMem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hJIn
    obtain ⟨_, _, hTagEq⟩ := List.mem_map.mp a.property
    have hFldEq : a.val.field = q.val.archive.field := by rw [← hTagEq]; rfl
    have hv := (hOrdValid q.val q.property).1
    refine ⟨BulkJoinRadixWidthCm.shell_key a.property hv.fieldHi hv.hiEq.le b.hKeyFit,
      le_foldr_max (fun e : BulkMarkedRadixCm.Entry => (word e.witness.tree).length) 0 es _ he,
      q.val, a.val, q.property, a.property, rfl, hFldEq⟩
  have hQueryFitOrd : ∀ l ∈ (srcReports.map NarrowSourceTicketBatchCm.Report.shell).flatMap BandShellRequestsCm.labels,
      BulkMarkedDictionaryCm.key l < 2 ^ wNum := by
    rw [hSrcMapShell]
    intro l hl
    obtain ⟨r, hr, hlr⟩ := List.mem_flatMap.mp hl
    exact BulkJoinRadixWidthCm.shell_key hlr (hSrcFields r hr) (hSrcUpper r hr) b.hKeyFit
  let cs := NarrowOddHistoryEvidenceCm.options srcReqs hs
  let slots := ps.map (fun q => NarrowOddTargetLookupCm.first q cs)
  have hCertKeysFit : ∀ certOpt ∈ cs, NarrowOddTargetRowsCm.key certOpt < 2 ^ AnchorBandBody.codeWidth req := by
    intro certOpt hMem
    cases certOpt with
    | none =>
      change 0 < 2 ^ AnchorBandBody.codeWidth req
      positivity
    | some cert =>
      obtain ⟨sReq, hsReq, _, _, _, rfl⟩ := NarrowOddHistoryEvidenceCm.exact_archive srcReqs hs cert hMem
      obtain ⟨w, hw, _, hv, _⟩ := hSrcValid sReq hsReq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      change sReq.archive.parent < 2 ^ AnchorBandBody.codeWidth req
      rw [hv.parentEq]
      exact (NarrowBandWindowRequestsCm.demand_fits req).2 p hp
  have hKeepSub : ∀ (ctx : NarrowOddHitSelectCm.Context) (xs : List Archive) (a : Archive),
      a ∈ NarrowOddHitSelectCm.keepList ctx xs → a ∈ xs := by
    intro ctx xs a; induction xs generalizing ctx with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h; simp only [NarrowOddHitSelectCm.keepList] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih _ htl)
      · exact List.mem_cons_of_mem _ (ih _ h)
  have hCertFieldAndRat : ∀ sReq ∈ srcReqs, ∀ hits ∈ hs,
      (∀ a ∈ sReq.archive :: NarrowOddLiveCommitCm.chosen sReq hits,
        2 ≤ a.field ∧ a.field ≤ m + 2 ∧ ∀ pe ∈ a.rational.factors, pe.1 ≤ bandJob.lower) := by
    intro sReq hsReq hits hHits a ha
    rcases List.mem_cons.mp ha with rfl | hCh
    · obtain ⟨w, hw, _, hv, _⟩ := hSrcValid sReq hsReq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
      have hWRat : (BandTargetWindowFramesCm.atKey bandJob.band p).rational = bandJob.lower := hBRat
      exact ⟨hv.fieldLo, hv.fieldHi, hWRat ▸ hv.ratSmooth⟩
    · obtain ⟨e, he, rfl⟩ := hFromEs hits hHits a (hKeepSub _ _ _ hCh)
      obtain ⟨_, _, q, tag, hqIn, _, hWitEq, hFldEq⟩ := hEntryOrigin e he
      have hv := (hOrdValid q hqIn).1
      rw [hWitEq]
      refine ⟨?_, ?_, ?_⟩
      · change 2 ≤ tag.field; rw [hFldEq]; exact hv.fieldLo
      · change tag.field ≤ m + 2; rw [hFldEq]; exact hv.fieldHi
      · change ∀ pe ∈ q.archive.rational.factors, pe.1 ≤ bandJob.lower
        have hBlkRat : blk.rational = bandJob.lower := hBRat
        exact hBlkRat ▸ hv.ratSmooth
  have hSlotsReady : ∀ cert, some cert ∈ slots →
      Nonempty (NarrowOddHistoryEvidenceCm.Ready (shiftedBook grpBook) cert) := by
    intro cert hMem
    obtain ⟨q, _, hqEq⟩ := List.mem_map.mp hMem
    have hInCs : some cert ∈ cs := by
      have h1 := List.mem_of_find?_eq_some hqEq
      obtain ⟨o, ho, hid⟩ := List.mem_filterMap.mp h1
      cases o with | none => simp at hid | some c2 => simp at hid; subst hid; exact ho
    obtain ⟨sReq, hsReq, hits, hHits, _, rfl⟩ := NarrowOddHistoryEvidenceCm.exact_archive srcReqs hs cert hInCs
    exact ⟨shiftedBook_ready_of_field_bounds P book sReq.archive (NarrowOddLiveCommitCm.chosen sReq hits)
      (fun a ha => let h := hCertFieldAndRat sReq hsReq hits hHits a ha; ⟨h.1, h.2.1⟩)⟩
  -- 4. Assemble `SingleBandConcreteInput`
  let scInput : Wave3GConcreteGoldenOddNarrowBandExecCm.SingleBandConcreteInput N := {
    seed := seed, c := c, s := s, is := is, bandJob := bandJob, remJobs := remJobs,
    main := main, past := past, front := front, firstKeys := firstKeys, laterKeys := laterKeys,
    provenance := provenance, beforeMiss := beforeMiss, grpBook := grpBook, hBookPort := b.hBook,
    ordReports := ordReports, srcReports := srcReports, coins := coins, prefixWork := prefixWork,
    hPrefixExec := hCoinsEq ▸ hPrefixExec,
    bOrd := bOrd, OOrd := OOrd, WOrd := WOrd, SOrd := SOrd, BOrd := BOrd, hs := hs, srcWork := srcWork,
    hSrcTrace := hSrcMapShell.symm ▸ hQueueTrace,
    hSpanFit := hSrcMapShell.symm ▸ b.hSpanFit srcReqs hSrcLenLe
      (fun r hr => let ⟨w, hw, _, hv, _⟩ := hSrcValid r hr; ⟨w, hw, hv⟩),
    hOrdWidth := hOrdWidth,
    hQueryFitOrd := hQueryFitOrd,
    hEntryFitOrd := fun e he => ⟨(hEntryOrigin e he).1, (hEntryOrigin e he).2.1⟩,
    hONonzero := hONonzero,
    hCertKeysFit := hSrcMapShell.symm ▸ hCertKeysFit,
    hSlotsReady := hSrcMapShell.symm ▸ hSlotsReady
  }
  -- 5. Align `bOut` (from `assembleShiftedBandReadOut`) with `slots`, `bOut.items`, and `bOut.multis`
  have hOrdCond : (∀ r ∈ ordReqs, r.archive.field ≤ m + 2) ∧ (∀ r ∈ ordReqs, r.upper ≤ bandJob.band.upper) :=
    ⟨hOrdFields, hOrdUpper⟩
  have hBOutEq : bOut = {
      certs := NarrowOddHistoryEvidenceCm.readable slots
      bandReport := slots.map Option.isSome
      multis := slots.flatMap (slotMulti srcReqs hs)
      items := slots.flatMap (slotItems P book srcReqs hs) } := by
    rw [← hAsm]
    unfold ShiftedBandPlanBundle.spec assembleShiftedBandReadOut
    have hOrdCond' := hOrdCond
    dsimp only [ordReqs, odReqs, evReqs, blk, acc] at hOrdCond'
    simp only [dite_eq_left hOrdCond']
    rfl
  have hReportEq : bOut.bandReport = slots.map Option.isSome := by rw [hBOutEq]
  have hMissedEq : NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots) =
      missed bOut.bandReport := by
    rw [hReportEq, commitQueue_missed_eq_latch_missed]
  have hAllHit : ∀ p ∈ ps, ∃ cert, NarrowOddTargetLookupCm.first p cs = some cert := by
    intro p hp
    have hMemBool : (NarrowOddTargetLookupCm.first p cs).isSome ∈ bOut.bandReport := by
      rw [hReportEq]; exact List.mem_map_of_mem (List.mem_map_of_mem hp)
    have hAllTrue : ∀ bs : List Bool, missed bs = false → ∀ flag ∈ bs, flag = true := by
      intro bs
      induction bs with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hm flag hf
        simp only [missed, Bool.or_eq_false_iff, Bool.not_eq_false'] at hm
        rcases List.mem_cons.mp hf with rfl | htl
        · exact hm.1
        · exact ih hm.2 flag htl
    cases hF : NarrowOddTargetLookupCm.first p cs with
    | none =>
      have := hAllTrue bOut.bandReport hNoMiss false (by rwa [hF] at hMemBool)
      cases this
    | some cert => exact ⟨cert, rfl⟩
  -- `bOut.multis` matches `slots.filterMap id` and `bOut.items` matches `bOut.multis.flatMap Multi.archives`
  have hSlotInCs : ∀ cert, some cert ∈ slots → some cert ∈ cs := by
    intro cert hm
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hm
    have h1 := List.mem_of_find?_eq_some hq
    obtain ⟨o, ho, hid⟩ := List.mem_filterMap.mp h1
    cases o with | none => simp at hid | some c2 => simp at hid; subst hid; exact ho
  have hMultisDense : bOut.multis.map Multi.certificate = slots.filterMap id := by
    rw [hBOutEq]
    have go : ∀ sls : List (Option Certificate),
        (∀ c, some c ∈ sls → some c ∈ cs) →
        (sls.flatMap (slotMulti srcReqs hs)).map Multi.certificate = sls.filterMap id := by
      intro sls
      induction sls with
      | nil => intro _; rfl
      | cons o tl ih =>
        intro hSub
        cases o with
        | none => simpa [slotMulti] using ih (fun c hc => hSub c (List.mem_cons_of_mem _ hc))
        | some c =>
          have hcIn : some c ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs := hSub c List.mem_cons_self
          have hTl := ih (fun c' hc' => hSub c' (List.mem_cons_of_mem _ hc'))
          simp only [List.flatMap_cons, List.map_append, List.filterMap_cons, id_eq, hTl]
          simp only [slotMulti, dite_eq_left hcIn, List.map_cons, List.map_nil, List.singleton_append]
          have hSpec := (exact_archive_paired srcReqs hs c hcIn).choose_spec.choose_spec.choose_spec
          exact congrArg (· :: List.filterMap id tl) hSpec.2.symm
    exact go slots hSlotInCs
  have hItemsSpec :
      (∀ it ∈ bOut.items, CorrectedArchiveBookMountCm.savedBook it.job = shiftedBook grpBook) ∧
      bOut.items.map NarrowOddCertificateSurveyCm.Item.raw = bOut.multis.flatMap Multi.archives ∧
      (∀ mu ∈ bOut.multis, ∀ a ∈ mu.archives,
        2 ≤ a.field ∧ a.field ≤ m + 2 ∧ ∀ pe ∈ a.rational.factors, pe.1 ≤ bandJob.lower) := by
    rw [hBOutEq]
    have hSlotProps : ∀ o ∈ slots,
        (∀ mu ∈ slotMulti srcReqs hs o, ∀ a ∈ mu.archives,
          2 ≤ a.field ∧ a.field ≤ m + 2 ∧ ∀ pe ∈ a.rational.factors, pe.1 ≤ bandJob.lower) := by
      intro o ho mu hmu
      cases o with
      | none => simp [slotMulti] at hmu
      | some c =>
        have hcIn : some c ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs := hSlotInCs c ho
        simp only [slotMulti, dite_eq_left hcIn, List.mem_singleton] at hmu
        subst hmu
        have hEx := exact_archive_paired srcReqs hs c hcIn
        exact hCertFieldAndRat (srcReqs[hEx.choose]'hEx.choose_spec.choose) (List.getElem_mem _)
          (hs[hEx.choose]'hEx.choose_spec.choose_spec.choose) (List.getElem_mem _)
    refine ⟨?_, ?_, ?_⟩
    · intro it hit
      obtain ⟨o, ho, h1⟩ := List.mem_flatMap.mp hit
      obtain ⟨mu, hmu, h2⟩ := List.mem_flatMap.mp h1
      have hF : ∀ a ∈ mu.archives, 2 ≤ a.field ∧ a.field ≤ m + 2 :=
        fun a ha => let h := hSlotProps o ho mu hmu a ha; ⟨h.1, h.2.1⟩
      simp only [dite_eq_left hF] at h2
      exact ((shiftedBook_ready_of_field_bounds P book mu.source mu.bulk hF).resident it h2).symm
    · simp only [List.map_flatMap, List.flatMap_assoc]
      apply List.flatMap_congr
      intro o ho
      simp only [slotItems, List.map_flatMap]
      apply List.flatMap_congr
      intro mu hmu
      have hF : ∀ a ∈ mu.archives, 2 ≤ a.field ∧ a.field ≤ m + 2 :=
        fun a ha => let h := hSlotProps o ho mu hmu a ha; ⟨h.1, h.2.1⟩
      simp only [dite_eq_left hF]
      exact (shiftedBook_ready_of_field_bounds P book mu.source mu.bulk hF).exactArchives
    · intro mu hmu
      obtain ⟨o, ho, hm⟩ := List.mem_flatMap.mp hmu
      exact hSlotProps o ho mu hm
  -- 6. Build `addedCanon` on `bOut.multis` & `rows bOut.items` for `CofinalOddLiveRationalOrderCm.from_dense`
  let addedCanon : NarrowOddCommittedHistoryCm.Added slots
      (CorrectedArchiveLedgerAppendCm.stream []).reverse
      (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows bOut.items)).reverse
      laterKeys ((certificates bOut.multis).reverse ++ laterKeys) := {
    kept := bOut.multis
    corrected := NarrowOddCertificateSurveyCm.rows bOut.items
    dense := hMultisDense
    sameArchives := by
      rw [← hItemsSpec.2.1]
      simp [NarrowOddCertificateSurveyCm.rows, NarrowOddCertificateSurveyCm.Item.row,
        NarrowOddCertificateSurveyCm.Item.raw, PairedBandOrdinalCm.archiveAt,
        CorrectedArchiveFrameCm.archive_exact, List.map_map, Function.comp_def]
    archiveTape := by simp [CorrectedArchiveLedgerAppendCm.stream, batch]
    keyTape := rfl
  }
  have hBand : CofinalOddLiveRationalOrderCm.Band main bandJob (past ++ front)
      (NarrowOddCertificateSurveyCm.rows bOut.items) bOut.multis :=
    CofinalOddLiveRationalOrderCm.from_dense main bandJob (past ++ front) addedCanon
      hAllHit (fun mu hmu a ha pe hpe => (hItemsSpec.2.2 mu hmu a ha).2.2 pe hpe)
  -- 7. Build `BandCertEvidence` for `concreteNarrowMultiCert_of_twoPass` & `binding_of_buildStage4ConcreteLedger`
  have hMultiOrigin : ∀ mRule ∈ bOut.multis,
      ∃ (idx : ℕ) (h1 : idx < srcReqs.length) (h2 : idx < hs.length),
        let sReq := srcReqs[idx]'h1
        let hits := hs[idx]'h2
        mRule = ⟨sReq.archive, NarrowOddLiveCommitCm.chosen sReq hits⟩ ∧
        NarrowOddLiveCommitCm.wanted sReq = NarrowOddLiveCommitCm.found sReq hits ∧
        (∀ a ∈ mRule.bulk,
          (∃ e ∈ es, e.tag ∈ BandShellRequestsCm.labels sReq ∧ a = e.witness) ∧
          ∃ (q : Request) (tag : BandShellRequestsCm.Label),
            q ∈ ordReqs ∧ tag ∈ BandShellRequestsCm.labels q ∧
            a = BulkMarkedArchiveCm.marked q.archive tag ∧ tag.field = q.archive.field) := by
    intro mRule hmRule
    rw [hBOutEq] at hmRule
    obtain ⟨o, ho, hmu⟩ := List.mem_flatMap.mp hmRule
    cases o with
    | none => simp [slotMulti] at hmu
    | some c =>
      have hcIn : some c ∈ NarrowOddHistoryEvidenceCm.options srcReqs hs := hSlotInCs c ho
      simp only [slotMulti, dite_eq_left hcIn, List.mem_singleton] at hmu
      subst hmu
      have hEx := exact_archive_paired srcReqs hs c hcIn
      let idx := hEx.choose
      have h1 : idx < srcReqs.length := hEx.choose_spec.choose
      have h2 : idx < hs.length := hEx.choose_spec.choose_spec.choose
      have hWF := hEx.choose_spec.choose_spec.choose_spec.1
      refine ⟨idx, h1, h2, rfl, hWF, ?_⟩
      intro a ha
      obtain ⟨e, he, hTagIn, rfl⟩ := canonWitnesses_paired wNum es 0 srcReqs idx h1 h2 a (hKeepSub _ _ _ ha)
      exact ⟨⟨e, he, hTagIn, rfl⟩, (hEntryOrigin e he).2.2⟩
  have hEvid : BandCertEvidence (N := N) (m := m) acc grpBook bandJob bOut := by
    refine ⟨hItemsSpec.2.1, ?_, ?_, ?_, ?_⟩
    · intro it hit
      have hArchMem : it.raw ∈ bOut.multis.flatMap Multi.archives := by
        rw [← hItemsSpec.2.1]; exact List.mem_map_of_mem hit
      obtain ⟨mRule, hmRule, hInRule⟩ := List.mem_flatMap.mp hArchMem
      have hFld := hItemsSpec.2.2 mRule hmRule it.raw hInRule
      have hSaved := hItemsSpec.1 it hit
      obtain ⟨idx, h1, h2, hRuleEq, _, hBlkOrig⟩ := hMultiOrigin mRule hmRule
      let sReq := srcReqs[idx]'h1
      have hsReq : sReq ∈ srcReqs := List.getElem_mem h1
      have hSrcEq : mRule.source = sReq.archive := by rw [hRuleEq]
      refine ⟨hFld.1, hFld.2.1, hSaved, ?_, ?_⟩
      · rcases List.mem_cons.mp hInRule with hEq | hInBlk
        · obtain ⟨w, hw, _, hv, _⟩ := hSrcValid sReq hsReq
          have hArchEq : it.job.archive = sReq.archive := hEq.trans hSrcEq
          have hIdx : sReq.archive.field - 2 < acc.length := by
            have := hv.fieldHi; have : acc.length = m + 1 := b.hAccLen; omega
          have hIdx' : it.job.archive.field - 2 < acc.length := hArchEq ▸ hIdx
          refine ⟨hIdx', ?_⟩
          have hVN := validNorm_of_validShellReq_source hv it.job hArchEq hIdx
          simpa only [hArchEq] using hVN
        · obtain ⟨_, q, tag, hqIn, hTagIn, hMkEq, hFldEq⟩ := hBlkOrig it.raw hInBlk
          have hv := (hOrdValid q hqIn).1
          have hArchEq : it.job.archive = BulkMarkedArchiveCm.marked q.archive tag := hMkEq
          have hFieldEq : it.job.archive.field = q.archive.field := by
            rw [hArchEq]; exact hFldEq
          have hIdx : q.archive.field - 2 < acc.length := by
            have := hv.fieldHi; have : acc.length = m + 1 := b.hAccLen; omega
          have hIdx' : it.job.archive.field - 2 < acc.length := hFieldEq ▸ hIdx
          refine ⟨hIdx', ?_⟩
          have hVN := validNorm_of_validShellReq_marked hv tag hTagIn it.job hArchEq hIdx
          simpa only [hFieldEq] using hVN
      · rcases List.mem_cons.mp hInRule with hEq | hInBlk
        · obtain ⟨w, hw, _, hv, hOrig⟩ := hSrcValid sReq hsReq
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
          obtain ⟨R, ord, hM, hV, hq, hqPos, hSlLt, ⟨hIdx, hQ, hR⟩, hDec⟩ := hOrig
          have hArchEq : it.job.archive = sReq.archive := hEq.trans hSrcEq
          refine ⟨R, ord, hM, Or.inl hV, Or.inl (by rw [hq, hArchEq, hv.parentEq]), hqPos, hSlLt,
            ⟨hArchEq ▸ hIdx, by simpa only [hArchEq] using hQ, by simpa only [hArchEq] using hR⟩,
            by rwa [hArchEq]⟩
        · obtain ⟨_, q, tag, hqIn, _, hMkEq, hFldEq⟩ := hBlkOrig it.raw hInBlk
          have hOrig := (hOrdValid q hqIn).2
          obtain ⟨R, ord, hM, hV, hq, hqPos, hSlLt, ⟨hIdx, hQ, hR⟩, hDec⟩ := hOrig
          have hArchEq : it.job.archive = BulkMarkedArchiveCm.marked q.archive tag := hMkEq
          have hFieldEq : it.job.archive.field = q.archive.field := by
            rw [hArchEq]; exact hFldEq
          have hPtEq : it.job.archive.point = q.archive.point := by rw [hArchEq]; rfl
          refine ⟨R, ord, hM, Or.inr hV, Or.inr hq, hqPos, hSlLt,
            ⟨hFieldEq ▸ hIdx, by simpa only [hFieldEq] using hQ, by simpa only [hFieldEq] using hR⟩,
            by rwa [hPtEq]⟩
    · intro mRule hmRule
      obtain ⟨idx, h1, _, hRuleEq, _, hBlkOrig⟩ := hMultiOrigin mRule hmRule
      let sReq := srcReqs[idx]'h1
      have hsReq : sReq ∈ srcReqs := List.getElem_mem h1
      have hSrcEq : mRule.source = sReq.archive := by rw [hRuleEq]
      obtain ⟨w, hw, _, hvSrc, _⟩ := hSrcValid sReq hsReq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
      obtain ⟨RSrc, _, _, _, _, _, hYSrc, _, ⟨hIdxSrc, hQSrc, hRSrc, _⟩, _, _, _, hRepSrc, _⟩ := hvSrc.origin
      refine ⟨hSrcEq ▸ hvSrc.fieldLo, hSrcEq ▸ hvSrc.fieldHi, hSrcEq ▸ sReq.source,
        ⟨RSrc, hSrcEq ▸ hRepSrc, ⟨hSrcEq ▸ hIdxSrc, by simpa only [hSrcEq] using hQSrc, by simpa only [hSrcEq] using hRSrc⟩,
          hYSrc.trans hBRat⟩, ?_⟩
      intro a ha
      obtain ⟨_, q, tag, hqIn, _, hMkEq, hFldEq⟩ := hBlkOrig a ha
      have hv := (hOrdValid q hqIn).1
      obtain ⟨RBlk, hRepBlk, ⟨hIdxB, hQB, hRB⟩, hYBlk⟩ := reportAt_marked_of_validShellReq hv tag
      have hFieldEq : a.field = q.archive.field := by rw [hMkEq]; exact hFldEq
      refine ⟨hFieldEq ▸ hv.fieldLo, hFieldEq ▸ hv.fieldHi, by rw [hMkEq]; rfl,
        RBlk, hMkEq ▸ hRepBlk, ⟨hFieldEq ▸ hIdxB, by simpa only [hFieldEq] using hQB, by simpa only [hFieldEq] using hRB⟩,
        hYBlk.trans hBRat⟩
    · intro mRule hmRule
      obtain ⟨idx, h1, h2, hRuleEq, hWantedEq, hBlkOrig⟩ := hMultiOrigin mRule hmRule
      let sReq := srcReqs[idx]'h1
      let hits := hs[idx]'h2
      have hsReq : sReq ∈ srcReqs := List.getElem_mem h1
      obtain ⟨w, hw, _, hvSrc, _⟩ := hSrcValid sReq hsReq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
      have hLoEq : sReq.lower = bandJob.band.lower := hvSrc.loEq
      have hBounded : ∀ pe ∈ sReq.archive.algebraic.factors, pe.1 ≤ sReq.upper := fun pe hpe =>
        (hvSrc.algVer pe hpe).2.1.trans_eq hvSrc.hiEq.symm
      rw [hRuleEq]
      refine ⟨sReq.source, ?_, NarrowOddHitSelectCm.unique (NarrowOddLiveCommitCm.start sReq) hits, ?_⟩
      · intro a ha
        obtain ⟨⟨e, he, hTagIn, rfl⟩, _⟩ := hBlkOrig a (by rw [hRuleEq]; exact ha)
        obtain ⟨rep, hRepMem, hRoot, hCut⟩ := entry_origin ordReports he
        obtain ⟨qprime, _, hNamed⟩ := List.mem_map.mp hTagIn
        have hFld : e.witness.field = sReq.archive.field :=
          e.field.trans (congrArg BandShellRequestsCm.Label.field hNamed.symm)
        have hPar : e.witness.parent = qprime :=
          e.parent.trans (congrArg BandShellRequestsCm.Label.prime hNamed.symm)
        have hSlope : FifthSourceIncidence.pointSlope e.witness.parent e.witness.point =
            FifthSourceIncidence.pointSlope e.witness.parent sReq.archive.point := by
          rw [hPar]
          rw [← hNamed] at hRoot
          exact (RetainedColumnCodes.residue_injective qprime hRoot).symm
        have hRepLo : rep.shell.lower ≤ bandJob.band.lower := by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hRepMem
          exact (hOrdValid q.val q.property).1.loEq.le
        exact ⟨e.mode, hFld, hSlope, fun pe hpe => (hCut pe hpe).trans hRepLo⟩
      · rw [← hLoEq]
        have hSub : ((NarrowOddLiveCommitCm.chosen sReq hits).map Archive.parent).toFinset ⊆
            NarrowOddShellParityCm.odd sReq.lower sReq.archive := by
          intro q hq
          rw [List.mem_toFinset, NarrowOddLiveCommitCm.chosen, NarrowOddHitSelectCm.keeps] at hq
          exact (NarrowOddSourceNeedCm.keys sReq hBounded q).mp hq.1
        have hCard : (NarrowOddShellParityCm.odd sReq.lower sReq.archive).card ≤
            ((NarrowOddLiveCommitCm.chosen sReq hits).map Archive.parent).toFinset.card := by
          have hNodup : ((NarrowOddLiveCommitCm.chosen sReq hits).map Archive.parent).Nodup :=
            NarrowOddHitSelectCm.unique (NarrowOddLiveCommitCm.start sReq) hits
          rw [List.toFinset_card_of_nodup hNodup, List.length_map,
            ← NarrowOddLiveCommitCm.count_selected, ← hWantedEq]
          exact (NarrowOddSourceNeedCm.measured sReq hBounded).symm.le
        exact Finset.eq_of_subset_of_card_le hSub hCard
    · intro mRule hmRule
      obtain ⟨idx, h1, _, hRuleEq, _, _⟩ := hMultiOrigin mRule hmRule
      let sReq := srcReqs[idx]'h1
      have hsReq : sReq ∈ srcReqs := List.getElem_mem h1
      obtain ⟨w, hw, hWPrime, hvSrc, _⟩ := hSrcValid sReq hsReq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      have hParEq : mRule.source.parent = p := by rw [hRuleEq]; exact hvSrc.parentEq
      have hBounds := key_bounds_of_requests bandJob main past front hp
      rw [hParEq]
      exact ⟨hWPrime, hBounds.1, hBounds.2⟩
  -- 8. Execute `NarrowOddHistoryCallbackCm.fixed true` directly via `trace_of_slots_items` + `callback_exec_of_commit_trace`
  have hSlotFld : ∀ o ∈ slots, ∀ mu ∈ slotMulti srcReqs hs o, ∀ a ∈ mu.archives,
      2 ≤ a.field ∧ a.field ≤ m + 2 := by
    intro o ho mu hmu a ha
    have hmuIn : mu ∈ bOut.multis := by rw [hBOutEq]; exact List.mem_flatMap.mpr ⟨o, ho, hmu⟩
    have h := hItemsSpec.2.2 mu hmuIn a ha
    exact ⟨h.1, h.2.1⟩
  obtain ⟨commitWork, hCommitRaw⟩ := trace_of_slots_items P book srcReqs hs slots [] laterKeys hSlotInCs hSlotFld
  have hCommitTrace : NarrowOddTargetCommitQueueCm.Trace (shiftedBook grpBook)
      (NarrowOddHistoryEvidenceCm.readable slots)
      (CorrectedArchiveLedgerAppendCm.stream []).reverse
      (CorrectedArchiveLedgerAppendCm.stream (NarrowOddCertificateSurveyCm.rows bOut.items)).reverse
      laterKeys ((certificates bOut.multis).reverse ++ laterKeys) commitWork := by
    simpa only [List.nil_append, hBOutEq] using hCommitRaw
  obtain ⟨work, hExec⟩ := callback_exec_of_commit_trace scInput
    (NarrowOddCertificateSurveyCm.rows bOut.items)
    ((certificates bOut.multis).reverse ++ laterKeys) commitWork (hSrcMapShell.symm ▸ hCommitTrace)
  dsimp only [scInput] at hExec
  refine ⟨tape (num (HistoryOpenedBandCm.metadata bandJob main past front).u),
    Emit.stream (HistoryOpenedBandCm.metadata bandJob main past front).u req 0,
    work, hBand, hEvid, ?_⟩
  dsimp only [req, ps, cs, slots] at hMissedEq ⊢
  simpa only [hSrcMapShell, hMissedEq] using hExec

/-- Corrected per-band adaptive execution interface parameterized by the actual descending schedule
`allJobs` (`allJobs.length = m`), conditioned on `missed bOut.bandReport = false`, and carrying
`BandCertEvidence` for every band! -/
structure ShiftedAdaptiveExec {N nGrp mSlot m : ℕ}
    (acc : List (Accepted nGrp)) (grpBook : T)
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (main : List (Record N))
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ)
    (allJobs : List Job) (hAllLen : allJobs.length = m) where
  step :
    ∀ (idx : Fin m) (remJobs : List Job)
      (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
      (firstKeys keys provenance : List Cell) (bad : Bool)
      (w : Stream) (bOut : BandReadOut) (coins : List Bool),
      let bandJob := allJobs[idx.val]'(idx.isLt.trans_eq hAllLen.symm)
      (stepReader idx pastItems frontItems).read coins = some (bOut, []) →
      Draw.Covers w 0 coins →
      missed bOut.bandReport = false →
      ∃ (size demands : List Cell) (work : ℕ),
        CofinalOddLiveRationalOrderCm.Band main bandJob
          (NarrowOddCertificateSurveyCm.rows pastItems ++
            NarrowOddCertificateSurveyCm.rows frontItems)
          (NarrowOddCertificateSurveyCm.rows bOut.items) bOut.multis ∧
        BandCertEvidence (N := N) (m := mSlot) acc grpBook bandJob bOut ∧
        (NarrowOddHistoryCallbackCm.fixed true).Exec
          (HistoryDemandEmitCm.surveyState
            (HistoryOpenedBandCm.state seed c s is bandJob remJobs
              (NarrowOddCertificateSurveyCm.rows pastItems)
              (NarrowOddCertificateSurveyCm.rows frontItems)
              firstKeys keys provenance bad) [] [])
          (HistoryDemandEmitCm.surveyState
            (HistoryBandRollCm.returned seed c s is bandJob remJobs
              (NarrowOddCertificateSurveyCm.rows pastItems)
              (NarrowOddCertificateSurveyCm.rows frontItems)
              (NarrowOddCertificateSurveyCm.rows bOut.items)
              firstKeys ((certificates bOut.multis).reverse ++ keys)
              provenance size demands (bad || missed bOut.bandReport)) [] [])
          coins work

/-- Build `ShiftedAdaptiveExec` directly from a per-band family of `ShiftedBandPlanBundle`s! -/
theorem buildShiftedAdaptiveExec_of_bundles
    {N nGrp mSlot m : ℕ} (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {P : FieldSlot mSlot → Proposal N nGrp} {book : LateUniformProbeFamily.Tuple P}
    (acc : List (Accepted nGrp))
    (main : List (Record N))
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (firstLo firstHi : ℕ)
    (hMainRead : seed CappedPrivateFirstBandCm.ledger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (allJobs : List Job) (hAllLen : allJobs.length = m)
    (bundleOf : ∀ (idx : Fin m) (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item),
      ShiftedBandPlanBundle P book s (allJobs[idx.val]'(idx.isLt.trans_eq hAllLen.symm)) main
        (NarrowOddCertificateSurveyCm.rows pastItems) (NarrowOddCertificateSurveyCm.rows frontItems))
    (hAccEq : ∀ idx pastItems frontItems, accepted (bundleOf idx pastItems frontItems).outsGrp = acc)
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (hStepEq : ∀ idx pastItems frontItems,
      stepReader idx pastItems frontItems =
        singleBandShellReader rh cg (bundleOf idx pastItems frontItems).spec) :
    ShiftedAdaptiveExec (mSlot := mSlot) acc (Wave3GCompactProbeMount.encoded P (some book))
      stepReader main seed c s is allJobs hAllLen where
  step := fun idx remJobs pastItems frontItems firstKeys keys provenance bad w bOut coins hRead hCov hNoMiss => by
    obtain ⟨sz, dm, wk, hBand, hEvid, hExec⟩ :=
      singleBand_exec_of_shifted_bundle rh cg seed c s is
        (allJobs[idx.val]'(idx.isLt.trans_eq hAllLen.symm)) remJobs main
        (NarrowOddCertificateSurveyCm.rows pastItems) (NarrowOddCertificateSurveyCm.rows frontItems)
        firstKeys keys provenance bad firstLo firstHi hMainRead
        (bundleOf idx pastItems frontItems) w bOut coins
        (by rwa [← hStepEq idx pastItems frontItems]) hCov hNoMiss
    rw [hAccEq idx pastItems frontItems] at hEvid
    exact ⟨sz, dm, wk, hBand, hEvid, hExec⟩

private theorem buildLaterChain_of_shiftedAdaptiveRead
    {N nGrp mSlot base high m : ℕ}
    {acc : List (Accepted nGrp)} {grpBook : T}
    {stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut}
    {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {is : List ℕ} {allJobs : List Job} {hAllLen : allJobs.length = m}
    (execStep : ShiftedAdaptiveExec (mSlot := mSlot) acc grpBook stepReader main seed c s is allJobs hAllLen)
    (firstKeys : List Cell)
    {jobs : List Job}
    (hJobs : Wave3GConcreteGoldenAdaptiveNarrowCm.ContiguousBandJobs base high jobs) :
    ∀ (offset : ℕ) (hOff : offset + jobs.length = m)
      (_hSuffix : ∀ (k : ℕ) (hk : k < jobs.length),
        jobs[k]'hk = allJobs[offset + k]'(by omega)),
      ∀ (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
        (keys provenance : List Cell) (bad : Bool)
        (w : Stream) (mid midS : List Bool) (outs : List BandReadOut),
        (Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom stepReader offset pastItems frontItems).read mid =
          some (outs, midS) →
        Draw.Covers w 0 mid →
        missed (outs.flatMap BandReadOut.bandReport) = false →
        ∃ (pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item)
          (endKeys endProgress : List Cell) (cBack : List Bool) (late : ℕ)
          (laterMulti : List Multi),
          mid = cBack ++ midS ∧
          List.Forall₂ (BandCertEvidence (N := N) (m := mSlot) acc grpBook) jobs outs ∧
          Nonempty (Wave3GConcreteGoldenOddNarrowBandExecCm.LaterBandChain N main base seed c s is
            firstKeys high jobs pastItems frontItems keys provenance bad w
            pastEndItems frontEndItems endKeys endProgress
            (bad || missed (outs.flatMap BandReadOut.bandReport))
            cBack late laterMulti outs) := by
  induction hJobs with
  | nil =>
    intro offset hOff _ pastItems frontItems keys provenance bad w mid midS outs hRead _ _
    have hGe : ¬ offset < m := by simp at hOff; omega
    rw [Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom, dite_eq_right hGe] at hRead
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    refine ⟨pastItems, frontItems, keys, provenance, [], 0, [], rfl, .nil, ?_⟩
    simpa only [List.flatMap_nil, missed, Bool.or_false] using
      ⟨Wave3GConcreteGoldenOddNarrowBandExecCm.LaterBandChain.done pastItems frontItems keys provenance bad w⟩
  | cons j js hDesc hRest ih =>
    intro offset hOff hSuffix pastItems frontItems keys provenance bad w mid midS outs hRead hCov hNoMissAll
    have hLt : offset < m := by simp only [List.length_cons] at hOff; omega
    rw [Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom, dite_eq_left hLt,
      Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨bHead, mid1, hHeadRead, hTailBind⟩ := hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hTailBind
    obtain ⟨restOuts, mid2, hTailRead, hDone⟩ := hTailBind
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    obtain ⟨hOutsEq, hMid2Eq⟩ := hDone
    subst hOutsEq; rw [hMid2Eq] at hTailRead
    obtain ⟨cHead, rfl, _, hHeadExact⟩ := reader_read_exact_prefix _ _ _ _ hHeadRead
    obtain ⟨hCovHead, hCovTail⟩ := covers_split_drop hCov
    simp only [List.flatMap_cons, LaterBandTargetLatchCm.missed_append, Bool.or_eq_false_iff] at hNoMissAll
    have hJobEq : j = allJobs[offset]'(hLt.trans_eq hAllLen.symm) := by
      simpa only [List.getElem_cons_zero, Nat.add_zero] using hSuffix 0 (Nat.zero_lt_succ _)
    obtain ⟨sizeH, demandsH, workH, hBandH, hEvidH, hScanH⟩ :=
      execStep.step ⟨offset, hLt⟩ js pastItems frontItems firstKeys keys provenance bad
        w bHead cHead hHeadExact hCovHead hNoMissAll.1
    rw [← hJobEq] at hBandH hEvidH hScanH
    let stepH : Wave3GConcreteGoldenOddNarrowBandExecCm.LaterBandStep N main seed c s is firstKeys j js
        (NarrowOddCertificateSurveyCm.rows pastItems)
        (NarrowOddCertificateSurveyCm.rows frontItems) keys provenance bad w := {
      descending := hDesc, newItems := bHead.items, first := bHead.multis, size := sizeH,
      demands := demandsH, report := bHead.bandReport, coins := cHead, work := workH,
      band := hBandH, scan := hScanH, fair := hCovHead }
    obtain ⟨pEI, fEI, eK, eP, cBackRest, lateRest, lmRest, rfl, hEvidRest, ⟨tailChain⟩⟩ :=
      ih (offset + 1) (by simp only [List.length_cons] at hOff; omega)
        (fun k hk => by
          have := hSuffix (k + 1) (Nat.succ_lt_succ hk)
          simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using this)
        (pastItems ++ frontItems) bHead.items
        ((certificates bHead.multis).reverse ++ keys)
        ((BandProgressTapesCm.tagged sizeH demandsH).reverse ++ provenance)
        (bad || missed bHead.bandReport) (Fair.drop cHead.length w) mid1 midS restOuts
        hTailRead hCovTail hNoMissAll.2
    have hBadAssoc :
        ((bad || missed bHead.bandReport) || missed (restOuts.flatMap BandReadOut.bandReport)) =
        (bad || missed ((bHead :: restOuts).flatMap BandReadOut.bandReport)) := by
      simp only [List.flatMap_cons, LaterBandTargetLatchCm.missed_append, Bool.or_assoc]
    rw [hBadAssoc] at tailChain
    refine ⟨pEI, fEI, eK, eP, cHead ++ cBackRest,
      NarrowHistoryRollCm.fee j (NarrowOddCertificateSurveyCm.rows frontItems)
        (NarrowOddCertificateSurveyCm.rows bHead.items) sizeH demandsH workH + 2 + lateRest,
      bHead.multis ++ lmRest, (List.append_assoc _ _ _).symm, .cons hEvidH hEvidRest, ?_⟩
    cases bHead with
    | mk certsB repB multisB itemsB =>
      exact ⟨Wave3GConcreteGoldenOddNarrowBandExecCm.LaterBandChain.step stepH certsB tailChain⟩

/-- Master forward bridge from `(adaptiveNarrowOfStep stepReader).read midN = some (out, midS)`
with `missed out.report = false` and `ShiftedAdaptiveExec` directly to `TwoPassOddNarrowData N`,
`CofinalOddNarrowRunCm.block.Exec`, `Draw.Covers`, `CofinalOddTwoPassRationalReceiptCm.Finished`,
AND full `BandCertEvidence` across all bands for `concreteNarrowMultiCert_of_twoPass`! -/
theorem buildTwoPass_of_shiftedAdaptiveRead
    {N nGrp mSlot base m : ℕ}
    {acc : List (Accepted nGrp)} {grpBook : T}
    {stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut}
    (mInst : Store CofinalWinningDriverCm.Tape Cell)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (main : List (Record N))
    (firstJob : Job) (restJobs : List Job) (provenance : List Cell)
    (fair : Stream)
    (hDesc0 : firstJob.lower ≤ firstJob.upper)
    (hJobs : Wave3GConcreteGoldenAdaptiveNarrowCm.ContiguousBandJobs base firstJob.lower restJobs)
    (hLen : (firstJob :: restJobs).length = m)
    (execStep : ShiftedAdaptiveExec (mSlot := mSlot) acc grpBook stepReader main seed c s is (firstJob :: restJobs) hLen)
    (hStartOn : ∀ p,
      NarrowFirstResultHandoffCm.bank
        (HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state seed c s is firstJob restJobs [] [] [] [] provenance false) [] []) [] p =
      mInst (CofinalOddNarrowRunCm.historyPort p))
    (hOutBlankAll : ∀ (last : Store NarrowHistoryDensePortsCm.History Cell) (firstBad : Bool)
      (i : NarrowHistoryResultTransferCm.Item),
      CofinalOddNarrowRunCm.resident
        (CofinalOddNarrowRunCm.afterHistory mInst (NarrowFirstResultHandoffCm.bank last (LaterBandTargetLatchCm.latch firstBad)))
        (NarrowHistoryResultTransferCm.target i) = [])
    (midN midS : List Bool) (out : Wave3GConcreteGoldenOddNarrowReachCm.NarrowAfterWideOut)
    (hRead : (Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowOfStep stepReader).read midN = some (out, midS))
    (hCov : Draw.Covers fair 0 midN)
    (hNoMiss : missed out.report = false) :
    ∃ (d : Wave3GConcreteGoldenOddNarrowReachCm.TwoPassOddNarrowData N) (outs : List BandReadOut),
      d.mInst = mInst ∧
      d.j = firstJob ∧
      d.js = restJobs ∧
      midN = (d.front ++ d.back) ++ midS ∧
      d.firstMulti = out.firstMulti ∧
      d.laterMulti = out.laterMulti ∧
      d.pastEnd = NarrowOddCertificateSurveyCm.rows out.pastItems ∧
      d.frontEnd = NarrowOddCertificateSurveyCm.rows out.frontItems ∧
      (d.firstBad || d.endBad) = false ∧
      out.pastItems ++ out.frontItems = outs.flatMap BandReadOut.items ∧
      out.firstMulti ++ out.laterMulti = outs.flatMap BandReadOut.multis ∧
      List.Forall₂ (BandCertEvidence (N := N) (m := mSlot) acc grpBook) (firstJob :: restJobs) outs ∧
      (let r := Wave3GConcreteGoldenOddNarrowReachCm.buildOddNarrowReach d
       CofinalOddNarrowRunCm.block.Exec mInst
         (CofinalOddNarrowRunCm.returned mInst (CofinalOddNarrowReachedClockCm.done r))
         (d.front ++ d.back) (CofinalOddNarrowReachedClockCm.work r) ∧
       Draw.Covers fair 0 (d.front ++ d.back) ∧
       CofinalOddTwoPassRationalReceiptCm.Finished main base firstJob.upper
         out.firstMulti out.laterMulti (CofinalOddNarrowReachedClockCm.done r)) := by
  have hPos : 0 < m := by simp only [List.length_cons] at hLen; omega
  unfold Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowOfStep at hRead
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
  obtain ⟨outs, midEnd, hBandsRead, hAsmDone⟩ := hRead
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hAsmDone
  obtain ⟨hOutEq, hMidEndEq⟩ := hAsmDone
  subst hOutEq; rw [hMidEndEq] at hBandsRead
  rw [Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom, dite_eq_left hPos,
    Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hBandsRead
  obtain ⟨b0, midAfter0, hRead0, hRestBind⟩ := hBandsRead
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRestBind
  obtain ⟨laterOuts, midEnd', hLaterRead, hConsDone⟩ := hRestBind
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hConsDone
  obtain ⟨hOutsEq, hMidEnd'Eq⟩ := hConsDone
  subst hOutsEq; rw [hMidEnd'Eq] at hLaterRead
  have hRepSplit : missed b0.bandReport = false ∧ missed (laterOuts.flatMap BandReadOut.bandReport) = false := by
    have hRep : (Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide (b0 :: laterOuts)).report =
        b0.bandReport ++ laterOuts.flatMap BandReadOut.bandReport := by
      simp [Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide]
    rw [hRep, LaterBandTargetLatchCm.missed_append, Bool.or_eq_false_iff] at hNoMiss
    exact hNoMiss
  obtain ⟨cFront, rfl, _, hExact0⟩ := reader_read_exact_prefix _ _ _ _ hRead0
  obtain ⟨hCov0, hCovRest⟩ := covers_split_drop hCov
  obtain ⟨size0, demands0, early, hBand0, hEvid0, hScan0⟩ :=
    execStep.step ⟨0, hPos⟩ restJobs [] [] [] [] provenance false fair b0 cFront hExact0 hCov0 hRepSplit.1
  simp only [List.getElem_cons_zero] at hBand0 hEvid0 hScan0
  have hScan0' : (NarrowOddHistoryCallbackCm.fixed true).Exec
      (HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seed c s is firstJob restJobs [] [] [] [] provenance false) [] [])
      (HistoryDemandEmitCm.surveyState
        (HistoryBandRollCm.returned seed c s is firstJob restJobs [] []
          (NarrowOddCertificateSurveyCm.rows b0.items)
          [] (certificates b0.multis).reverse provenance size0 demands0 (missed b0.bandReport)) [] [])
      cFront early := by
    simpa only [NarrowOddCertificateSurveyCm.rows, List.map_nil, List.append_nil, Bool.false_or] using hScan0
  obtain ⟨pastEndItems, frontEndItems, endKeys, endProgress, cBack, late, laterMulti, rfl, hEvidRest, ⟨chain⟩⟩ :=
    buildLaterChain_of_shiftedAdaptiveRead execStep (certificates b0.multis).reverse hJobs
      1 (by simp only [List.length_cons] at hLen; omega)
      (fun k hk => by simp only [List.getElem_cons_succ, Nat.add_comm 1 k])
      [] b0.items [] ((BandProgressTapesCm.tagged size0 demands0).reverse ++ provenance) false
      (Fair.drop cFront.length fair) midAfter0 midS laterOuts
      (by simpa only [List.nil_append] using hLaterRead) hCovRest hRepSplit.2
  let firstBad := missed b0.bandReport
  let endBad := false || missed (laterOuts.flatMap BandReadOut.bandReport)
  let d : Wave3GConcreteGoldenOddNarrowReachCm.TwoPassOddNarrowData N := {
    mInst := mInst, seed := seed, c := c, s := s, is := is, main := main, base := base,
    j := firstJob, js := restJobs, firstFront := NarrowOddCertificateSurveyCm.rows b0.items,
    pastEnd := NarrowOddCertificateSurveyCm.rows pastEndItems,
    frontEnd := NarrowOddCertificateSurveyCm.rows frontEndItems,
    provenance := provenance, size := size0, demands := demands0, endKeys := endKeys,
    endProgress := endProgress, firstBad := firstBad, endBad := endBad, fair := fair,
    firstMulti := b0.multis, laterMulti := laterMulti, front := cFront, back := cBack,
    early := early, late := late, descending := hDesc0, begin := hBand0, head := hScan0',
    aFair := hCov0, tail := Wave3GConcreteGoldenOddNarrowBandExecCm.buildLaterChain chain,
    hStartOn := hStartOn, hOutBlank := fun i => hOutBlankAll _ _ i }
  obtain ⟨hExec, hCovNar, hFin⟩ := Wave3GConcreteGoldenOddNarrowReachCm.twoPass_oddNarrow_exec_and_finished d
  obtain ⟨hItemsSum, hMultisSum, hAsm⟩ := Wave3GConcreteGoldenOddNarrowBandExecCm.laterBandChain_items_eq chain
  have hAsm0 := hAsm b0 rfl rfl
  refine ⟨d, b0 :: laterOuts, rfl, rfl, rfl, (List.append_assoc _ _ _).symm, rfl, hAsm0.2.2.symm,
    congrArg NarrowOddCertificateSurveyCm.rows hAsm0.1.symm,
    congrArg NarrowOddCertificateSurveyCm.rows hAsm0.2.1.symm, ?_, ?_, ?_, .cons hEvid0 hEvidRest,
    hExec, hCovNar, ?_⟩
  · change (missed b0.bandReport || (false || missed (laterOuts.flatMap BandReadOut.bandReport))) = false
    rw [hRepSplit.1, hRepSplit.2]; rfl
  · rw [hAsm0.1, hAsm0.2.1, hItemsSum]
    simp only [List.nil_append, List.flatMap_cons]
  · change b0.multis ++ (Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide (b0 :: laterOuts)).laterMulti =
      (b0 :: laterOuts).flatMap BandReadOut.multis
    rw [hAsm0.2.2, hMultisSum, List.flatMap_cons]
  · change CofinalOddTwoPassRationalReceiptCm.Finished main base firstJob.upper
      b0.multis (Wave3GConcreteGoldenOddNarrowReachCm.assembleNarrowAfterWide (b0 :: laterOuts)).laterMulti
      (CofinalOddNarrowReachedClockCm.done (Wave3GConcreteGoldenOddNarrowReachCm.buildOddNarrowReach d))
    rw [hAsm0.2.2]
    exact hFin

end Wave3GConcreteGoldenNarrowPlanBridgeCm

#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedLimit_rate
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.project_call_sized
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.selected_shifted_sized
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.allFields_shifted_sized
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.packets_ready_shifted
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.raw_atKey_source_le
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.counters_atKey_source_le
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.install_shifted_plans
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.install_shifted_plans_at
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.box_of_validShellReq
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.reportAt_marked_of_validShellReq
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.validNorm_of_validShellReq_source
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.validNorm_of_validShellReq_marked
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.decode_ordered_reader
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.fieldShellPass_of_read
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.lapKind_exec_of_read
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.sourceWindows_trace_of_shifted
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.shiftedBook_eq_padded_encoded
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.exists_canon_sourceQueue_trace
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.BandCertEvidence.item_box
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.singleBand_exec_of_shifted_bundle
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.buildShiftedAdaptiveExec_of_bundles
#print axioms Wave3GConcreteGoldenNarrowPlanBridgeCm.buildTwoPass_of_shiftedAdaptiveRead
