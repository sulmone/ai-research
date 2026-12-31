/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ArchivedMixedMainCm
public import ReachedMixedLedgerCm
public import BitTapeLookupTickets
public import ExpandedRadixRecoveryCm
public import BitTapeModMount
public import Batteries.Tactic.OpenPrivate
import all ArchivedMixedMainCm
import all ReachedMixedLedgerCm
import all BitTapeLookupTickets
import all BitTapeModMount
public import FullExpandedFrameLedgerCm
public import PrivateRowChronologyCm
public import RetainedMainPeelCm
public import MainExpandedFlagsCm
public import ExpandedSignedParityCm
public import ExpandedFrameWalkCm
import all ExpandedFrameWalkCm
public import MixedMainFrameCallbackCm
import all MixedMainFrameCallbackCm
public import MixedPeeledFrameCm
import all MixedPeeledFrameCm
import all ExpandedSignedSplitCm
import all OrderedPhysicalPeelCm
import all RetainedSignedMainFramesCm
import all ExpandedSignedParityCm
import all RetainedMainPeelCm
import all TreeTapePairCm
import all MixedMainFramePhasesCm

public section

/-! Select the reached qualified private prefix once, unpack the resident
probe context in linear `BitTape` time, peel all retained rows in `Rate (2 * B)`,
resolve Narrow archive lookups via one batched `BitTape.Lookup` radix join in
`Rate B`, and run one `Walk.block` pass with only `(orders, c.probes.mixed.tree)`
in `ctx` (`Rate (B + 3 * η)`). -/
noncomputable section
namespace PrivateMixedLedgersCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitYBackend (Rate Cost)
open BitTape.Packing.Queue (place)
open TreeIO (state tape width word)
open PhysicalSignedPeelingCm (StampedAtom Row atomTree)
open OrderedPhysicalPeelCm (peeled frames)
open WideCompletionGateCm (eligible)
open LaterBandTargetLatchCm (latch missed)
open InitialMainSignedLedgerCm (ReachedRow)
open ReachedMixedLedgerCm (Ready)
open ExpandedSignedLedgerAppendCm (stream)
open FullExpandedFrameLedgerCm (bank expandedPort)
open ExpandedRadixRecoveryCm (injection)
open BitYPrivate (listTree)
open Wave3GCRTParityLabels (Column code rational)
open SparseSequentialJoin (lookup attach Ordered)
open ExpandedSignedParityCm (keyFee)
open private selected_map from ReachedMixedLedgerCm open private mount mounted retainedSource privateWalk machineLink from FullExpandedFrameLedgerCm open private transfer transferExec finish from PrivateRowChronologyCm open private projection from RetainedMainPeelCm open private append_flags from MainExpandedFlagsCm open private rationalCode positiveCode from ExpandedSignedParityCm
open private queueLink callLink writeLink from ExpandedFrameWalkCm
open MixedMainFrameCallbackCm (unwrap)
open private inputLink peelLink frameLink project load copyRules peel answer stop armRule reset
  workFrame jobWire jobFlag savedOriginal peelWord targetRules savedGuard from MixedMainFrameCallbackCm
open private pairLink joinLink copyOriginal copyRow save arm split pair from MixedPeeledFrameCm
open private baseLink capture archiveLink scratch source append from ArchivedMixedMainCm

set_option warningAsError true
set_option maxRecDepth 35000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 120000

abbrev Work := ArchivedMixedMainCm.Work
abbrev Port := FullExpandedFrameLedgerCm.Port Work

local instance : DecidableEq Port := Classical.decEq _
local instance : DecidableEq MixedPeeledFrameCm.Port := Classical.decEq _
local instance : DecidableEq MixedMainFrameCallbackCm.Port := Classical.decEq _
local instance : DecidableEq ArchivedMixedMainCm.Port := Classical.decEq _

@[expose] def signedPort : Port := .inr (.inl (.inr ArchivedMixedMainCm.signedArchive))
@[expose] def countPort : Port := .inl (.inl QualifiedRetainedMainCm.countPort)

@[expose] def result {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (r : Ready (N:=N) c field report limit) : Row StampedAtom :=
  peeled r.signed (eligible report c.wide++c.narrow)

@[expose] def work (c : MixedMainFrameCallbackCm.Resident) (archive : List Cell) :=
  ArchivedMixedMainCm.work (MixedMainFrameCallbackCm.work c) [] archive

private def archBank (s : Store MixedMainFrameCallbackCm.Port Cell) (sc arch : List Cell) :
    Store ArchivedMixedMainCm.Port Cell
  | .inl p => s (.inl p)
  | .inr (.inl p) => s (.inr p)
  | .inr (.inr b) => if b then arch else sc

/-! ## Section 1. Linear `BitTape` Tree-Unpacking, Frame-Popping & Reply-Bundling Rules -/

inductive SplitPort where
  | src | rev | stk | out
  deriving DecidableEq

instance : Fintype SplitPort :=
  ⟨{.src, .rev, .stk, .out}, by intro i; cases i <;> simp⟩

private def splitBank (src rev stk out : List Cell) : Store SplitPort Cell
  | .src => src
  | .rev => rev
  | .stk => stk
  | .out => out

inductive SplitPC where
  | start | scan | flip | done
  deriving DecidableEq

instance : Fintype SplitPC :=
  ⟨{.start, .scan, .flip, .done}, by intro i; cases i <;> simp⟩

private def splitRule : Rule SplitPort Cell SplitPC
  | .start, v =>
    match v .src with
    | some (.bit false) => (.scan, fun | .src => .pop | .stk => .push (.bit true) | _ => .stay)
    | _ => (.done, fun _ => .stay)
  | .scan, v =>
    match v .stk with
    | none => (.flip, fun _ => .stay)
    | some _ =>
      match v .src with
      | some (.bit true) =>
        (.scan, fun | .src => .pop | .rev => .push (.bit true) | .stk => .pop | .out => .stay)
      | some (.bit false) =>
        (.scan, fun | .src => .pop | .rev => .push (.bit false) | .stk => .push (.bit true) | .out => .stay)
      | _ => (.done, fun _ => .stay)
  | .flip, v =>
    match v .rev with
    | some c => (.flip, fun | .rev => .pop | .out => .push c | _ => .stay)
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem split_stopped : Stopped splitRule .done := fun _ => rfl

private def splitPairBlock : Block SplitPort :=
  (Sweep.identity SplitPort).call splitRule .start .done split_stopped

private theorem split_scan_tree (a : T) (tail rev stk out : List Cell) :
    Runs splitRule .scan (splitBank (tape a ++ tail) rev (.bit true :: stk) out)
      .scan (splitBank tail ((tape a).reverse ++ rev) stk out) (width a) := by
  induction a generalizing tail rev stk with
  | nil =>
    have h : tape .nil ++ tail = .bit true :: tail := rfl
    rw [h, TreeIO.nil_width]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | pair x y ihx ihy =>
    have h : tape (.pair x y) ++ tail = .bit false :: (tape x ++ (tape y ++ tail)) := by
      simp [tape, word, bits]
    rw [h, TreeIO.pair_width]
    have s0 : Runs splitRule .scan
        (splitBank (.bit false :: (tape x ++ (tape y ++ tail))) rev (.bit true :: stk) out)
        .scan (splitBank (tape x ++ (tape y ++ tail)) (.bit false :: rev) (.bit true :: .bit true :: stk) out) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s1 := ihx (tape y ++ tail) (.bit false :: rev) (.bit true :: stk)
    have s2 := ihy tail ((tape x).reverse ++ (.bit false :: rev)) stk
    have revEq : (tape y).reverse ++ ((tape x).reverse ++ (.bit false :: rev)) =
        (tape (.pair x y)).reverse ++ rev := by
      simp [tape, word, bits, List.reverse_append, List.append_assoc]
    rw [revEq] at s2
    exact ((s0.trans s1).trans s2).mono (by omega)

private theorem split_flip_runs (rev src out : List Cell) :
    Runs splitRule .flip (splitBank src rev [] out)
      .done (splitBank src [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil =>
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c cs ih =>
    have s0 : Runs splitRule .flip (splitBank src (c :: cs) [] out)
        .flip (splitBank src cs [] (c :: out)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm, Nat.add_assoc] using s0.trans (ih (c :: out))

private theorem splitPair_exec (a b : T) :
    splitPairBlock.Exec (splitBank (tape (.pair a b)) [] [] [])
      (splitBank (tape b) [] [] (tape a)) (2 * width a + 3) := by
  have h0 : tape (.pair a b) = .bit false :: (tape a ++ tape b) := by
    simp [tape, word, bits]
  have s0 : Runs splitRule .start (splitBank (tape (.pair a b)) [] [] [])
      .scan (splitBank (tape a ++ tape b) [] [.bit true] []) 1 := by
    rw [h0]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  have s1 := split_scan_tree a (tape b) [] [] []
  rw [List.append_nil] at s1
  have s2 : Runs splitRule .scan (splitBank (tape b) (tape a).reverse [] [])
      .flip (splitBank (tape b) (tape a).reverse [] []) 1 :=
    Runs.one rfl (by intro i; cases i <;> rfl)
  have s3 := split_flip_runs (tape a).reverse (tape b) []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, TreeIO.tape_len] at s3
  have total : Runs splitRule .start (splitBank (tape (.pair a b)) [] [] [])
      .done (splitBank (tape b) [] [] (tape a)) (2 * width a + 3) :=
    (((s0.trans s1).trans s2).trans s3).mono (by omega)
  exact (Sweep.identity SplitPort).invoke split_stopped total
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)

/-- Pop one `.last`-terminated `Packing.segment x` from `.src` onto `.out` as `tape x`. -/
inductive PopPort where
  | src | rev | out
  deriving DecidableEq

instance : Fintype PopPort :=
  ⟨{.src, .rev, .out}, by intro i; cases i <;> simp⟩

private def popBank (src rev out : List Cell) : Store PopPort Cell
  | .src => src
  | .rev => rev
  | .out => out

inductive PopPC where
  | copy | flip | done
  deriving DecidableEq

instance : Fintype PopPC :=
  ⟨{.copy, .flip, .done}, by intro i; cases i <;> simp⟩

private def popFrameRule : Rule PopPort Cell PopPC
  | .copy, v =>
    match v .src with
    | some (.bit b) => (.copy, fun | .src => .pop | .rev => .push (.bit b) | .out => .stay)
    | some .last => (.flip, fun | .src => .pop | _ => .stay)
    | _ => (.done, fun _ => .stay)
  | .flip, v =>
    match v .rev with
    | some c => (.flip, fun | .rev => .pop | .out => .push c | .src => .stay)
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem popFrame_stopped : Stopped popFrameRule .done := fun _ => rfl

private def popFrameBlock : Block PopPort :=
  (Sweep.identity PopPort).call popFrameRule .copy .done popFrame_stopped

private theorem popFrame_bits (bs : List Bool) (tail rev out : List Cell) :
    Runs popFrameRule .copy (popBank (bits bs ++ tail) rev out)
      .copy (popBank tail ((bits bs).reverse ++ rev) out) bs.length := by
  induction bs generalizing rev with
  | nil => exact .refl _ _
  | cons b bs ih =>
    have s0 : Runs popFrameRule .copy (popBank (.bit b :: (bits bs ++ tail)) rev out)
        .copy (popBank (bits bs ++ tail) (.bit b :: rev) out) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [bits, List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
      List.map_nil, List.nil_append, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm] using s0.trans (ih (.bit b :: rev))

private theorem popFrame_flip (rev src out : List Cell) :
    Runs popFrameRule .flip (popBank src rev out)
      .done (popBank src [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c cs ih =>
    have s0 : Runs popFrameRule .flip (popBank src (c :: cs) out)
        .flip (popBank src cs (c :: out)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm, Nat.add_assoc] using s0.trans (ih (c :: out))

private theorem popFrame_exec (x : T) (rest : List Cell) :
    popFrameBlock.Exec (popBank (Packing.segment x ++ rest) [] [])
      (popBank rest [] (tape x)) (2 * width x + 2) := by
  have segEq : Packing.segment x ++ rest = bits (word x) ++ (.last :: rest) := by
    simp [Packing.segment, tape]
  have s0 := popFrame_bits (word x) (.last :: rest) [] []
  rw [List.append_nil, ← segEq] at s0
  have s1 : Runs popFrameRule .copy (popBank (.last :: rest) (bits (word x)).reverse [])
      .flip (popBank rest (bits (word x)).reverse []) 1 :=
    Runs.one rfl (by intro i; cases i <;> rfl)
  have s2 := popFrame_flip (bits (word x)).reverse rest []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at s2
  change Runs popFrameRule .flip (popBank rest (tape x).reverse [])
    .done (popBank rest [] (tape x)) ((tape x).length + 1) at s2
  rw [TreeIO.tape_len] at s2
  have hw : (word x).length = width x := rfl
  rw [hw] at s0
  have total : Runs popFrameRule .copy (popBank (Packing.segment x ++ rest) [] [])
      .done (popBank rest [] (tape x)) (2 * width x + 2) :=
    ((s0.trans s1).trans s2).mono (by omega)
  exact (Sweep.identity PopPort).invoke popFrame_stopped total
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)

/-- Convert `tape (ReversePublicFrontierTreeCm.rows rs)` into `batch frame rs` in linear time. -/
inductive RowsPort where
  | src | stk | rev | out
  deriving DecidableEq

instance : Fintype RowsPort :=
  ⟨{.src, .stk, .rev, .out}, by intro i; cases i <;> simp⟩

private def rowsBank (src stk rev out : List Cell) : Store RowsPort Cell
  | .src => src
  | .stk => stk
  | .rev => rev
  | .out => out

inductive RowsPC where
  | next | scan | flip | done
  deriving DecidableEq

instance : Fintype RowsPC :=
  ⟨{.next, .scan, .flip, .done}, by intro i; cases i <;> simp⟩

private def rowsRule : Rule RowsPort Cell RowsPC
  | .next, v =>
    match v .src with
    | some (.bit true) => (.flip, fun | .src => .pop | _ => .stay)
    | some (.bit false) => (.scan, fun | .src => .pop | .stk => .push (.bit true) | _ => .stay)
    | _ => (.done, fun _ => .stay)
  | .scan, v =>
    match v .stk with
    | none => (.next, fun | .rev => .push .last | _ => .stay)
    | some _ =>
      match v .src with
      | some (.bit true) =>
        (.scan, fun | .src => .pop | .rev => .push (.bit true) | .stk => .pop | .out => .stay)
      | some (.bit false) =>
        (.scan, fun | .src => .pop | .rev => .push (.bit false) | .stk => .push (.bit true) | .out => .stay)
      | _ => (.done, fun _ => .stay)
  | .flip, v =>
    match v .rev with
    | some c => (.flip, fun | .rev => .pop | .out => .push c | _ => .stay)
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem rows_stopped : Stopped rowsRule .done := fun _ => rfl

private def rowsToBatchBlock : Block RowsPort :=
  (Sweep.identity RowsPort).call rowsRule .next .done rows_stopped

private theorem rows_scan_tree (a : T) (tail stk rev out : List Cell) :
    Runs rowsRule .scan (rowsBank (tape a ++ tail) (.bit true :: stk) rev out)
      .scan (rowsBank tail stk ((tape a).reverse ++ rev) out) (width a) := by
  induction a generalizing tail stk rev with
  | nil =>
    have h : tape .nil ++ tail = .bit true :: tail := rfl
    rw [h, TreeIO.nil_width]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | pair x y ihx ihy =>
    have h : tape (.pair x y) ++ tail = .bit false :: (tape x ++ (tape y ++ tail)) := by
      simp [tape, word, bits]
    rw [h, TreeIO.pair_width]
    have s0 : Runs rowsRule .scan
        (rowsBank (.bit false :: (tape x ++ (tape y ++ tail))) (.bit true :: stk) rev out)
        .scan (rowsBank (tape x ++ (tape y ++ tail)) (.bit true :: .bit true :: stk) (.bit false :: rev) out) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s1 := ihx (tape y ++ tail) (.bit true :: stk) (.bit false :: rev)
    have s2 := ihy tail stk ((tape x).reverse ++ (.bit false :: rev))
    have revEq : (tape y).reverse ++ ((tape x).reverse ++ (.bit false :: rev)) =
        (tape (.pair x y)).reverse ++ rev := by
      simp [tape, word, bits, List.reverse_append, List.append_assoc]
    rw [revEq] at s2
    exact ((s0.trans s1).trans s2).mono (by omega)

private theorem rows_collect (rs : List CorrectedPrivateSurveyCm.Public) (rev : List Cell) :
    Runs rowsRule .next (rowsBank (tape (ReversePublicFrontierTreeCm.rows rs)) [] rev [])
      .flip (rowsBank [] [] ((batch CorrectedPublicLowerDemandCm.frame rs).reverse ++ rev) [])
      ((batch CorrectedPublicLowerDemandCm.frame rs).length + rs.length + 1) := by
  induction rs generalizing rev with
  | nil =>
    have h : tape (ReversePublicFrontierTreeCm.rows []) = [.bit true] := rfl
    rw [h]
    simpa [batch] using (Runs.one rfl (by intro i; cases i <;> rfl) :
      Runs rowsRule .next (rowsBank [.bit true] [] rev []) .flip (rowsBank [] [] rev []) 1)
  | cons r rs ih =>
    let f := CorrectedPublicLowerDemandCm.frame r
    have h0 : tape (ReversePublicFrontierTreeCm.rows (r :: rs)) =
        .bit false :: (tape f ++ tape (ReversePublicFrontierTreeCm.rows rs)) := by
      simp [ReversePublicFrontierTreeCm.rows, f, tape, word, bits]
    have s0 : Runs rowsRule .next (rowsBank (tape (ReversePublicFrontierTreeCm.rows (r :: rs))) [] rev [])
        .scan (rowsBank (tape f ++ tape (ReversePublicFrontierTreeCm.rows rs)) [.bit true] rev []) 1 := by
      rw [h0]
      exact Runs.one rfl (by intro i; cases i <;> rfl)
    have s1 := rows_scan_tree f (tape (ReversePublicFrontierTreeCm.rows rs)) [] rev []
    have s2 : Runs rowsRule .scan
        (rowsBank (tape (ReversePublicFrontierTreeCm.rows rs)) [] ((tape f).reverse ++ rev) [])
        .next (rowsBank (tape (ReversePublicFrontierTreeCm.rows rs)) []
          ((Packing.segment f).reverse ++ rev) []) 1 := by
      have segRev : .last :: ((tape f).reverse ++ rev) = (Packing.segment f).reverse ++ rev := by
        simp [Packing.segment, List.reverse_append]
      rw [← segRev]
      exact Runs.one rfl (by intro i; cases i <;> rfl)
    have s3 := ih ((Packing.segment f).reverse ++ rev)
    have eqOut : (batch CorrectedPublicLowerDemandCm.frame rs).reverse ++ ((Packing.segment f).reverse ++ rev) =
        (batch CorrectedPublicLowerDemandCm.frame (r :: rs)).reverse ++ rev := by
      simp [batch, f, List.reverse_append, List.append_assoc]
    rw [eqOut] at s3
    have lenEq : (batch CorrectedPublicLowerDemandCm.frame (r :: rs)).length =
        width f + 1 + (batch CorrectedPublicLowerDemandCm.frame rs).length := by
      simp only [batch, List.flatMap_cons, List.length_append, Packing.segment,
        List.length_singleton, TreeIO.tape_len, f]
    exact (((s0.trans s1).trans s2).trans s3).mono (by rw [lenEq, List.length_cons]; omega)

private theorem rows_flip (rev out : List Cell) :
    Runs rowsRule .flip (rowsBank [] [] rev out)
      .done (rowsBank [] [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c cs ih =>
    have s0 : Runs rowsRule .flip (rowsBank [] [] (c :: cs) out)
        .flip (rowsBank [] [] cs (c :: out)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm, Nat.add_assoc] using s0.trans (ih (c :: out))

private theorem rowsToBatch_exec (rs : List CorrectedPrivateSurveyCm.Public) :
    rowsToBatchBlock.Exec (rowsBank (tape (ReversePublicFrontierTreeCm.rows rs)) [] [] [])
      (rowsBank [] [] [] (batch CorrectedPublicLowerDemandCm.frame rs))
      (2 * (batch CorrectedPublicLowerDemandCm.frame rs).length + rs.length + 2) := by
  have s0 := rows_collect rs []
  rw [List.append_nil] at s0
  have s1 := rows_flip (batch CorrectedPublicLowerDemandCm.frame rs).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at s1
  have total : Runs rowsRule .next (rowsBank (tape (ReversePublicFrontierTreeCm.rows rs)) [] [] [])
      .done (rowsBank [] [] [] (batch CorrectedPublicLowerDemandCm.frame rs))
      (2 * (batch CorrectedPublicLowerDemandCm.frame rs).length + rs.length + 2) :=
    (s0.trans s1).mono (by omega)
  exact (Sweep.identity RowsPort).invoke rows_stopped total
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)

/-- Bundle each row skeleton with its pre-fetched Narrow archive frames from `BitTape.Lookup`. -/
inductive BundlePort where
  | skelSrc | cntSrc | replySrc | rev | out
  deriving DecidableEq

instance : Fintype BundlePort :=
  ⟨{.skelSrc, .cntSrc, .replySrc, .rev, .out}, by intro i; cases i <;> simp⟩

private def bundleBank (skel cnt reply rev out : List Cell) : Store BundlePort Cell
  | .skelSrc => skel
  | .cntSrc => cnt
  | .replySrc => reply
  | .rev => rev
  | .out => out

inductive BundlePC where
  | nextRow | copySkel | nextAtom | skipHeader | copyReply | sealRow | flip | done
  deriving DecidableEq

instance : Fintype BundlePC :=
  ⟨{.nextRow, .copySkel, .nextAtom, .skipHeader, .copyReply, .sealRow, .flip, .done},
    by intro i; cases i <;> simp⟩

private def bundleRule : Rule BundlePort Cell BundlePC
  | .nextRow, v =>
    match v .skelSrc with
    | none => (.flip, fun _ => .stay)
    | some _ => (.copySkel, fun | .rev => .push (.bit false) | _ => .stay)
  | .copySkel, v =>
    match v .skelSrc with
    | some (.bit b) => (.copySkel, fun | .skelSrc => .pop | .rev => .push (.bit b) | _ => .stay)
    | some .last => (.nextAtom, fun | .skelSrc => .pop | _ => .stay)
    | _ => (.done, fun _ => .stay)
  | .nextAtom, v =>
    match v .cntSrc with
    | some (.bit false) =>
      (.skipHeader, fun | .cntSrc => .pop | .rev => .push (.bit false) | _ => .stay)
    | some (.bit true) =>
      (.sealRow, fun | .cntSrc => .pop | .rev => .push (.bit true) | _ => .stay)
    | _ => (.done, fun _ => .stay)
  | .skipHeader, v =>
    match v .replySrc with
    | some .sep => (.copyReply, fun | .replySrc => .pop | _ => .stay)
    | some _ => (.skipHeader, fun | .replySrc => .pop | _ => .stay)
    | none => (.done, fun _ => .stay)
  | .copyReply, v =>
    match v .replySrc with
    | some (.bit b) => (.copyReply, fun | .replySrc => .pop | .rev => .push (.bit b) | _ => .stay)
    | some .last => (.nextAtom, fun | .replySrc => .pop | _ => .stay)
    | _ => (.done, fun _ => .stay)
  | .sealRow, _ =>
    (.nextRow, fun | .rev => .push .last | _ => .stay)
  | .flip, v =>
    match v .rev with
    | some c => (.flip, fun | .rev => .pop | .out => .push c | _ => .stay)
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem bundle_stopped : Stopped bundleRule .done := fun _ => rfl

private def bundleBlock : Block BundlePort :=
  (Sweep.identity BundlePort).call bundleRule .nextRow .done bundle_stopped

private theorem bundle_copySkel_bits (bs : List Bool) (tail cnt reply rev out : List Cell) :
    Runs bundleRule .copySkel (bundleBank (bits bs ++ tail) cnt reply rev out)
      .copySkel (bundleBank tail cnt reply ((bits bs).reverse ++ rev) out) bs.length := by
  induction bs generalizing rev with
  | nil => exact .refl _ _
  | cons b bs ih =>
    have s0 : Runs bundleRule .copySkel (bundleBank (.bit b :: (bits bs ++ tail)) cnt reply rev out)
        .copySkel (bundleBank (bits bs ++ tail) cnt reply (.bit b :: rev) out) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [bits, List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
      List.map_nil, List.nil_append, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm] using s0.trans (ih (.bit b :: rev))

private theorem bundle_skipHeader_bits (bs : List Bool) (skel cnt tail rev out : List Cell) :
    Runs bundleRule .skipHeader (bundleBank skel cnt (bits bs ++ tail) rev out)
      .skipHeader (bundleBank skel cnt tail rev out) bs.length := by
  induction bs with
  | nil => exact .refl _ _
  | cons b bs ih =>
    have s0 : Runs bundleRule .skipHeader (bundleBank skel cnt (.bit b :: (bits bs ++ tail)) rev out)
        .skipHeader (bundleBank skel cnt (bits bs ++ tail) rev out) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [bits, List.map_cons, List.cons_append, List.length_cons, Nat.add_comm] using s0.trans ih

private theorem bundle_copyReply_bits (bs : List Bool) (skel cnt tail rev out : List Cell) :
    Runs bundleRule .copyReply (bundleBank skel cnt (bits bs ++ tail) rev out)
      .copyReply (bundleBank skel cnt tail ((bits bs).reverse ++ rev) out) bs.length := by
  induction bs generalizing rev with
  | nil => exact .refl _ _
  | cons b bs ih =>
    have s0 : Runs bundleRule .copyReply (bundleBank skel cnt (.bit b :: (bits bs ++ tail)) rev out)
        .copyReply (bundleBank skel cnt (bits bs ++ tail) (.bit b :: rev) out) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [bits, List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
      List.map_nil, List.nil_append, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm] using s0.trans (ih (.bit b :: rev))

private def replyRows (i0 : ℕ) (arcs : List T) : List BitTape.Row :=
  (arcs.zipIdx i0).map fun p => (p.2, word p.1)

private theorem replyRows_append (i0 : ℕ) (a b : List T) :
    replyRows i0 (a ++ b) = replyRows i0 a ++ replyRows (i0 + a.length) b := by
  simp [replyRows, List.zipIdx_append, List.map_append]

private theorem bundle_atoms (w i0 : ℕ) (arcs : List T) (skel cntRest replyRest rev : List Cell) :
    Runs bundleRule .nextAtom
      (bundleBank skel (List.replicate arcs.length (Cell.bit false) ++ (Cell.bit true :: cntRest))
        (BitTape.output w (replyRows i0 arcs) ++ replyRest) rev [])
      .sealRow
      (bundleBank skel cntRest replyRest ((tape (listTree id arcs)).reverse ++ rev) [])
      ((arcs.map fun a : T => w + width a + 4).sum + 1) := by
  induction arcs generalizing i0 rev with
  | nil =>
    have h0 : tape (listTree id ([] : List T)) = [Cell.bit true] := rfl
    rw [h0]
    simpa [replyRows, BitTape.output, BitTape.block] using
      (Runs.one rfl (by intro i; cases i <;> rfl) :
        Runs bundleRule .nextAtom (bundleBank skel (Cell.bit true :: cntRest) replyRest rev [])
          .sealRow (bundleBank skel cntRest replyRest (Cell.bit true :: rev) []) 1)
  | cons a as ih =>
    let restCnt := List.replicate as.length (Cell.bit false) ++ (Cell.bit true :: cntRest)
    let restReply := BitTape.output w (replyRows (i0 + 1) as) ++ replyRest
    have outCons : BitTape.output w (replyRows i0 (a :: as)) ++ replyRest =
        .mark :: (bits (high i0 w) ++ (.sep :: (bits (word a) ++ (.last :: restReply)))) := by
      simp [replyRows, BitTape.output, BitTape.block, BitTape.stage, BitTape.pack, digits, bits,
        restReply, List.append_assoc]
    rw [List.length_cons, List.replicate_succ, List.cons_append, outCons]
    have s0 : Runs bundleRule .nextAtom
        (bundleBank skel (Cell.bit false :: restCnt)
          (.mark :: (bits (high i0 w) ++ (.sep :: (bits (word a) ++ (.last :: restReply))))) rev [])
        .skipHeader
        (bundleBank skel restCnt
          (.mark :: (bits (high i0 w) ++ (.sep :: (bits (word a) ++ (.last :: restReply)))))
          (Cell.bit false :: rev) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s1 : Runs bundleRule .skipHeader
        (bundleBank skel restCnt
          (.mark :: (bits (high i0 w) ++ (.sep :: (bits (word a) ++ (.last :: restReply)))))
          (Cell.bit false :: rev) [])
        .skipHeader
        (bundleBank skel restCnt
          (bits (high i0 w) ++ (.sep :: (bits (word a) ++ (.last :: restReply))))
          (Cell.bit false :: rev) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s2 := bundle_skipHeader_bits (high i0 w) skel restCnt
      (.sep :: (bits (word a) ++ (.last :: restReply))) (Cell.bit false :: rev) []
    have hw : (high i0 w).length = w := by simp [high, low]
    rw [hw] at s2
    have s3 : Runs bundleRule .skipHeader
        (bundleBank skel restCnt (.sep :: (bits (word a) ++ (.last :: restReply))) (Cell.bit false :: rev) [])
        .copyReply
        (bundleBank skel restCnt (bits (word a) ++ (.last :: restReply)) (Cell.bit false :: rev) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s4 := bundle_copyReply_bits (word a) skel restCnt (.last :: restReply) (Cell.bit false :: rev) []
    have s5 : Runs bundleRule .copyReply
        (bundleBank skel restCnt (.last :: restReply) ((bits (word a)).reverse ++ (Cell.bit false :: rev)) [])
        .nextAtom
        (bundleBank skel restCnt restReply ((bits (word a)).reverse ++ (Cell.bit false :: rev)) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s6 := ih (i0 + 1) ((bits (word a)).reverse ++ (Cell.bit false :: rev))
    have eqTree : (tape (listTree id as)).reverse ++ ((bits (word a)).reverse ++ (Cell.bit false :: rev)) =
        (tape (listTree id (a :: as))).reverse ++ rev := by
      simp [listTree, tape, word, bits, List.reverse_append, List.append_assoc]
    rw [eqTree] at s6
    have hwa : (word a).length = width a := rfl
    rw [hwa] at s4
    exact ((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).mono (by
      simp only [List.map_cons, List.sum_cons]
      omega)

private theorem bundle_rows (w i0 : ℕ) (pairs : List (T × List T)) (rev : List Cell) :
    Runs bundleRule .nextRow
      (bundleBank (batch Prod.fst pairs)
        (pairs.flatMap fun p : T × List T => List.replicate p.2.length (Cell.bit false) ++ [Cell.bit true])
        (BitTape.output w (replyRows i0 (pairs.flatMap Prod.snd))) rev [])
      .flip
      (bundleBank [] [] []
        ((batch (fun p : T × List T => .pair p.1 (listTree id p.2)) pairs).reverse ++ rev) [])
      ((pairs.map fun p : T × List T => width p.1 + 4 + (p.2.map fun a : T => w + width a + 4).sum).sum + 1) := by
  induction pairs generalizing i0 rev with
  | nil =>
    simpa [batch, replyRows, BitTape.output, BitTape.block] using
      (Runs.one rfl (by intro i; cases i <;> rfl) :
        Runs bundleRule .nextRow (bundleBank [] [] [] rev []) .flip (bundleBank [] [] [] rev []) 1)
  | cons p ps ih =>
    rcases p with ⟨skel, arcs⟩
    let skelRest := batch Prod.fst ps
    let cntRest := ps.flatMap fun q : T × List T => List.replicate q.2.length (Cell.bit false) ++ [Cell.bit true]
    let replyRest := BitTape.output w (replyRows (i0 + arcs.length) (ps.flatMap Prod.snd))
    have skelEq : batch Prod.fst ((skel, arcs) :: ps) = bits (word skel) ++ (.last :: skelRest) := by
      simp [batch, Packing.segment, tape, skelRest]
    have cntEq : ((skel, arcs) :: ps).flatMap
        (fun q : T × List T => List.replicate q.2.length (Cell.bit false) ++ [Cell.bit true]) =
        List.replicate arcs.length (Cell.bit false) ++ (Cell.bit true :: cntRest) := by
      simp [cntRest, List.append_assoc]
    have repEq : BitTape.output w (replyRows i0 (((skel, arcs) :: ps).flatMap Prod.snd)) =
        BitTape.output w (replyRows i0 arcs) ++ replyRest := by
      simp only [List.flatMap_cons, replyRows_append, BitTape.output, BitTape.block,
        List.flatMap_append, replyRest]
    rw [skelEq, cntEq, repEq]
    have s0 : Runs bundleRule .nextRow
        (bundleBank (bits (word skel) ++ (.last :: skelRest))
          (List.replicate arcs.length (Cell.bit false) ++ (Cell.bit true :: cntRest))
          (BitTape.output w (replyRows i0 arcs) ++ replyRest) rev [])
        .copySkel
        (bundleBank (bits (word skel) ++ (.last :: skelRest))
          (List.replicate arcs.length (Cell.bit false) ++ (Cell.bit true :: cntRest))
          (BitTape.output w (replyRows i0 arcs) ++ replyRest) (Cell.bit false :: rev) []) 1 := by
      cases word skel with
      | nil =>
        exact Runs.one (by simp [bundleRule, peek, bundleBank, bits])
          (by intro i; cases i <;> simp [bundleRule, peek, bundleBank, bits, Cmd.act])
      | cons b bs =>
        exact Runs.one (by simp [bundleRule, peek, bundleBank, bits])
          (by intro i; cases i <;> simp [bundleRule, peek, bundleBank, bits, Cmd.act])
    have s1 := bundle_copySkel_bits (word skel) (.last :: skelRest)
      (List.replicate arcs.length (Cell.bit false) ++ (Cell.bit true :: cntRest))
      (BitTape.output w (replyRows i0 arcs) ++ replyRest) (Cell.bit false :: rev) []
    have hws : (word skel).length = width skel := rfl
    rw [hws] at s1
    have s2 : Runs bundleRule .copySkel
        (bundleBank (.last :: skelRest)
          (List.replicate arcs.length (Cell.bit false) ++ (Cell.bit true :: cntRest))
          (BitTape.output w (replyRows i0 arcs) ++ replyRest)
          ((bits (word skel)).reverse ++ (Cell.bit false :: rev)) [])
        .nextAtom
        (bundleBank skelRest
          (List.replicate arcs.length (Cell.bit false) ++ (Cell.bit true :: cntRest))
          (BitTape.output w (replyRows i0 arcs) ++ replyRest)
          ((bits (word skel)).reverse ++ (Cell.bit false :: rev)) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have s3 := bundle_atoms w i0 arcs skelRest cntRest replyRest
      ((bits (word skel)).reverse ++ (Cell.bit false :: rev))
    have s4 : Runs bundleRule .sealRow
        (bundleBank skelRest cntRest replyRest
          ((tape (listTree id arcs)).reverse ++ ((bits (word skel)).reverse ++ (Cell.bit false :: rev))) [])
        .nextRow
        (bundleBank skelRest cntRest replyRest
          ((Packing.segment (.pair skel (listTree id arcs))).reverse ++ rev) []) 1 := by
      have segEq : .last :: ((tape (listTree id arcs)).reverse ++ ((bits (word skel)).reverse ++ (Cell.bit false :: rev))) =
          (Packing.segment (.pair skel (listTree id arcs))).reverse ++ rev := by
        simp [Packing.segment, tape, word, bits, List.reverse_append, List.append_assoc]
      rw [← segEq]
      exact Runs.one rfl (by intro i; cases i <;> rfl)
    have s5 := ih (i0 + arcs.length) ((Packing.segment (.pair skel (listTree id arcs))).reverse ++ rev)
    have outEq : (batch (fun p : T × List T => .pair p.1 (listTree id p.2)) ps).reverse ++
        ((Packing.segment (.pair skel (listTree id arcs))).reverse ++ rev) =
        (batch (fun p : T × List T => .pair p.1 (listTree id p.2)) ((skel, arcs) :: ps)).reverse ++ rev := by
      simp [batch, List.reverse_append, List.append_assoc]
    rw [outEq] at s5
    exact (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).mono (by
      simp only [List.map_cons, List.sum_cons]
      omega)

private theorem bundle_flip (rev out : List Cell) :
    Runs bundleRule .flip (bundleBank [] [] [] rev out)
      .done (bundleBank [] [] [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c cs ih =>
    have s0 : Runs bundleRule .flip (bundleBank [] [] [] (c :: cs) out)
        .flip (bundleBank [] [] [] cs (c :: out)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_comm, Nat.add_assoc] using s0.trans (ih (c :: out))

def bundlePrice (w : ℕ) (pairs : List (T × List T)) : ℕ :=
  (pairs.map fun p : T × List T => width p.1 + 4 + (p.2.map fun a : T => w + width a + 4).sum).sum +
    (batch (fun p : T × List T => .pair p.1 (listTree id p.2)) pairs).length + 2

private theorem bundle_exec (w : ℕ) (pairs : List (T × List T)) :
    bundleBlock.Exec
      (bundleBank (batch Prod.fst pairs)
        (pairs.flatMap fun p : T × List T => List.replicate p.2.length (Cell.bit false) ++ [Cell.bit true])
        (BitTape.output w (replyRows 0 (pairs.flatMap Prod.snd))) [] [])
      (bundleBank [] [] [] [] (batch (fun p : T × List T => .pair p.1 (listTree id p.2)) pairs))
      (bundlePrice w pairs) := by
  let target := batch (fun p : T × List T => .pair p.1 (listTree id p.2)) pairs
  have s0 := bundle_rows w 0 pairs []
  rw [List.append_nil] at s0
  have s1 := bundle_flip target.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at s1
  have total : Runs bundleRule .nextRow
      (bundleBank (batch Prod.fst pairs)
        (pairs.flatMap fun p : T × List T => List.replicate p.2.length (Cell.bit false) ++ [Cell.bit true])
        (BitTape.output w (replyRows 0 (pairs.flatMap Prod.snd))) [] [])
      .done (bundleBank [] [] [] [] target) (bundlePrice w pairs) :=
    (s0.trans s1).mono (by unfold bundlePrice; dsimp only [target]; omega)
  exact (Sweep.identity BundlePort).invoke bundle_stopped total
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)

/-! ## Section 2. Explicit `Within` Programs (Zero `Fast` / `BitYSeed.exp`) -/

private theorem width_bits_bounds (bs : List Bool) :
    bs.length + 1 ≤ width (.bits bs) ∧ width (.bits bs) ≤ 4 * bs.length + 1 := by
  induction bs with
  | nil =>
    change 0 + 1 ≤ width T.nil ∧ width T.nil ≤ 4 * 0 + 1
    rw [TreeIO.nil_width]
    omega
  | cons b bs ih =>
    cases b
    · change bs.length + 1 + 1 ≤ width (T.pair T.nil (.bits bs)) ∧
        width (T.pair T.nil (.bits bs)) ≤ 4 * (bs.length + 1) + 1
      rw [TreeIO.pair_width, TreeIO.nil_width]
      omega
    · change bs.length + 1 + 1 ≤ width (T.pair (T.pair T.nil T.nil) (.bits bs)) ∧
        width (T.pair (T.pair T.nil T.nil) (.bits bs)) ≤ 4 * (bs.length + 1) + 1
      rw [TreeIO.pair_width, TreeIO.pair_width, TreeIO.nil_width]
      omega

private theorem width_num_bounds (n : ℕ) :
    n.size + 1 ≤ width (num n) ∧ width (num n) ≤ 4 * n.size + 1 := by
  have h := width_bits_bounds (BitXHeap.encode n.size n)
  rw [BitXHeap.encode_length] at h
  exact h

private theorem nat_size_le_self (m : ℕ) : m.size ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases pos : 0 < m
    · rw [BitTape.Countdown.half_size pos]
      have h := ih (m / 2) (Nat.div_lt_self pos (by decide))
      omega
    · have hm : m = 0 := by omega
      subst hm
      simp

private theorem pred_within {P ρ : T} {n c : ℕ} (h : Within P ρ (num n) c) :
    Within (.app predCode P) ρ (num (n - 1)) (c + 15 * n.size + 6) := by
  obtain ⟨r, _, e⟩ := h
  exact Within.mono (BitYArithmetic.pred_counted e) (by omega)

private theorem writes_cells (x : T) (tail : List Cell) (e : T) :
    Within TreeIO.write (TreeIO.frame TreeIO.write (.pair x (Walk.cells tail)) e)
      (Walk.cells (tape x ++ tail)) (40 * width x) := by
  induction x generalizing tail with
  | nil =>
    have a : Within (.fst .arg) (TreeIO.frame TreeIO.write (.pair .nil (Walk.cells tail)) e) .nil 3 :=
      Within.arg.left
    exact (Within.no a (Within.mk Within.literal Within.arg.right)).mono
      (by rw [TreeIO.nil_width]; decide)
  | pair x y ix iy =>
    let s := TreeIO.frame TreeIO.write (.pair (.pair x y) (Walk.cells tail)) e
    have a : Within (.fst .arg) s (.pair x y) 3 := Within.arg.left
    have h : Within (.app .self (.mk (.snd (.fst .arg)) (.snd .arg))) s
        (Walk.cells (tape y ++ tail)) (2 + (4 + 3 + 1) + 40 * width y + 1) :=
      Within.app Within.self (Within.mk a.right Within.arg.right) (iy tail)
    have b := Within.app (Within.self (x := T.pair (.pair x y) (Walk.cells tail)) (f := T.pair TreeIO.write e))
      (Within.mk a.left h) (ix (tape y ++ tail))
    have eq : tape (.pair x y) ++ tail = .bit false :: (tape x ++ (tape y ++ tail)) := by
      simp [tape, word, bits]
    rw [eq, TreeIO.pair_width]
    exact (Within.yes a (Within.mk Within.literal b)).mono (by omega)

private def lowBitOf (n : T) : T := .branch n (.literal (.bit false)) n.fst

private theorem lowBit_within {P ρ : T} {k c : ℕ} (hk : Within P ρ (num k) c) :
    Within (lowBitOf P) ρ (.bit (decide (k % 2 = 1))) (2 * c + 3) ∧
      Within P.snd ρ (num (k / 2)) (c + 1) := by
  by_cases pos : 0 < k
  · have hpos : Within P ρ (.pair (.bit (decide (k % 2 = 1))) (num (k / 2))) c := by
      rwa [← BitXCode.num_pos pos]
    exact ⟨(hpos.yes (a := .literal (.bit false)) hpos.left).mono (by omega), hpos.right⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    have hnil : Within P ρ .nil c := by simpa only [num_zero] using hk
    have hhalf : Within P.snd ρ (num 0) (c + 1) := by
      rw [num_zero]
      exact hnil.snd
    exact ⟨(hnil.no (b := P.fst) Within.literal).mono (by omega), hhalf⟩

private def padBitsBody : T :=
  let nk := T.arg.fst.fst
  let nw := T.arg.fst.snd
  let rest := T.arg.snd
  .branch nw rest
    (.mk (lowBitOf nk) (.app .self ((nk.snd.mk (.app predCode nw)).mk rest)))

private theorem padBits_within (k w B : ℕ) (small : w.size ≤ B) (tail : List Cell) (ctx : T) :
    Within padBitsBody (TreeIO.frame padBitsBody (.pair (.pair (num k) (num w)) (Walk.cells tail)) ctx)
      (Walk.cells (bits (low k w) ++ tail)) (w * (15 * B + 45) + 10) := by
  rw [BitTape.Mod.Update.low_eq]
  induction w generalizing k with
  | zero =>
    let ρ := TreeIO.frame padBitsBody (.pair (.pair (num k) (num 0)) (Walk.cells tail)) ctx
    have a : Within .arg ρ (.pair (.pair (num k) (num 0)) (Walk.cells tail)) 2 := .arg
    have nw0 : Within T.arg.fst.snd ρ .nil 4 := by simpa only [num_zero] using a.left.right
    exact (nw0.no a.right).mono (by simp)
  | succ r ih =>
    let ρ := TreeIO.frame padBitsBody (.pair (.pair (num k) (num (r + 1))) (Walk.cells tail)) ctx
    have a : Within .arg ρ (.pair (.pair (num k) (num (r + 1))) (Walk.cells tail)) 2 := .arg
    obtain ⟨hbit, hhalf⟩ := lowBit_within a.left.left
    have hdec : Within (.app predCode T.arg.fst.snd) ρ (num r) (4 + 15 * (r + 1).size + 6) := by
      simpa only [Nat.add_sub_cancel] using pred_within a.left.right
    have rSmall : r.size ≤ B := (Nat.size_le_size (Nat.le_succ r)).trans small
    have recCall := Within.app Within.self ((hhalf.mk hdec).mk a.right) (ih (k / 2) rSmall)
    have body := hbit.mk recCall
    have branched := a.left.right.positive (a := T.arg.snd) (Nat.succ_pos r) body
    have eqCells : T.pair (.bit (decide (k % 2 = 1))) (Walk.cells (bits (BitXHeap.encode r (k / 2)) ++ tail)) =
        Walk.cells (bits (BitXHeap.encode (r + 1) k) ++ tail) := by
      rfl
    rw [eqCells] at branched
    refine branched.mono ?_
    simp only [Nat.add_mul, one_mul]
    omega

private def highPadBody : T :=
  let nk := T.arg.fst.fst
  let nw := T.arg.fst.snd
  let rest := T.arg.snd
  .branch nw rest
    (.app .self ((nk.snd.mk (.app predCode nw)).mk (.mk (lowBitOf nk) rest)))

private theorem high_encode_step (k r : ℕ) :
    (BitXHeap.encode (r + 1) k).reverse = (BitXHeap.encode r (k / 2)).reverse ++ [decide (k % 2 = 1)] := by
  simp [BitXHeap.encode]

private theorem highPad_within (k w B : ℕ) (small : w.size ≤ B) (tail : List Cell) (ctx : T) :
    Within highPadBody (TreeIO.frame highPadBody (.pair (.pair (num k) (num w)) (Walk.cells tail)) ctx)
      (Walk.cells (bits (high k w) ++ tail)) (w * (15 * B + 45) + 10) := by
  unfold high
  rw [BitTape.Mod.Update.low_eq]
  induction w generalizing k tail with
  | zero =>
    let ρ := TreeIO.frame highPadBody (.pair (.pair (num k) (num 0)) (Walk.cells tail)) ctx
    have a : Within .arg ρ (.pair (.pair (num k) (num 0)) (Walk.cells tail)) 2 := .arg
    have nw0 : Within T.arg.fst.snd ρ .nil 4 := by simpa only [num_zero] using a.left.right
    exact (nw0.no a.right).mono (by simp)
  | succ r ih =>
    let ρ := TreeIO.frame highPadBody (.pair (.pair (num k) (num (r + 1))) (Walk.cells tail)) ctx
    have a : Within .arg ρ (.pair (.pair (num k) (num (r + 1))) (Walk.cells tail)) 2 := .arg
    obtain ⟨hbit, hhalf⟩ := lowBit_within a.left.left
    have hdec : Within (.app predCode T.arg.fst.snd) ρ (num r) (4 + 15 * (r + 1).size + 6) := by
      simpa only [Nat.add_sub_cancel] using pred_within a.left.right
    have rSmall : r.size ≤ B := (Nat.size_le_size (Nat.le_succ r)).trans small
    have nextTail : Within (.mk (lowBitOf T.arg.fst.fst) T.arg.snd) ρ
        (Walk.cells (Cell.bit (decide (k % 2 = 1)) :: tail)) _ := hbit.mk a.right
    have recCall := Within.app Within.self ((hhalf.mk hdec).mk nextTail)
      (ih (k / 2) rSmall (Cell.bit (decide (k % 2 = 1)) :: tail))
    have branched := a.left.right.positive (a := T.arg.snd) (Nat.succ_pos r) recCall
    have eqCells : bits (BitXHeap.encode r (k / 2)).reverse ++ (Cell.bit (decide (k % 2 = 1)) :: tail) =
        bits (BitXHeap.encode (r + 1) k).reverse ++ tail := by
      simp only [high_encode_step, bits, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
    rw [eqCells] at branched
    refine branched.mono ?_
    simp only [Nat.add_mul, one_mul]
    omega

private def sizeBody : T :=
  .branch .arg (.literal (num 0)) (.app succCode (.app .self T.arg.snd))

private theorem sizeBody_within (n : ℕ) (ctx : T) :
    Within sizeBody (TreeIO.frame sizeBody (num n) ctx) (num n.size)
      (n.size * (15 * n.size + 35) + 10) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases pos : 0 < n
    · let ρ := TreeIO.frame sizeBody (num n) ctx
      have harg : Within .arg ρ (.pair (.bit (decide (n % 2 = 1))) (num (n / 2))) 2 := by
        rw [← BitXCode.num_pos pos]
        exact .arg
      have hrec := Within.app Within.self harg.right (ih (n / 2) (Nat.div_lt_self pos (by decide)))
      have hsucc := BitYPre.succ_apply hrec
      have hsize : (n / 2).size + 1 = n.size := (BitTape.Countdown.half_size pos).symm
      rw [hsize] at hsucc
      have hss : (n / 2).size.size ≤ (n / 2).size := nat_size_le_self _
      have hle : (n / 2).size ≤ n.size := by omega
      have hmul : (n / 2).size * (15 * (n / 2).size + 35) ≤ (n / 2).size * (15 * n.size + 35) :=
        Nat.mul_le_mul_left _ (by omega)
      have hsplit : n.size * (15 * n.size + 35) = (n / 2).size * (15 * n.size + 35) + (15 * n.size + 35) := by
        rw [← hsize, Nat.add_mul, one_mul]
      exact (harg.yes (a := .literal (num 0)) hsucc).mono (by omega)
    · have hn0 : n = 0 := by omega
      subst hn0
      let ρ := TreeIO.frame sizeBody (num 0) ctx
      have harg : Within .arg ρ .nil 2 := by
        have h : Within .arg ρ (num 0) 2 := .arg
        rwa [num_zero] at h
      exact (harg.no Within.literal).mono (by simp)

/-! ## Section 3. Narrow Slot Queries, Archive Table Formatting & `BitTape.Lookup` -/

@[expose] def isNarrowOrd (base wideBase ord : ℕ) : Bool :=
  decide (¬ (ord < base)) && decide (ord < wideBase)

@[expose] def narrowSlots (base wideBase : ℕ) : List ExpandedSignedSplitCm.SignedAtom → List ℕ
  | [] => []
  | a :: rest =>
    if isNarrowOrd base wideBase a.1.ordinal then
      (a.1.ordinal - base) :: narrowSlots base wideBase rest
    else
      narrowSlots base wideBase rest

@[expose] def rowNarrowMarks (base wideBase : ℕ) (as : List ExpandedSignedSplitCm.SignedAtom) : List Cell :=
  List.replicate (narrowSlots base wideBase as).length (Cell.bit false) ++ [Cell.bit true]

@[expose] def rowNarrowFrames (c : MixedExpandedFlagsCm.Resident) : List ExpandedSignedSplitCm.SignedAtom → List T
  | [] => []
  | a :: rest =>
    if isNarrowOrd c.base c.wideBase a.1.ordinal then
      ((c.archive[a.1.ordinal - c.base]?).map CorrectedPublicLowerDemandCm.frame |>.getD .nil) ::
        rowNarrowFrames c rest
    else
      rowNarrowFrames c rest

def rowSkeleton {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) : T :=
  .pair (RetainedMainSignedJobCm.identity r.source) (ExpandedSignedSplitCm.output (result r))

def bundledRow {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) : T :=
  .pair (rowSkeleton r)
    (listTree id (rowNarrowFrames c.probes (ExpandedSignedSplitCm.atomPart (result r).entries)))

@[expose] def archiveTable (rs : List CorrectedPrivateSurveyCm.Public) : List BitTape.Row :=
  (rs.zipIdx 0).map fun p => (p.2, word (CorrectedPublicLowerDemandCm.frame p.1))

private theorem archiveTable_lookup (rs : List CorrectedPrivateSurveyCm.Public) (m j : ℕ)
    (r : CorrectedPrivateSurveyCm.Public) (hit : rs[j]? = some r) :
    lookup (m + j) ((rs.zipIdx m).map fun p => (p.2, word (CorrectedPublicLowerDemandCm.frame p.1))) =
      some (word (CorrectedPublicLowerDemandCm.frame r)) := by
  induction rs generalizing m j with
  | nil => simp at hit
  | cons p ps ih =>
    cases j with
    | zero =>
      have eq : p = r := Option.some.inj hit
      subst eq
      simp [lookup]
    | succ k =>
      have ne : m + (k + 1) ≠ m := by omega
      have step := ih (m + 1) k (by simpa using hit)
      rw [show m + 1 + k = m + (k + 1) by omega] at step
      simpa [List.zipIdx_cons, lookup, ne] using step

private theorem archiveTable_pairwise_lt (rs : List CorrectedPrivateSurveyCm.Public) (m : ℕ) :
    ((rs.zipIdx m).map fun p => (p.2, word (CorrectedPublicLowerDemandCm.frame p.1))).Pairwise
      (fun a b => a.1 < b.1) := by
  induction rs generalizing m with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih (m + 1)⟩
    intro y hy
    obtain ⟨⟨_, idx⟩, hmem, rfl⟩ := List.mem_map.mp hy
    have hb := (BitTape.Lookup.zip_ticket_bounds hmem).2.1
    omega

private theorem archiveTable_ordered (rs : List CorrectedPrivateSurveyCm.Public) :
    Ordered (archiveTable rs) :=
  (archiveTable_pairwise_lt rs 0).imp (fun h => Nat.le_of_lt h)

private theorem trace_narrow_slots_bounded {c : MixedExpandedFlagsCm.Resident}
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {es : List (SparseParityRuns.Entry Column)} {spent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace c as es spent) :
    ∀ k ∈ narrowSlots c.base c.wideBase as, k < c.wideBase := by
  induction tr with
  | done => intro k hk; cases hk
  | @main a rest out cost before _ _ _ ih =>
    have hno : isNarrowOrd c.base c.wideBase a.1.ordinal = false := by
      simp [isNarrowOrd, before]
    simpa [narrowSlots, hno] using ih
  | @wide a rest out cost after later _ _ _ ih =>
    have hno : isNarrowOrd c.base c.wideBase a.1.ordinal = false := by
      simp [isNarrowOrd, not_lt_of_ge later]
    simpa [narrowSlots, hno] using ih
  | @narrow a rest out cost ready _ ih =>
    have habove : ¬ (a.1.ordinal < c.base) := by have := ready.attached; omega
    have hyes : isNarrowOrd c.base c.wideBase a.1.ordinal = true := by
      simp [isNarrowOrd, habove, ready.belowWide]
    intro k hk
    simp only [narrowSlots, hyes, ↓reduceIte, List.mem_cons] at hk
    rcases hk with rfl | hrest
    · have := ready.belowWide; omega
    · exact ih k hrest

private theorem attach_cons_hit {e : BitTape.Lookup.Request} {es : List BitTape.Lookup.Request}
    {xs : List BitTape.Row} {v : List Bool} (hlook : lookup e.1 xs = some v) :
    attach (e :: es) xs = (e.2, v) :: attach es xs := by
  simp [attach, hlook]

private theorem attach_append_eq (a b : List BitTape.Lookup.Request) (xs : List BitTape.Row) :
    attach (a ++ b) xs = attach a xs ++ attach b xs :=
  List.filterMap_append

private theorem trace_attach_row {c : MixedExpandedFlagsCm.Resident}
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {es : List (SparseParityRuns.Entry Column)} {spent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace c as es spent) (i0 : ℕ) :
    attach ((narrowSlots c.base c.wideBase as).zipIdx i0) (archiveTable c.archive) =
      replyRows i0 (rowNarrowFrames c as) := by
  induction tr generalizing i0 with
  | done => rfl
  | @main a rest out cost before _ _ _ ih =>
    have hno : isNarrowOrd c.base c.wideBase a.1.ordinal = false := by
      simp [isNarrowOrd, before]
    simpa [narrowSlots, rowNarrowFrames, hno] using ih i0
  | @wide a rest out cost after later _ _ _ ih =>
    have hno : isNarrowOrd c.base c.wideBase a.1.ordinal = false := by
      simp [isNarrowOrd, not_lt_of_ge later]
    simpa [narrowSlots, rowNarrowFrames, hno] using ih i0
  | @narrow a rest out cost ready _ ih =>
    have habove : ¬ (a.1.ordinal < c.base) := by have := ready.attached; omega
    have hyes : isNarrowOrd c.base c.wideBase a.1.ordinal = true := by
      simp [isNarrowOrd, habove, ready.belowWide]
    have hslot : a.1.ordinal - c.base = ready.slot := by have := ready.attached; omega
    have hlook : lookup ready.slot (archiveTable c.archive) =
        some (word (CorrectedPublicLowerDemandCm.frame (.archive ready.request ready.bound ready.fit))) := by
      simpa [archiveTable] using archiveTable_lookup c.archive 0 ready.slot _ ready.archived
    simp only [narrowSlots, rowNarrowFrames, hyes, ↓reduceIte, hslot, ready.archived,
      Option.map_some, Option.getD_some, List.zipIdx_cons]
    rw [attach_cons_hit hlook, ih (i0 + 1)]
    rfl

private theorem attach_all_rows {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (rows : List (Ready (N:=N) c field report limit)) (i0 : ℕ) :
    attach ((rows.flatMap fun r => narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).zipIdx i0)
      (archiveTable c.probes.archive) =
    replyRows i0 (rows.flatMap fun r => rowNarrowFrames c.probes
        (ExpandedSignedSplitCm.atomPart (result r).entries)) := by
  induction rows generalizing i0 with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.zipIdx_append, attach_append_eq, replyRows_append]
    have hhead : attach ((narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).zipIdx i0)
        (archiveTable c.probes.archive) =
        replyRows i0 (rowNarrowFrames c.probes (ExpandedSignedSplitCm.atomPart (result r).entries)) :=
      trace_attach_row r.reached i0
    have hlen : (narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length =
        (rowNarrowFrames c.probes (ExpandedSignedSplitCm.atomPart (result r).entries)).length := by
      clear hhead ih
      generalize ExpandedSignedSplitCm.atomPart (result r).entries = as
      induction as with
      | nil => rfl
      | cons a rest iha =>
        by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
        · simp [narrowSlots, rowNarrowFrames, h, iha]
        · simp [narrowSlots, rowNarrowFrames, h, iha]
    rw [hhead, hlen, ih]

/-! ### `Walk.block` Programs for Passes 1–4 & `computeWProgram` -/

private def prependMarkFalse : T :=
  ((T.literal (Walk.glyph (Cell.bit false))).mk T.arg.fst).mk T.arg.snd

private def marksCountLoop : T :=
  let asList := T.arg.fst
  let qNum := T.arg.snd
  let ord := asList.fst.fst.snd.fst
  let isLow := T.app (T.app ltCode ord) T.outer.fst
  let isNarrow := T.app (T.app ltCode ord) T.outer.snd
  let keepCall := T.app .self (asList.snd.mk qNum)
  let incCall := T.app (.lam prependMarkFalse) (T.app .self (asList.snd.mk (T.app succCode qNum)))
  .branch asList ((T.literal (Walk.cells [Cell.bit true])).mk qNum)
    (.branch isLow (.branch isNarrow keepCall incCall) keepCall)

private theorem marksCountLoop_within (base wideBase q0 Q : ℕ) (hq : q0 ≤ Q)
    (as : List ExpandedSignedSplitCm.SignedAtom)
    (hqEnd : q0 + (narrowSlots base wideBase as).length ≤ Q) :
    Within marksCountLoop
      (TreeIO.frame marksCountLoop
        (.pair (listTree ExpandedSignedSplitCm.signedAtomTree as) (num q0))
        (.pair (num base) (num wideBase)))
      (.pair (Walk.cells (rowNarrowMarks base wideBase as))
        (num (q0 + (narrowSlots base wideBase as).length)))
      (as.length * (40 * base.size + 40 * wideBase.size + 15 * Q.size + 180) + 12) := by
  induction as generalizing q0 with
  | nil =>
    let ρ := TreeIO.frame marksCountLoop (.pair .nil (num q0)) (.pair (num base) (num wideBase))
    have x : Within .arg ρ (.pair .nil (num q0)) 2 := .arg
    have h0 : Within marksCountLoop ρ (.pair (Walk.cells [Cell.bit true]) (num q0)) 12 :=
      (x.left.no (Within.literal.mk x.right)).mono (by decide)
    change Within marksCountLoop ρ
      (.pair (Walk.cells (rowNarrowMarks base wideBase []))
        (num (q0 + (narrowSlots base wideBase []).length)))
      (0 * (40 * base.size + 40 * wideBase.size + 15 * Q.size + 180) + 12)
    simpa only [rowNarrowMarks, narrowSlots, List.length_nil, List.replicate_zero, List.nil_append,
      Nat.add_zero, Nat.zero_mul, Nat.zero_add] using h0
  | cons a rest ih =>
    let orders := T.pair (num base) (num wideBase)
    let ρ := TreeIO.frame marksCountLoop
      (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest)) (num q0)) orders
    have x : Within .arg ρ (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest)) (num q0)) 2 := .arg
    have cfg : Within .outer ρ orders 3 := .outer
    have hord : Within T.arg.fst.fst.fst.snd.fst ρ (num a.1.ordinal) 7 := x.left.left.left.right.left
    have tLow : Within (T.app (T.app ltCode T.arg.fst.fst.fst.snd.fst) T.outer.fst) ρ
        (.bit (decide (a.1.ordinal < base))) (38 * base.size + 49) :=
      (BitYPre.lt_apply hord cfg.left).mono (by have := min_le_right a.1.ordinal.size base.size; omega)
    have tHigh : Within (T.app (T.app ltCode T.arg.fst.fst.fst.snd.fst) T.outer.snd) ρ
        (.bit (decide (a.1.ordinal < wideBase))) (38 * wideBase.size + 49) :=
      (BitYPre.lt_apply hord cfg.right).mono (by have := min_le_right a.1.ordinal.size wideBase.size; omega)
    by_cases hLow : a.1.ordinal < base
    · have hno : isNarrowOrd base wideBase a.1.ordinal = false := by simp [isNarrowOrd, hLow]
      rw [decide_eq_true hLow] at tLow
      have hqRest : q0 + (narrowSlots base wideBase rest).length ≤ Q := by
        simpa [narrowSlots, hno] using hqEnd
      have recCall := Within.app Within.self (x.left.right.mk x.right) (ih q0 hq hqRest)
      have br := tLow.yes
        (a := .branch (T.app (T.app ltCode T.arg.fst.fst.fst.snd.fst) T.outer.snd)
          (T.app .self (T.arg.fst.snd.mk T.arg.snd))
          (T.app (.lam prependMarkFalse) (T.app .self (T.arg.fst.snd.mk (T.app succCode T.arg.snd)))))
        recCall
      have full : Within marksCountLoop ρ
          (.pair (Walk.cells (rowNarrowMarks base wideBase rest)) (num (q0 + (narrowSlots base wideBase rest).length)))
          ((a :: rest).length * (40 * base.size + 40 * wideBase.size + 15 * Q.size + 180) + 12) :=
        (x.left.yes (a := (T.literal (Walk.cells [Cell.bit true])).mk T.arg.snd) br).mono (by
          simp only [List.length_cons, Nat.add_mul, one_mul]; omega)
      simpa only [rowNarrowMarks, narrowSlots, hno, Bool.false_eq_true, ↓reduceIte] using full
    · rw [decide_eq_false hLow] at tLow
      by_cases hHigh : a.1.ordinal < wideBase
      · have hyes : isNarrowOrd base wideBase a.1.ordinal = true := by simp [isNarrowOrd, hLow, hHigh]
        rw [decide_eq_true hHigh] at tHigh
        have hq1 : q0 + 1 ≤ Q := by
          simp only [narrowSlots, hyes, ↓reduceIte, List.length_cons] at hqEnd
          omega
        have hqRest : (q0 + 1) + (narrowSlots base wideBase rest).length ≤ Q := by
          simp only [narrowSlots, hyes, ↓reduceIte, List.length_cons] at hqEnd
          omega
        have hqSize : q0.size ≤ Q.size := Nat.size_le_size hq
        have hsucc := (BitYPre.succ_apply x.right).mono (show 3 + 15 * q0.size + 6 ≤ 15 * Q.size + 9 by omega)
        have recCall := Within.app Within.self (x.left.right.mk hsucc) (ih (q0 + 1) hq1 hqRest)
        let innerRes := T.pair (Walk.cells (rowNarrowMarks base wideBase rest))
          (num ((q0 + 1) + (narrowSlots base wideBase rest).length))
        let envP := TreeIO.frame prependMarkFalse innerRes ρ
        have argP : Within .arg envP innerRes 2 := .arg
        have prep : Within prependMarkFalse envP
            (.pair (Walk.cells (Cell.bit false :: rowNarrowMarks base wideBase rest))
              (num ((q0 + 1) + (narrowSlots base wideBase rest).length))) 9 :=
          ((Within.literal.mk argP.left).mk argP.right).mono (by decide)
        have wrapped := Within.app Within.lam recCall prep
        have br := tLow.no
          (b := T.app .self (T.arg.fst.snd.mk T.arg.snd))
          (tHigh.yes (a := T.app .self (T.arg.fst.snd.mk T.arg.snd)) wrapped)
        have full : Within marksCountLoop ρ
            (.pair (Walk.cells (Cell.bit false :: rowNarrowMarks base wideBase rest))
              (num ((q0 + 1) + (narrowSlots base wideBase rest).length)))
            ((a :: rest).length * (40 * base.size + 40 * wideBase.size + 15 * Q.size + 180) + 12) :=
          (x.left.yes (a := (T.literal (Walk.cells [Cell.bit true])).mk T.arg.snd) br).mono (by
            simp only [List.length_cons, Nat.add_mul, one_mul]; omega)
        have eqMarks : Cell.bit false :: rowNarrowMarks base wideBase rest =
            rowNarrowMarks base wideBase (a :: rest) := by
          simp [rowNarrowMarks, narrowSlots, hyes, List.replicate_succ]
        have eqLen : (q0 + 1) + (narrowSlots base wideBase rest).length =
            q0 + (narrowSlots base wideBase (a :: rest)).length := by
          simp [narrowSlots, hyes]
          omega
        rw [eqMarks, eqLen] at full
        exact full
      · have hno : isNarrowOrd base wideBase a.1.ordinal = false := by simp [isNarrowOrd, hHigh]
        rw [decide_eq_false hHigh] at tHigh
        have hqRest : q0 + (narrowSlots base wideBase rest).length ≤ Q := by
          simpa [narrowSlots, hno] using hqEnd
        have recCall := Within.app Within.self (x.left.right.mk x.right) (ih q0 hq hqRest)
        have br := tLow.no
          (b := T.app .self (T.arg.fst.snd.mk T.arg.snd))
          (tHigh.no
            (b := T.app (.lam prependMarkFalse) (T.app .self (T.arg.fst.snd.mk (T.app succCode T.arg.snd))))
            recCall)
        have full : Within marksCountLoop ρ
            (.pair (Walk.cells (rowNarrowMarks base wideBase rest)) (num (q0 + (narrowSlots base wideBase rest).length)))
            ((a :: rest).length * (40 * base.size + 40 * wideBase.size + 15 * Q.size + 180) + 12) :=
          (x.left.yes (a := (T.literal (Walk.cells [Cell.bit true])).mk T.arg.snd) br).mono (by
            simp only [List.length_cons, Nat.add_mul, one_mul]; omega)
        simpa only [rowNarrowMarks, narrowSlots, hno, Bool.false_eq_true, ↓reduceIte] using full

private def marksAndCountBody : T :=
  let skel := T.arg.fst
  let orders := T.arg.snd.fst
  let qNum := T.arg.snd.snd
  let atomsTree := skel.snd.snd.snd
  let res := T.app ((T.literal marksCountLoop).mk orders) (atomsTree.mk qNum)
  ((res.fst.mk (orders.mk res.snd)).mk (.literal (.bit false)))

private def marksAndCountProgram : T := .pair marksAndCountBody .nil

private def countArchiveProgram : T :=
  .pair ((((T.literal (Walk.cells [])).mk (T.app succCode T.arg.snd)).mk (T.literal (.bit false)))) .nil

private theorem countArchive_call (x : T) (i : ℕ) :
    Call countArchiveProgram (.pair x (num i))
      (.pair (.pair (Walk.cells []) (num (i + 1))) (.bit false)) (15 * i.size + 16) := by
  apply Call.body
  let ρ := TreeIO.frame countArchiveProgram.left (.pair x (num i)) .nil
  have a : Within .arg ρ (.pair x (num i)) 2 := .arg
  exact ((Within.literal.mk (BitYPre.succ_apply a.right)).mk Within.literal).mono (by omega)

private def computeWBody : T :=
  let orders := T.arg.fst.fst
  let qNum := T.arg.fst.snd
  let arcNum := T.arg.snd
  let sum1 := T.app (T.app addCode arcNum) qNum
  let sum2 := T.app (T.app addCode sum1) orders.snd
  let sum3 := T.app succCode sum2
  (T.app (.lam sizeBody) sum3).mk (.literal (.bit false))

private def computeWProgram : T := .pair computeWBody .nil

private theorem computeW_call (base wideBase qLen arcLen : ℕ) :
    let w := (arcLen + qLen + wideBase + 1).size
    Call computeWProgram
      (.pair (.pair (.pair (num base) (num wideBase)) (num qLen)) (num arcLen))
      (.pair (num w) (.bit false))
      (200 * (w + 1) ^ 2) := by
  intro w
  apply Call.body
  let inp := T.pair (.pair (.pair (num base) (num wideBase)) (num qLen)) (num arcLen)
  let ρ := TreeIO.frame computeWBody inp .nil
  have a : Within .arg ρ inp 2 := .arg
  have hArc : Within T.arg.snd ρ (num arcLen) 3 := a.right
  have hQ : Within T.arg.fst.snd ρ (num qLen) 4 := a.left.right
  have hWide : Within T.arg.fst.fst.snd ρ (num wideBase) 5 := a.left.left.right
  have s1 := BitYPre.add_apply hArc hQ
  have s2 := BitYPre.add_apply s1 hWide
  have s3 := BitYPre.succ_apply s2
  have hs0 : arcLen.size ≤ w := Nat.size_le_size (by omega)
  have hs1 : qLen.size ≤ w := Nat.size_le_size (by omega)
  have hs2 : wideBase.size ≤ w := Nat.size_le_size (by omega)
  have hs12 : (arcLen + qLen).size ≤ w := Nat.size_le_size (by omega)
  have hs123 : (arcLen + qLen + wideBase).size ≤ w := Nat.size_le_size (by omega)
  have hw := Within.app Within.lam s3 (sizeBody_within (arcLen + qLen + wideBase + 1) ρ)
  have done := hw.mk (Within.literal (y := .bit false))
  have hsq : w * (15 * w + 35) + 180 * w + 90 ≤ 200 * (w + 1) ^ 2 := by
    nlinarith
  exact done.mono (by dsimp only [w] at *; omega)

private def formatTableBody : T :=
  let arcFrame := T.arg.fst
  let wNum := T.arg.snd.fst
  let iNum := T.arg.snd.snd
  let tail1 := T.app (.lam TreeIO.write) (arcFrame.mk (T.literal (Walk.cells [.last])))
  let tail2 := (T.literal (Walk.glyph .sep)).mk tail1
  let tail3 := T.app (.lam highPadBody) ((iNum.mk wNum).mk tail2)
  let rowCells := (T.literal (Walk.glyph .mark)).mk tail3
  let nextState := wNum.mk (T.app succCode iNum)
  (rowCells.mk nextState).mk (T.literal (.bit false))

private def formatTableProgram : T := .pair formatTableBody .nil

private theorem formatTable_call (arcFrame : T) (w i : ℕ) :
    Call formatTableProgram (.pair arcFrame (.pair (num w) (num i)))
      (.pair (.pair (Walk.cells (BitTape.ready w (i, word arcFrame))) (.pair (num w) (num (i + 1))))
        (.bit false))
      (40 * width arcFrame + w * (15 * w.size + 45) + 15 * i.size + 80) := by
  apply Call.body
  let inp := T.pair arcFrame (.pair (num w) (num i))
  let ρ := TreeIO.frame formatTableBody inp .nil
  have a : Within .arg ρ inp 2 := .arg
  have t1 := Within.app Within.lam (a.left.mk Within.literal) (writes_cells arcFrame [.last] ρ)
  have t2 : Within ((T.literal (Walk.glyph .sep)).mk _) ρ
      (Walk.cells (.sep :: (tape arcFrame ++ [.last]))) _ := Within.literal.mk t1
  have t3 := Within.app Within.lam ((a.right.right.mk a.right.left).mk t2)
    (highPad_within i w w.size le_rfl (.sep :: (tape arcFrame ++ [.last])) ρ)
  have rc : Within _ ρ
      (Walk.cells (.mark :: (bits (high i w) ++ (.sep :: (tape arcFrame ++ [.last]))))) _ :=
    Within.literal.mk t3
  have eqReady : Cell.mark :: (bits (high i w) ++ (Cell.sep :: (tape arcFrame ++ [Cell.last]))) =
      BitTape.ready w (i, word arcFrame) := by
    simp [BitTape.ready, BitTape.stage, BitTape.pack, digits, bits, tape]
  rw [eqReady] at rc
  have ns := a.right.left.mk (BitYPre.succ_apply a.right.right)
  exact ((rc.mk ns).mk Within.literal).mono (by omega)

/-- Prepend one `BitTape.incoming w (slot, low ticket w)` record onto `restCells`.
Input `.arg = .pair (.pair (num slot) (num ticket)) (.pair (num w) (.pair restCells nextTicket))`. -/
private def prependReqBody : T :=
  let slot := T.arg.fst.fst
  let ticket := T.arg.fst.snd
  let wNum := T.arg.snd.fst
  let restCells := T.arg.snd.snd.fst
  let endTicket := T.arg.snd.snd.snd
  let c1 := T.app (.lam padBitsBody) ((ticket.mk wNum).mk ((T.literal (Walk.glyph .last)).mk restCells))
  let c2 := (T.literal (Walk.glyph .mark)).mk ((T.literal (Walk.glyph .sep)).mk c1)
  let c3 := T.app (.lam padBitsBody) ((slot.mk wNum).mk c2)
  c3.mk endTicket

private theorem prependReq_within (slot ticket w endT : ℕ) (rest : List Cell) (ctx : T) :
    Within prependReqBody
      (TreeIO.frame prependReqBody
        (.pair (.pair (num slot) (num ticket)) (.pair (num w) (.pair (Walk.cells rest) (num endT)))) ctx)
      (.pair (Walk.cells (BitTape.incoming w (slot, low ticket w) ++ rest)) (num endT))
      (2 * (w * (15 * w.size + 45)) + 75) := by
  let inp := T.pair (.pair (num slot) (num ticket)) (.pair (num w) (.pair (Walk.cells rest) (num endT)))
  let ρ := TreeIO.frame prependReqBody inp ctx
  have a : Within .arg ρ inp 2 := .arg
  have hLast : Within ((T.literal (Walk.glyph .last)).mk T.arg.snd.snd.fst) ρ
      (Walk.cells (.last :: rest)) 7 := Within.literal.mk a.right.right.left
  have c1 := Within.app Within.lam ((a.left.right.mk a.right.left).mk hLast)
    (padBits_within ticket w w.size le_rfl (.last :: rest) ρ)
  have c2 : Within _ ρ
      (Walk.cells (.mark :: .sep :: (bits (low ticket w) ++ (.last :: rest)))) _ :=
    Within.literal.mk (Within.literal.mk c1)
  have c3 := Within.app Within.lam ((a.left.left.mk a.right.left).mk c2)
    (padBits_within slot w w.size le_rfl (.mark :: .sep :: (bits (low ticket w) ++ (.last :: rest))) ρ)
  have eqInc : bits (low slot w) ++ (.mark :: .sep :: (bits (low ticket w) ++ (.last :: rest))) =
      BitTape.incoming w (slot, low ticket w) ++ rest := by
    simp [BitTape.incoming, BitTape.stage, BitTape.pack, high, low, digits, bits, List.append_assoc]
  rw [eqInc] at c3
  exact (c3.mk a.right.right.right).mono (by omega)

/-- Walk `atomsTree`: `.arg = .pair atomsTree (num t0)`, `.outer = .pair (.pair (num base) (num wideBase)) (num w)`. -/
private def requestsLoop : T :=
  let asList := T.arg.fst
  let tNum := T.arg.snd
  let ord := asList.fst.fst.snd.fst
  let baseNum := T.outer.fst.fst
  let wideNum := T.outer.fst.snd
  let wNum := T.outer.snd
  let isLow := T.app (T.app ltCode ord) baseNum
  let isNarrow := T.app (T.app ltCode ord) wideNum
  let keepCall := T.app .self (asList.snd.mk tNum)
  let slotNum := T.app (T.app subCode ord) baseNum
  let tailRes := T.app .self (asList.snd.mk (T.app succCode tNum))
  let emitCall := T.app (.lam prependReqBody) (((slotNum.mk tNum).mk (wNum.mk tailRes)))
  .branch asList ((T.literal (Walk.cells [])).mk tNum)
    (.branch isLow (.branch isNarrow keepCall emitCall) keepCall)

private theorem requestsLoop_within (base wideBase w t0 Q ordCap : ℕ)
    (ht : t0 ≤ Q) (as : List ExpandedSignedSplitCm.SignedAtom)
    (htEnd : t0 + (narrowSlots base wideBase as).length ≤ Q)
    (hOrd : ∀ a ∈ as, a.1.ordinal.size ≤ ordCap) :
    Within requestsLoop
      (TreeIO.frame requestsLoop
        (.pair (listTree ExpandedSignedSplitCm.signedAtomTree as) (num t0))
        (.pair (.pair (num base) (num wideBase)) (num w)))
      (.pair (Walk.cells (BitTape.Lookup.requests w ((narrowSlots base wideBase as).zipIdx t0)))
        (num (t0 + (narrowSlots base wideBase as).length)))
      (as.length * (150 * base.size + 40 * wideBase.size + 15 * ordCap + 15 * Q.size +
        2 * (w * (15 * w.size + 45)) + 300) + 12) := by
  induction as generalizing t0 with
  | nil =>
    let cfg := T.pair (.pair (num base) (num wideBase)) (num w)
    let ρ := TreeIO.frame requestsLoop (.pair .nil (num t0)) cfg
    have x : Within .arg ρ (.pair .nil (num t0)) 2 := .arg
    have h0 : Within requestsLoop ρ (.pair (Walk.cells []) (num t0)) 12 :=
      (x.left.no (Within.literal.mk x.right)).mono (by decide)
    change Within requestsLoop ρ
      (.pair (Walk.cells (BitTape.Lookup.requests w ((narrowSlots base wideBase []).zipIdx t0)))
        (num (t0 + (narrowSlots base wideBase []).length)))
      (0 * (150 * base.size + 40 * wideBase.size + 15 * ordCap + 15 * Q.size +
        2 * (w * (15 * w.size + 45)) + 300) + 12)
    simpa only [narrowSlots, BitTape.Lookup.requests, BitTape.input, BitTape.block,
      BitTape.Sparse.payloads, List.zipIdx_nil, List.map_nil, List.flatMap_nil, List.length_nil,
      Nat.add_zero, Nat.zero_mul, Nat.zero_add] using h0
  | cons a rest ih =>
    let cfg := T.pair (.pair (num base) (num wideBase)) (num w)
    let ρ := TreeIO.frame requestsLoop
      (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest)) (num t0)) cfg
    have x : Within .arg ρ (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest)) (num t0)) 2 := .arg
    have hcfg : Within .outer ρ cfg 3 := .outer
    have hord : Within T.arg.fst.fst.fst.snd.fst ρ (num a.1.ordinal) 7 := x.left.left.left.right.left
    have hOrdHead : a.1.ordinal.size ≤ ordCap := hOrd a List.mem_cons_self
    have hOrdRest : ∀ x ∈ rest, x.1.ordinal.size ≤ ordCap :=
      fun x hx => hOrd x (List.mem_cons_of_mem _ hx)
    have tLow : Within (T.app (T.app ltCode T.arg.fst.fst.fst.snd.fst) T.outer.fst.fst) ρ
        (.bit (decide (a.1.ordinal < base))) (38 * base.size + 50) :=
      (BitYPre.lt_apply hord hcfg.left.left).mono (by have := min_le_right a.1.ordinal.size base.size; omega)
    have tHigh : Within (T.app (T.app ltCode T.arg.fst.fst.fst.snd.fst) T.outer.fst.snd) ρ
        (.bit (decide (a.1.ordinal < wideBase))) (38 * wideBase.size + 50) :=
      (BitYPre.lt_apply hord hcfg.left.right).mono (by have := min_le_right a.1.ordinal.size wideBase.size; omega)
    by_cases hLow : a.1.ordinal < base
    · have hno : isNarrowOrd base wideBase a.1.ordinal = false := by simp [isNarrowOrd, hLow]
      rw [decide_eq_true hLow] at tLow
      have htRest : t0 + (narrowSlots base wideBase rest).length ≤ Q := by
        simpa [narrowSlots, hno] using htEnd
      have recCall := Within.app Within.self (x.left.right.mk x.right) (ih t0 ht htRest hOrdRest)
      have br := tLow.yes
        (a := .branch (T.app (T.app ltCode T.arg.fst.fst.fst.snd.fst) T.outer.fst.snd)
          (T.app .self (T.arg.fst.snd.mk T.arg.snd))
          (T.app (.lam prependReqBody)
            ((((T.app (T.app subCode T.arg.fst.fst.fst.snd.fst) T.outer.fst.fst).mk T.arg.snd).mk
              (T.outer.snd.mk (T.app .self (T.arg.fst.snd.mk (T.app succCode T.arg.snd))))))))
        recCall
      have full : Within requestsLoop ρ
          (.pair (Walk.cells (BitTape.Lookup.requests w ((narrowSlots base wideBase rest).zipIdx t0)))
            (num (t0 + (narrowSlots base wideBase rest).length)))
          ((a :: rest).length * (150 * base.size + 40 * wideBase.size + 15 * ordCap + 15 * Q.size +
            2 * (w * (15 * w.size + 45)) + 300) + 12) :=
        (x.left.yes (a := (T.literal (Walk.cells [])).mk T.arg.snd) br).mono (by
          simp only [List.length_cons, Nat.add_mul, one_mul]; omega)
      simpa only [narrowSlots, hno, Bool.false_eq_true, ↓reduceIte] using full
    · rw [decide_eq_false hLow] at tLow
      by_cases hHigh : a.1.ordinal < wideBase
      · have hyes : isNarrowOrd base wideBase a.1.ordinal = true := by simp [isNarrowOrd, hLow, hHigh]
        rw [decide_eq_true hHigh] at tHigh
        have ht1 : t0 + 1 ≤ Q := by
          simp only [narrowSlots, hyes, ↓reduceIte, List.length_cons] at htEnd
          omega
        have htRest : (t0 + 1) + (narrowSlots base wideBase rest).length ≤ Q := by
          simp only [narrowSlots, hyes, ↓reduceIte, List.length_cons] at htEnd
          omega
        have htSize : t0.size ≤ Q.size := Nat.size_le_size ht
        have hsucc := (BitYPre.succ_apply x.right).mono (show 3 + 15 * t0.size + 6 ≤ 15 * Q.size + 9 by omega)
        have recCall := Within.app Within.self (x.left.right.mk hsucc) (ih (t0 + 1) ht1 htRest hOrdRest)
        have hsub := (BitYPre.sub_apply hord hcfg.left.left).mono
          (show 7 + 5 + 15 * a.1.ordinal.size + 106 * base.size + 68 ≤ 15 * ordCap + 106 * base.size + 80 by omega)
        have prepArg := ((hsub.mk x.right).mk (hcfg.right.mk recCall))
        have emitted := Within.app Within.lam prepArg
          (prependReq_within (a.1.ordinal - base) t0 w
            ((t0 + 1) + (narrowSlots base wideBase rest).length)
            (BitTape.Lookup.requests w ((narrowSlots base wideBase rest).zipIdx (t0 + 1))) ρ)
        have br := tLow.no
          (b := T.app .self (T.arg.fst.snd.mk T.arg.snd))
          (tHigh.yes (a := T.app .self (T.arg.fst.snd.mk T.arg.snd)) emitted)
        have full : Within requestsLoop ρ
            (.pair (Walk.cells (BitTape.incoming w (a.1.ordinal - base, low t0 w) ++
              BitTape.Lookup.requests w ((narrowSlots base wideBase rest).zipIdx (t0 + 1))))
              (num ((t0 + 1) + (narrowSlots base wideBase rest).length)))
            ((a :: rest).length * (150 * base.size + 40 * wideBase.size + 15 * ordCap + 15 * Q.size +
              2 * (w * (15 * w.size + 45)) + 300) + 12) :=
          (x.left.yes (a := (T.literal (Walk.cells [])).mk T.arg.snd) br).mono (by
            simp only [List.length_cons, Nat.add_mul, one_mul]; omega)
        have eqReqs : BitTape.incoming w (a.1.ordinal - base, low t0 w) ++
            BitTape.Lookup.requests w ((narrowSlots base wideBase rest).zipIdx (t0 + 1)) =
            BitTape.Lookup.requests w ((narrowSlots base wideBase (a :: rest)).zipIdx t0) := by
          simp [narrowSlots, hyes, BitTape.Lookup.requests, BitTape.input, BitTape.block]
          rfl
        have eqLen : (t0 + 1) + (narrowSlots base wideBase rest).length =
            t0 + (narrowSlots base wideBase (a :: rest)).length := by
          simp [narrowSlots, hyes]
          omega
        rw [eqReqs, eqLen] at full
        exact full
      · have hno : isNarrowOrd base wideBase a.1.ordinal = false := by simp [isNarrowOrd, hHigh]
        rw [decide_eq_false hHigh] at tHigh
        have htRest : t0 + (narrowSlots base wideBase rest).length ≤ Q := by
          simpa [narrowSlots, hno] using htEnd
        have recCall := Within.app Within.self (x.left.right.mk x.right) (ih t0 ht htRest hOrdRest)
        have br := tLow.no
          (b := T.app .self (T.arg.fst.snd.mk T.arg.snd))
          (tHigh.no
            (b := T.app (.lam prependReqBody)
              ((((T.app (T.app subCode T.arg.fst.fst.fst.snd.fst) T.outer.fst.fst).mk T.arg.snd).mk
                (T.outer.snd.mk (T.app .self (T.arg.fst.snd.mk (T.app succCode T.arg.snd)))))))
            recCall)
        have full : Within requestsLoop ρ
            (.pair (Walk.cells (BitTape.Lookup.requests w ((narrowSlots base wideBase rest).zipIdx t0)))
              (num (t0 + (narrowSlots base wideBase rest).length)))
            ((a :: rest).length * (150 * base.size + 40 * wideBase.size + 15 * ordCap + 15 * Q.size +
              2 * (w * (15 * w.size + 45)) + 300) + 12) :=
          (x.left.yes (a := (T.literal (Walk.cells [])).mk T.arg.snd) br).mono (by
            simp only [List.length_cons, Nat.add_mul, one_mul]; omega)
        simpa only [narrowSlots, hno, Bool.false_eq_true, ↓reduceIte] using full

private def requestsBody : T :=
  let skel := T.arg.fst
  let cfg := T.arg.snd.fst
  let tNum := T.arg.snd.snd
  let atomsTree := skel.snd.snd.snd
  let res := T.app ((T.literal requestsLoop).mk cfg) (atomsTree.mk tNum)
  ((res.fst.mk (cfg.mk res.snd)).mk (.literal (.bit false)))

private def requestsProgram : T := .pair requestsBody .nil

/-! ## Section 4. `FastTrace` & `fastParityProgram` (Step 5 `Walk.block` Emitter) -/

def smallCtx (c : MixedExpandedFlagsCm.Resident) : T :=
  .pair (.pair (num c.base) (num c.wideBase)) c.mixed.tree

@[expose] def fastNarrowFee (a : ExpandedSignedSplitCm.SignedAtom) : ℕ :=
  15 * a.2.natAbs.size + BitYArithmetic.divCost a.2.natAbs 2 + 120

inductive FastTrace (c : MixedExpandedFlagsCm.Resident) :
    List ExpandedSignedSplitCm.SignedAtom → List (SparseParityRuns.Entry Column) → ℕ → Prop
  | done : FastTrace c [] [] 12
  | main {a rest out spent} (before : a.1.ordinal < c.base) (field : a.1.field = 0)
      (reached : MainExpandedFlagsCm.Mounted c.mixed a) (tail : FastTrace c rest out spent) :
      FastTrace c (a :: rest) (MainExpandedAtomParityCm.flags reached.input ++ out)
        (spent + MixedExpandedFlagsCm.oneFee c a
          (c.mixed.cost + MainExpandedAtomParityCm.steps reached.input)
          (MainExpandedAtomParityCm.flags reached.input).length)
  | wide {a rest out spent} (after : c.base ≤ a.1.ordinal) (later : c.wideBase ≤ a.1.ordinal)
      (field : a.1.field = 1) (reached : MainExpandedFlagsCm.Mounted c.mixed a)
      (tail : FastTrace c rest out spent) :
      FastTrace c (a :: rest) (MainExpandedAtomParityCm.flags reached.input ++ out)
        (spent + MixedExpandedFlagsCm.oneFee c a
          (c.mixed.cost + MainExpandedAtomParityCm.steps reached.input)
          (MainExpandedAtomParityCm.flags reached.input).length)
  | narrow {a rest out spent} (reached : MixedExpandedFlagsCm.Narrow c a)
      (tail : FastTrace c rest out spent) :
      FastTrace c (a :: rest) (reached.flags ++ out)
        (spent + MixedExpandedFlagsCm.oneFee c a (fastNarrowFee a) reached.flags.length)

theorem fastTrace_of_trace {c : MixedExpandedFlagsCm.Resident}
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {es : List (SparseParityRuns.Entry Column)} {oldSpent : ℕ}
    (tr : MixedExpandedFlagsCm.Trace c as es oldSpent) :
    ∃ n, FastTrace c as es n := by
  induction tr with
  | done => exact ⟨_, .done⟩
  | main before field reached _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨_, .main before field reached h⟩
  | wide after later field reached _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨_, .wide after later field reached h⟩
  | narrow reached _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨_, .narrow reached h⟩

private def fastSigned : T := T.arg.fst.fst
private def fastOrd : T := fastSigned.fst.snd.fst
private def fastEarlier : T := T.app (T.app ltCode fastOrd) T.outer.fst.fst
private def fastNarrowRange : T := T.app (T.app ltCode fastOrd) T.outer.fst.snd

private def fastDirect : T :=
  let resident := T.outer.snd
  let n := T.app resident.snd fastSigned.fst.fst
  let data := fastSigned.mk (resident.fst.mk n)
  (T.app (.literal MainExpandedAtomParityCm.program) data).fst.snd

private def fastNarrowFlags : T :=
  let arcFrame := T.arg.snd.fst
  let status := T.app (T.app modCode (BitYReconstruct.absInt fastSigned.snd)) (.literal (num 2))
  T.branch status (.literal .nil) arcFrame.snd.snd.snd

private def fastFlagsLoop : T :=
  let asList := T.arg.fst
  let arcsList := T.arg.snd
  let recKeep := T.app .self (asList.snd.mk arcsList)
  let recDrop := T.app .self (asList.snd.mk arcsList.snd)
  let joinDirect := T.app (.lam BitYSparseMount.appendBody) (fastDirect.mk recKeep)
  let joinNarrow := T.app (.lam BitYSparseMount.appendBody) (fastNarrowFlags.mk recDrop)
  .branch asList (.literal .nil)
    (.branch fastEarlier (.branch fastNarrowRange joinDirect joinNarrow) joinDirect)

private def fastFlagsEnv (c : MixedExpandedFlagsCm.Resident)
    (as : List ExpandedSignedSplitCm.SignedAtom) : T :=
  TreeIO.frame fastFlagsLoop
    (.pair (listTree ExpandedSignedSplitCm.signedAtomTree as) (listTree id (rowNarrowFrames c as)))
    (smallCtx c)

private theorem fastFlags_tests (c : MixedExpandedFlagsCm.Resident)
    (a : ExpandedSignedSplitCm.SignedAtom) (rest : List ExpandedSignedSplitCm.SignedAtom) :
    Within fastEarlier (fastFlagsEnv c (a :: rest)) (.bit (decide (a.1.ordinal < c.base)))
      (38 * c.base.size + 49) ∧
    Within fastNarrowRange (fastFlagsEnv c (a :: rest)) (.bit (decide (a.1.ordinal < c.wideBase)))
      (38 * c.wideBase.size + 49) := by
  have x : Within .arg (fastFlagsEnv c (a :: rest))
      (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest))
        (listTree id (rowNarrowFrames c (a :: rest)))) 2 := .arg
  have cfg : Within .outer (fastFlagsEnv c (a :: rest)) (smallCtx c) 3 := .outer
  have idx : Within fastOrd (fastFlagsEnv c (a :: rest)) (num a.1.ordinal) 7 :=
    x.left.left.left.right.left
  exact ⟨(BitYPre.lt_apply idx cfg.left.left).mono (by have := min_le_right a.1.ordinal.size c.base.size; omega),
    (BitYPre.lt_apply idx cfg.left.right).mono (by have := min_le_right a.1.ordinal.size c.wideBase.size; omega)⟩

private theorem fastReadDirect {c : MixedExpandedFlagsCm.Resident}
    {a : ExpandedSignedSplitCm.SignedAtom} (rest : List ExpandedSignedSplitCm.SignedAtom)
    (ready : MainExpandedFlagsCm.Mounted c.mixed a) :
    Within fastDirect (fastFlagsEnv c (a :: rest))
      (BitYFlag.pack code (MainExpandedAtomParityCm.flags ready.input))
      (c.mixed.cost + MainExpandedAtomParityCm.steps ready.input + 35) := by
  have x : Within .arg (fastFlagsEnv c (a :: rest))
      (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest))
        (listTree id (rowNarrowFrames c (a :: rest)))) 2 := .arg
  have cfg : Within .outer (fastFlagsEnv c (a :: rest)) (smallCtx c) 3 := .outer
  have count := ready.count.run cfg.right.right x.left.left.left.left
  have book := cfg.right.left
  rw [ready.book] at book
  have out := (MainExpandedAtomParityCm.counted ready.input).run Within.literal
    (x.left.left.mk (book.mk count))
  exact out.left.right.mono (by omega)

private theorem fastReadNarrow {c : MixedExpandedFlagsCm.Resident}
    {a : ExpandedSignedSplitCm.SignedAtom} (rest : List ExpandedSignedSplitCm.SignedAtom)
    (ready : MixedExpandedFlagsCm.Narrow c a) :
    Within fastNarrowFlags (fastFlagsEnv c (a :: rest))
      (BitYFlag.pack code ready.flags) (fastNarrowFee a) := by
  have habove : ¬ (a.1.ordinal < c.base) := by have := ready.attached; omega
  have hyes : isNarrowOrd c.base c.wideBase a.1.ordinal = true := by
    simp [isNarrowOrd, habove, ready.belowWide]
  have hslot : a.1.ordinal - c.base = ready.slot := by have := ready.attached; omega
  have hframes : rowNarrowFrames c (a :: rest) =
      CorrectedPublicLowerDemandCm.frame (.archive ready.request ready.bound ready.fit) ::
        rowNarrowFrames c rest := by
    simp [rowNarrowFrames, hyes, hslot, ready.archived]
  have x : Within .arg (fastFlagsEnv c (a :: rest))
      (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest))
        (listTree id (rowNarrowFrames c (a :: rest)))) 2 := .arg
  have harcList : Within T.arg.snd (fastFlagsEnv c (a :: rest))
      (.pair (CorrectedPublicLowerDemandCm.frame (.archive ready.request ready.bound ready.fit))
        (listTree id (rowNarrowFrames c rest))) 3 := by
    have h := x.right
    rw [hframes] at h
    exact h
  have hvals : Within T.arg.snd.fst.snd.snd.snd (fastFlagsEnv c (a :: rest))
      (BitYFlag.pack code ready.request.other) 7 := harcList.left.right.right.right
  have hexp : Within fastSigned.snd (fastFlagsEnv c (a :: rest)) (integer a.2) 5 :=
    x.left.left.right
  have mod := BitYPre.mod_apply (BitYReconstruct.abs_int hexp) (Within.literal (y := num 2))
  by_cases hpar : a.2.natAbs % 2 = 0
  · rw [hpar, num_zero] at mod
    have hfl : ready.flags = [] := by
      simp [MixedExpandedFlagsCm.Narrow.flags, PairedArchiveParityOrdinalCm.flags,
        PairedBandParityBaseCm.localAtom, hpar]
    rw [hfl]
    exact (mod.no (b := T.arg.snd.fst.snd.snd.snd) Within.literal).mono
      (by unfold fastNarrowFee; omega)
  · have hfl : ready.flags = ready.request.other := by
      simp [MixedExpandedFlagsCm.Narrow.flags, PairedArchiveParityOrdinalCm.flags,
        PairedBandParityBaseCm.localAtom, hpar]
    rw [hfl]
    exact (mod.positive (a := .literal .nil) (Nat.pos_of_ne_zero hpar) hvals).mono
      (by unfold fastNarrowFee; omega)

private theorem fastFlags_within {c : MixedExpandedFlagsCm.Resident}
    {as : List ExpandedSignedSplitCm.SignedAtom}
    {es : List (SparseParityRuns.Entry Column)} {n : ℕ}
    (ftr : FastTrace c as es n) :
    Within fastFlagsLoop (fastFlagsEnv c as) (BitYFlag.pack code es) n := by
  induction ftr with
  | done =>
    have x : Within .arg (fastFlagsEnv c []) (.pair .nil .nil) 2 := .arg
    exact (x.left.no Within.literal).mono (by decide)
  | @main a rest out spent before _ ready _ ih =>
    have hno : isNarrowOrd c.base c.wideBase a.1.ordinal = false := by
      simp [isNarrowOrd, before]
    have hframes : rowNarrowFrames c (a :: rest) = rowNarrowFrames c rest := by
      simp [rowNarrowFrames, hno]
    obtain ⟨tLow, _⟩ := fastFlags_tests c a rest
    rw [decide_eq_true before] at tLow
    have x : Within .arg (fastFlagsEnv c (a :: rest))
        (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest))
          (listTree id (rowNarrowFrames c (a :: rest)))) 2 := .arg
    have harcs : Within T.arg.snd (fastFlagsEnv c (a :: rest))
        (listTree id (rowNarrowFrames c rest)) 3 := by
      have h := x.right; rw [hframes] at h; exact h
    have recCall := Within.app Within.self (x.left.right.mk harcs) ih
    have joined := Within.app Within.lam ((fastReadDirect rest ready).mk recCall)
      (append_flags (MainExpandedAtomParityCm.flags ready.input) out (fastFlagsEnv c (a :: rest)))
    have branched := tLow.yes
      (a := .branch fastNarrowRange
        (T.app (.lam BitYSparseMount.appendBody) (fastDirect.mk (T.app .self (T.arg.fst.snd.mk T.arg.snd))))
        (T.app (.lam BitYSparseMount.appendBody) (fastNarrowFlags.mk (T.app .self (T.arg.fst.snd.mk T.arg.snd.snd)))))
      joined
    exact (x.left.yes (a := .literal .nil) branched).mono
      (by unfold MixedExpandedFlagsCm.oneFee MixedExpandedFlagsCm.routeFee; omega)
  | @wide a rest out spent after later _ ready _ ih =>
    have hno : isNarrowOrd c.base c.wideBase a.1.ordinal = false := by
      simp [isNarrowOrd, not_lt_of_ge later]
    have hframes : rowNarrowFrames c (a :: rest) = rowNarrowFrames c rest := by
      simp [rowNarrowFrames, hno]
    obtain ⟨tLow, tHigh⟩ := fastFlags_tests c a rest
    rw [decide_eq_false (not_lt_of_ge after)] at tLow
    rw [decide_eq_false (not_lt_of_ge later)] at tHigh
    have x : Within .arg (fastFlagsEnv c (a :: rest))
        (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest))
          (listTree id (rowNarrowFrames c (a :: rest)))) 2 := .arg
    have harcs : Within T.arg.snd (fastFlagsEnv c (a :: rest))
        (listTree id (rowNarrowFrames c rest)) 3 := by
      have h := x.right; rw [hframes] at h; exact h
    have recCall := Within.app Within.self (x.left.right.mk harcs) ih
    have joined := Within.app Within.lam ((fastReadDirect rest ready).mk recCall)
      (append_flags (MainExpandedAtomParityCm.flags ready.input) out (fastFlagsEnv c (a :: rest)))
    have branched := tLow.no
      (b := T.app (.lam BitYSparseMount.appendBody) (fastDirect.mk (T.app .self (T.arg.fst.snd.mk T.arg.snd))))
      (tHigh.no
        (b := T.app (.lam BitYSparseMount.appendBody) (fastNarrowFlags.mk (T.app .self (T.arg.fst.snd.mk T.arg.snd.snd))))
        joined)
    exact (x.left.yes (a := .literal .nil) branched).mono
      (by unfold MixedExpandedFlagsCm.oneFee MixedExpandedFlagsCm.routeFee; omega)
  | @narrow a rest out spent ready _ ih =>
    have habove : ¬ (a.1.ordinal < c.base) := by have := ready.attached; omega
    have hyes : isNarrowOrd c.base c.wideBase a.1.ordinal = true := by
      simp [isNarrowOrd, habove, ready.belowWide]
    have hslot : a.1.ordinal - c.base = ready.slot := by have := ready.attached; omega
    have hframes : rowNarrowFrames c (a :: rest) =
        CorrectedPublicLowerDemandCm.frame (.archive ready.request ready.bound ready.fit) ::
          rowNarrowFrames c rest := by
      simp [rowNarrowFrames, hyes, hslot, ready.archived]
    obtain ⟨tLow, tHigh⟩ := fastFlags_tests c a rest
    rw [decide_eq_false habove] at tLow
    rw [decide_eq_true ready.belowWide] at tHigh
    have x : Within .arg (fastFlagsEnv c (a :: rest))
        (.pair (listTree ExpandedSignedSplitCm.signedAtomTree (a :: rest))
          (listTree id (rowNarrowFrames c (a :: rest)))) 2 := .arg
    have harcTail : Within T.arg.snd.snd (fastFlagsEnv c (a :: rest))
        (listTree id (rowNarrowFrames c rest)) 4 := by
      have h := x.right; rw [hframes] at h; exact h.right
    have recCall := Within.app Within.self (x.left.right.mk harcTail) ih
    have joined := Within.app Within.lam ((fastReadNarrow rest ready).mk recCall)
      (append_flags ready.flags out (fastFlagsEnv c (a :: rest)))
    have branched := tLow.no
      (b := T.app (.lam BitYSparseMount.appendBody) (fastDirect.mk (T.app .self (T.arg.fst.snd.mk T.arg.snd))))
      (tHigh.yes
        (a := T.app (.lam BitYSparseMount.appendBody) (fastDirect.mk (T.app .self (T.arg.fst.snd.mk T.arg.snd))))
        joined)
    exact (x.left.yes (a := .literal .nil) branched).mono
      (by unfold MixedExpandedFlagsCm.oneFee MixedExpandedFlagsCm.routeFee; omega)

private theorem zmod2_val_eq_mod (z : ℤ) : (z : ZMod 2).val = z.natAbs % 2 := by
  by_cases h : z.natAbs % 2 = 0
  · have hz0 : (z : ZMod 2) = 0 := (MainExpandedAtomParityCm.sign_parity z).mp h
    rw [hz0, h]
    rfl
  · have hnz : (z : ZMod 2) ≠ 0 := fun hz => h ((MainExpandedAtomParityCm.sign_parity z).mpr hz)
    have hz1 : (z : ZMod 2) = 1 := (BitYSparseCode.bits_cases (z : ZMod 2)).resolve_left hnz
    have hm1 : z.natAbs % 2 = 1 := by omega
    rw [hz1, hm1]
    rfl

private def fastRatFlagBody : T :=
  let codeNum := T.app (.lam rationalCode) T.arg
  let bitNum := T.app (T.app modCode (BitYReconstruct.absInt T.arg.snd.snd)) (.literal (num 2))
  codeNum.mk bitNum

@[expose] def fastRatEntryFee (e : LiteralPublicRational.Entry) : ℕ :=
  keyFee e.1 + 15 * e.2.natAbs.size + BitYArithmetic.divCost e.2.natAbs 2 + 80

private theorem fastRatFlag_within (e : LiteralPublicRational.Entry) (ctx : T) :
    Within fastRatFlagBody (TreeIO.frame fastRatFlagBody (BitYReconstruct.entryTree e) ctx)
      (BitYFlag.entry (code (rational e.1)) (e.2 : ZMod 2)) (fastRatEntryFee e) := by
  let ρ := TreeIO.frame fastRatFlagBody (BitYReconstruct.entryTree e) ctx
  have x : Within .arg ρ (BitYReconstruct.entryTree e) 2 := .arg
  have hcode := Within.app Within.lam x (positiveCode e (.pair rationalCode ρ))
  have hbit := BitYPre.mod_apply (BitYReconstruct.abs_int x.right.right) (Within.literal (y := num 2))
  have hres : num (e.2.natAbs % 2) = residue 2 (e.2 : ZMod 2) := by
    rw [BitYPre.residue_pos (by decide : 0 < 2), zmod2_val_eq_mod]
  rw [hres] at hbit
  exact (hcode.mk hbit).mono (by unfold fastRatEntryFee; omega)

private def fastRatAppendBody : T :=
  let rs := T.arg.fst
  let rest := T.arg.snd
  .branch rs rest
    (.mk (T.app (.lam fastRatFlagBody) rs.fst)
      (T.app .self (rs.snd.mk rest)))

@[expose] def fastRatAppendFee : List LiteralPublicRational.Entry → ℕ
  | [] => 10
  | e :: es => fastRatEntryFee e + fastRatAppendFee es + 30

private theorem fastRatAppend_within (es : List LiteralPublicRational.Entry)
    (field : List (SparseParityRuns.Entry ℕ)) (ctx : T) :
    Within fastRatAppendBody
      (TreeIO.frame fastRatAppendBody
        (.pair (listTree BitYReconstruct.entryTree es) (BitYFlag.pack id field)) ctx)
      (BitYFlag.pack id (ExpandedSignedParityCm.rationalTerms es ++ field))
      (fastRatAppendFee es) := by
  induction es with
  | nil =>
    exact (Within.arg.left.no Within.arg.right).mono (by simp [fastRatAppendFee])
  | cons e es ih =>
    let ρ := TreeIO.frame fastRatAppendBody
      (.pair (listTree BitYReconstruct.entryTree (e :: es)) (BitYFlag.pack id field)) ctx
    have x : Within .arg ρ
        (.pair (.pair (BitYReconstruct.entryTree e) (listTree BitYReconstruct.entryTree es))
          (BitYFlag.pack id field)) 2 := .arg
    have hhead := Within.app Within.lam x.left.left (fastRatFlag_within e ρ)
    have htail := Within.app Within.self (x.left.right.mk x.right) ih
    exact (x.left.yes (hhead.mk htail)).mono (by simp only [fastRatAppendFee]; omega)

private def fastParityBody : T :=
  let skel := T.arg.fst.fst
  let narrowArcs := T.arg.fst.snd
  let ctx := T.arg.snd
  let oid := skel.fst
  let ratTree := skel.snd.snd.fst
  let atomsTree := skel.snd.snd.snd
  let fieldFlags := T.app ((T.literal fastFlagsLoop).mk ctx) (atomsTree.mk narrowArcs)
  let allTerms := T.app (.lam fastRatAppendBody) (ratTree.mk fieldFlags)
  let frameTree := (T.literal (.bit true)).mk (oid.mk allTerms)
  let segCells := T.app (.lam TreeIO.write) (frameTree.mk (T.literal (Walk.cells [.last])))
  (segCells.mk ctx).mk (T.literal (.bit false))

private def fastParityProgram : T := .pair fastParityBody .nil

@[expose] def fastFlagsCost {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) : ℕ :=
  open scoped Classical in
  Nat.find (fastTrace_of_trace r.reached)

@[expose] def fastParityRowVisits {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) : ℕ :=
  fastFlagsCost r + fastRatAppendFee (ExpandedSignedSplitCm.rationalPart (result r).entries) +
    40 * width (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) + 80

private theorem fastParity_call {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (r : Ready (N:=N) c field report limit) :
    Call fastParityProgram (.pair (bundledRow r) (smallCtx c.probes))
      (.pair (.pair (Walk.cells (Packing.segment (ExpandedLedgerSurveyCm.frame (Ready.expanded r))))
        (smallCtx c.probes)) (.bit false))
      (fastParityRowVisits r) := by
  classical
  apply Call.body
  let inp := T.pair (bundledRow r) (smallCtx c.probes)
  let ρ := TreeIO.frame fastParityBody inp .nil
  have a : Within .arg ρ inp 2 := .arg
  have htr : FastTrace c.probes (ExpandedSignedSplitCm.atomPart (result r).entries)
      r.terms (fastFlagsCost r) :=
    Nat.find_spec (fastTrace_of_trace r.reached)
  have hflags := Within.app (Within.literal.mk a.right)
    (a.left.left.right.right.right.mk a.left.right) (fastFlags_within htr)
  have packedEq : BitYFlag.pack code r.terms = BitYFlag.pack id (MainExpandedFlagsCm.terms r.terms) := by
    simp [BitYFlag.pack, MainExpandedFlagsCm.terms, Function.comp_def]
  rw [packedEq] at hflags
  have hrat := Within.app Within.lam (a.left.left.right.right.left.mk hflags)
    (fastRatAppend_within (ExpandedSignedSplitCm.rationalPart (result r).entries)
      (MainExpandedFlagsCm.terms r.terms) ρ)
  have hframe : Within ((T.literal (.bit true)).mk (T.arg.fst.fst.fst.mk _)) ρ
      (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) _ :=
    Within.literal.mk (a.left.left.left.mk hrat)
  have hseg := Within.app Within.lam (hframe.mk Within.literal)
    (writes_cells (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) [.last] ρ)
  have eqSeg : tape (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) ++ [.last] =
      Packing.segment (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) := rfl
  rw [eqSeg] at hseg
  exact ((hseg.mk a.right).mk Within.literal).mono (by unfold fastParityRowVisits; omega)

/-! ## Section 5a. Fast Peel-to-Skeleton Walk (`peelSkelCallback`) & `Walk.Step` Lemmas -/

private def fstOnly : T := .pair (.mk T.arg.fst (T.literal (.bit false))) .nil

private theorem fstOnly_call (a b : T) :
    Call fstOnly (.pair a b) (.pair a (.bit false)) 5 :=
  Call.body (Within.arg.left.mk Within.literal)

private def fastExpand : Block MixedPeeledFrameCm.Port :=
  (((((((Block.copy (.inl RetainedMainPeelCm.original) MixedPeeledFrameCm.framePort (by nofun)).seq
    (pairLink.subcall (TreeIO.body fstOnly))).seq
    (Block.move MixedPeeledFrameCm.framePort (.inr (.inr true)) (by nofun))).seq
    (Block.copy (.inl RetainedMainPeelCm.signed) MixedPeeledFrameCm.framePort (by nofun))).seq
    arm).seq
    (pairLink.subcall (TreeIO.body ExpandedSignedSplitCm.program))).seq
    (joinLink.subcall TreeTapePairCm.block))

private theorem fastExpand_run {N : ℕ} (base : Store MixedPeeledFrameCm.Base Cell)
    (r : ReachedRow N) (before after : Row StampedAtom) (c : MixedExpandedFlagsCm.Resident)
    (hOrig : base RetainedMainPeelCm.original = tape (RetainedMainSignedJobCm.job r before))
    (hPeeled : base RetainedMainPeelCm.signed = tape (after.tree atomTree)) :
    let oid := RetainedMainSignedJobCm.identity r
    let skel := T.pair oid (ExpandedSignedSplitCm.output after)
    fastExpand.Exec (MixedPeeledFrameCm.bank base (Pair.setup [] [] [] [.bit true]) (tape c.tree) [])
      (MixedPeeledFrameCm.bank base (state skel true) (tape c.tree) [])
      ((((((3 * width (RetainedMainSignedJobCm.job r before) + 4 + 1 +
        TreeIO.bill fstOnly (RetainedMainSignedJobCm.job r before) oid false 5) + 1 +
        (4 * width oid + 7)) + 1 + (3 * width (after.tree atomTree) + 4)) + 1 + 1) + 1 +
        ExpandedSignedSplitCm.price after) + 1 + TreeTapePairCm.fee oid) := by
  intro oid skel
  let early := RetainedMainSignedJobCm.job r before
  let raw := after.tree atomTree
  let splitRow := ExpandedSignedSplitCm.output after
  let data := tape c.tree
  let stage (q : Store Pair.Port Cell) (s : List Cell) := MixedPeeledFrameCm.bank base q data s
  let zero := Pair.setup [] [] [] [.bit true]
  have a := Block.copy_exec (.inl RetainedMainPeelCm.original : MixedPeeledFrameCm.Port)
    MixedPeeledFrameCm.framePort (by nofun) (m := stage zero []) (s := stage (state early true) [])
    hOrig rfl rfl (by
      rintro (_|(p|b)) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases b <;> rfl)
  have hB := pairLink.subrun (TreeIO.one (fstOnly_call oid (before.tree atomTree)))
    (m := stage (state early true) []) (s := stage (state oid false) [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|b')) h
      · rfl
      · cases h
      · cases b' <;> rfl)
  have c1 := Block.move_exec MixedPeeledFrameCm.framePort (.inr (.inr true)) (by nofun)
    (m := stage (state oid false) []) (s := stage (Pair.setup [] [] [] []) (tape oid)) (a := tape oid)
    rfl rfl rfl rfl (by
      rintro (_|(p|b')) h1 h2
      · rfl
      · cases p <;> first | rfl | exact (h1 rfl).elim
      · cases b' <;> first | rfl | exact (h2 rfl).elim)
  have d := Block.copy_exec (.inl RetainedMainPeelCm.signed : MixedPeeledFrameCm.Port)
    MixedPeeledFrameCm.framePort (by nofun)
    (m := stage (Pair.setup [] [] [] []) (tape oid)) (s := stage (state raw false) (tape oid))
    hPeeled rfl rfl (by
      rintro (_|(p|b')) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases b' <;> rfl)
  have e : arm.Exec (stage (state raw false) (tape oid)) (stage (state raw true) (tape oid)) 1 := by
    apply Order.Control.exec
    rintro (_|(p|b'))
    · rfl
    · cases p <;> rfl
    · cases b' <;> rfl
  have f := pairLink.subrun (TreeIO.one (ExpandedSignedSplitCm.counted after))
    (m := stage (state raw true) (tape oid)) (s := stage (state splitRow true) (tape oid))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|b')) h
      · rfl
      · cases h
      · cases b' <;> rfl)
  have hG := joinLink.subrun (TreeTapePairCm.exec oid splitRow)
    (m := stage (state splitRow true) (tape oid)) (s := stage (state skel true) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_|(p|b')) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases b' <;> first | rfl | cases h)
  simpa only [fastExpand, early, raw, splitRow, RetainedMainSignedJobCm.job,
    TreeIO.tape_len, ExpandedSignedSplitCm.price] using
    (((((a.seq hB).seq c1).seq d).seq e).seq f).seq hG

private def fastSuffix : Block MixedMainFrameCallbackCm.Port :=
  (((frameLink.subcall fastExpand).seq answer).seq stop).seq reset

private def peelSkelCallback : Block (Pair.Port ⊕ Work) :=
  (((baseLink.subcall MixedMainFramePhasesCm.peelPhase).seq capture).seq append).seq
    (baseLink.subcall fastSuffix)

private def peelSkelRowFee {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (lo hi : ℕ) (ctx : T) (r : Ready (N := N) c field report limit) : ℕ :=
  let raw := Ready.raw lo hi r
  let job := RetainedMainSignedJobCm.job r.source r.signed
  let out := result r
  let oid := RetainedMainSignedJobCm.identity r.source
  let skel := rowSkeleton r
  let peelPhaseFee :=
    ((TreeIO.bill unwrap (.pair ctx raw) raw true 5 + 1 +
      (4 * width raw + 7)) + 1 + (3 * (frames atomTree c.narrow).length + 4)) + 1 +
      RetainedMainPeelCm.fee field lo hi limit r.source r.signed c.wide c.narrow report
  let fastExpFee :=
    (((((3 * width job + 4 + 1 + TreeIO.bill fstOnly job oid false 5) + 1 +
      (4 * width oid + 7)) + 1 + (3 * width (out.tree atomTree) + 4)) + 1 + 1) + 1 +
      ExpandedSignedSplitCm.price out) + 1 + TreeTapePairCm.fee oid
  let sufFee :=
    (((fastExpFee + 1 + (4 * width skel + 7)) + 1 + 3) + 1 +
      ((((width job + 2) + 1 + (width (out.tree atomTree) + 2)) + 1 +
        ((latch (missed report)).length + 2)) + 1 + 1))
  (((peelPhaseFee + 1 + (3 * width (PostPeelSignedArchiveCm.frame out) + 4)) + 1 +
    (width (PostPeelSignedArchiveCm.frame out) + 1)) + 1 + sufFee)

private theorem peelPhase_exec {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident)
    (ctx : T) (lo hi : ℕ) (report : List Bool) (r : Ready (N := N) c field report limit)
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report)) :
    let raw := Ready.raw lo hi r
    let payload := RetainedMainSignedJobCm.job r.source r.signed
    let out := result r
    let idle := RetainedMainPeelCm.initial c.erasure c.wide [] c.aux []
    let returned := RetainedMainPeelCm.finished c.erasure c.wide report c.aux (out.tree atomTree)
    let armed := Pair.setup [] [] [] [.bit true]
    let blank := Pair.setup [] [] [] []
    MixedMainFramePhasesCm.peelPhase.Exec
      (MixedMainFrameCallbackCm.bank (state (.pair ctx raw) true) c (RetainedMainPeelCm.bank idle armed []) armed)
      (MixedMainFrameCallbackCm.bank armed c (RetainedMainPeelCm.bank returned blank (tape payload)) armed)
      (((TreeIO.bill unwrap (.pair ctx raw) raw true 5 + 1 +
        (4 * width raw + 7)) + 1 + (3 * (frames atomTree c.narrow).length + 4)) + 1 +
        RetainedMainPeelCm.fee field lo hi limit r.source r.signed c.wide c.narrow report) := by
  intro raw payload out idle returned armed blank
  let live := RetainedMainPeelCm.initial c.erasure c.wide c.narrow c.aux []
  let stage (front : Store Pair.Port Cell) (p : Store RetainedMainPeelCm.Base Cell)
      (job frameWork : Store Pair.Port Cell) (saved : List Cell) :=
    MixedMainFrameCallbackCm.bank front c (RetainedMainPeelCm.bank p job saved) frameWork
  have a1 := inputLink.subrun (TreeIO.one (MixedMainFrameCallbackCm.unwrap_run ctx raw))
    (m := stage (state (.pair ctx raw) true) idle armed armed [])
    (s := stage (state raw true) idle armed armed [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|_) h
      · cases h
      · rfl)
  have a2 := Block.move_exec (.inl .x : MixedMainFrameCallbackCm.Port) jobWire (by nofun)
    (m := stage (state raw true) idle armed armed [])
    (s := stage armed idle (state raw true) armed []) (a := tape raw)
    rfl rfl rfl rfl (by
      rintro (p|(((_|(i|u))|(j|f))|z)) outside inside
      · cases p <;> first | rfl | exact (outside rfl).elim
      · rfl
      · cases i <;> first | rfl | exact (inside rfl).elim
      · cases u; rfl
      · rfl
      · cases f <;> rfl
      · cases z; rfl)
  have a3 := Block.copy_exec MixedMainFrameCallbackCm.narrowSource targetRules (by nofun)
    (m := stage armed idle (state raw true) armed [])
    (s := stage armed live (state raw true) armed []) (a := frames atomTree c.narrow)
    rfl rfl rfl (by
      rintro (_|((((e|((a|p)|f))|(j|u))|(fx|v))|z)) h
      · rfl
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases f <;> rfl
      · rfl
      · cases u; rfl
      · rfl
      · cases v <;> rfl
      · cases z; rfl)
  have a4 := peelLink.subrun
    (RetainedMainPeelCm.run field lo hi r.source r.signed r.valid c.erasure c.wide c.narrow report c.aux guard r.fits)
    (m := stage armed live (state raw true) armed [])
    (s := stage armed returned blank armed (tape payload))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|((_|(_|b))|_)) h
      · rfl
      · cases h
      · rfl
      · cases b <;> rfl
      · rfl)
  have hDone := ((a1.seq a2).seq a3).seq a4
  change MixedMainFramePhasesCm.peelPhase.Exec
    (MixedMainFrameCallbackCm.bank (state (.pair ctx raw) true) c (RetainedMainPeelCm.bank idle armed []) armed)
    (MixedMainFrameCallbackCm.bank armed c (RetainedMainPeelCm.bank returned blank (tape payload)) armed) _ at hDone
  simpa only [TreeIO.tape_len] using hDone

private theorem fastSuffix_exec {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident)
    (report : List Bool) (r : Ready (N := N) c field report limit) :
    let payload := RetainedMainSignedJobCm.job r.source r.signed
    let out := result r
    let oid := RetainedMainSignedJobCm.identity r.source
    let skel := rowSkeleton r
    let idle := RetainedMainPeelCm.initial c.erasure c.wide [] c.aux []
    let returned := RetainedMainPeelCm.finished c.erasure c.wide report c.aux (out.tree atomTree)
    let armed := Pair.setup [] [] [] [.bit true]
    let blank := Pair.setup [] [] [] []
    let fastExpFee :=
      (((((3 * width payload + 4 + 1 + TreeIO.bill fstOnly payload oid false 5) + 1 +
        (4 * width oid + 7)) + 1 + (3 * width (out.tree atomTree) + 4)) + 1 + 1) + 1 +
        ExpandedSignedSplitCm.price out) + 1 + TreeTapePairCm.fee oid
    fastSuffix.Exec
      (MixedMainFrameCallbackCm.bank armed c (RetainedMainPeelCm.bank returned blank (tape payload)) armed)
      (MixedMainFrameCallbackCm.bank (state skel false) c (RetainedMainPeelCm.bank idle armed []) armed)
      (((fastExpFee + 1 + (4 * width skel + 7)) + 1 + 3) + 1 +
        ((((width payload + 2) + 1 + (width (out.tree atomTree) + 2)) + 1 +
          ((latch (missed report)).length + 2)) + 1 + 1)) := by
  intro payload out oid skel idle returned armed blank fastExpFee
  let stage (front : Store Pair.Port Cell) (p : Store RetainedMainPeelCm.Base Cell)
      (job frameWork : Store Pair.Port Cell) (saved : List Cell) :=
    MixedMainFrameCallbackCm.bank front c (RetainedMainPeelCm.bank p job saved) frameWork
  let mid := stage armed returned blank armed (tape payload)
  have b1 := frameLink.subrun
    (fastExpand_run (RetainedMainPeelCm.bank returned blank (tape payload)) r.source r.signed out c.probes rfl rfl)
    (m := mid) (s := stage armed returned blank (state skel true) (tape payload))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|_)) h
      · rfl
      · cases h
      · rfl)
  have b2 := Block.move_exec workFrame (.inl .x : MixedMainFrameCallbackCm.Port) (by nofun)
    (m := stage armed returned blank (state skel true) (tape payload))
    (s := stage (state skel true) returned blank armed (tape payload)) (a := tape skel)
    rfl rfl rfl rfl (by
      rintro (p|((_|(j|b))|_)) h g
      · cases p <;> first | rfl | exact (g rfl).elim
      · rfl
      · cases j <;> first | rfl | exact (h rfl).elim
      · cases b <;> rfl
      · rfl)
  have b3 := Block.clear_exec (.inl .second : MixedMainFrameCallbackCm.Port)
    (m := stage (state skel true) returned blank armed (tape payload))
    (s := stage (state skel false) returned blank armed (tape payload)) (a := [.bit true])
    rfl rfl (by
      rintro (p|_) h
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl)
  let bare := WidePeelFromErasureCm.bank c.erasure
    (WideNarrowPeelGateCm.bank (WideNarrowRuleWireCm.bank (Walk.place [] c.aux [])
      (Walk.bank [] [] [] [] [])) (frames atomTree c.wide) (latch (missed report)))
  have b4 := Block.clear_exec savedOriginal
    (m := stage (state skel false) returned blank armed (tape payload))
    (s := stage (state skel false) returned blank armed []) (a := tape payload)
    rfl rfl (by
      rintro (_|(((_|(_|u))|(_|b))|_)) no
      · rfl
      · rfl
      · rfl
      · cases u; exact (no rfl).elim
      · rfl
      · cases b <;> rfl
      · rfl)
  have b5 := Block.clear_exec peelWord
    (m := stage (state skel false) returned blank armed [])
    (s := stage (state skel false) bare blank armed []) (a := tape (out.tree atomTree))
    rfl rfl (by
      rintro (_|((((e|((a|p)|f))|(j|u))|(fx|v))|z)) h
      · rfl
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases f <;> rfl
      · rfl
      · cases u; rfl
      · rfl
      · cases v <;> rfl
      · cases z; rfl)
  have b6 := Block.clear_exec savedGuard
    (m := stage (state skel false) bare blank armed [])
    (s := stage (state skel false) idle blank armed []) (a := latch (missed report))
    rfl rfl (by
      rintro (_|((((e|((a|p)|f))|(j|u))|(fx|v))|z)) h
      · rfl
      · rfl
      · rfl
      · cases p <;> rfl
      · cases f <;> first | rfl | exact (h rfl).elim
      · rfl
      · cases u; rfl
      · rfl
      · cases v <;> rfl
      · cases z; rfl)
  have b7 : (Order.Control.one armRule).Exec
      (stage (state skel false) idle blank armed [])
      (stage (state skel false) idle armed armed []) 1 := by
    apply Order.Control.exec
    rintro (_|(((_|(i|u))|(fx|v))|z))
    · rfl
    · rfl
    · cases i <;> rfl
    · cases u; rfl
    · rfl
    · cases v <;> rfl
    · cases z; rfl
  simpa only [fastSuffix, answer, stop, reset, TreeIO.tape_len, List.length_singleton] using
    ((b1.seq b2).seq b3).seq (((b4.seq b5).seq b6).seq b7)

private theorem peelSkelCallback_run {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident)
    (ctx : T) (lo hi : ℕ) (report : List Bool) (r : Ready (N := N) c field report limit)
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (prior : List Cell) :
    let out := result r
    let skel := rowSkeleton r
    let nextArch := (Packing.segment (PostPeelSignedArchiveCm.frame out)).reverse ++ prior
    peelSkelCallback.Exec
      (ExpandedFrameWalkCm.callState (state (.pair ctx (Ready.raw lo hi r)) true) (work c prior))
      (ExpandedFrameWalkCm.callState (state skel false) (work c nextArch))
      (peelSkelRowFee lo hi ctx r) := by
  intro out skel nextArch
  let raw := Ready.raw lo hi r
  let payload := RetainedMainSignedJobCm.job r.source r.signed
  let idle := RetainedMainPeelCm.initial c.erasure c.wide [] c.aux []
  let returned := RetainedMainPeelCm.finished c.erasure c.wide report c.aux (out.tree atomTree)
  let armed := Pair.setup [] [] [] [.bit true]
  let blank := Pair.setup [] [] [] []
  let mid := MixedMainFrameCallbackCm.bank armed c (RetainedMainPeelCm.bank returned blank (tape payload)) armed
  let before := ExpandedFrameWalkCm.callState (state (.pair ctx raw) true) (MixedMainFrameCallbackCm.work c)
  let after := ExpandedFrameWalkCm.callState (state skel false) (MixedMainFrameCallbackCm.work c)
  let archPayload := tape (PostPeelSignedArchiveCm.frame out)
  have hPeel := peelPhase_exec c ctx lo hi report r guard
  have hSuf := fastSuffix_exec c report r
  have lift1 := baseLink.subrun hPeel (m := archBank before [] prior)
    (s := archBank mid [] prior)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by
      rintro (_|(_|z)) h
      · cases h
      · cases h
      · cases z <;> rfl)
  have lift2 := Block.copy_exec source scratch (by nofun)
    (m := archBank mid [] prior) (s := archBank mid archPayload prior)
    (a := archPayload) rfl rfl rfl (by
      rintro (_|(_|z)) h
      · rfl
      · rfl
      · cases z
        · exact (h rfl).elim
        · rfl)
  have lift3 := archiveLink.subrun (transferExec (some .last) archPayload prior)
    (m := archBank mid archPayload prior) (s := archBank mid [] nextArch)
    (by intro q; cases q <;> rfl) (by
      intro q; cases q
      · rfl
      · change Cell.last :: (archPayload.reverse ++ prior) = nextArch
        simp [nextArch, archPayload, Packing.segment])
    (by
      rintro (_|(_|z)) h
      · rfl
      · rfl
      · cases z <;> cases h)
  have lift4 := baseLink.subrun hSuf (m := archBank mid [] nextArch)
    (s := archBank after [] nextArch)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by
      rintro (_|(_|z)) h
      · cases h
      · cases h
      · cases z <;> rfl)
  have endpoint (p : Store Pair.Port Cell) (w0 : Store MixedMainFrameCallbackCm.Work Cell) (arch : List Cell) :
      archBank (ExpandedFrameWalkCm.callState p w0) [] arch =
        ExpandedFrameWalkCm.callState p (ArchivedMixedMainCm.work w0 [] arch) := by
    funext i; rcases i with q|q
    · rfl
    · cases q <;> rfl
  have ran := ((lift1.seq lift2).seq lift3).seq lift4
  change peelSkelCallback.Exec (archBank before [] prior)
    (archBank after [] nextArch) _ at ran
  dsimp only [before, after] at ran
  rw [endpoint, endpoint] at ran
  simpa only [work, peelSkelRowFee, raw, payload, out, skel, archPayload, TreeIO.tape_len] using ran

private theorem peelWalk_one (P : Block (Pair.Port ⊕ Work)) (ctx msg outTree : T)
    (pending ledger : List Cell) (before after : Store Work Cell) {paid : ℕ}
    (built : P.Exec (ExpandedFrameWalkCm.callState (state (.pair ctx msg) true) before)
      (ExpandedFrameWalkCm.callState (state outTree false) after) paid) :
    (ExpandedFrameWalkCm.lap P).Exec
      (ExpandedFrameWalkCm.bank (place ctx (Packing.segment msg ++ pending) ledger) before)
      (ExpandedFrameWalkCm.bank (place ctx pending ((Packing.segment outTree).reverse ++ ledger)) after)
      ((2 * width msg + 2 * width ctx + 4) + 1 + paid + 1 + (width outTree + 1)) := by
  let out := (Packing.segment outTree).reverse ++ ledger
  have a := queueLink.subrun (BitTape.Packing.Queue.Read.exec ctx msg pending ledger)
    (m := ExpandedFrameWalkCm.bank (place ctx (Packing.segment msg ++ pending) ledger) before)
    (s := ExpandedFrameWalkCm.bank (Queue.invoke ctx pending ledger (.pair ctx msg) true) before)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|_) h
      · cases h
      · rfl)
  have hB := callLink.subrun built
    (m := ExpandedFrameWalkCm.bank (Queue.invoke ctx pending ledger (.pair ctx msg) true) before)
    (s := ExpandedFrameWalkCm.bank (Queue.invoke ctx pending ledger outTree false) after)
    (by
      rintro (i|p)
      · cases i <;> rfl
      · rfl)
    (by
      rintro (i|p)
      · cases i <;> rfl
      · rfl)
    (by
      rintro (i|p) h
      · cases i <;> first | rfl | cases h
      · cases h)
  have tr := transferExec (some .last) (tape outTree) ledger
  have eq : finish (some .last) ((tape outTree).reverse ++ ledger) = out := by
    simp only [out, finish, Option.elim, Packing.segment, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.nil_append]
  rw [eq, TreeIO.tape_len] at tr
  have localWrite := writeLink.subrun tr (m := Queue.invoke ctx pending ledger outTree false)
    (s := place ctx pending out) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have c1 := queueLink.subrun localWrite
    (m := ExpandedFrameWalkCm.bank (Queue.invoke ctx pending ledger outTree false) after)
    (s := ExpandedFrameWalkCm.bank (place ctx pending out) after)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|_) h
      · cases h
      · rfl)
  exact (a.seq hB).seq c1

private def peelAllRowsFee {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (lo hi : ℕ) (ctx : T) : List (Ready (N := N) c field report limit) → ℕ
  | [] => 0
  | r :: rs =>
    ((2 * width (Ready.raw lo hi r) + 2 * width ctx + 4) + 1 + peelSkelRowFee lo hi ctx r + 1 +
      (width (rowSkeleton r) + 1)) + 2 + peelAllRowsFee lo hi ctx rs

private theorem peelSkel_walk_exec {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident)
    (ctx : T) (lo hi : ℕ) (report : List Bool) (rows : List (Ready (N := N) c field report limit))
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (ledger prior : List Cell) :
    (ExpandedFrameWalkCm.block peelSkelCallback).Exec
      (ExpandedFrameWalkCm.bank (place ctx (batch (Ready.raw lo hi) rows) ledger) (work c prior))
      (ExpandedFrameWalkCm.bank (place ctx [] ((batch rowSkeleton rows).reverse ++ ledger))
        (work c ((PostPeelSignedArchiveCm.stream (rows.map result)).reverse ++ prior)))
      (peelAllRowsFee lo hi ctx rows + 1) := by
  induction rows generalizing ledger prior with
  | nil =>
    simpa only [ExpandedFrameWalkCm.block, batch, PostPeelSignedArchiveCm.stream, List.map_nil,
      List.flatMap_nil, List.reverse_nil, List.nil_append, peelAllRowsFee, Nat.zero_add] using
      (Block.exit (ExpandedFrameWalkCm.lap peelSkelCallback) rfl :
        ((ExpandedFrameWalkCm.lap peelSkelCallback).loop (.inl .src)).Exec
          (ExpandedFrameWalkCm.bank (place ctx [] ledger) (work c prior))
          (ExpandedFrameWalkCm.bank (place ctx [] ledger) (work c prior)) 1)
  | cons r rs ih =>
    let archExtra := (Packing.segment (PostPeelSignedArchiveCm.frame (result r))).reverse
    let skelExtra := (Packing.segment (rowSkeleton r)).reverse
    have hOne := peelWalk_one peelSkelCallback ctx (Ready.raw lo hi r) (rowSkeleton r)
      (batch (Ready.raw lo hi) rs) ledger (work c prior) (work c (archExtra ++ prior))
      (peelSkelCallback_run c ctx lo hi report r guard prior)
    have hActive : ExpandedFrameWalkCm.bank
        (place ctx (Packing.segment (Ready.raw lo hi r) ++ batch (Ready.raw lo hi) rs) ledger)
        (work c prior) (.inl .src) ≠ [] := by
      change Packing.segment (Ready.raw lo hi r) ++ batch (Ready.raw lo hi) rs ≠ []
      simp [Packing.segment]
    have hRest := ih (skelExtra ++ ledger) (archExtra ++ prior)
    have hStep := hOne.iter hActive hRest
    have hSkelEq : (batch rowSkeleton rs).reverse ++ (skelExtra ++ ledger) =
        (batch rowSkeleton (r :: rs)).reverse ++ ledger := by
      simp [batch, skelExtra, List.reverse_append, List.append_assoc]
    have hArchEq : (PostPeelSignedArchiveCm.stream (rs.map result)).reverse ++ (archExtra ++ prior) =
        (PostPeelSignedArchiveCm.stream ((r :: rs).map result)).reverse ++ prior := by
      simp [PostPeelSignedArchiveCm.stream, batch, archExtra, List.reverse_append, List.append_assoc]
    have hSrcEq : Packing.segment (Ready.raw lo hi r) ++ batch (Ready.raw lo hi) rs =
        batch (Ready.raw lo hi) (r :: rs) := rfl
    rw [hSkelEq, hArchEq, hSrcEq] at hStep
    simpa only [ExpandedFrameWalkCm.block, peelAllRowsFee, Nat.add_assoc] using hStep

/-! ### `Walk.Step` Lemmas for Passes 1–5 -/

private theorem marksAndCount_step {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (r : Ready (N := N) c field report limit) (q0 Q skelCap atomCap : ℕ)
    (hq : q0 ≤ Q)
    (hqEnd : q0 + (narrowSlots c.probes.base c.probes.wideBase
      (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ Q)
    (hSkel : width (rowSkeleton r) ≤ skelCap)
    (hAtoms : (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ atomCap) :
    let orders := T.pair (num c.probes.base) (num c.probes.wideBase)
    let M := 2 * (atomCap * (40 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * Q.size + 180)) +
      skelCap + 4 * c.probes.base.size + 4 * c.probes.wideBase.size + 4 * Q.size + 90
    Walk.Step marksAndCountProgram M (rowSkeleton r) (.pair orders (num q0))
      (rowNarrowMarks c.probes.base c.probes.wideBase (ExpandedSignedSplitCm.atomPart (result r).entries))
      (.pair orders (num (q0 + (narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length))) := by
  intro orders M
  let as := ExpandedSignedSplitCm.atomPart (result r).entries
  let q1 := q0 + (narrowSlots c.probes.base c.probes.wideBase as).length
  have hCall : Call marksAndCountProgram (.pair (rowSkeleton r) (.pair orders (num q0)))
      (.pair (.pair (Walk.cells (rowNarrowMarks c.probes.base c.probes.wideBase as))
        (.pair orders (num q1))) (.bit false))
      (2 * (as.length * (40 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * Q.size + 180)) + 80) := by
    apply Call.body
    let ρ := TreeIO.frame marksAndCountBody (.pair (rowSkeleton r) (.pair orders (num q0))) .nil
    have a : Within .arg ρ (.pair (rowSkeleton r) (.pair orders (num q0))) 2 := .arg
    have hLoop := Within.app (Within.literal.mk a.right.left)
      (a.left.right.right.right.mk a.right.right)
      (marksCountLoop_within c.probes.base c.probes.wideBase q0 Q hq as hqEnd)
    exact ((hLoop.left.mk (a.right.left.mk hLoop.right)).mk Within.literal).mono (by omega)
  have hMarkLen : (rowNarrowMarks c.probes.base c.probes.wideBase as).length ≤ atomCap + 1 := by
    have hSub : (narrowSlots c.probes.base c.probes.wideBase as).length ≤ as.length := by
      clear hAtoms hqEnd hCall
      induction as with
      | nil => simp [narrowSlots]
      | cons a rest ih =>
        by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
        · simp [narrowSlots, h]; omega
        · simp [narrowSlots, h]; omega
    simp only [rowNarrowMarks, List.length_append, List.length_replicate, List.length_singleton]
    dsimp only [as] at hSub ⊢
    omega
  have hOrdW : width orders ≤ 4 * c.probes.base.size + 4 * c.probes.wideBase.size + 3 := by
    have h1 := (width_num_bounds c.probes.base).2
    have h2 := (width_num_bounds c.probes.wideBase).2
    simp only [orders, TreeIO.pair_width]; omega
  have hQ0W : width (num q0) ≤ 4 * Q.size + 1 :=
    (width_num_bounds q0).2.trans (by have := Nat.size_le_size hq; omega)
  have hQ1W : width (num q1) ≤ 4 * Q.size + 1 :=
    (width_num_bounds q1).2.trans (by
      have hSz : q1.size ≤ Q.size := Nat.size_le_size hqEnd
      omega)
  refine ⟨_, hCall, ?_, ?_, ?_, ?_, ?_⟩
  · have hMul := Nat.mul_le_mul_right (40 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * Q.size + 180) hAtoms
    dsimp only [as]
    omega
  · omega
  · simp only [TreeIO.pair_width]; omega
  · simp only [TreeIO.pair_width]; dsimp only [q1, as] at hQ1W; omega
  · have hMul : atomCap ≤ atomCap * (40 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * Q.size + 180) :=
      Nat.le_mul_of_pos_right atomCap (by omega)
    dsimp only [as] at hMarkLen
    omega

private theorem countArchive_step (arcFrame : T) (i arcCap arcWCap : ℕ)
    (hi : i + 1 ≤ arcCap) (hW : width arcFrame ≤ arcWCap) :
    let M := arcWCap + 15 * arcCap.size + 25
    Walk.Step countArchiveProgram M arcFrame (num i) [] (num (i + 1)) := by
  intro M
  have h1 := countArchive_call arcFrame i
  have hiSz : i.size ≤ arcCap.size := Nat.size_le_size (by omega)
  have hi1Sz : (i + 1).size ≤ arcCap.size := Nat.size_le_size hi
  have hW0 : width (num i) ≤ 4 * arcCap.size + 1 := (width_num_bounds i).2.trans (by omega)
  have hW1 : width (num (i + 1)) ≤ 4 * arcCap.size + 1 := (width_num_bounds (i + 1)).2.trans (by omega)
  exact ⟨_, h1, by omega, by omega, by omega, by omega, by simp⟩

private theorem formatTable_step (arcFrame : T) (w i arcCap arcWCap : ℕ)
    (hi : i + 1 ≤ arcCap) (hW : width arcFrame ≤ arcWCap) :
    let M := 40 * arcWCap + w * (15 * w.size + 45) + 15 * arcCap.size + 4 * w.size + 90
    Walk.Step formatTableProgram M arcFrame (.pair (num w) (num i))
      (BitTape.ready w (i, word arcFrame)) (.pair (num w) (num (i + 1))) := by
  intro M
  have h1 := formatTable_call arcFrame w i
  have hiSz : i.size ≤ arcCap.size := Nat.size_le_size (by omega)
  have hi1Sz : (i + 1).size ≤ arcCap.size := Nat.size_le_size hi
  have hWW : width (num w) ≤ 4 * w.size + 1 := (width_num_bounds w).2
  have hWI0 : width (num i) ≤ 4 * arcCap.size + 1 := (width_num_bounds i).2.trans (by omega)
  have hWI1 : width (num (i + 1)) ≤ 4 * arcCap.size + 1 := (width_num_bounds (i + 1)).2.trans (by omega)
  have hReadyLen : (BitTape.ready w (i, word arcFrame)).length ≤ w + arcWCap + 3 := by
    have hWL : (word arcFrame).length = width arcFrame := rfl
    simp only [BitTape.ready, BitTape.length_stage, hWL]
    omega
  have hWLe : w ≤ w * (15 * w.size + 45) := Nat.le_mul_of_pos_right w (by omega)
  refine ⟨_, h1, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · simp only [TreeIO.pair_width]; omega
  · simp only [TreeIO.pair_width]; omega
  · omega

private theorem requests_step {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (r : Ready (N := N) c field report limit)
    (w t0 Q ordCap skelCap atomCap : ℕ)
    (ht : t0 ≤ Q)
    (htEnd : t0 + (narrowSlots c.probes.base c.probes.wideBase
      (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ Q)
    (hOrd : ∀ a ∈ ExpandedSignedSplitCm.atomPart (result r).entries, a.1.ordinal.size ≤ ordCap)
    (hSkel : width (rowSkeleton r) ≤ skelCap)
    (hAtoms : (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ atomCap) :
    let cfg := T.pair (.pair (num c.probes.base) (num c.probes.wideBase)) (num w)
    let M := 2 * (atomCap * (150 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * ordCap +
      15 * Q.size + 2 * (w * (15 * w.size + 45)) + 300)) +
      skelCap + 4 * c.probes.base.size + 4 * c.probes.wideBase.size + 4 * w.size + 4 * Q.size + 90
    Walk.Step requestsProgram M (rowSkeleton r) (.pair cfg (num t0))
      (BitTape.Lookup.requests w ((narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).zipIdx t0))
      (.pair cfg (num (t0 + (narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length))) := by
  intro cfg M
  let as := ExpandedSignedSplitCm.atomPart (result r).entries
  let t1 := t0 + (narrowSlots c.probes.base c.probes.wideBase as).length
  have hCall : Call requestsProgram (.pair (rowSkeleton r) (.pair cfg (num t0)))
      (.pair (.pair (Walk.cells (BitTape.Lookup.requests w ((narrowSlots c.probes.base c.probes.wideBase as).zipIdx t0)))
        (.pair cfg (num t1))) (.bit false))
      (2 * (as.length * (150 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * ordCap +
        15 * Q.size + 2 * (w * (15 * w.size + 45)) + 300)) + 80) := by
    apply Call.body
    let ρ := TreeIO.frame requestsBody (.pair (rowSkeleton r) (.pair cfg (num t0))) .nil
    have a : Within .arg ρ (.pair (rowSkeleton r) (.pair cfg (num t0))) 2 := .arg
    have hLoop := Within.app (Within.literal.mk a.right.left)
      (a.left.right.right.right.mk a.right.right)
      (requestsLoop_within c.probes.base c.probes.wideBase w t0 Q ordCap ht as htEnd hOrd)
    exact ((hLoop.left.mk (a.right.left.mk hLoop.right)).mk Within.literal).mono (by omega)
  have hSub : (narrowSlots c.probes.base c.probes.wideBase as).length ≤ atomCap := by
    have h1 : (narrowSlots c.probes.base c.probes.wideBase as).length ≤ as.length := by
      clear hAtoms htEnd hOrd hCall
      induction as with
      | nil => simp [narrowSlots]
      | cons a rest ih =>
        by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
        · simp [narrowSlots, h]; omega
        · simp [narrowSlots, h]; omega
    exact h1.trans hAtoms
  have hReqLen : (BitTape.Lookup.requests w ((narrowSlots c.probes.base c.probes.wideBase as).zipIdx t0)).length ≤
      atomCap * (2 * w + 3) := by
    rw [BitTape.Lookup.requests_length, List.length_zipIdx]
    exact Nat.mul_le_mul_right _ hSub
  have hCfgW : width cfg ≤ 4 * c.probes.base.size + 4 * c.probes.wideBase.size + 4 * w.size + 5 := by
    have h1 := (width_num_bounds c.probes.base).2
    have h2 := (width_num_bounds c.probes.wideBase).2
    have h3 := (width_num_bounds w).2
    simp only [cfg, TreeIO.pair_width]; omega
  have hT0W : width (num t0) ≤ 4 * Q.size + 1 :=
    (width_num_bounds t0).2.trans (by have := Nat.size_le_size ht; omega)
  have hT1W : width (num t1) ≤ 4 * Q.size + 1 :=
    (width_num_bounds t1).2.trans (by
      have hSz : t1.size ≤ Q.size := Nat.size_le_size htEnd
      omega)
  refine ⟨_, hCall, ?_, ?_, ?_, ?_, ?_⟩
  · have hMul := Nat.mul_le_mul_right
      (150 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * ordCap +
        15 * Q.size + 2 * (w * (15 * w.size + 45)) + 300) hAtoms
    dsimp only [as]
    omega
  · omega
  · simp only [TreeIO.pair_width]; omega
  · simp only [TreeIO.pair_width]; dsimp only [t1, as] at hT1W; omega
  · have hWLe : 2 * w + 3 ≤ 150 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * ordCap +
        15 * Q.size + 2 * (w * (15 * w.size + 45)) + 300 := by
      have : w ≤ w * (15 * w.size + 45) := Nat.le_mul_of_pos_right w (by omega)
      omega
    exact hReqLen.trans ((Nat.mul_le_mul_left atomCap hWLe).trans (by omega))

private theorem divCost2_le (m : ℕ) : BitYArithmetic.divCost m 2 ≤ 510 * m.size := by
  unfold BitYArithmetic.divCost
  have h2 : (2 : ℕ).size = 2 := by decide
  have hmin : 159 * min m.size (2 : ℕ).size + 192 ≤ 510 := by
    have := min_le_right m.size (2 : ℕ).size; omega
  calc
    m.size * (159 * min m.size (2 : ℕ).size + 192) ≤ m.size * 510 := Nat.mul_le_mul_left m.size hmin
    _ = 510 * m.size := Nat.mul_comm _ _

private theorem fastFlagsCost_le {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (r : Ready (N := N) c field report limit)
    (ordCap mixedCostMax mixedStepsMax maxFlagLen atomExpCap : ℕ)
    (hCost : c.probes.mixed.cost ≤ mixedCostMax)
    (hOrd : ∀ a ∈ ExpandedSignedSplitCm.atomPart (result r).entries,
      a.1.ordinal.size ≤ ordCap ∧ a.2.natAbs.size ≤ atomExpCap)
    (hTr : ∀ {a rest out sp},
      MixedExpandedFlagsCm.Trace c.probes (a :: rest) out sp →
      ∀ (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsMax ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagLen)
    (hNar : ∀ {a rest out sp},
      MixedExpandedFlagsCm.Trace c.probes (a :: rest) out sp →
      ∀ (n : MixedExpandedFlagsCm.Narrow c.probes a), n.flags.length ≤ maxFlagLen) :
    fastFlagsCost r ≤
      (ExpandedSignedSplitCm.atomPart (result r).entries).length *
        (85 * (c.probes.base.size + c.probes.wideBase.size + ordCap + 1) +
          (mixedCostMax + mixedStepsMax + 525 * atomExpCap + 120) + 22 * maxFlagLen + 100) + 12 := by
  classical
  have hAux : ∀ {as : List ExpandedSignedSplitCm.SignedAtom} {es : List (SparseParityRuns.Entry Column)}
      {sp : ℕ} (tr : MixedExpandedFlagsCm.Trace c.probes as es sp),
      (∀ a ∈ as, a.1.ordinal.size ≤ ordCap ∧ a.2.natAbs.size ≤ atomExpCap) →
      (∀ {a rest out s}, MixedExpandedFlagsCm.Trace c.probes (a :: rest) out s →
        ∀ (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
          MainExpandedAtomParityCm.steps m.input ≤ mixedStepsMax ∧
          (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagLen) →
      (∀ {a rest out s}, MixedExpandedFlagsCm.Trace c.probes (a :: rest) out s →
        ∀ (n : MixedExpandedFlagsCm.Narrow c.probes a), n.flags.length ≤ maxFlagLen) →
      ∃ n, FastTrace c.probes as es n ∧
        n ≤ as.length *
          (85 * (c.probes.base.size + c.probes.wideBase.size + ordCap + 1) +
            (mixedCostMax + mixedStepsMax + 525 * atomExpCap + 120) + 22 * maxFlagLen + 100) + 12 := by
    intro as es sp tr
    induction tr with
    | done => intro _ _ _; exact ⟨12, .done, by simp⟩
    | @main a rest out sp before field m tail ih =>
      intro hO hM hN
      obtain ⟨n, ftr, hn⟩ := ih (fun x hx => hO x (List.mem_cons_of_mem _ hx)) hM hN
      obtain ⟨hSt, hFl⟩ := hM (.main before field m tail) m
      have hOA := (hO a List.mem_cons_self).1
      refine ⟨_, .main before field m ftr, ?_⟩
      simp only [MixedExpandedFlagsCm.oneFee, MixedExpandedFlagsCm.routeFee, List.length_cons,
        Nat.add_mul, one_mul]
      omega
    | @wide a rest out sp after later field m tail ih =>
      intro hO hM hN
      obtain ⟨n, ftr, hn⟩ := ih (fun x hx => hO x (List.mem_cons_of_mem _ hx)) hM hN
      obtain ⟨hSt, hFl⟩ := hM (.wide after later field m tail) m
      have hOA := (hO a List.mem_cons_self).1
      refine ⟨_, .wide after later field m ftr, ?_⟩
      simp only [MixedExpandedFlagsCm.oneFee, MixedExpandedFlagsCm.routeFee, List.length_cons,
        Nat.add_mul, one_mul]
      omega
    | @narrow a rest out sp nar tail ih =>
      intro hO hM hN
      obtain ⟨n, ftr, hn⟩ := ih (fun x hx => hO x (List.mem_cons_of_mem _ hx)) hM hN
      have hFl := hN (.narrow nar tail) nar
      obtain ⟨hOA, hEA⟩ := hO a List.mem_cons_self
      have hDiv := divCost2_le a.2.natAbs
      refine ⟨_, .narrow nar ftr, ?_⟩
      simp only [MixedExpandedFlagsCm.oneFee, MixedExpandedFlagsCm.routeFee, fastNarrowFee,
        List.length_cons, Nat.add_mul, one_mul]
      omega
  obtain ⟨n, ftr, hn⟩ := hAux r.reached hOrd hTr hNar
  exact (Nat.find_min' (fastTrace_of_trace r.reached) ftr).trans hn

private theorem fastRatAppendFee_le (es : List LiteralPublicRational.Entry) (keyCap expCap : ℕ)
    (hEs : ∀ e ∈ es, keyFee e.1 ≤ keyCap ∧ e.2.natAbs.size ≤ expCap) :
    fastRatAppendFee es ≤ es.length * (keyCap + 525 * expCap + 110) + 10 := by
  induction es with
  | nil => simp [fastRatAppendFee]
  | cons e es ih =>
    obtain ⟨hk, he⟩ := hEs e List.mem_cons_self
    have hr := ih (fun x hx => hEs x (List.mem_cons_of_mem _ hx))
    have hDiv := divCost2_le e.2.natAbs
    simp only [fastRatAppendFee, fastRatEntryFee, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem fastParity_step {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (r : Ready (N := N) c field report limit)
    (skelCap arcWCap atomCap expFrameCap smallCtxWCap rowVisitsCap : ℕ)
    (hSkel : width (rowSkeleton r) ≤ skelCap)
    (hArcW : ∀ x ∈ c.probes.archive, width (CorrectedPublicLowerDemandCm.frame x) ≤ arcWCap)
    (hAtoms : (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ atomCap)
    (hExpF : width (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) ≤ expFrameCap)
    (hSmallCtx : width (smallCtx c.probes) ≤ smallCtxWCap)
    (hVisits : fastParityRowVisits r ≤ rowVisitsCap) :
    let M := rowVisitsCap + skelCap + atomCap * (arcWCap + 2) + smallCtxWCap + expFrameCap + 10
    Walk.Step fastParityProgram M (bundledRow r) (smallCtx c.probes)
      (Packing.segment (ExpandedLedgerSurveyCm.frame (Ready.expanded r))) (smallCtx c.probes) := by
  intro M
  have hArcListW : width (listTree id (rowNarrowFrames c.probes
      (ExpandedSignedSplitCm.atomPart (result r).entries))) ≤ atomCap * (arcWCap + 2) + 1 := by
    have hAux : ∀ ls : List ExpandedSignedSplitCm.SignedAtom,
        width (listTree id (rowNarrowFrames c.probes ls)) ≤ ls.length * (arcWCap + 2) + 1 := by
      intro ls
      induction ls with
      | nil => simp [rowNarrowFrames, listTree, TreeIO.nil_width]
      | cons a rest ih =>
        by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
        · simp only [rowNarrowFrames, h, ↓reduceIte, listTree, List.foldr_cons, id_eq,
            TreeIO.pair_width, List.length_cons, Nat.add_mul, one_mul] at ih ⊢
          have hFrameW : width ((c.probes.archive[a.1.ordinal - c.probes.base]?).map
              CorrectedPublicLowerDemandCm.frame |>.getD .nil) ≤ arcWCap + 1 := by
            cases hget : c.probes.archive[a.1.ordinal - c.probes.base]? with
            | none => simp [TreeIO.nil_width]
            | some pub =>
              simp only [Option.map_some, Option.getD_some]
              have := hArcW pub (List.mem_of_getElem? hget)
              omega
          omega
        · simp only [rowNarrowFrames, h, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, Nat.add_mul, one_mul]
          omega
    exact (hAux _).trans (by have := Nat.mul_le_mul_right (arcWCap + 2) hAtoms; omega)
  have hBundW : width (bundledRow r) ≤ skelCap + atomCap * (arcWCap + 2) + 2 := by
    simp only [bundledRow, TreeIO.pair_width]; omega
  have hSegLen : (Packing.segment (ExpandedLedgerSurveyCm.frame (Ready.expanded r))).length ≤ expFrameCap + 1 := by
    simp only [Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len]; omega
  exact ⟨_, fastParity_call r, by omega, by omega, by omega, by omega, by omega⟩

/-! ### Section 5b. Post-Peel Streaming Machine (`Mount.hide`) -/

private def residentPort : Port :=
  .inr (.inl (.inr (.inl (.inl (.inr (.inr false))))))

private inductive Scratch where
  | sp (i : SplitPort)
  | rows (i : RowsPort)
  | walk (i : Walk.Port)
  | lkp (i : BitTape.Lookup.Stack)
  | bnd (i : BundlePort)
  | tmp (i : Fin 8)
  deriving DecidableEq

private instance : Fintype Scratch :=
  ⟨Finset.univ.image Scratch.sp ∪ Finset.univ.image Scratch.rows ∪
    Finset.univ.image Scratch.walk ∪ Finset.univ.image Scratch.lkp ∪
    Finset.univ.image Scratch.bnd ∪ Finset.univ.image Scratch.tmp, by
    intro x; cases x <;> simp⟩

private abbrev Full := Port ⊕ Scratch

private local instance : DecidableEq Full := Classical.decEq _

private def keepPort : Full → Bool
  | .inl _ => true
  | .inr _ => false

private abbrev pSkels : Scratch := .tmp 0
private abbrev pOrders : Scratch := .tmp 1
private abbrev pArcBatch : Scratch := .tmp 2
private abbrev pSmallCtx : Scratch := .tmp 3
private abbrev pQCount : Scratch := .tmp 4
private abbrev pWTree : Scratch := .tmp 5
private abbrev pMarks : Scratch := .tmp 6
private abbrev pWork : Scratch := .tmp 7

private theorem tmp_ne {i j : Fin 8} (h : i ≠ j) : (Sum.inr (.tmp i) : Full) ≠ .inr (.tmp j) :=
  fun e => h (by cases e; rfl)

private theorem fin8_cases {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (k : Fin 8) : P k := by
  fin_cases k <;> assumption

private def flushLink (a b : Full) (ne : a ≠ b) : Link Bool Full :=
  injection (fun i => if i then b else a) (by
    intro i j h; cases i <;> cases j <;> simp_all)

private def onceLink (a b : Full) (ne : a ≠ b) : Link Once.Port Full :=
  injection (fun | .x => a | .out => b) (by
    intro i j h; cases i <;> cases j <;> simp_all)

private def spLink : Link SplitPort Full :=
  injection (fun i => .inr (.sp i)) (by intro i j h; cases h; rfl)

private def rowsLink : Link RowsPort Full :=
  injection (fun i => .inr (.rows i)) (by intro i j h; cases h; rfl)

private def walkLink : Link Walk.Port Full :=
  injection (fun i => .inr (.walk i)) (by intro i j h; cases h; rfl)

private def lkpLink : Link BitTape.Lookup.Stack Full :=
  injection (fun i => .inr (.lkp i)) (by intro i j h; cases h; rfl)

private def bndLink : Link BundlePort Full :=
  injection (fun i => .inr (.bnd i)) (by intro i j h; cases h; rfl)

private def walkPairLink : Link Pair.Port Full :=
  injection (fun
    | .x => .inr (.walk .ctx)
    | .arg => .inr (.walk .out)
    | .first => .inr (.walk .tmp)
    | .second => .inr (.walk .flag)) (by
    intro i j h; cases i <;> cases j <;> simp_all)

private def pushCell (p : Full) (c : Cell) : Block Full :=
  Order.Control.one (fun _ i => if i = p then .push c else .stay)

private theorem pushCell_exec (p : Full) (c : Cell) (m : Store Full Cell) :
    (pushCell p c).Exec m (Function.update m p (c :: m p)) 1 := by
  apply Order.Control.exec
  intro i
  by_cases h : i = p
  · subst h; simp [Cmd.act]
  · simp [h, Cmd.act]

private theorem copy_upd (p q : Full) (ne : p ≠ q) (m : Store Full Cell) (a : List Cell)
    (hp : m p = a) (hq : m q = []) :
    (Block.copy p q ne).Exec m (Function.update m q a) (3 * a.length + 4) :=
  Block.copy_exec p q ne hp hq (Function.update_self q a m)
    (fun _ hi => (Function.update_of_ne hi a m).symm)

private theorem move_upd (p q : Full) (ne : p ≠ q) (m : Store Full Cell) (a : List Cell)
    (hp : m p = a) (hq : m q = []) :
    (Block.move p q ne).Exec m (Function.update (Function.update m p []) q a) (4 * a.length + 7) :=
  Block.move_exec p q ne hp hq
    (by rw [Function.update_of_ne ne, Function.update_self])
    (by rw [Function.update_self])
    (fun _ hi1 hi2 => by rw [Function.update_of_ne hi2, Function.update_of_ne hi1])

private theorem clear_upd (p : Full) (m : Store Full Cell) (a : List Cell) (hp : m p = a) :
    (Block.clear p).Exec m (Function.update m p []) (a.length + 2) :=
  Block.clear_exec p hp (Function.update_self p [] m)
    (fun _ hi => (Function.update_of_ne hi [] m).symm)

private theorem sp_off (m : Store Full Cell) (s : Store SplitPort Cell) (q : Full)
    (hq : ∀ i, q ≠ .inr (.sp i)) :
    ExpandedRadixRecoveryCm.overlay spLink m s q = m q :=
  ExpandedRadixRecoveryCm.overlay_off spLink m s (ExpandedRadixRecoveryCm.injection_off _ _ (fun i h => hq i h.symm))

private theorem rows_off (m : Store Full Cell) (s : Store RowsPort Cell) (q : Full)
    (hq : ∀ i, q ≠ .inr (.rows i)) :
    ExpandedRadixRecoveryCm.overlay rowsLink m s q = m q :=
  ExpandedRadixRecoveryCm.overlay_off rowsLink m s (ExpandedRadixRecoveryCm.injection_off _ _ (fun i h => hq i h.symm))

private theorem walk_off (m : Store Full Cell) (s : Store Walk.Port Cell) (q : Full)
    (hq : ∀ i, q ≠ .inr (.walk i)) :
    ExpandedRadixRecoveryCm.overlay walkLink m s q = m q :=
  ExpandedRadixRecoveryCm.overlay_off walkLink m s (ExpandedRadixRecoveryCm.injection_off _ _ (fun i h => hq i h.symm))

private theorem lkp_off (m : Store Full Cell) (s : Store BitTape.Lookup.Stack Cell) (q : Full)
    (hq : ∀ i, q ≠ .inr (.lkp i)) :
    ExpandedRadixRecoveryCm.overlay lkpLink m s q = m q :=
  ExpandedRadixRecoveryCm.overlay_off lkpLink m s (ExpandedRadixRecoveryCm.injection_off _ _ (fun i h => hq i h.symm))

private theorem bnd_off (m : Store Full Cell) (s : Store BundlePort Cell) (q : Full)
    (hq : ∀ i, q ≠ .inr (.bnd i)) :
    ExpandedRadixRecoveryCm.overlay bndLink m s q = m q :=
  ExpandedRadixRecoveryCm.overlay_off bndLink m s (ExpandedRadixRecoveryCm.injection_off _ _ (fun i h => hq i h.symm))

private theorem walkPair_off (m : Store Full Cell) (s : Store Pair.Port Cell) (q : Full)
    (hq1 : q ≠ .inr (.walk .ctx)) (hq2 : q ≠ .inr (.walk .out))
    (hq3 : q ≠ .inr (.walk .tmp)) (hq4 : q ≠ .inr (.walk .flag)) :
    ExpandedRadixRecoveryCm.overlay walkPairLink m s q = m q :=
  ExpandedRadixRecoveryCm.overlay_off walkPairLink m s (ExpandedRadixRecoveryCm.injection_off _ _ (fun i h => by
    cases i
    · exact hq1 h.symm
    · exact hq2 h.symm
    · exact hq3 h.symm
    · exact hq4 h.symm))

private theorem flushLink_exec (a b : Full) (ne : a ≠ b) (m : Store Full Cell) (xs ys : List Cell)
    (ha : m a = xs.reverse) (hb : m b = ys) :
    ((flushLink a b ne).subcall PrivateRowChronologyCm.flush).Exec m
      (Function.update (Function.update m a []) b (xs ++ ys)) (xs.length + 1) := by
  have h := ExpandedRadixRecoveryCm.sub (flushLink a b ne) (fun i => if i then b else a)
    (fun _ => rfl) (PrivateRowChronologyCm.flush_exec xs ys) (m := m) (by
      intro i; cases i
      · simpa [PrivateRowChronologyCm.bank] using ha.symm
      · simpa [PrivateRowChronologyCm.bank] using hb.symm)
  have hEq : ExpandedRadixRecoveryCm.overlay (flushLink a b ne) m (PrivateRowChronologyCm.bank [] (xs ++ ys)) =
      Function.update (Function.update m a []) b (xs ++ ys) := by
    funext q
    by_cases hqb : q = b
    · rw [hqb]
      simpa [PrivateRowChronologyCm.bank] using
        ExpandedRadixRecoveryCm.overlay_at (flushLink a b ne) m (PrivateRowChronologyCm.bank [] (xs ++ ys))
          (i := true) (j := b) rfl
    · by_cases hqa : q = a
      · rw [hqa]
        simpa [PrivateRowChronologyCm.bank, ne] using
          ExpandedRadixRecoveryCm.overlay_at (flushLink a b ne) m (PrivateRowChronologyCm.bank [] (xs ++ ys))
            (i := false) (j := a) rfl
      · have hOff : (flushLink a b ne).fromSlot q = none :=
          ExpandedRadixRecoveryCm.injection_off _ _ (by
            intro i; cases i
            · exact Ne.symm hqa
            · exact Ne.symm hqb)
        simpa [hqa, hqb] using
          ExpandedRadixRecoveryCm.overlay_off (flushLink a b ne) m (PrivateRowChronologyCm.bank [] (xs ++ ys)) hOff
  rwa [hEq] at h

private theorem pairLink_exec (a b : Full) (ne : a ≠ b) (m : Store Full Cell) (x y : T)
    (ha : m a = tape x) (hb : m b = tape y) :
    ((onceLink a b ne).subcall TreeTapePairCm.block).Exec m
      (Function.update (Function.update m a []) b (tape (.pair x y))) (TreeTapePairCm.fee x) := by
  have h := ExpandedRadixRecoveryCm.sub (onceLink a b ne) (fun | .x => a | .out => b)
    (fun i => by cases i <;> rfl) (TreeTapePairCm.exec x y) (m := m) (by
      intro i; cases i
      · simpa [Once.bank] using ha.symm
      · simpa [Once.bank] using hb.symm)
  have hEq : ExpandedRadixRecoveryCm.overlay (onceLink a b ne) m (Once.bank [] (tape (.pair x y))) =
      Function.update (Function.update m a []) b (tape (.pair x y)) := by
    funext q
    by_cases hqb : q = b
    · rw [hqb]
      simpa [Once.bank] using
        ExpandedRadixRecoveryCm.overlay_at (onceLink a b ne) m (Once.bank [] (tape (.pair x y)))
          (i := .out) (j := b) rfl
    · by_cases hqa : q = a
      · rw [hqa]
        simpa [Once.bank, ne] using
          ExpandedRadixRecoveryCm.overlay_at (onceLink a b ne) m (Once.bank [] (tape (.pair x y)))
            (i := .x) (j := a) rfl
      · have hOff : (onceLink a b ne).fromSlot q = none :=
          ExpandedRadixRecoveryCm.injection_off _ _ (by
            intro i; cases i
            · exact Ne.symm hqa
            · exact Ne.symm hqb)
        simpa [hqa, hqb] using
          ExpandedRadixRecoveryCm.overlay_off (onceLink a b ne) m (Once.bank [] (tape (.pair x y))) hOff
  rwa [hEq] at h

private def lookupBlock : Block BitTape.Lookup.Stack :=
  (Sweep.identity BitTape.Lookup.Stack).call BitTape.Lookup.rule BitTape.Lookup.start
    BitTape.Lookup.done BitTape.Lookup.stopped

private def step1Skel : Block Full :=
  (flushLink (.inl expandedPort) (.inr pSkels) (by nofun)).subcall PrivateRowChronologyCm.flush

private def step2Unpack : Block Full :=
  (((((((((Block.copy (.inl residentPort) (.inr (.sp .src)) (by nofun)).seq
    (spLink.subcall splitPairBlock)).seq
    (Block.move (.inr (.sp .out)) (.inr pOrders) (by nofun))).seq
    (spLink.subcall splitPairBlock)).seq
    (Block.move (.inr (.sp .out)) (.inr (.rows .src)) (by nofun))).seq
    (rowsLink.subcall rowsToBatchBlock)).seq
    (Block.move (.inr (.rows .out)) (.inr pArcBatch) (by nofun))).seq
    (Block.copy (.inr pOrders) (.inr pWork) (by nofun))).seq
    (Block.move (.inr (.sp .src)) (.inr pSmallCtx) (by nofun))).seq
    ((onceLink (.inr pWork) (.inr pSmallCtx) (by nofun)).subcall TreeTapePairCm.block)

private def step3Pass1 : Block Full :=
  ((((((Block.copy (.inr pSkels) (.inr (.walk .src)) (by nofun)).seq
    (Block.copy (.inr pOrders) (.inr pWork) (by nofun))).seq
    (pushCell (.inr (.walk .ctx)) (.bit true))).seq
    ((onceLink (.inr pWork) (.inr (.walk .ctx)) (by nofun)).subcall TreeTapePairCm.block)).seq
    (walkLink.subcall (Walk.block marksAndCountProgram))).seq
    (Block.move (.inr (.walk .ctx)) (.inr pQCount) (by nofun))).seq
    (Block.move (.inr (.walk .src)) (.inr pMarks) (by nofun))

private def step4Pass2AndW : Block Full :=
  ((((((Block.copy (.inr pArcBatch) (.inr (.walk .src)) (by nofun)).seq
    (pushCell (.inr (.walk .ctx)) (.bit true))).seq
    (walkLink.subcall (Walk.block countArchiveProgram))).seq
    ((onceLink (.inr pQCount) (.inr (.walk .ctx)) (by nofun)).subcall TreeTapePairCm.block)).seq
    (pushCell (.inr (.walk .flag)) (.bit true))).seq
    (walkPairLink.subcall (TreeIO.body computeWProgram))).seq
    (Block.move (.inr (.walk .ctx)) (.inr pWTree) (by nofun))

private def step5Pass3 : Block Full :=
  ((((((Block.move (.inr pArcBatch) (.inr (.walk .src)) (by nofun)).seq
    (Block.copy (.inr pWTree) (.inr pWork) (by nofun))).seq
    (pushCell (.inr (.walk .ctx)) (.bit true))).seq
    ((onceLink (.inr pWork) (.inr (.walk .ctx)) (by nofun)).subcall TreeTapePairCm.block)).seq
    (walkLink.subcall (Walk.block formatTableProgram))).seq
    (Block.clear (.inr (.walk .ctx)))).seq
    (Block.move (.inr (.walk .src)) (.inr (.lkp .values)) (by nofun))

private def step6Pass4 : Block Full :=
  ((((((Block.copy (.inr pSkels) (.inr (.walk .src)) (by nofun)).seq
    ((onceLink (.inr pOrders) (.inr pWTree) (by nofun)).subcall TreeTapePairCm.block)).seq
    (pushCell (.inr (.walk .ctx)) (.bit true))).seq
    ((onceLink (.inr pWTree) (.inr (.walk .ctx)) (by nofun)).subcall TreeTapePairCm.block)).seq
    (walkLink.subcall (Walk.block requestsProgram))).seq
    (Block.clear (.inr (.walk .ctx)))).seq
    (Block.move (.inr (.walk .src)) (.inr (.lkp .edges)) (by nofun))

private def step7LookupAndBundle : Block Full :=
  (((((lkpLink.subcall lookupBlock).seq
    (Block.move (.inr pSkels) (.inr (.bnd .skelSrc)) (by nofun))).seq
    (Block.move (.inr pMarks) (.inr (.bnd .cntSrc)) (by nofun))).seq
    (Block.move (.inr (.lkp .result)) (.inr (.bnd .replySrc)) (by nofun))).seq
    (bndLink.subcall bundleBlock)).seq
    (Block.move (.inr (.bnd .out)) (.inr (.walk .src)) (by nofun))

private def step8Pass5AndWrite : Block Full :=
  ((Block.move (.inr pSmallCtx) (.inr (.walk .ctx)) (by nofun)).seq
    (walkLink.subcall (Walk.block fastParityProgram))).seq
    ((flushLink (.inr (.walk .src)) (.inl expandedPort) (by nofun)).subcall PrivateRowChronologyCm.flush)

private def postPeelWork : Block Full :=
  (((((((step1Skel.seq step2Unpack).seq step3Pass1).seq step4Pass2AndW).seq
    step5Pass3).seq step6Pass4).seq step7LookupAndBundle).seq step8Pass5AndWrite)

private def postPeelBlock : Block Port :=
  BitTape.Mod.Mount.hide (postPeelWork.seq (Sweep.program keepPort))

private def selectLink : Link QualifiedRetainedMainCm.Port Port where
  toSlot p := some (.inl (.inl p))
  fromSlot | .inl (.inl p) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro ((_|_)|_) i h <;> cases h; rfl

def block : Draw.Block Port :=
  (selectLink.drawSub QualifiedRetainedMainCm.block).seq
    ((((mount (Work := Work) retainedSource (by nofun)).seq
      (privateWalk peelSkelCallback)).seq postPeelBlock).draw)

/-! ### Section 5c. Explicit `LedgersBounds`, `ledgersWorkCap`, `produced_with_origin_fast`, & `Rate` -/

structure LedgersBounds where
  origCount : ℕ
  retCount : ℕ
  rawW : ℕ
  ctxW : ℕ
  jobW : ℕ
  outW : ℕ
  oidW : ℕ
  skelW : ℕ
  wideLen : ℕ
  narrowLen : ℕ
  wideCells : ℕ
  narrowCells : ℕ
  peelLimit : ℕ
  reportLen : ℕ
  outEntries : ℕ
  atomCap : ℕ
  ratEntries : ℕ
  ordCap : ℕ
  atomExpCap : ℕ
  ratKeyCap : ℕ
  ratExpCap : ℕ
  baseSz : ℕ
  wideBaseSz : ℕ
  wideBase : ℕ
  arcLen : ℕ
  arcW : ℕ
  mixedTreeW : ℕ
  mixedCostMax : ℕ
  mixedStepsMax : ℕ
  maxFlagLen : ℕ
  expFrameW : ℕ

structure LedgersFit {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (original : List (ReachedRow N))
    (rows : List (Ready (N := N) c field report limit)) (B : LedgersBounds) : Prop where
  origCount : original.length ≤ B.origCount
  retCount : rows.length ≤ B.retCount
  origRawW : ∀ r ∈ original, width (r.output field lo hi) ≤ B.rawW
  ctxW : width ctx ≤ B.ctxW
  wideLen : c.wide.length ≤ B.wideLen
  narrowLen : c.narrow.length ≤ B.narrowLen
  wideCells : (frames atomTree c.wide).length ≤ B.wideCells
  narrowCells : (frames atomTree c.narrow).length ≤ B.narrowCells
  peelLimit : limit ≤ B.peelLimit
  reportLen : (latch (missed report)).length ≤ B.reportLen
  baseSz : c.probes.base.size ≤ B.baseSz
  wideBaseSz : c.probes.wideBase.size ≤ B.wideBaseSz
  wideBase : c.probes.wideBase ≤ B.wideBase
  arcLen : c.probes.archive.length ≤ B.arcLen
  arcW : ∀ x ∈ c.probes.archive, width (CorrectedPublicLowerDemandCm.frame x) ≤ B.arcW
  mixedTreeW : width c.probes.mixed.tree ≤ B.mixedTreeW
  mixedCost : c.probes.mixed.cost ≤ B.mixedCostMax
  rowRawW : ∀ r ∈ rows, width (Ready.raw lo hi r) ≤ B.rawW
  rowJobW : ∀ r ∈ rows, width (RetainedMainSignedJobCm.job r.source r.signed) ≤ B.jobW
  rowOutW : ∀ r ∈ rows, width ((result r).tree atomTree) ≤ B.outW
  rowOidW : ∀ r ∈ rows, width (RetainedMainSignedJobCm.identity r.source) ≤ B.oidW
  rowSkelW : ∀ r ∈ rows, width (rowSkeleton r) ≤ B.skelW
  rowOutEntries : ∀ r ∈ rows, (result r).entries.length ≤ B.outEntries
  rowAtoms : ∀ r ∈ rows, (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ B.atomCap
  rowRats : ∀ r ∈ rows, (ExpandedSignedSplitCm.rationalPart (result r).entries).length ≤ B.ratEntries
  rowAtomMeta : ∀ r ∈ rows, ∀ a ∈ ExpandedSignedSplitCm.atomPart (result r).entries,
    a.1.ordinal.size ≤ B.ordCap ∧ a.2.natAbs.size ≤ B.atomExpCap
  rowRatMeta : ∀ r ∈ rows, ∀ e ∈ ExpandedSignedSplitCm.rationalPart (result r).entries,
    keyFee e.1 ≤ B.ratKeyCap ∧ e.2.natAbs.size ≤ B.ratExpCap
  rowMounted : ∀ r ∈ rows, ∀ {a rest out sp},
    MixedExpandedFlagsCm.Trace c.probes (a :: rest) out sp →
    ∀ (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
      MainExpandedAtomParityCm.steps m.input ≤ B.mixedStepsMax ∧
      (MainExpandedAtomParityCm.flags m.input).length ≤ B.maxFlagLen
  rowNarrow : ∀ r ∈ rows, ∀ {a rest out sp},
    MixedExpandedFlagsCm.Trace c.probes (a :: rest) out sp →
    ∀ (n : MixedExpandedFlagsCm.Narrow c.probes a), n.flags.length ≤ B.maxFlagLen
  rowExpFrameW : ∀ r ∈ rows, width (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) ≤ B.expFrameW

@[expose] def capQ (B : LedgersBounds) : ℕ := B.retCount * B.atomCap
@[expose] def capW (B : LedgersBounds) : ℕ := (B.arcLen + capQ B + B.wideBase + 1).size
@[expose] def capOrdersW (B : LedgersBounds) : ℕ := 4 * B.baseSz + 4 * B.wideBaseSz + 3
@[expose] def capSmallCtxW (B : LedgersBounds) : ℕ := capOrdersW B + B.mixedTreeW + 1
@[expose] def capM1 (B : LedgersBounds) : ℕ :=
  2 * (B.atomCap * (40 * B.baseSz + 40 * B.wideBaseSz + 15 * (capQ B).size + 180)) +
    B.skelW + 4 * B.baseSz + 4 * B.wideBaseSz + 4 * (capQ B).size + 90
@[expose] def capM2 (B : LedgersBounds) : ℕ := B.arcW + 15 * B.arcLen.size + 25
@[expose] def capM3 (B : LedgersBounds) : ℕ :=
  40 * B.arcW + capW B * (15 * (capW B).size + 45) + 15 * B.arcLen.size + 4 * (capW B).size + 90
@[expose] def capM4 (B : LedgersBounds) : ℕ :=
  2 * (B.atomCap * (150 * B.baseSz + 40 * B.wideBaseSz + 15 * B.ordCap +
    15 * (capQ B).size + 2 * (capW B * (15 * (capW B).size + 45)) + 300)) +
    B.skelW + 4 * B.baseSz + 4 * B.wideBaseSz + 4 * (capW B).size + 4 * (capQ B).size + 90
@[expose] def capRowVisits (B : LedgersBounds) : ℕ :=
  (B.atomCap * (85 * (B.baseSz + B.wideBaseSz + B.ordCap + 1) +
      (B.mixedCostMax + B.mixedStepsMax + 525 * B.atomExpCap + 120) + 22 * B.maxFlagLen + 100) + 12) +
    (B.ratEntries * (B.ratKeyCap + 525 * B.ratExpCap + 110) + 10) +
    (40 * B.expFrameW + 80)
@[expose] def capM5 (B : LedgersBounds) : ℕ :=
  capRowVisits B + B.skelW + B.atomCap * (B.arcW + 2) + capSmallCtxW B + B.expFrameW + 10

@[expose] def capSelectFee (B : LedgersBounds) : ℕ :=
  B.origCount * (5 * B.rawW + 2 * (B.origCount + 1).size + 25) + 25

@[expose] def capMountFee (B : LedgersBounds) : ℕ :=
  4 * (B.retCount * (B.rawW + 1)) + 10

def capPeelRowFee (B : LedgersBounds) : ℕ :=
  let unwrapB := TreeIO.cubic unwrap (40 * (B.ctxW + B.rawW + 1) + 40 * B.rawW + 45)
  let jobB := TreeIO.cubic RetainedMainSignedJobCm.program (40 * B.rawW + 40 * B.jobW + 60)
  let projB := TreeIO.cubic (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil) (40 * B.jobW + 40 * B.jobW + 45)
  let fstB := TreeIO.cubic fstOnly (40 * B.jobW + 40 * B.oidW + 45)
  let splitB := TreeIO.cubic ExpandedSignedSplitCm.program (40 * B.outW + 40 * B.skelW + 70 * B.outEntries + 60)
  let peelGateB := 5 * B.wideCells + Walk.price OrderedPhysicalPeelCm.program B.peelLimit (B.wideLen + B.narrowLen) + 15
  2 * B.rawW + 2 * B.ctxW + unwrapB + 4 * B.rawW + 3 * B.narrowCells +
    jobB + 12 * B.jobW + projB + 12 * B.outW + 5 * B.reportLen + peelGateB +
    fstB + 6 * B.oidW + splitB + 5 * B.skelW + 150

def capPeelAllFee (B : LedgersBounds) : ℕ :=
  B.retCount * capPeelRowFee B + 1

def capPostPeelWork (B : LedgersBounds) : ℕ :=
  let skelTapeL := B.retCount * (B.skelW + 1)
  let arcTapeL := B.arcLen * (B.arcW + 1)
  let arcTreeW := B.arcLen * (B.arcW + 1) + 1
  let probeTreeW := capOrdersW B + arcTreeW + B.mixedTreeW + 2
  let marksL := B.retCount * (B.atomCap + 1)
  let qCountW := capOrdersW B + 4 * (capQ B).size + 2
  let wTreeW := 4 * (capW B).size + 1
  let computeWB := TreeIO.cubic computeWProgram
    (40 * (qCountW + 4 * B.arcLen.size + 2) + 40 * wTreeW + 200 * (capW B + 1) ^ 2 + 40)
  let tableL := B.arcLen * (capW B + B.arcW + 3)
  let reqsL := capQ B * (2 * capW B + 3)
  let repL := capQ B * (capW B + B.arcW + 3)
  let bundL := B.retCount * (B.skelW + B.atomCap * (B.arcW + 2) + 3)
  let bundCost := B.retCount * (B.skelW + 4 + B.atomCap * (capW B + B.arcW + 5)) + bundL + 2
  let expStreamL := B.retCount * (B.expFrameW + 1)
  -- Step 1
  (skelTapeL + 1) + 1 +
  -- Step 2
  (3 * probeTreeW + 4 + (2 * capOrdersW B + 3) + (4 * capOrdersW B + 7) +
    (2 * arcTreeW + 3) + (4 * arcTreeW + 7) + (2 * arcTapeL + B.arcLen + 2) +
    (4 * arcTapeL + 7) + (3 * capOrdersW B + 4) + (4 * B.mixedTreeW + 7) +
    (2 * capOrdersW B + 4) + 10) + 1 +
  -- Step 3
  (3 * skelTapeL + 4 + 3 * capOrdersW B + 4 + 1 + (2 * capOrdersW B + 4) +
    Walk.price marksAndCountProgram (capM1 B) B.retCount +
    (4 * qCountW + 7) + (4 * marksL + 7) + 10) + 1 +
  -- Step 4
  (3 * arcTapeL + 4 + 1 + Walk.price countArchiveProgram (capM2 B) B.arcLen +
    (2 * qCountW + 4) + 1 + computeWB + (4 * wTreeW + 7) + 10) + 1 +
  -- Step 5
  (4 * arcTapeL + 7 + 3 * wTreeW + 4 + 1 + (2 * wTreeW + 4) +
    Walk.price formatTableProgram (capM3 B) B.arcLen +
    (2 * (wTreeW + 4 * B.arcLen.size + 2) + 1) + (4 * tableL + 7) + 10) + 1 +
  -- Step 6
  (3 * skelTapeL + 4 + (2 * capOrdersW B + 4) + 1 + (2 * (capOrdersW B + wTreeW + 1) + 4) +
    Walk.price requestsProgram (capM4 B) B.retCount +
    (2 * (capOrdersW B + wTreeW + 4 * (capQ B).size + 3) + 1) + (4 * reqsL + 7) + 10) + 1 +
  -- Step 7
  (BitTape.Lookup.price (capW B) B.arcW (capQ B) B.arcLen +
    (4 * skelTapeL + 7) + (4 * marksL + 7) + (4 * repL + 7) + bundCost + (4 * bundL + 7) + 10) + 1 +
  -- Step 8
  (4 * capSmallCtxW B + 7 + Walk.price fastParityProgram (capM5 B) B.retCount +
    (expStreamL + 1) + 10)

def ledgersWorkCap (B : LedgersBounds) : ℕ :=
  capSelectFee B + 1 + (capMountFee B + 1 + capPeelAllFee B + 1 + (2 * capPostPeelWork B + 2))

private theorem borrow_le_length : ∀ w : List Bool, BitTape.Countdown.borrow w ≤ w.length
  | [] => by simp [BitTape.Countdown.borrow]
  | false :: ws => by
    have := borrow_le_length ws
    simp only [BitTape.Countdown.borrow, List.length_cons]
    omega
  | true :: ws => by simp [BitTape.Countdown.borrow]

private theorem qualified_fee_le {N : ℕ} (original : List (ReachedRow N)) (clean : List Bool)
    (field lo hi origCap rawW : ℕ)
    (hLen : original.length = clean.length)
    (hOrig : original.length ≤ origCap)
    (hRaw : ∀ r ∈ original, width (r.output field lo hi) ≤ rawW) :
    let entries := (original.map (ReachedRow.output field lo hi)).zip clean
    QualifiedRetainedMainCm.fee entries ≤
      origCap * (5 * rawW + 2 * (origCap + 1).size + 25) + 25 := by
  intro entries
  have hAligned := QualifiedRetainedMainCm.aligned
    (original.map (ReachedRow.output field lo hi)) clean (by simpa using hLen)
  have hFramedLen : (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.inputRows entries)).length ≤
      original.length * (rawW + 1) := by
    rw [hAligned.1]
    have hAux : ∀ rs : List (ReachedRow N), (∀ r ∈ rs, width (r.output field lo hi) ≤ rawW) →
        (RetainedSignedMainFramesCm.framed (rs.map (ReachedRow.output field lo hi))).length ≤ rs.length * (rawW + 1) := by
      intro rs hrs
      induction rs with
      | nil => simp [RetainedSignedMainFramesCm.framed, batch]
      | cons r rs ih =>
        have h1 := hrs r List.mem_cons_self
        have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
        simp only [RetainedSignedMainFramesCm.framed, batch, id_eq, List.map_cons, List.flatMap_cons,
          List.length_append, Packing.segment, TreeIO.tape_len, List.length_cons, List.length_nil,
          Nat.add_mul, one_mul] at h2 ⊢
        omega
    exact hAux original hRaw
  have hDecLen : (RetainedSignedMainFramesCm.decisions entries).length = clean.length := by
    rw [hAligned.2.1]; simp [bits]
  have hScanAux : ∀ (es : List RetainedSignedMainFramesCm.Entry) (n : ℕ),
      (∀ e ∈ es, width e.1 ≤ rawW) → n + es.length ≤ origCap →
      RetainedSignedMainFramesCm.scanFee es n ≤
        es.length * (rawW + 2 * (origCap + 1).size + 15) := by
    intro es
    induction es with
    | nil => intro n _ _; simp [RetainedSignedMainFramesCm.scanFee]
    | cons e es ih =>
      intro n hW hN
      have heW := hW e List.mem_cons_self
      have hRest := ih (n + e.2.toNat) (fun x hx => hW x (List.mem_cons_of_mem _ hx)) (by
        cases e.2 <;> simp at hN ⊢ <;> omega)
      have hBor : BitTape.Countdown.borrow (BitTape.Countdown.code (n + 1)) ≤ (origCap + 1).size := by
        have h1 := borrow_le_length (BitTape.Countdown.code (n + 1))
        rw [BitTape.Countdown.code_length] at h1
        have h2 : (n + 1).size ≤ (origCap + 1).size := Nat.size_le_size (by simp at hN; omega)
        omega
      have hSeg : (Packing.segment e.1).length = width e.1 + 1 := by
        simp [Packing.segment, TreeIO.tape_len]
      simp only [RetainedSignedMainFramesCm.scanFee, List.length_cons, Nat.add_mul, one_mul]
      change (Packing.segment e.1).length +
          (if e.2 then 1 + (2 * BitTape.Countdown.borrow (BitTape.Countdown.code (n + 1)) + 3) else 0) + 4 + 2 +
          RetainedSignedMainFramesCm.scanFee es (n + e.2.toNat) ≤ _
      cases hb : e.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false] at hRest ⊢; omega
      · simp only [hb, ↓reduceIte, Bool.toNat_true] at hRest ⊢; omega
  have hEntLen : entries.length = original.length := by simp [entries, hLen]
  have hEntW : ∀ e ∈ entries, width e.1 ≤ rawW := by
    intro e he
    have h1 : e.1 ∈ original.map (ReachedRow.output field lo hi) := (List.of_mem_zip he).1
    obtain ⟨r, hr, hEq⟩ := List.mem_map.mp h1
    rw [← hEq]
    exact hRaw r hr
  have hScan := hScanAux entries 0 hEntW (by omega)
  rw [hEntLen] at hScan
  have hMul1 : original.length * (rawW + 1) ≤ origCap * (rawW + 1) := Nat.mul_le_mul_right _ hOrig
  have hMul2 : original.length * (rawW + 2 * (origCap + 1).size + 15) ≤
      origCap * (rawW + 2 * (origCap + 1).size + 15) := Nat.mul_le_mul_right _ hOrig
  simp only [QualifiedRetainedMainCm.fee, RetainedSignedMainFramesCm.fee, hDecLen]
  have hDist : origCap * (5 * rawW + 2 * (origCap + 1).size + 25) =
      4 * (origCap * (rawW + 1)) + origCap * (rawW + 2 * (origCap + 1).size + 15) + 6 * origCap := by
    ring
  omega

private theorem walk_price_mono (p : T) {M1 M2 n1 n2 : ℕ} (hM : M1 ≤ M2) (hn : n1 ≤ n2) :
    Walk.price p M1 n1 ≤ Walk.price p M2 n2 := by
  unfold Walk.price Walk.unit TreeIO.cubic TreeIO.gas Arena.segmentCost Boot.price Arena.work Arena.tick
    Extract.price Arena.price
  dsimp only
  gcongr

private theorem peelAllRowsFee_le {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {ctx : T} {lo hi : ℕ} {report : List Bool} {original : List (ReachedRow N)}
    {rows : List (Ready (N := N) c field report limit)} {B : LedgersBounds}
    (hFit : LedgersFit c ctx lo hi report original rows B) :
    peelAllRowsFee lo hi ctx rows + 1 ≤ capPeelAllFee B := by
  have hRow : ∀ r ∈ rows,
      ((2 * width (Ready.raw lo hi r) + 2 * width ctx + 4) + 1 + peelSkelRowFee lo hi ctx r + 1 +
        (width (rowSkeleton r) + 1)) + 2 ≤ capPeelRowFee B := by
    intro r hr
    have hRawW := hFit.rowRawW r hr
    have hRawW' : width (r.source.output field lo hi) ≤ B.rawW := hRawW
    have hCtxW := hFit.ctxW
    have hJobW := hFit.rowJobW r hr
    have hSignedW : width (r.signed.tree atomTree) ≤ B.jobW := by
      have h := hJobW
      simp only [RetainedMainSignedJobCm.job, TreeIO.pair_width] at h
      omega
    have hOutW := hFit.rowOutW r hr
    have hOidW := hFit.rowOidW r hr
    have hSkelW := hFit.rowSkelW r hr
    have hEntL := hFit.rowOutEntries r hr
    have hUnwrap : TreeIO.bill unwrap (.pair ctx (Ready.raw lo hi r)) (Ready.raw lo hi r) true 5 ≤
        TreeIO.cubic unwrap (40 * (B.ctxW + B.rawW + 1) + 40 * B.rawW + 45) := by
      apply TreeIO.cubic_bound
      unfold TreeIO.visits
      simp only [TreeIO.pair_width]; omega
    have hJobBill : TreeIO.bill RetainedMainSignedJobCm.program
        (r.source.output field lo hi) (RetainedMainSignedJobCm.job r.source r.signed) true 20 ≤
        TreeIO.cubic RetainedMainSignedJobCm.program (40 * B.rawW + 40 * B.jobW + 60) := by
      apply TreeIO.cubic_bound
      unfold TreeIO.visits; omega
    have hProjBill : TreeIO.bill (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil)
        (RetainedMainSignedJobCm.job r.source r.signed) (r.signed.tree atomTree) false 5 ≤
        TreeIO.cubic (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil) (40 * B.jobW + 40 * B.jobW + 45) := by
      apply TreeIO.cubic_bound
      unfold TreeIO.visits; omega
    have hFstBill : TreeIO.bill fstOnly
        (RetainedMainSignedJobCm.job r.source r.signed) (RetainedMainSignedJobCm.identity r.source) false 5 ≤
        TreeIO.cubic fstOnly (40 * B.jobW + 40 * B.oidW + 45) := by
      apply TreeIO.cubic_bound
      unfold TreeIO.visits; omega
    have hSplitPrice : ExpandedSignedSplitCm.price (result r) ≤
        TreeIO.cubic ExpandedSignedSplitCm.program (40 * B.outW + 40 * B.skelW + 70 * B.outEntries + 60) := by
      have hOutSkel : width (ExpandedSignedSplitCm.output (result r)) ≤ B.skelW := by
        have := hSkelW
        simp only [rowSkeleton, TreeIO.pair_width] at this
        omega
      have hFeeLe : ExpandedSignedSplitCm.fee (result r).entries + 12 ≤ 70 * B.outEntries + 20 := by
        have hAux : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
            ExpandedSignedSplitCm.fee es ≤ 70 * es.length + 8 := by
          intro es
          induction es with
          | nil => simp [ExpandedSignedSplitCm.fee]
          | cons e es ih =>
            cases e; simp only [ExpandedSignedSplitCm.fee, List.length_cons]; omega
        have := hAux (result r).entries
        omega
      apply TreeIO.cubic_bound
      unfold TreeIO.visits; omega
    have hPeelGate : WideNarrowPeelGateCm.fee c.wide c.narrow report limit ≤
        5 * B.wideCells + Walk.price OrderedPhysicalPeelCm.program B.peelLimit (B.wideLen + B.narrowLen) + 15 := by
      have hEligCells : (frames atomTree (eligible report c.wide)).length ≤ B.wideCells := by
        unfold eligible
        split_ifs
        · simp [frames, batch]
        · exact hFit.wideCells
      have hEligLen : ((eligible report c.wide) ++ c.narrow).length ≤ B.wideLen + B.narrowLen := by
        unfold eligible
        split_ifs
        · simp; have := hFit.narrowLen; omega
        · simp; have := hFit.wideLen; have := hFit.narrowLen; omega
      have hWalk : Walk.price OrderedPhysicalPeelCm.program limit ((eligible report c.wide) ++ c.narrow).length ≤
          Walk.price OrderedPhysicalPeelCm.program B.peelLimit (B.wideLen + B.narrowLen) :=
        walk_price_mono OrderedPhysicalPeelCm.program hFit.peelLimit hEligLen
      simp only [WideNarrowPeelGateCm.fee]
      have hWideCells := hFit.wideCells
      split_ifs <;> omega
    have hNarCells := hFit.narrowCells
    have hRepLen := hFit.reportLen
    have hArchW : width (PostPeelSignedArchiveCm.frame (result r)) = width ((result r).tree atomTree) := rfl
    have hProjBill' : TreeIO.bill projection
        (RetainedMainSignedJobCm.job r.source r.signed) (r.signed.tree atomTree) false 5 ≤
        TreeIO.cubic (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil) (40 * B.jobW + 40 * B.jobW + 45) :=
      hProjBill
    simp only [peelSkelRowFee, capPeelRowFee, RetainedMainPeelCm.fee, TreeTapePairCm.fee, hArchW]
    omega
  have hSum : ∀ rs : List (Ready (N := N) c field report limit),
      (∀ r ∈ rs, ((2 * width (Ready.raw lo hi r) + 2 * width ctx + 4) + 1 +
        peelSkelRowFee lo hi ctx r + 1 + (width (rowSkeleton r) + 1)) + 2 ≤ capPeelRowFee B) →
      peelAllRowsFee lo hi ctx rs ≤ rs.length * capPeelRowFee B := by
    intro rs hrs
    induction rs with
    | nil => simp [peelAllRowsFee]
    | cons r rs ih =>
      have h1 := hrs r List.mem_cons_self
      have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
      simp only [peelAllRowsFee, List.length_cons, Nat.add_mul, one_mul]
      omega
  have h1 := hSum rows hRow
  have h2 := Nat.mul_le_mul_right (capPeelRowFee B) hFit.retCount
  simp only [capPeelAllFee]
  omega

private theorem batch_width_le {α : Type} (f : α → T) (xs : List α) (wCap : ℕ)
    (hw : ∀ x ∈ xs, width (f x) ≤ wCap) :
    (batch f xs).length ≤ xs.length * (wCap + 1) := by
  induction xs with
  | nil => simp [batch]
  | cons x xs ih =>
    have h1 := hw x List.mem_cons_self
    have h2 := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    simp only [batch, List.flatMap_cons, List.length_append, Packing.segment,
      TreeIO.tape_len, List.length_cons, List.length_nil, Nat.add_mul, one_mul] at h2 ⊢
    omega

private theorem rowsTree_width_le (rs : List CorrectedPrivateSurveyCm.Public) (arcW : ℕ)
    (hw : ∀ x ∈ rs, width (CorrectedPublicLowerDemandCm.frame x) ≤ arcW) :
    width (ReversePublicFrontierTreeCm.rows rs) ≤ rs.length * (arcW + 1) + 1 := by
  induction rs with
  | nil => simp [ReversePublicFrontierTreeCm.rows, TreeIO.nil_width]
  | cons x rs ih =>
    have h1 := hw x List.mem_cons_self
    have h2 := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    simp only [ReversePublicFrontierTreeCm.rows, List.foldr_cons, TreeIO.pair_width,
      List.length_cons, Nat.add_mul, one_mul] at h2 ⊢
    omega

private theorem walk_marksAndCount_rounds {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (rows : List (Ready (N := N) c field report limit))
    (q0 Q skelCap atomCap : ℕ)
    (hqEnd : q0 + (rows.flatMap fun r => narrowSlots c.probes.base c.probes.wideBase
      (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ Q)
    (hSkel : ∀ r ∈ rows, width (rowSkeleton r) ≤ skelCap)
    (hAtoms : ∀ r ∈ rows, (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ atomCap) :
    let orders := T.pair (num c.probes.base) (num c.probes.wideBase)
    let M := 2 * (atomCap * (40 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * Q.size + 180)) +
      skelCap + 4 * c.probes.base.size + 4 * c.probes.wideBase.size + 4 * Q.size + 90
    Walk.Rounds marksAndCountProgram M (batch rowSkeleton rows) (.pair orders (num q0))
      (rows.flatMap fun r => rowNarrowMarks c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries))
      (.pair orders (num (q0 + (rows.flatMap fun r => narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length))) rows.length := by
  induction rows generalizing q0 with
  | nil =>
    simpa only [batch, List.flatMap_nil, List.length_nil, Nat.add_zero] using
      Walk.Rounds.stop _
  | cons r rs ih =>
    have hq0 : q0 ≤ Q := by simp at hqEnd; omega
    have hq1 : q0 + (narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ Q := by
      simp at hqEnd; omega
    have hStep := marksAndCount_step r q0 Q skelCap atomCap hq0 hq1
      (hSkel r List.mem_cons_self) (hAtoms r List.mem_cons_self)
    have hRest := ih (q0 + (narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length)
      (by simp only [List.flatMap_cons, List.length_append] at hqEnd; omega)
      (fun x hx => hSkel x (List.mem_cons_of_mem _ hx))
      (fun x hx => hAtoms x (List.mem_cons_of_mem _ hx))
    simpa only [batch, List.flatMap_cons, List.length_cons, List.length_append,
      Nat.add_assoc] using Walk.Rounds.step hStep hRest

private theorem walk_countArchive_rounds (xs : List T) (i0 arcCap arcWCap : ℕ)
    (hiEnd : i0 + xs.length ≤ arcCap) (hW : ∀ x ∈ xs, width x ≤ arcWCap) :
    let M := arcWCap + 15 * arcCap.size + 25
    Walk.Rounds countArchiveProgram M (batch id xs) (num i0) [] (num (i0 + xs.length)) xs.length := by
  induction xs generalizing i0 with
  | nil => simpa [batch] using Walk.Rounds.stop _
  | cons x xs ih =>
    have hStep := countArchive_step x i0 arcCap arcWCap (by simp at hiEnd; omega) (hW x List.mem_cons_self)
    have hRest := ih (i0 + 1) (by simp at hiEnd; omega) (fun y hy => hW y (List.mem_cons_of_mem _ hy))
    simpa only [batch, id_eq, List.flatMap_cons, List.nil_append, List.length_cons,
      Nat.add_assoc, Nat.add_comm 1] using Walk.Rounds.step hStep hRest

private theorem walk_formatTable_rounds (rs : List CorrectedPrivateSurveyCm.Public)
    (w i0 arcCap arcWCap : ℕ) (hiEnd : i0 + rs.length ≤ arcCap)
    (hW : ∀ x ∈ rs, width (CorrectedPublicLowerDemandCm.frame x) ≤ arcWCap) :
    let M := 40 * arcWCap + w * (15 * w.size + 45) + 15 * arcCap.size + 4 * w.size + 90
    Walk.Rounds formatTableProgram M (batch CorrectedPublicLowerDemandCm.frame rs)
      (.pair (num w) (num i0))
      (BitTape.output w ((rs.zipIdx i0).map fun p => (p.2, word (CorrectedPublicLowerDemandCm.frame p.1))))
      (.pair (num w) (num (i0 + rs.length))) rs.length := by
  induction rs generalizing i0 with
  | nil =>
    simpa [batch, BitTape.output, BitTape.block] using Walk.Rounds.stop _
  | cons r rs ih =>
    have hStep := formatTable_step (CorrectedPublicLowerDemandCm.frame r) w i0 arcCap arcWCap
      (by simp at hiEnd; omega) (hW r List.mem_cons_self)
    have hRest := ih (i0 + 1) (by simp at hiEnd; omega) (fun y hy => hW y (List.mem_cons_of_mem _ hy))
    simpa only [batch, List.map_cons, List.zipIdx_cons, BitTape.output, BitTape.block, BitTape.ready,
      List.flatMap_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
      Walk.Rounds.step hStep hRest

private theorem walk_requests_rounds {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (rows : List (Ready (N := N) c field report limit))
    (w t0 Q ordCap skelCap atomCap : ℕ)
    (htEnd : t0 + (rows.flatMap fun r => narrowSlots c.probes.base c.probes.wideBase
      (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ Q)
    (hOrd : ∀ r ∈ rows, ∀ a ∈ ExpandedSignedSplitCm.atomPart (result r).entries, a.1.ordinal.size ≤ ordCap)
    (hSkel : ∀ r ∈ rows, width (rowSkeleton r) ≤ skelCap)
    (hAtoms : ∀ r ∈ rows, (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ atomCap) :
    let cfg := T.pair (.pair (num c.probes.base) (num c.probes.wideBase)) (num w)
    let M := 2 * (atomCap * (150 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * ordCap +
      15 * Q.size + 2 * (w * (15 * w.size + 45)) + 300)) +
      skelCap + 4 * c.probes.base.size + 4 * c.probes.wideBase.size + 4 * w.size + 4 * Q.size + 90
    Walk.Rounds requestsProgram M (batch rowSkeleton rows) (.pair cfg (num t0))
      (BitTape.Lookup.requests w ((rows.flatMap fun r => narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).zipIdx t0))
      (.pair cfg (num (t0 + (rows.flatMap fun r => narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length))) rows.length := by
  induction rows generalizing t0 with
  | nil =>
    simpa [batch, BitTape.Lookup.requests, BitTape.input, BitTape.block, BitTape.Sparse.payloads] using
      Walk.Rounds.stop _
  | cons r rs ih =>
    have ht0 : t0 ≤ Q := by simp at htEnd; omega
    have ht1 : t0 + (narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ Q := by
      simp at htEnd; omega
    have hStep := requests_step r w t0 Q ordCap skelCap atomCap ht0 ht1
      (hOrd r List.mem_cons_self) (hSkel r List.mem_cons_self) (hAtoms r List.mem_cons_self)
    have hRest := ih (t0 + (narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).length)
      (by simp only [List.flatMap_cons, List.length_append] at htEnd; omega)
      (fun x hx => hOrd x (List.mem_cons_of_mem _ hx))
      (fun x hx => hSkel x (List.mem_cons_of_mem _ hx))
      (fun x hx => hAtoms x (List.mem_cons_of_mem _ hx))
    have hReqApp : BitTape.Lookup.requests w ((narrowSlots c.probes.base c.probes.wideBase
        (ExpandedSignedSplitCm.atomPart (result r).entries)).zipIdx t0) ++
        BitTape.Lookup.requests w ((rs.flatMap fun x => narrowSlots c.probes.base c.probes.wideBase
          (ExpandedSignedSplitCm.atomPart (result x).entries)).zipIdx
          (t0 + (narrowSlots c.probes.base c.probes.wideBase
            (ExpandedSignedSplitCm.atomPart (result r).entries)).length)) =
        BitTape.Lookup.requests w (((r :: rs).flatMap fun x => narrowSlots c.probes.base c.probes.wideBase
          (ExpandedSignedSplitCm.atomPart (result x).entries)).zipIdx t0) := by
      simp [BitTape.Lookup.requests, BitTape.input, BitTape.block, BitTape.Sparse.payloads,
        List.flatMap_cons, List.zipIdx_append, List.map_append, List.flatMap_append]
    rw [← hReqApp]
    simpa only [batch, List.flatMap_cons, List.length_cons, List.length_append,
      Nat.add_assoc] using Walk.Rounds.step hStep hRest

private theorem walk_fastParity_rounds {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident}
    {report : List Bool} (rows : List (Ready (N := N) c field report limit))
    (skelCap arcWCap atomCap expFrameCap smallCtxWCap rowVisitsCap : ℕ)
    (hSkel : ∀ r ∈ rows, width (rowSkeleton r) ≤ skelCap)
    (hArcW : ∀ x ∈ c.probes.archive, width (CorrectedPublicLowerDemandCm.frame x) ≤ arcWCap)
    (hAtoms : ∀ r ∈ rows, (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ atomCap)
    (hExpF : ∀ r ∈ rows, width (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) ≤ expFrameCap)
    (hSmallCtx : width (smallCtx c.probes) ≤ smallCtxWCap)
    (hVisits : ∀ r ∈ rows, fastParityRowVisits r ≤ rowVisitsCap) :
    let M := rowVisitsCap + skelCap + atomCap * (arcWCap + 2) + smallCtxWCap + expFrameCap + 10
    Walk.Rounds fastParityProgram M (batch bundledRow rows) (smallCtx c.probes)
      (stream (rows.map Ready.expanded)) (smallCtx c.probes) rows.length := by
  induction rows with
  | nil =>
    simpa [stream, batch] using Walk.Rounds.stop _
  | cons r rs ih =>
    have hStep := fastParity_step r skelCap arcWCap atomCap expFrameCap smallCtxWCap rowVisitsCap
      (hSkel r List.mem_cons_self) hArcW (hAtoms r List.mem_cons_self)
      (hExpF r List.mem_cons_self) hSmallCtx (hVisits r List.mem_cons_self)
    have hRest := ih
      (fun x hx => hSkel x (List.mem_cons_of_mem _ hx))
      (fun x hx => hAtoms x (List.mem_cons_of_mem _ hx))
      (fun x hx => hExpF x (List.mem_cons_of_mem _ hx))
      (fun x hx => hVisits x (List.mem_cons_of_mem _ hx))
    simpa only [List.map_cons, stream, batch, List.flatMap_cons, List.length_cons] using
      Walk.Rounds.step hStep hRest

private def stageStore (sPre : Store Port Cell)
    (t0 t1 t2 t3 t4 t5 t6 lkpV lkpE : List Cell) : Store Full Cell
  | .inl p => if p = expandedPort then [] else sPre p
  | .inr (.tmp k) => match k.val with
    | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3 | 4 => t4 | 5 => t5 | 6 => t6 | _ => []
  | .inr (.lkp j) => match j with
    | .values => lkpV | .edges => lkpE | _ => []
  | .inr _ => []

private theorem postPeel_exec_raw {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident)
    (_ctx : T) (_lo _hi : ℕ) (report : List Bool) (_original : List (ReachedRow N))
    (rows : List (Ready (N := N) c field report limit)) (B : LedgersBounds) (rowVisitsCap : ℕ)
    (hRet : rows.length ≤ B.retCount)
    (hBaseSz : c.probes.base.size ≤ B.baseSz)
    (hWideBaseSz : c.probes.wideBase.size ≤ B.wideBaseSz)
    (hWideBase : c.probes.wideBase ≤ B.wideBase)
    (hArcLen : c.probes.archive.length ≤ B.arcLen)
    (hArcW : ∀ x ∈ c.probes.archive, width (CorrectedPublicLowerDemandCm.frame x) ≤ B.arcW)
    (hMixTreeW : width c.probes.mixed.tree ≤ B.mixedTreeW)
    (hRowSkelW : ∀ r ∈ rows, width (rowSkeleton r) ≤ B.skelW)
    (hRowAtoms : ∀ r ∈ rows, (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ B.atomCap)
    (hRowOrd : ∀ r ∈ rows, ∀ a ∈ ExpandedSignedSplitCm.atomPart (result r).entries, a.1.ordinal.size ≤ B.ordCap)
    (hRowExpW : ∀ r ∈ rows, width (ExpandedLedgerSurveyCm.frame (Ready.expanded r)) ≤ B.expFrameW)
    (hVisits : ∀ r ∈ rows, fastParityRowVisits r ≤ rowVisitsCap)
    (hVisLe : rowVisitsCap ≤ capRowVisits B)
    (sPre : Store Port Cell)
    (hExp : sPre expandedPort = (batch rowSkeleton rows).reverse)
    (hRes : sPre residentPort = tape c.probes.tree) :
    ∃ paid, postPeelBlock.Exec sPre
      (Function.update sPre expandedPort (stream (rows.map Ready.expanded)).reverse) paid ∧
      paid ≤ 2 * capPostPeelWork B + 2 := by
  let orders := T.pair (num c.probes.base) (num c.probes.wideBase)
  let arcRows := ReversePublicFrontierTreeCm.rows c.probes.archive
  let inner := T.pair arcRows c.probes.mixed.tree
  let skelTape := batch rowSkeleton rows
  let arcBatch := batch CorrectedPublicLowerDemandCm.frame c.probes.archive
  let allSlots := rows.flatMap fun r => narrowSlots c.probes.base c.probes.wideBase
    (ExpandedSignedSplitCm.atomPart (result r).entries)
  let allMarks := rows.flatMap fun r => rowNarrowMarks c.probes.base c.probes.wideBase
    (ExpandedSignedSplitCm.atomPart (result r).entries)
  let qLen := allSlots.length
  let arcLen := c.probes.archive.length
  let w := (arcLen + qLen + c.probes.wideBase + 1).size
  let tableTape := BitTape.output w (archiveTable c.probes.archive)
  let reqsTape := BitTape.Lookup.requests w (allSlots.zipIdx 0)
  let repRows := attach (allSlots.zipIdx 0) (archiveTable c.probes.archive)
  let repTape := BitTape.output w repRows
  let bundTape := batch bundledRow rows
  let expStream := stream (rows.map Ready.expanded)
  -- Common numeric bounds
  have hQLe : qLen ≤ capQ B := by
    have hAux : ∀ rs : List (Ready (N := N) c field report limit),
        (∀ r ∈ rs, (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ B.atomCap) →
        (rs.flatMap fun r => narrowSlots c.probes.base c.probes.wideBase
          (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ rs.length * B.atomCap := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        have hSub : ∀ as : List ExpandedSignedSplitCm.SignedAtom,
            (narrowSlots c.probes.base c.probes.wideBase as).length ≤ as.length := by
          intro as; induction as with
          | nil => simp [narrowSlots]
          | cons a as iha =>
            by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
            · simp [narrowSlots, h]; omega
            · simp [narrowSlots, h]; omega
        have h1 := (hSub _).trans (hrs r List.mem_cons_self)
        have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
        omega
    exact (hAux rows hRowAtoms).trans (Nat.mul_le_mul_right _ hRet)
  have hWLe : w ≤ capW B := Nat.size_le_size (by dsimp only [arcLen, qLen]; omega)
  have hOrdersW : width orders ≤ capOrdersW B := by
    have h1 := (width_num_bounds c.probes.base).2
    have h2 := (width_num_bounds c.probes.wideBase).2
    simp only [orders, capOrdersW, TreeIO.pair_width]; omega
  have hSmallCtxW : width (smallCtx c.probes) ≤ capSmallCtxW B := by
    have h1 := (width_num_bounds c.probes.base).2
    have h2 := (width_num_bounds c.probes.wideBase).2
    simp only [smallCtx, capSmallCtxW, capOrdersW, TreeIO.pair_width]; omega
  have hArcTreeW : width arcRows ≤ B.arcLen * (B.arcW + 1) + 1 :=
    (rowsTree_width_le c.probes.archive B.arcW hArcW).trans
      (by have := Nat.mul_le_mul_right (B.arcW + 1) hArcLen; omega)
  have hProbeTreeW : width c.probes.tree ≤ capOrdersW B + (B.arcLen * (B.arcW + 1) + 1) + B.mixedTreeW + 2 := by
    have hEq : c.probes.tree = .pair orders inner := rfl
    rw [hEq]; simp only [inner, TreeIO.pair_width]; omega
  have hSkelTapeL : skelTape.length ≤ B.retCount * (B.skelW + 1) :=
    (batch_width_le rowSkeleton rows B.skelW hRowSkelW).trans (Nat.mul_le_mul_right _ hRet)
  have hArcTapeL : arcBatch.length ≤ B.arcLen * (B.arcW + 1) :=
    (batch_width_le CorrectedPublicLowerDemandCm.frame c.probes.archive B.arcW hArcW).trans
      (Nat.mul_le_mul_right _ hArcLen)
  have hMarksL : allMarks.length ≤ B.retCount * (B.atomCap + 1) := by
    have hAux : ∀ rs : List (Ready (N := N) c field report limit),
        (∀ r ∈ rs, (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ B.atomCap) →
        (rs.flatMap fun r => rowNarrowMarks c.probes.base c.probes.wideBase
          (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ rs.length * (B.atomCap + 1) := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        have hSub : ∀ as : List ExpandedSignedSplitCm.SignedAtom,
            (narrowSlots c.probes.base c.probes.wideBase as).length ≤ as.length := by
          intro as; induction as with
          | nil => simp [narrowSlots]
          | cons a as iha =>
            by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
            · simp [narrowSlots, h]; omega
            · simp [narrowSlots, h]; omega
        have h1 := (hSub _).trans (hrs r List.mem_cons_self)
        have hHead : (rowNarrowMarks c.probes.base c.probes.wideBase
            (ExpandedSignedSplitCm.atomPart (result r).entries)).length ≤ B.atomCap + 1 := by
          simp only [rowNarrowMarks, List.length_append, List.length_replicate, List.length_singleton]
          omega
        have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul] at h2 ⊢
        omega
    exact (hAux rows hRowAtoms).trans (Nat.mul_le_mul_right _ hRet)
  have hQCountW : width (.pair orders (num qLen)) ≤ capOrdersW B + 4 * (capQ B).size + 2 := by
    have h1 := (width_num_bounds qLen).2
    have h2 : qLen.size ≤ (capQ B).size := Nat.size_le_size hQLe
    simp only [TreeIO.pair_width]; omega
  have hWTreeW : width (num w) ≤ 4 * (capW B).size + 1 :=
    (width_num_bounds w).2.trans (by have := Nat.size_le_size hWLe; omega)
  have hExpStreamL : expStream.length ≤ B.retCount * (B.expFrameW + 1) := by
    have : expStream = batch (fun r => ExpandedLedgerSurveyCm.frame (Ready.expanded r)) rows := by
      simp [expStream, stream, batch, List.flatMap_map]
    rw [this]
    exact (batch_width_le _ rows B.expFrameW hRowExpW).trans (Nat.mul_le_mul_right _ hRet)
  -- Initial lifted state `s0`
  let s0 : Store Full Cell := Block.fill Scratch sPre
  -- Step 1: flush `expandedPort` -> `pSkels`
  let s1 := stageStore sPre skelTape [] [] [] [] [] [] [] []
  have hS1 : step1Skel.Exec s0 s1 (skelTape.length + 1) := by
    have hRaw := flushLink_exec (.inl expandedPort) (.inr pSkels) (by nofun) s0 skelTape [] hExp rfl
    rw [List.append_nil] at hRaw
    have hEq : Function.update (Function.update s0 (.inl expandedPort) []) (.inr pSkels) skelTape = s1 := by
      funext q; rcases q with p | sc
      · by_cases hp : p = expandedPort
        · subst hp; simp [s1, stageStore, pSkels]
        · simp [s1, stageStore, s0, Block.fill, pSkels, hp]
      · cases sc with
        | tmp k => fin_cases k <;> simp [s1, stageStore, s0, Block.fill, pSkels]
        | lkp j => cases j <;> simp [s1, stageStore, s0, Block.fill, pSkels]
        | _ => simp [s1, stageStore, s0, Block.fill, pSkels]
    rwa [hEq] at hRaw
  -- Step 2: unpack `residentPort` -> `pOrders`, `pArcBatch`, `pSmallCtx`
  let s2a := Function.update s1 (.inr (.sp .src)) (tape c.probes.tree)
  have h2a : (Block.copy (.inl residentPort) (.inr (.sp .src)) (by nofun)).Exec s1 s2a
      (3 * width c.probes.tree + 4) := by
    have hRes1 : s1 (.inl residentPort) = tape c.probes.tree := by
      have hNe : residentPort ≠ expandedPort := by nofun
      simp [s1, stageStore, hNe, hRes]
    simpa only [TreeIO.tape_len] using copy_upd (.inl residentPort) (.inr (.sp .src)) (by nofun) s1
      (tape c.probes.tree) hRes1 rfl
  let s2b := ExpandedRadixRecoveryCm.overlay spLink s2a (splitBank (tape inner) [] [] (tape orders))
  have h2b : (spLink.subcall splitPairBlock).Exec s2a s2b (2 * width orders + 3) :=
    ExpandedRadixRecoveryCm.sub spLink (fun i => .inr (.sp i)) (fun _ => rfl)
      (splitPair_exec orders inner) (by
        intro i; cases i
        · change tape (.pair orders inner) = s2a (.inr (.sp .src))
          simp only [s2a, Function.update_self]; rfl
        · simp [s2a, s1, stageStore, splitBank]
        · simp [s2a, s1, stageStore, splitBank]
        · simp [s2a, s1, stageStore, splitBank])
  let s2c := Function.update (Function.update s2b (.inr (.sp .out)) []) (.inr pOrders) (tape orders)
  have h2c : (Block.move (.inr (.sp .out)) (.inr pOrders) (by nofun)).Exec s2b s2c (4 * width orders + 7) := by
    simpa only [TreeIO.tape_len] using move_upd (.inr (.sp .out)) (.inr pOrders) (by nofun) s2b (tape orders)
      (ExpandedRadixRecoveryCm.overlay_at spLink s2a _ (i := .out) rfl)
      (by dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]; simp [s2a, s1, stageStore, pOrders])
  let s2d := ExpandedRadixRecoveryCm.overlay spLink s2c (splitBank (tape c.probes.mixed.tree) [] [] (tape arcRows))
  have h2d : (spLink.subcall splitPairBlock).Exec s2c s2d (2 * width arcRows + 3) :=
    ExpandedRadixRecoveryCm.sub spLink (fun i => .inr (.sp i)) (fun _ => rfl)
      (splitPair_exec arcRows c.probes.mixed.tree) (by
        intro i; cases i
        · change tape (.pair arcRows c.probes.mixed.tree) = s2c (.inr (.sp .src))
          simp only [s2c, Function.update_of_ne (by nofun : (Sum.inr (.sp .src) : Full) ≠ .inr pOrders),
            Function.update_of_ne (by nofun : (Sum.inr (.sp .src) : Full) ≠ .inr (.sp .out))]
          dsimp only [s2b]
          exact (ExpandedRadixRecoveryCm.overlay_at spLink s2a
            (splitBank (tape inner) [] [] (tape orders)) (i := .src) rfl).symm
        · change [] = s2c (.inr (.sp .rev))
          simp only [s2c, Function.update_of_ne (by nofun : (Sum.inr (.sp .rev) : Full) ≠ .inr pOrders),
            Function.update_of_ne (by nofun : (Sum.inr (.sp .rev) : Full) ≠ .inr (.sp .out))]
          dsimp only [s2b]
          exact (ExpandedRadixRecoveryCm.overlay_at spLink s2a
            (splitBank (tape inner) [] [] (tape orders)) (i := .rev) rfl).symm
        · change [] = s2c (.inr (.sp .stk))
          simp only [s2c, Function.update_of_ne (by nofun : (Sum.inr (.sp .stk) : Full) ≠ .inr pOrders),
            Function.update_of_ne (by nofun : (Sum.inr (.sp .stk) : Full) ≠ .inr (.sp .out))]
          dsimp only [s2b]
          exact (ExpandedRadixRecoveryCm.overlay_at spLink s2a
            (splitBank (tape inner) [] [] (tape orders)) (i := .stk) rfl).symm
        · simp [s2c, splitBank, pOrders])
  let s2e := Function.update (Function.update s2d (.inr (.sp .out)) []) (.inr (.rows .src)) (tape arcRows)
  have h2e : (Block.move (.inr (.sp .out)) (.inr (.rows .src)) (by nofun)).Exec s2d s2e (4 * width arcRows + 7) := by
    simpa only [TreeIO.tape_len] using move_upd (.inr (.sp .out)) (.inr (.rows .src)) (by nofun) s2d (tape arcRows)
      (ExpandedRadixRecoveryCm.overlay_at spLink s2c _ (i := .out) rfl)
      (by
        dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
        dsimp only [s2c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
        simp [s2a, s1, stageStore])
  let s2f := ExpandedRadixRecoveryCm.overlay rowsLink s2e (rowsBank [] [] [] arcBatch)
  have h2f : (rowsLink.subcall rowsToBatchBlock).Exec s2e s2f (2 * arcBatch.length + arcLen + 2) :=
    ExpandedRadixRecoveryCm.sub rowsLink (fun i => .inr (.rows i)) (fun _ => rfl)
      (rowsToBatch_exec c.probes.archive) (by
        intro i; cases i
        · simp [s2e, rowsBank]; rfl
        · change [] = s2e (.inr (.rows .stk))
          dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
          dsimp only [s2c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
          simp [s2a, s1, stageStore]
        · change [] = s2e (.inr (.rows .rev))
          dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
          dsimp only [s2c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
          simp [s2a, s1, stageStore]
        · change [] = s2e (.inr (.rows .out))
          dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
          dsimp only [s2c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
          simp [s2a, s1, stageStore])
  let s2g := Function.update (Function.update s2f (.inr (.rows .out)) []) (.inr pArcBatch) arcBatch
  have h2g : (Block.move (.inr (.rows .out)) (.inr pArcBatch) (by nofun)).Exec s2f s2g (4 * arcBatch.length + 7) :=
    move_upd (.inr (.rows .out)) (.inr pArcBatch) (by nofun) s2f arcBatch
      (ExpandedRadixRecoveryCm.overlay_at rowsLink s2e _ (i := .out) rfl)
      (by
        dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
        dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
        dsimp only [s2c]; rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 1)), Function.update_of_ne (by nofun)]
        dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
        simp [s2a, s1, stageStore])
  let s2h := Function.update s2g (.inr pWork) (tape orders)
  have h2h : (Block.copy (.inr pOrders) (.inr pWork) (by nofun)).Exec s2g s2h (3 * width orders + 4) := by
    simpa only [TreeIO.tape_len] using copy_upd (.inr pOrders) (.inr pWork) (by nofun) s2g (tape orders)
      (by
        dsimp only [s2g]; rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 2)), Function.update_of_ne (by nofun)]
        dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
        dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
        simp [s2c])
      (by
        dsimp only [s2g]; rw [Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 2)), Function.update_of_ne (by nofun)]
        dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
        dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
        dsimp only [s2c]; rw [Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 1)), Function.update_of_ne (by nofun)]
        dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
        simp [s2a, s1, stageStore])
  let s2i := Function.update (Function.update s2h (.inr (.sp .src)) []) (.inr pSmallCtx) (tape c.probes.mixed.tree)
  have h2i : (Block.move (.inr (.sp .src)) (.inr pSmallCtx) (by nofun)).Exec s2h s2i
      (4 * width c.probes.mixed.tree + 7) := by
    simpa only [TreeIO.tape_len] using move_upd (.inr (.sp .src)) (.inr pSmallCtx) (by nofun) s2h (tape c.probes.mixed.tree)
      (by
        dsimp only [s2h]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
        dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        exact ExpandedRadixRecoveryCm.overlay_at spLink s2c _ (i := .src) rfl)
      (by
        dsimp only [s2h]; rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 7))]
        dsimp only [s2g]; rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 2)), Function.update_of_ne (by nofun)]
        dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
        dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
        dsimp only [s2c]; rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 1)), Function.update_of_ne (by nofun)]
        dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
        simp [s2a, s1, stageStore])
  let s2 := stageStore sPre skelTape (tape orders) arcBatch (tape (smallCtx c.probes)) [] [] [] [] []
  have h2j : ((onceLink (.inr pWork) (.inr pSmallCtx) (by nofun)).subcall TreeTapePairCm.block).Exec s2i s2
      (TreeTapePairCm.fee orders) := by
    have hRaw := pairLink_exec (.inr pWork) (.inr pSmallCtx) (by nofun) s2i orders c.probes.mixed.tree
      (by
        dsimp only [s2i]; rw [Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 3)), Function.update_of_ne (by nofun)]
        simp [s2h])
      (by simp [s2i])
    have hEq : Function.update (Function.update s2i (.inr pWork) []) (.inr pSmallCtx) (tape (.pair orders c.probes.mixed.tree)) = s2 := by
      funext q
      rcases q with p | sc
      · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2i]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2h]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
        dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
        dsimp only [s2c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
        dsimp only [s2a]; rw [Function.update_of_ne (by nofun)]
        rfl
      · cases sc with
        | tmp k =>
          revert k; refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 3)), Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 7))]
            dsimp only [s2i]; rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 3)), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 7))]
            dsimp only [s2g]; rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 2)), Function.update_of_ne (by nofun)]
            dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
            dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
            dsimp only [s2c]; rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 1)), Function.update_of_ne (by nofun)]
            dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
            dsimp only [s2a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 3)), Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 7))]
            dsimp only [s2i]; rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 3)), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 7))]
            dsimp only [s2g]; rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 2)), Function.update_of_ne (by nofun)]
            dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
            dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
            simp [s2c, s2, stageStore, pOrders]
          · rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 3)), Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 7))]
            dsimp only [s2i]; rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 3)), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 7))]
            simp [s2g, s2, stageStore, pArcBatch]
          · simp [s2, stageStore, pSmallCtx, smallCtx, orders]
          · rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 3)), Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 7))]
            dsimp only [s2i]; rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 3)), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 7))]
            dsimp only [s2g]; rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 2)), Function.update_of_ne (by nofun)]
            dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
            dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
            dsimp only [s2c]; rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 1)), Function.update_of_ne (by nofun)]
            dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
            dsimp only [s2a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 3)), Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 7))]
            dsimp only [s2i]; rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 3)), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 7))]
            dsimp only [s2g]; rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 2)), Function.update_of_ne (by nofun)]
            dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
            dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
            dsimp only [s2c]; rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 1)), Function.update_of_ne (by nofun)]
            dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
            dsimp only [s2a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 3)), Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 7))]
            dsimp only [s2i]; rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 3)), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 7))]
            dsimp only [s2g]; rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 2)), Function.update_of_ne (by nofun)]
            dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
            dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
            dsimp only [s2c]; rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 1)), Function.update_of_ne (by nofun)]
            dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
            dsimp only [s2a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 3))]; simp [s2, stageStore, pWork]
        | sp j =>
          rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          cases j
          · simp [s2i, s2, stageStore]
          · dsimp only [s2i]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
            dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at spLink s2c _ (i := .rev) rfl
          · dsimp only [s2i]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
            dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at spLink s2c _ (i := .stk) rfl
          · dsimp only [s2i]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2h]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
            simp [s2e, s2, stageStore]
        | rows j =>
          rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2i]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2h]; rw [Function.update_of_ne (by nofun)]
          cases j
          · dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at rowsLink s2e _ (i := .src) rfl
          · dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at rowsLink s2e _ (i := .stk) rfl
          · dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at rowsLink s2e _ (i := .rev) rfl
          · dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_self]; rfl
        | _ =>
          rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2i]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2h]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s2g]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2f]; rw [rows_off _ _ _ (by intro _; nofun)]
          dsimp only [s2e]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2d]; rw [sp_off _ _ _ (by intro _; nofun)]
          dsimp only [s2c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s2b]; rw [sp_off _ _ _ (by intro _; nofun)]
          dsimp only [s2a]; rw [Function.update_of_ne (by nofun)]
          rfl
    rwa [hEq] at hRaw
  have hS2 : step2Unpack.Exec s1 s2 _ :=
    ((((((((h2a.seq h2b).seq h2c).seq h2d).seq h2e).seq h2f).seq h2g).seq h2h).seq h2i).seq h2j
  -- Step 3: Pass 1 (`marksAndCountProgram`)
  let s3a := Function.update s2 (.inr (.walk .src)) skelTape
  have h3a : (Block.copy (.inr pSkels) (.inr (.walk .src)) (by nofun)).Exec s2 s3a (3 * skelTape.length + 4) :=
    copy_upd (.inr pSkels) (.inr (.walk .src)) (by nofun) s2 skelTape rfl rfl
  let s3b := Function.update s3a (.inr pWork) (tape orders)
  have h3b : (Block.copy (.inr pOrders) (.inr pWork) (by nofun)).Exec s3a s3b (3 * width orders + 4) := by
    simpa only [TreeIO.tape_len] using copy_upd (.inr pOrders) (.inr pWork) (by nofun) s3a (tape orders)
      (by dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl)
      (by dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl)
  let s3c := Function.update s3b (.inr (.walk .ctx)) (tape (num 0))
  have h3c : (pushCell (.inr (.walk .ctx)) (.bit true)).Exec s3b s3c 1 := by
    have h0 : s3b (.inr (.walk .ctx)) = [] := by
      dsimp only [s3b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
    have hEq : [.bit true] = tape (num 0) := by simp [tape, word, bits, num]
    simpa only [s3c, h0, hEq] using pushCell_exec (.inr (.walk .ctx)) (.bit true) s3b
  let s3d := Function.update (Function.update s3c (.inr pWork) []) (.inr (.walk .ctx))
    (tape (.pair orders (num 0)))
  have h3d : ((onceLink (.inr pWork) (.inr (.walk .ctx)) (by nofun)).subcall TreeTapePairCm.block).Exec
      s3c s3d (TreeTapePairCm.fee orders) :=
    pairLink_exec (.inr pWork) (.inr (.walk .ctx)) (by nofun) s3c orders (num 0)
      (by dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]; simp [s3b])
      (by simp [s3c])
  let M1 := 2 * (B.atomCap * (40 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * (capQ B).size + 180)) +
    B.skelW + 4 * c.probes.base.size + 4 * c.probes.wideBase.size + 4 * (capQ B).size + 90
  have hM1Le : M1 ≤ capM1 B := by
    have h3 : B.atomCap * (40 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * (capQ B).size + 180) ≤
        B.atomCap * (40 * B.baseSz + 40 * B.wideBaseSz + 15 * (capQ B).size + 180) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [M1, capM1]; omega
  have hR1 := walk_marksAndCount_rounds rows 0 (capQ B) B.skelW B.atomCap
    (by simpa only [qLen, allSlots, List.length_flatMap, Nat.zero_add] using hQLe) hRowSkelW hRowAtoms
  let s3e := ExpandedRadixRecoveryCm.overlay walkLink s3d
    (Walk.place allMarks (.pair orders (num qLen)) [])
  have h3e : (walkLink.subcall (Walk.block marksAndCountProgram)).Exec s3d s3e
      (Walk.price marksAndCountProgram M1 rows.length) := by
    apply ExpandedRadixRecoveryCm.sub walkLink (fun i => .inr (.walk i)) (fun _ => rfl)
      (by simpa only [Nat.zero_add] using Walk.Rounds.exec hR1)
    intro i; cases i
    · change skelTape = s3d (.inr (.walk .src))
      dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s3b]; rw [Function.update_of_ne (by nofun)]; simp [s3a]
    · simp [s3d, Walk.place, Walk.bank, orders]
    · change [] = s3d (.inr (.walk .out))
      dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s3b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
    · change [] = s3d (.inr (.walk .tmp))
      dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s3b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
    · change [] = s3d (.inr (.walk .flag))
      dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s3b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
  let s3f := Function.update (Function.update s3e (.inr (.walk .ctx)) []) (.inr pQCount)
    (tape (.pair orders (num qLen)))
  have h3f : (Block.move (.inr (.walk .ctx)) (.inr pQCount) (by nofun)).Exec s3e s3f
      (4 * width (.pair orders (num qLen)) + 7) := by
    simpa only [TreeIO.tape_len] using move_upd (.inr (.walk .ctx)) (.inr pQCount) (by nofun) s3e
      (tape (.pair orders (num qLen)))
      (ExpandedRadixRecoveryCm.overlay_at walkLink s3d _ (i := .ctx) rfl)
      (by
        dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 7))]
        dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s3b]; rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 7))]
        dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl)
  let s3 := stageStore sPre skelTape (tape orders) arcBatch (tape (smallCtx c.probes))
    (tape (.pair orders (num qLen))) [] allMarks [] []
  have h3g : (Block.move (.inr (.walk .src)) (.inr pMarks) (by nofun)).Exec s3f s3
      (4 * allMarks.length + 7) := by
    have hRaw := move_upd (.inr (.walk .src)) (.inr pMarks) (by nofun) s3f allMarks
      (by
        dsimp only [s3f]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        exact ExpandedRadixRecoveryCm.overlay_at walkLink s3d _ (i := .src) rfl)
      (by
        dsimp only [s3f]; rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 4)), Function.update_of_ne (by nofun)]
        dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 7))]
        dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s3b]; rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 7))]
        dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl)
    have hEq : Function.update (Function.update s3f (.inr (.walk .src)) []) (.inr pMarks) allMarks = s3 := by
      funext q; rcases q with p | sc
      · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s3f]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s3b]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
      · cases sc with
        | tmp k =>
          revert k; refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 6)), Function.update_of_ne (by nofun)]
            dsimp only [s3f]; rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 4)), Function.update_of_ne (by nofun)]
            dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 7))]
            dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s3b]; rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 7))]
            dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 6)), Function.update_of_ne (by nofun)]
            dsimp only [s3f]; rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 4)), Function.update_of_ne (by nofun)]
            dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 7))]
            dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s3b]; rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 7))]
            dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 6)), Function.update_of_ne (by nofun)]
            dsimp only [s3f]; rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 4)), Function.update_of_ne (by nofun)]
            dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 7))]
            dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s3b]; rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 7))]
            dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 6)), Function.update_of_ne (by nofun)]
            dsimp only [s3f]; rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 4)), Function.update_of_ne (by nofun)]
            dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 7))]
            dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s3b]; rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 7))]
            dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 6)), Function.update_of_ne (by nofun)]
            simp [s3f, s3, stageStore, pQCount]
          · rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 6)), Function.update_of_ne (by nofun)]
            dsimp only [s3f]; rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 4)), Function.update_of_ne (by nofun)]
            dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 7))]
            dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s3b]; rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 7))]
            dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
          · simp [s3, stageStore, pMarks]
          · rw [Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 6)), Function.update_of_ne (by nofun)]
            dsimp only [s3f]; rw [Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 4)), Function.update_of_ne (by nofun)]
            dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_self]; rfl
        | walk j =>
          rw [Function.update_of_ne (by nofun)]
          cases j
          · rw [Function.update_self]; rfl
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s3f]
            rw [Function.update_of_ne (by nofun), Function.update_self]; rfl
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s3f]
            rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s3d _ (i := .out) rfl
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s3f]
            rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s3d _ (i := .tmp) rfl
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s3f]
            rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s3d _ (i := .flag) rfl
        | _ =>
          rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s3f]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s3e]; rw [walk_off _ _ _ (by intro _; nofun)]
          dsimp only [s3d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s3c]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s3b]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s3a]; rw [Function.update_of_ne (by nofun)]; rfl
    rwa [hEq] at hRaw
  have hS3 : step3Pass1.Exec s2 s3 _ := (((((h3a.seq h3b).seq h3c).seq h3d).seq h3e).seq h3f).seq h3g
  -- Step 4: Pass 2 (`countArchiveProgram`) + `computeWProgram`
  let s4a := Function.update s3 (.inr (.walk .src)) arcBatch
  have h4a : (Block.copy (.inr pArcBatch) (.inr (.walk .src)) (by nofun)).Exec s3 s4a (3 * arcBatch.length + 4) :=
    copy_upd (.inr pArcBatch) (.inr (.walk .src)) (by nofun) s3 arcBatch rfl rfl
  let s4b := Function.update s4a (.inr (.walk .ctx)) (tape (num 0))
  have h4b : (pushCell (.inr (.walk .ctx)) (.bit true)).Exec s4a s4b 1 := by
    have h0 : s4a (.inr (.walk .ctx)) = [] := by
      dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
    have hEq : [.bit true] = tape (num 0) := by simp [tape, word, bits, num]
    simpa only [s4b, h0, hEq] using pushCell_exec (.inr (.walk .ctx)) (.bit true) s4a
  have hR2 := walk_countArchive_rounds (c.probes.archive.map CorrectedPublicLowerDemandCm.frame)
    0 B.arcLen B.arcW (by simpa using hArcLen) (by
      intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hArcW p hp)
  let s4c := ExpandedRadixRecoveryCm.overlay walkLink s4b (Walk.place [] (num arcLen) [])
  have h4c : (walkLink.subcall (Walk.block countArchiveProgram)).Exec s4b s4c
      (Walk.price countArchiveProgram (capM2 B) arcLen) := by
    apply ExpandedRadixRecoveryCm.sub walkLink (fun i => .inr (.walk i)) (fun _ => rfl)
      (by simpa only [Nat.zero_add, List.length_map, capM2] using Walk.Rounds.exec hR2)
    intro i; cases i
    · change batch id (c.probes.archive.map CorrectedPublicLowerDemandCm.frame) = s4b (.inr (.walk .src))
      dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
      simp [s4a, arcBatch, batch, List.flatMap_map]
    · simp [s4b, Walk.place, Walk.bank]
    · change [] = s4b (.inr (.walk .out))
      dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
    · change [] = s4b (.inr (.walk .tmp))
      dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
    · change [] = s4b (.inr (.walk .flag))
      dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
  let wArg := T.pair (.pair orders (num qLen)) (num arcLen)
  let s4d := Function.update (Function.update s4c (.inr pQCount) []) (.inr (.walk .ctx)) (tape wArg)
  have h4d : ((onceLink (.inr pQCount) (.inr (.walk .ctx)) (by nofun)).subcall TreeTapePairCm.block).Exec
      s4c s4d (TreeTapePairCm.fee (.pair orders (num qLen))) :=
    pairLink_exec (.inr pQCount) (.inr (.walk .ctx)) (by nofun) s4c (.pair orders (num qLen)) (num arcLen)
      (by
        dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl)
      (ExpandedRadixRecoveryCm.overlay_at walkLink s4b _ (i := .ctx) rfl)
  let s4e := Function.update s4d (.inr (.walk .flag)) [.bit true]
  have h4e : (pushCell (.inr (.walk .flag)) (.bit true)).Exec s4d s4e 1 := by
    have h0 : s4d (.inr (.walk .flag)) = [] := by
      dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      exact ExpandedRadixRecoveryCm.overlay_at walkLink s4b _ (i := .flag) rfl
    simpa only [s4e, h0] using pushCell_exec (.inr (.walk .flag)) (.bit true) s4d
  let s4f := ExpandedRadixRecoveryCm.overlay walkPairLink s4e (state (num w) false)
  have h4f : (walkPairLink.subcall (TreeIO.body computeWProgram)).Exec s4e s4f
      (TreeIO.bill computeWProgram wArg (num w) false (200 * (w + 1) ^ 2)) := by
    apply ExpandedRadixRecoveryCm.sub walkPairLink
      (fun | .x => .inr (.walk .ctx) | .arg => .inr (.walk .out)
           | .first => .inr (.walk .tmp) | .second => .inr (.walk .flag))
      (by intro i; cases i <;> rfl)
      (TreeIO.one (computeW_call c.probes.base c.probes.wideBase qLen arcLen))
    intro i; cases i
    · change tape wArg = s4e (.inr (.walk .ctx))
      dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]; simp [s4d]
    · change [] = s4e (.inr (.walk .out))
      dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s4c]
      exact (ExpandedRadixRecoveryCm.overlay_at walkLink s4b (Walk.place [] (num arcLen) []) (i := .out) rfl).symm
    · change [] = s4e (.inr (.walk .tmp))
      dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s4c]
      exact (ExpandedRadixRecoveryCm.overlay_at walkLink s4b (Walk.place [] (num arcLen) []) (i := .tmp) rfl).symm
    · simp [s4e, state, Pair.setup]; decide
  let s4 := stageStore sPre skelTape (tape orders) arcBatch (tape (smallCtx c.probes))
    [] (tape (num w)) allMarks [] []
  have h4g : (Block.move (.inr (.walk .ctx)) (.inr pWTree) (by nofun)).Exec s4f s4
      (4 * width (num w) + 7) := by
    have hRaw := move_upd (.inr (.walk .ctx)) (.inr pWTree) (by nofun) s4f (tape (num w))
      (ExpandedRadixRecoveryCm.overlay_at walkPairLink s4e _ (i := .x) rfl)
      (by
        dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
        dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 4))]
        dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl)
    have hEq : Function.update (Function.update s4f (.inr (.walk .ctx)) []) (.inr pWTree) (tape (num w)) = s4 := by
      funext q; rcases q with p | sc
      · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
        dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
      · cases sc with
        | tmp k =>
          revert k; refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 5)), Function.update_of_ne (by nofun)]
            dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
            dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 4))]
            dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 5)), Function.update_of_ne (by nofun)]
            dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
            dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 4))]
            dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 5)), Function.update_of_ne (by nofun)]
            dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
            dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 4))]
            dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 5)), Function.update_of_ne (by nofun)]
            dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
            dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 4))]
            dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 5)), Function.update_of_ne (by nofun)]
            dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
            dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_self]; rfl
          · simp [s4, stageStore, pWTree]
          · rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 5)), Function.update_of_ne (by nofun)]
            dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
            dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 4))]
            dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 5)), Function.update_of_ne (by nofun)]
            dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
            dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 4))]
            dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
        | walk j =>
          rw [Function.update_of_ne (by nofun)]
          cases j
          · rw [Function.update_of_ne (by nofun)]
            dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
            dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s4b _ (i := .src) rfl
          · rw [Function.update_self]; rfl
          · rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkPairLink s4e _ (i := .arg) rfl
          · rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkPairLink s4e _ (i := .first) rfl
          · rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkPairLink s4e _ (i := .second) rfl
        | _ =>
          rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s4f]; rw [walkPair_off _ _ _ (by nofun) (by nofun) (by nofun) (by nofun)]
          dsimp only [s4e]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s4d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s4c]; rw [walk_off _ _ _ (by intro _; nofun)]
          dsimp only [s4b]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s4a]; rw [Function.update_of_ne (by nofun)]; rfl
    rw [hEq] at hRaw
    simpa only [TreeIO.tape_len] using hRaw
  have hS4 : step4Pass2AndW.Exec s3 s4 _ := (((((h4a.seq h4b).seq h4c).seq h4d).seq h4e).seq h4f).seq h4g
  -- Step 5: Pass 3 (`formatTableProgram`) -> `.lkp .values`
  let s5a := Function.update (Function.update s4 (.inr pArcBatch) []) (.inr (.walk .src)) arcBatch
  have h5a : (Block.move (.inr pArcBatch) (.inr (.walk .src)) (by nofun)).Exec s4 s5a (4 * arcBatch.length + 7) :=
    move_upd (.inr pArcBatch) (.inr (.walk .src)) (by nofun) s4 arcBatch rfl rfl
  let s5b := Function.update s5a (.inr pWork) (tape (num w))
  have h5b : (Block.copy (.inr pWTree) (.inr pWork) (by nofun)).Exec s5a s5b (3 * width (num w) + 4) := by
    simpa only [TreeIO.tape_len] using copy_upd (.inr pWTree) (.inr pWork) (by nofun) s5a (tape (num w))
      (by dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 2))]; rfl)
      (by dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 2))]; rfl)
  let s5c := Function.update s5b (.inr (.walk .ctx)) (tape (num 0))
  have h5c : (pushCell (.inr (.walk .ctx)) (.bit true)).Exec s5b s5c 1 := by
    have h0 : s5b (.inr (.walk .ctx)) = [] := by
      dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; rfl
    have hEq : [.bit true] = tape (num 0) := by simp [tape, word, bits, num]
    simpa only [s5c, h0, hEq] using pushCell_exec (.inr (.walk .ctx)) (.bit true) s5b
  let s5d := Function.update (Function.update s5c (.inr pWork) []) (.inr (.walk .ctx)) (tape (.pair (num w) (num 0)))
  have h5d : ((onceLink (.inr pWork) (.inr (.walk .ctx)) (by nofun)).subcall TreeTapePairCm.block).Exec
      s5c s5d (TreeTapePairCm.fee (num w)) :=
    pairLink_exec (.inr pWork) (.inr (.walk .ctx)) (by nofun) s5c (num w) (num 0)
      (by dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]; simp [s5b])
      (by simp [s5c])
  let M3 := 40 * B.arcW + w * (15 * w.size + 45) + 15 * B.arcLen.size + 4 * w.size + 90
  have hM3Le : M3 ≤ capM3 B := by
    have hWSz : w.size ≤ (capW B).size := Nat.size_le_size hWLe
    have hMul : w * (15 * w.size + 45) ≤ capW B * (15 * (capW B).size + 45) :=
      Nat.mul_le_mul hWLe (by omega)
    simp only [M3, capM3]; omega
  have hR3 := walk_formatTable_rounds c.probes.archive w 0 B.arcLen B.arcW (by simpa using hArcLen) hArcW
  let s5e := ExpandedRadixRecoveryCm.overlay walkLink s5d (Walk.place tableTape (.pair (num w) (num arcLen)) [])
  have h5e : (walkLink.subcall (Walk.block formatTableProgram)).Exec s5d s5e
      (Walk.price formatTableProgram M3 arcLen) := by
    apply ExpandedRadixRecoveryCm.sub walkLink (fun i => .inr (.walk i)) (fun _ => rfl)
      (by simpa only [Nat.zero_add, tableTape, archiveTable] using Walk.Rounds.exec hR3)
    intro i; cases i
    · change arcBatch = s5d (.inr (.walk .src))
      dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]; simp [s5a]
    · simp [s5d, Walk.place, Walk.bank]
    · change [] = s5d (.inr (.walk .out))
      dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; rfl
    · change [] = s5d (.inr (.walk .tmp))
      dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; rfl
    · change [] = s5d (.inr (.walk .flag))
      dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; rfl
  let s5f := Function.update s5e (.inr (.walk .ctx)) []
  have h5f : (Block.clear (.inr (.walk .ctx))).Exec s5e s5f (width (.pair (num w) (num arcLen)) + 2) := by
    simpa only [TreeIO.tape_len] using clear_upd (.inr (.walk .ctx)) s5e (tape (.pair (num w) (num arcLen)))
      (ExpandedRadixRecoveryCm.overlay_at walkLink s5d _ (i := .ctx) rfl)
  let s5 := stageStore sPre skelTape (tape orders) [] (tape (smallCtx c.probes))
    [] (tape (num w)) allMarks tableTape []
  have h5g : (Block.move (.inr (.walk .src)) (.inr (.lkp .values)) (by nofun)).Exec s5f s5
      (4 * tableTape.length + 7) := by
    have hRaw := move_upd (.inr (.walk .src)) (.inr (.lkp .values)) (by nofun) s5f tableTape
      (by
        dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
        exact ExpandedRadixRecoveryCm.overlay_at walkLink s5d _ (i := .src) rfl)
      (by
        dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; rfl)
    have hEq : Function.update (Function.update s5f (.inr (.walk .src)) []) (.inr (.lkp .values)) tableTape = s5 := by
      funext q; rcases q with p | sc
      · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; rfl
      · cases sc with
        | tmp k =>
          revert k; refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 7))]
            dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5b]; rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 7))]
            dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 2))]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 7))]
            dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5b]; rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 7))]
            dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 2))]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 7))]
            dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5b]; rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 7))]
            dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_self]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 7))]
            dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5b]; rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 7))]
            dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 2))]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 7))]
            dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5b]; rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 7))]
            dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 2))]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 7))]
            dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5b]; rw [Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 7))]
            dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (5 : Fin 8) ≠ 2))]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 7))]
            dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5b]; rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 7))]
            dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 2))]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_self]; rfl
        | walk j =>
          rw [Function.update_of_ne (by nofun)]
          cases j
          · rw [Function.update_self]; rfl
          · rw [Function.update_of_ne (by nofun)]; simp [s5f, s5, stageStore]
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s5d _ (i := .out) rfl
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s5d _ (i := .tmp) rfl
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s5d _ (i := .flag) rfl
        | lkp j =>
          cases j <;> first
            | (simp [s5, stageStore]; done)
            | (rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
               dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
               dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
               dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
               dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
               dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]
               dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; rfl)
        | _ =>
          rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s5f]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s5e]; rw [walk_off _ _ _ (by intro _; nofun)]
          dsimp only [s5d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s5c]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s5b]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s5a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; rfl
    rwa [hEq] at hRaw
  have hS5 : step5Pass3.Exec s4 s5 _ := (((((h5a.seq h5b).seq h5c).seq h5d).seq h5e).seq h5f).seq h5g
  -- Step 6: Pass 4 (`requestsProgram`) -> `.lkp .edges`
  let cfg := T.pair orders (num w)
  let s6a := Function.update s5 (.inr (.walk .src)) skelTape
  have h6a : (Block.copy (.inr pSkels) (.inr (.walk .src)) (by nofun)).Exec s5 s6a (3 * skelTape.length + 4) :=
    copy_upd (.inr pSkels) (.inr (.walk .src)) (by nofun) s5 skelTape rfl rfl
  let s6b := Function.update (Function.update s6a (.inr pOrders) []) (.inr pWTree) (tape cfg)
  have h6b : ((onceLink (.inr pOrders) (.inr pWTree) (by nofun)).subcall TreeTapePairCm.block).Exec
      s6a s6b (TreeTapePairCm.fee orders) :=
    pairLink_exec (.inr pOrders) (.inr pWTree) (by nofun) s6a orders (num w)
      (by dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl)
      (by dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl)
  let s6c := Function.update s6b (.inr (.walk .ctx)) (tape (num 0))
  have h6c : (pushCell (.inr (.walk .ctx)) (.bit true)).Exec s6b s6c 1 := by
    have h0 : s6b (.inr (.walk .ctx)) = [] := by
      dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
    have hEq : [.bit true] = tape (num 0) := by simp [tape, word, bits, num]
    simpa only [s6c, h0, hEq] using pushCell_exec (.inr (.walk .ctx)) (.bit true) s6b
  let s6d := Function.update (Function.update s6c (.inr pWTree) []) (.inr (.walk .ctx)) (tape (.pair cfg (num 0)))
  have h6d : ((onceLink (.inr pWTree) (.inr (.walk .ctx)) (by nofun)).subcall TreeTapePairCm.block).Exec
      s6c s6d (TreeTapePairCm.fee cfg) :=
    pairLink_exec (.inr pWTree) (.inr (.walk .ctx)) (by nofun) s6c cfg (num 0)
      (by dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]; simp [s6b])
      (by simp [s6c])
  let M4 := 2 * (B.atomCap * (150 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * B.ordCap +
    15 * (capQ B).size + 2 * (w * (15 * w.size + 45)) + 300)) +
    B.skelW + 4 * c.probes.base.size + 4 * c.probes.wideBase.size + 4 * w.size + 4 * (capQ B).size + 90
  have hM4Le : M4 ≤ capM4 B := by
    have hWSz : w.size ≤ (capW B).size := Nat.size_le_size hWLe
    have hWMul : w * (15 * w.size + 45) ≤ capW B * (15 * (capW B).size + 45) :=
      Nat.mul_le_mul hWLe (by omega)
    have hAMul : B.atomCap * (150 * c.probes.base.size + 40 * c.probes.wideBase.size + 15 * B.ordCap +
        15 * (capQ B).size + 2 * (w * (15 * w.size + 45)) + 300) ≤
        B.atomCap * (150 * B.baseSz + 40 * B.wideBaseSz + 15 * B.ordCap +
        15 * (capQ B).size + 2 * (capW B * (15 * (capW B).size + 45)) + 300) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [M4, capM4]; omega
  have hR4 := walk_requests_rounds rows w 0 (capQ B) B.ordCap B.skelW B.atomCap
    (by simpa only [qLen, allSlots, List.length_flatMap, Nat.zero_add] using hQLe) hRowOrd hRowSkelW hRowAtoms
  let s6e := ExpandedRadixRecoveryCm.overlay walkLink s6d (Walk.place reqsTape (.pair cfg (num qLen)) [])
  have h6e : (walkLink.subcall (Walk.block requestsProgram)).Exec s6d s6e
      (Walk.price requestsProgram M4 rows.length) := by
    apply ExpandedRadixRecoveryCm.sub walkLink (fun i => .inr (.walk i)) (fun _ => rfl)
      (by simpa only [Nat.zero_add, reqsTape, allSlots] using Walk.Rounds.exec hR4)
    intro i; cases i
    · change skelTape = s6d (.inr (.walk .src))
      dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; simp [s6a]
    · simp [s6d, Walk.place, Walk.bank, cfg, orders]
    · change [] = s6d (.inr (.walk .out))
      dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
    · change [] = s6d (.inr (.walk .tmp))
      dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
    · change [] = s6d (.inr (.walk .flag))
      dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
      dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
  let s6f := Function.update s6e (.inr (.walk .ctx)) []
  have h6f : (Block.clear (.inr (.walk .ctx))).Exec s6e s6f (width (.pair cfg (num qLen)) + 2) := by
    simpa only [TreeIO.tape_len] using clear_upd (.inr (.walk .ctx)) s6e (tape (.pair cfg (num qLen)))
      (ExpandedRadixRecoveryCm.overlay_at walkLink s6d _ (i := .ctx) rfl)
  let s6 := stageStore sPre skelTape [] [] (tape (smallCtx c.probes)) [] [] allMarks tableTape reqsTape
  have h6g : (Block.move (.inr (.walk .src)) (.inr (.lkp .edges)) (by nofun)).Exec s6f s6
      (4 * reqsTape.length + 7) := by
    have hRaw := move_upd (.inr (.walk .src)) (.inr (.lkp .edges)) (by nofun) s6f reqsTape
      (by
        dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
        exact ExpandedRadixRecoveryCm.overlay_at walkLink s6d _ (i := .src) rfl)
      (by
        dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl)
    have hEq : Function.update (Function.update s6f (.inr (.walk .src)) []) (.inr (.lkp .edges)) reqsTape = s6 := by
      funext q; rcases q with p | sc
      · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
        dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
      · cases sc with
        | tmp k =>
          revert k; refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 5))]
            dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6b]; rw [Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 5)), Function.update_of_ne (tmp_ne (by decide : (0 : Fin 8) ≠ 1))]
            dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 5))]
            dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6b]; rw [Function.update_of_ne (tmp_ne (by decide : (1 : Fin 8) ≠ 5)), Function.update_self]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 5))]
            dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6b]; rw [Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 5)), Function.update_of_ne (tmp_ne (by decide : (2 : Fin 8) ≠ 1))]
            dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 5))]
            dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6b]; rw [Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 5)), Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 1))]
            dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 5))]
            dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6b]; rw [Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 5)), Function.update_of_ne (tmp_ne (by decide : (4 : Fin 8) ≠ 1))]
            dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_self]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 5))]
            dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6b]; rw [Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 5)), Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 1))]
            dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
          · rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
            dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
            dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 5))]
            dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
            dsimp only [s6b]; rw [Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 5)), Function.update_of_ne (tmp_ne (by decide : (7 : Fin 8) ≠ 1))]
            dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
        | walk j =>
          rw [Function.update_of_ne (by nofun)]
          cases j
          · rw [Function.update_self]; rfl
          · rw [Function.update_of_ne (by nofun)]; simp [s6f, s6, stageStore]
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s6d _ (i := .out) rfl
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s6d _ (i := .tmp) rfl
          · rw [Function.update_of_ne (by nofun)]; dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
            exact ExpandedRadixRecoveryCm.overlay_at walkLink s6d _ (i := .flag) rfl
        | lkp j =>
          cases j <;> first
            | (simp [s6, stageStore]; done)
            | (rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
               dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
               dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
               dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
               dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
               dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
               dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl)
        | _ =>
          rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s6f]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s6e]; rw [walk_off _ _ _ (by intro _; nofun)]
          dsimp only [s6d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s6c]; rw [Function.update_of_ne (by nofun)]
          dsimp only [s6b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
          dsimp only [s6a]; rw [Function.update_of_ne (by nofun)]; rfl
    rwa [hEq] at hRaw
  have hS6 : step6Pass4.Exec s5 s6 _ := (((((h6a.seq h6b).seq h6c).seq h6d).seq h6e).seq h6f).seq h6g
  -- Step 7: `BitTape.Lookup` + `bundleBlock`
  have hPowW : arcLen + qLen + c.probes.wideBase + 1 < 2 ^ w := Nat.lt_size_self _
  have hKeysFit : ∀ k ∈ allSlots, k < 2 ^ w := by
    intro k hk
    obtain ⟨r, hr, hkr⟩ := List.mem_flatMap.mp hk
    have := trace_narrow_slots_bounded r.reached k hkr
    omega
  have hCountFit : allSlots.length ≤ 2 ^ w := by omega
  have hTableFit : BitTape.Lookup.TableFit w B.arcW (archiveTable c.probes.archive) := by
    intro row hrow
    simp only [archiveTable, List.mem_map] at hrow
    obtain ⟨⟨x, idx⟩, hmem, rfl⟩ := hrow
    have hBnd := BitTape.Lookup.zip_ticket_bounds hmem
    refine ⟨by omega, ?_⟩
    exact hArcW x hBnd.1
  have hLkpRun : lookupBlock.Exec
      (BitTape.Lookup.store reqsTape tableTape [])
      (BitTape.Lookup.store [] tableTape repTape)
      (BitTape.Lookup.price w B.arcW qLen arcLen) := by
    have hRuns := BitTape.Lookup.runs_keys hKeysFit hCountFit hTableFit
      (archiveTable_ordered c.probes.archive)
    have hLenT : (archiveTable c.probes.archive).length = arcLen := by simp [archiveTable, arcLen]
    rw [hLenT] at hRuns
    exact (Sweep.identity BitTape.Lookup.Stack).invoke BitTape.Lookup.stopped hRuns
      (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)
  let s7a := ExpandedRadixRecoveryCm.overlay lkpLink s6 (BitTape.Lookup.store [] tableTape repTape)
  have h7a : (lkpLink.subcall lookupBlock).Exec s6 s7a (BitTape.Lookup.price w B.arcW qLen arcLen) :=
    ExpandedRadixRecoveryCm.sub lkpLink (fun i => .inr (.lkp i)) (fun _ => rfl) hLkpRun (by
      intro i; cases i <;> rfl)
  let s7b := Function.update (Function.update s7a (.inr pSkels) []) (.inr (.bnd .skelSrc)) skelTape
  have h7b : (Block.move (.inr pSkels) (.inr (.bnd .skelSrc)) (by nofun)).Exec s7a s7b (4 * skelTape.length + 7) :=
    move_upd (.inr pSkels) (.inr (.bnd .skelSrc)) (by nofun) s7a skelTape
      (by dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl)
      (by dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl)
  let s7c := Function.update (Function.update s7b (.inr pMarks) []) (.inr (.bnd .cntSrc)) allMarks
  have h7c : (Block.move (.inr pMarks) (.inr (.bnd .cntSrc)) (by nofun)).Exec s7b s7c (4 * allMarks.length + 7) :=
    move_upd (.inr pMarks) (.inr (.bnd .cntSrc)) (by nofun) s7b allMarks
      (by
        dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (6 : Fin 8) ≠ 0))]
        dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl)
      (by
        dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl)
  let s7d := Function.update (Function.update s7c (.inr (.lkp .result)) []) (.inr (.bnd .replySrc)) repTape
  have h7d : (Block.move (.inr (.lkp .result)) (.inr (.bnd .replySrc)) (by nofun)).Exec s7c s7d
      (4 * repTape.length + 7) :=
    move_upd (.inr (.lkp .result)) (.inr (.bnd .replySrc)) (by nofun) s7c repTape
      (by
        dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        exact ExpandedRadixRecoveryCm.overlay_at lkpLink s6 _ (i := .result) rfl)
      (by
        dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl)
  let pairs : List (T × List T) :=
    rows.map fun r => (rowSkeleton r, rowNarrowFrames c.probes (ExpandedSignedSplitCm.atomPart (result r).entries))
  have hPairSkel : batch Prod.fst pairs = skelTape := by
    simp [pairs, skelTape, batch, List.flatMap_map]
  have hPairMarks : (pairs.flatMap fun p : T × List T => List.replicate p.2.length (Cell.bit false) ++ [Cell.bit true]) =
      allMarks := by
    have hLenEq : ∀ as : List ExpandedSignedSplitCm.SignedAtom,
        (rowNarrowFrames c.probes as).length = (narrowSlots c.probes.base c.probes.wideBase as).length := by
      intro as; induction as with
      | nil => rfl
      | cons a as iha =>
        by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
        · simp [rowNarrowFrames, narrowSlots, h, iha]
        · simp [rowNarrowFrames, narrowSlots, h, iha]
    simp only [pairs, allMarks, rowNarrowMarks, List.flatMap_map]
    congr 1; funext r; simp [hLenEq]
  have hPairRep : BitTape.output w (replyRows 0 (pairs.flatMap Prod.snd)) = repTape := by
    simp only [pairs, repTape, repRows, allSlots, List.flatMap_map]
    rw [attach_all_rows rows 0]
  have hPairOut : batch (fun p : T × List T => .pair p.1 (listTree id p.2)) pairs = bundTape := by
    simp [pairs, bundTape, bundledRow, batch, List.flatMap_map]
  let s7e := ExpandedRadixRecoveryCm.overlay bndLink s7d (bundleBank [] [] [] [] bundTape)
  have h7e : (bndLink.subcall bundleBlock).Exec s7d s7e (bundlePrice w pairs) := by
    apply ExpandedRadixRecoveryCm.sub bndLink (fun i => .inr (.bnd i)) (fun _ => rfl)
      (by simpa only [hPairSkel, hPairMarks, hPairRep, hPairOut] using bundle_exec w pairs)
    intro i; cases i
    · change skelTape = s7d (.inr (.bnd .skelSrc))
      dsimp only [s7d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; simp [s7b]
    · change allMarks = s7d (.inr (.bnd .cntSrc))
      dsimp only [s7d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]; simp [s7c]
    · simp [s7d, bundleBank]
    · change [] = s7d (.inr (.bnd .rev))
      dsimp only [s7d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl
    · change [] = s7d (.inr (.bnd .out))
      dsimp only [s7d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl
  let s7 := Function.update (Function.update s7e (.inr (.bnd .out)) []) (.inr (.walk .src)) bundTape
  have h7f : (Block.move (.inr (.bnd .out)) (.inr (.walk .src)) (by nofun)).Exec s7e s7 (4 * bundTape.length + 7) :=
    move_upd (.inr (.bnd .out)) (.inr (.walk .src)) (by nofun) s7e bundTape
      (ExpandedRadixRecoveryCm.overlay_at bndLink s7d _ (i := .out) rfl)
      (by
        dsimp only [s7e]; rw [bnd_off _ _ _ (by intro _; nofun)]
        dsimp only [s7d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl)
  have hS7 : step7LookupAndBundle.Exec s6 s7 _ := ((((h7a.seq h7b).seq h7c).seq h7d).seq h7e).seq h7f
  have hs7_port : ∀ p : Port, s7 (.inl p) = if p = expandedPort then [] else sPre p := by
    intro p
    dsimp only [s7]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
    dsimp only [s7e]; rw [bnd_off _ _ _ (by intro _; nofun)]
    dsimp only [s7d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
    dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
    dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
    dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl
  have hs7_smallCtx : s7 (.inr pSmallCtx) = tape (smallCtx c.probes) := by
    dsimp only [s7]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
    dsimp only [s7e]; rw [bnd_off _ _ _ (by intro _; nofun)]
    dsimp only [s7d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
    dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 6))]
    dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (tmp_ne (by decide : (3 : Fin 8) ≠ 0))]
    dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl
  have hs7_walk : ∀ j : Walk.Port, s7 (.inr (.walk j)) = if j = .src then bundTape else [] := by
    intro j
    cases j with
    | src => simp [s7]
    | _ =>
      dsimp only [s7]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7e]; rw [bnd_off _ _ _ (by intro _; nofun)]
      dsimp only [s7d]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7c]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7b]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      dsimp only [s7a]; rw [lkp_off _ _ _ (by intro _; nofun)]; rfl
  -- Step 8: Pass 5 (`fastParityProgram`) + flush to `expandedPort`
  let s8a := Function.update (Function.update s7 (.inr pSmallCtx) []) (.inr (.walk .ctx)) (tape (smallCtx c.probes))
  have h8a : (Block.move (.inr pSmallCtx) (.inr (.walk .ctx)) (by nofun)).Exec s7 s8a
      (4 * width (smallCtx c.probes) + 7) := by
    simpa only [TreeIO.tape_len] using move_upd (.inr pSmallCtx) (.inr (.walk .ctx)) (by nofun) s7
      (tape (smallCtx c.probes)) hs7_smallCtx (by simp [hs7_walk])
  have hVisitsCap : ∀ r ∈ rows, fastParityRowVisits r ≤ capRowVisits B :=
    fun r hr => (hVisits r hr).trans hVisLe
  have hR5 := walk_fastParity_rounds rows B.skelW B.arcW B.atomCap B.expFrameW (capSmallCtxW B) (capRowVisits B)
    hRowSkelW hArcW hRowAtoms hRowExpW hSmallCtxW hVisitsCap
  let s8b := ExpandedRadixRecoveryCm.overlay walkLink s8a (Walk.place expStream (smallCtx c.probes) [])
  have h8b : (walkLink.subcall (Walk.block fastParityProgram)).Exec s8a s8b
      (Walk.price fastParityProgram (capM5 B) rows.length) := by
    apply ExpandedRadixRecoveryCm.sub walkLink (fun i => .inr (.walk i)) (fun _ => rfl)
      (by simpa only [capM5, expStream] using Walk.Rounds.exec hR5)
    intro i; cases i
    · change bundTape = s8a (.inr (.walk .src))
      dsimp only [s8a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      exact (hs7_walk .src).symm
    · simp [s8a, Walk.place, Walk.bank]
    · change [] = s8a (.inr (.walk .out))
      dsimp only [s8a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      exact (hs7_walk .out).symm
    · change [] = s8a (.inr (.walk .tmp))
      dsimp only [s8a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      exact (hs7_walk .tmp).symm
    · change [] = s8a (.inr (.walk .flag))
      dsimp only [s8a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      exact (hs7_walk .flag).symm
  let s8 := Function.update (Function.update s8b (.inr (.walk .src)) []) (.inl expandedPort) expStream.reverse
  have h8c : ((flushLink (.inr (.walk .src)) (.inl expandedPort) (by nofun)).subcall
      PrivateRowChronologyCm.flush).Exec s8b s8 (expStream.length + 1) := by
    have hSrc : s8b (.inr (.walk .src)) = expStream.reverse.reverse := by
      rw [List.reverse_reverse]
      exact ExpandedRadixRecoveryCm.overlay_at walkLink s8a _ (i := .src) rfl
    have hExp0 : s8b (.inl expandedPort) = [] := by
      dsimp only [s8b]; rw [walk_off _ _ _ (by intro _; nofun)]
      dsimp only [s8a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
      simp [hs7_port]
    simpa only [List.append_nil, List.length_reverse] using
      flushLink_exec (.inr (.walk .src)) (.inl expandedPort) (by nofun) s8b expStream.reverse [] hSrc hExp0
  have hS8 : step8Pass5AndWrite.Exec s7 s8 _ := (h8a.seq h8b).seq h8c
  -- Combine all 8 steps + Sweep!
  have hWork0 := ((((((hS1.seq hS2).seq hS3).seq hS4).seq hS5).seq hS6).seq hS7).seq hS8
  obtain ⟨wActual, hWork, hwDef⟩ : ∃ wA, postPeelWork.Exec s0 s8 wA ∧ wA = _ := ⟨_, hWork0, rfl⟩
  have hSweep : (Sweep.program keepPort).Exec s8 (Sweep.retain keepPort s8) (wActual + 1) := by
    apply Sweep.exec keepPort s8 wActual
    intro i hi
    cases i with
    | inl _ => simp [keepPort] at hi
    | inr sc =>
      have hLen := hWork.length (.inr sc)
      simpa only [s0, Block.fill, List.length_nil, Nat.zero_add] using hLen
  have hRetainEq : Sweep.retain keepPort s8 =
      Block.fill Scratch (Function.update sPre expandedPort expStream.reverse) := by
    funext q
    cases q with
    | inr sc => simp [Sweep.retain, keepPort, Block.fill]
    | inl p =>
      simp only [Sweep.retain, keepPort, ite_true, Block.fill]
      by_cases hp : p = expandedPort
      · subst hp; simp [s8]
      · dsimp only [s8]
        rw [Function.update_of_ne (show (Sum.inl p : Full) ≠ .inl expandedPort from fun h => hp (Sum.inl.inj h)),
          Function.update_of_ne (by nofun)]
        dsimp only [s8b]; rw [walk_off _ _ _ (by intro _; nofun)]
        dsimp only [s8a]; rw [Function.update_of_ne (by nofun), Function.update_of_ne (by nofun)]
        simp [hs7_port, hp]
  have hHide : postPeelBlock.Exec sPre (Function.update sPre expandedPort expStream.reverse)
      (wActual + 1 + (wActual + 1)) := by
    have hRun := hWork.seq hSweep
    rw [hRetainEq] at hRun
    exact BitTape.Mod.Mount.hide_exec (P := postPeelWork.seq (Sweep.program keepPort)) hRun
  -- Bound `wActual ≤ capPostPeelWork B`
  have hOutputLen : ∀ xs : List BitTape.Row, BitTape.Lookup.TableFit w B.arcW xs →
      (BitTape.output w xs).length ≤ xs.length * (w + B.arcW + 3) := by
    intro xs hxs
    induction xs with
    | nil => simp [BitTape.output, BitTape.block]
    | cons x xs ih =>
      have h1 := (hxs x List.mem_cons_self).2
      have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      simp only [BitTape.output, BitTape.block, List.flatMap_cons, List.length_append,
        BitTape.length_stage, List.length_cons, Nat.add_mul, one_mul] at h2 ⊢
      omega
  have hTableL : tableTape.length ≤ B.arcLen * (capW B + B.arcW + 3) := by
    have h1 := hOutputLen (archiveTable c.probes.archive) hTableFit
    have hLenT : (archiveTable c.probes.archive).length = arcLen := by simp [archiveTable, arcLen]
    rw [hLenT] at h1
    exact h1.trans (Nat.mul_le_mul hArcLen (by omega))
  have hReqsL : reqsTape.length ≤ capQ B * (2 * capW B + 3) := by
    rw [BitTape.Lookup.requests_length, List.length_zipIdx]
    exact Nat.mul_le_mul hQLe (by omega)
  have hRepL : repTape.length ≤ capQ B * (capW B + B.arcW + 3) := by
    have hReqFit : BitTape.Lookup.RequestFit w (allSlots.zipIdx 0) := by
      intro e he
      have hBnd := BitTape.Lookup.zip_ticket_bounds he
      exact ⟨hKeysFit e.1 hBnd.1, by omega⟩
    have hRepFit : BitTape.Lookup.TableFit w B.arcW repRows :=
      BitTape.Lookup.attach_fit hReqFit hTableFit
    have hRepLen : repRows.length ≤ qLen := by
      simpa [repRows, qLen] using BitTape.Lookup.attach_length (allSlots.zipIdx 0) (archiveTable c.probes.archive)
    exact (hOutputLen repRows hRepFit).trans (Nat.mul_le_mul (hRepLen.trans hQLe) (by omega))
  have hBundL : bundTape.length ≤ B.retCount * (B.skelW + B.atomCap * (B.arcW + 2) + 3) := by
    have hEach : ∀ r ∈ rows, width (bundledRow r) ≤ B.skelW + B.atomCap * (B.arcW + 2) + 2 := by
      intro r hr
      have hSk := hRowSkelW r hr
      have hAt := hRowAtoms r hr
      have hAux : ∀ ls : List ExpandedSignedSplitCm.SignedAtom,
          width (listTree id (rowNarrowFrames c.probes ls)) ≤ ls.length * (B.arcW + 2) + 1 := by
        intro ls; induction ls with
        | nil => simp [rowNarrowFrames, listTree, TreeIO.nil_width]
        | cons a ls ih =>
          by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
          · simp only [rowNarrowFrames, h, ↓reduceIte, listTree, List.foldr_cons, id_eq,
              TreeIO.pair_width, List.length_cons, Nat.add_mul, one_mul] at ih ⊢
            have hFW : width ((c.probes.archive[a.1.ordinal - c.probes.base]?).map
                CorrectedPublicLowerDemandCm.frame |>.getD .nil) ≤ B.arcW + 1 := by
              cases hget : c.probes.archive[a.1.ordinal - c.probes.base]? with
              | none => simp [TreeIO.nil_width]
              | some pub =>
                simp only [Option.map_some, Option.getD_some]
                have := hArcW pub (List.mem_of_getElem? hget)
                omega
            omega
          · simp only [rowNarrowFrames, h, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_mul, one_mul]
            omega
      have hL : width (listTree id (rowNarrowFrames c.probes (ExpandedSignedSplitCm.atomPart (result r).entries))) ≤
          B.atomCap * (B.arcW + 2) + 1 :=
        (hAux (ExpandedSignedSplitCm.atomPart (result r).entries)).trans
          (by have := Nat.mul_le_mul_right (B.arcW + 2) hAt; omega)
      simp only [bundledRow, TreeIO.pair_width]; omega
    exact (batch_width_le bundledRow rows _ hEach).trans (Nat.mul_le_mul_right _ hRet)
  have hBundCost : bundlePrice w pairs ≤
      B.retCount * (B.skelW + 4 + B.atomCap * (capW B + B.arcW + 5)) +
        B.retCount * (B.skelW + B.atomCap * (B.arcW + 2) + 3) + 2 := by
    have hSum : (pairs.map fun p : T × List T => width p.1 + 4 + (p.2.map fun a : T => w + width a + 4).sum).sum ≤
        rows.length * (B.skelW + 4 + B.atomCap * (capW B + B.arcW + 5)) := by
      have hAux : ∀ rs : List (Ready (N := N) c field report limit),
          (∀ r ∈ rs, width (rowSkeleton r) ≤ B.skelW) →
          (∀ r ∈ rs, (ExpandedSignedSplitCm.atomPart (result r).entries).length ≤ B.atomCap) →
          ((rs.map fun r => (rowSkeleton r, rowNarrowFrames c.probes
              (ExpandedSignedSplitCm.atomPart (result r).entries))).map
            fun p : T × List T => width p.1 + 4 + (p.2.map fun a : T => w + width a + 4).sum).sum ≤
          rs.length * (B.skelW + 4 + B.atomCap * (capW B + B.arcW + 5)) := by
        intro rs hS hA
        induction rs with
        | nil => simp
        | cons r rs ih =>
          have h1 := hS r List.mem_cons_self
          have h2 := hA r List.mem_cons_self
          have h3 := ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)) (fun x hx => hA x (List.mem_cons_of_mem _ hx))
          have hIn : ∀ ls : List ExpandedSignedSplitCm.SignedAtom,
              ((rowNarrowFrames c.probes ls).map fun a : T => w + width a + 4).sum ≤
                ls.length * (capW B + B.arcW + 5) := by
            intro ls; induction ls with
            | nil => simp [rowNarrowFrames]
            | cons a ls ihl =>
              by_cases h : isNarrowOrd c.probes.base c.probes.wideBase a.1.ordinal
              · simp only [rowNarrowFrames, h, ↓reduceIte, List.map_cons, List.sum_cons,
                  List.length_cons, Nat.add_mul, one_mul]
                have hFW : width ((c.probes.archive[a.1.ordinal - c.probes.base]?).map
                    CorrectedPublicLowerDemandCm.frame |>.getD .nil) ≤ B.arcW + 1 := by
                  cases hget : c.probes.archive[a.1.ordinal - c.probes.base]? with
                  | none => simp [TreeIO.nil_width]
                  | some pub =>
                    simp only [Option.map_some, Option.getD_some]
                    have := hArcW pub (List.mem_of_getElem? hget)
                    omega
                omega
              · simp only [rowNarrowFrames, h, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_mul, one_mul]
                omega
          have hIn2 := (hIn _).trans (Nat.mul_le_mul_right _ h2)
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at h3 ⊢
          omega
      exact hAux rows hRowSkelW hRowAtoms
    simp only [bundlePrice, hPairOut]
    have hMul := Nat.mul_le_mul_right (B.skelW + 4 + B.atomCap * (capW B + B.arcW + 5)) hRet
    omega
  have hCompWBill : TreeIO.bill computeWProgram wArg (num w) false (200 * (w + 1) ^ 2) ≤
      TreeIO.cubic computeWProgram
        (40 * ((capOrdersW B + 4 * (capQ B).size + 2) + 4 * B.arcLen.size + 2) +
          40 * (4 * (capW B).size + 1) + 200 * (capW B + 1) ^ 2 + 40) := by
    have hArcW0 : width (num arcLen) ≤ 4 * B.arcLen.size + 1 :=
      (width_num_bounds arcLen).2.trans (by have := Nat.size_le_size hArcLen; dsimp only [arcLen]; omega)
    have hQSz0 : width (num qLen) ≤ 4 * (capQ B).size + 1 :=
      (width_num_bounds qLen).2.trans (by have := Nat.size_le_size hQLe; omega)
    have hSq : (w + 1) ^ 2 ≤ (capW B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    simp only [wArg, TreeIO.pair_width]; omega
  have hLkpPrice : BitTape.Lookup.price w B.arcW qLen arcLen ≤
      BitTape.Lookup.price (capW B) B.arcW (capQ B) B.arcLen := by
    unfold BitTape.Lookup.price BitTape.Lookup.sortRequests BitTape.Lookup.sortReplies
    gcongr
  have hWP1 : Walk.price marksAndCountProgram M1 rows.length ≤
      Walk.price marksAndCountProgram (capM1 B) B.retCount :=
    walk_price_mono _ hM1Le hRet
  have hWP2 : Walk.price countArchiveProgram (capM2 B) arcLen ≤
      Walk.price countArchiveProgram (capM2 B) B.arcLen :=
    walk_price_mono _ le_rfl hArcLen
  have hWP3 : Walk.price formatTableProgram M3 arcLen ≤
      Walk.price formatTableProgram (capM3 B) B.arcLen :=
    walk_price_mono _ hM3Le hArcLen
  have hWP4 : Walk.price requestsProgram M4 rows.length ≤
      Walk.price requestsProgram (capM4 B) B.retCount :=
    walk_price_mono _ hM4Le hRet
  have hWP5 : Walk.price fastParityProgram (capM5 B) rows.length ≤
      Walk.price fastParityProgram (capM5 B) B.retCount :=
    walk_price_mono _ le_rfl hRet
  have hWActual : wActual ≤ capPostPeelWork B := by
    have hArcSz : width (num arcLen) ≤ 4 * B.arcLen.size + 1 :=
      (width_num_bounds arcLen).2.trans (by have := Nat.size_le_size hArcLen; dsimp only [arcLen]; omega)
    have hQSz : width (num qLen) ≤ 4 * (capQ B).size + 1 :=
      (width_num_bounds qLen).2.trans (by have := Nat.size_le_size hQLe; omega)
    rw [hwDef]
    simp only [capPostPeelWork, TreeTapePairCm.fee, cfg, TreeIO.pair_width]
    omega
  exact ⟨wActual + 1 + (wActual + 1), hHide, by omega⟩

private theorem postPeel_exec {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident)
    (ctx : T) (lo hi : ℕ) (report : List Bool) (original : List (ReachedRow N))
    (rows : List (Ready (N := N) c field report limit)) (B : LedgersBounds)
    (hFit : LedgersFit c ctx lo hi report original rows B)
    (sPre : Store Port Cell)
    (hExp : sPre expandedPort = (batch rowSkeleton rows).reverse)
    (hRes : sPre residentPort = tape c.probes.tree) :
    ∃ paid, postPeelBlock.Exec sPre
      (Function.update sPre expandedPort (stream (rows.map Ready.expanded)).reverse) paid ∧
      paid ≤ 2 * capPostPeelWork B + 2 := by
  have hVisits : ∀ r ∈ rows, fastParityRowVisits r ≤ capRowVisits B := by
    intro r hr
    have hFl := fastFlagsCost_le r B.ordCap B.mixedCostMax B.mixedStepsMax B.maxFlagLen B.atomExpCap
      hFit.mixedCost (hFit.rowAtomMeta r hr) (hFit.rowMounted r hr) (hFit.rowNarrow r hr)
    have hRat := fastRatAppendFee_le (ExpandedSignedSplitCm.rationalPart (result r).entries)
      B.ratKeyCap B.ratExpCap (hFit.rowRatMeta r hr)
    have hAt := hFit.rowAtoms r hr
    have hRt := hFit.rowRats r hr
    have hEF := hFit.rowExpFrameW r hr
    have hB1 := hFit.baseSz; have hB2 := hFit.wideBaseSz
    have hMulFl : (ExpandedSignedSplitCm.atomPart (result r).entries).length *
        (85 * (c.probes.base.size + c.probes.wideBase.size + B.ordCap + 1) +
          (B.mixedCostMax + B.mixedStepsMax + 525 * B.atomExpCap + 120) + 22 * B.maxFlagLen + 100) ≤
        B.atomCap * (85 * (B.baseSz + B.wideBaseSz + B.ordCap + 1) +
          (B.mixedCostMax + B.mixedStepsMax + 525 * B.atomExpCap + 120) + 22 * B.maxFlagLen + 100) :=
      Nat.mul_le_mul hAt (by omega)
    have hMulRt : (ExpandedSignedSplitCm.rationalPart (result r).entries).length *
        (B.ratKeyCap + 525 * B.ratExpCap + 110) ≤
        B.ratEntries * (B.ratKeyCap + 525 * B.ratExpCap + 110) :=
      Nat.mul_le_mul_right _ hRt
    simp only [fastParityRowVisits, capRowVisits]
    omega
  exact postPeel_exec_raw c ctx lo hi report original rows B (capRowVisits B)
    hFit.retCount hFit.baseSz hFit.wideBaseSz hFit.wideBase hFit.arcLen hFit.arcW hFit.mixedTreeW
    hFit.rowSkelW hFit.rowAtoms (fun r hr a ha => (hFit.rowAtomMeta r hr a ha).1)
    hFit.rowExpFrameW hVisits le_rfl sPre hExp hRes

theorem trace {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (rows : List (Ready (N:=N) c field report limit))
    (guard : c.erasure WidePeelFromErasureCm.latchSource=latch (missed report))
    (prior : List Cell) :
    ∃ paid, ExpandedFrameWalkCm.Trace ArchivedMixedMainCm.block ctx
      (rows.map (Ready.raw lo hi)) (rows.map Ready.expanded) (work c prior)
      (work c ((PostPeelSignedArchiveCm.stream (rows.map result)).reverse++prior)) paid := by
  induction rows generalizing prior with
  | nil => exact ⟨0,.done _⟩
  | cons r tail ih =>
    let extra := (segment (PostPeelSignedArchiveCm.frame (result r))).reverse
    obtain ⟨paid, ran⟩ := ArchivedMixedMainCm.run c ctx field lo hi r.source r.signed r.valid
      report guard r.fits r.reached r.width r.bounded prior
    obtain ⟨later, next⟩ := ih (extra++prior)
    have walked := ExpandedFrameWalkCm.Trace.next ran next
    exact ⟨_,by simpa only [PostPeelSignedArchiveCm.stream,batch,List.map_cons,List.flatMap_cons,
      List.reverse_append,List.append_assoc,extra,Ready.raw,Ready.expanded,work] using walked⟩

theorem produced_with_origin_fast {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (original : List (ReachedRow N)) (clean : List Bool)
    (rows : List (Ready (N := N) c field report limit)) (B : LedgersBounds)
    (hFit : LedgersFit c ctx lo hi report original rows B)
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (signedTape : Store InitialMainSignedLedgerCm.Port Cell)
    (size : original.length = clean.length)
    (measured : c.erasure WideQualifiedMaskCm.maskPort = bits clean)
    (kept : rows.map Ready.source = DescendantExpandedSparseCm.selected original clean)
    (signed : signedTape CappedPrivateDescendantBatchCm.descendantPort =
      (batch (ReachedRow.output field lo hi) original).reverse) :
    let initial := QualifiedRetainedMainCm.bank c.erasure signedTape (CompletedPrivatePrefixCm.bank [] [] [] 0)
    let start := bank initial (fun _ => []) (ExpandedFrameWalkCm.bank (place ctx [] []) (work c [])) []
    ∃ (done : Store Port Cell) (spent : ℕ), block.Exec start done [] spent ∧
      spent ≤ ledgersWorkCap B ∧
      done expandedPort = (stream (rows.map Ready.expanded)).reverse ∧
      done signedPort = (PostPeelSignedArchiveCm.stream (rows.map result)).reverse ∧
      done countPort = Compact.bin (clean.count true) ∧
      done (.inl (.inl QualifiedRetainedMainCm.outputPort)) = (batch (Ready.raw lo hi) rows).reverse := by
  intro initial start
  obtain ⟨selection, tapeSel, count⟩ := QualifiedRetainedMainCm.mounted c.erasure signedTape original clean
    field lo hi size signed measured
  let entries := (original.map (ReachedRow.output field lo hi)).zip clean
  let retained := QualifiedRetainedMainCm.bank c.erasure signedTape (RetainedSignedMainFramesCm.output entries)
  have filtered : RetainedSignedMainFramesCm.retained entries = rows.map (Ready.raw lo hi) := by
    change DescendantExpandedSparseCm.selected (original.map (ReachedRow.output field lo hi)) clean = _
    rw [selected_map, ← kept, List.map_map]
    rfl
  let raw := batch id (rows.map (Ready.raw lo hi))
  have selected : retained QualifiedRetainedMainCm.outputPort = raw.reverse := by
    change retained QualifiedRetainedMainCm.outputPort =
      (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.retained entries)).reverse at tapeSel
    rw [tapeSel, filtered]
    simp [raw, RetainedSignedMainFramesCm.framed]
  let setup (src frames archive : List Cell) :=
    bank retained (fun _ => []) (ExpandedFrameWalkCm.bank (place ctx src frames) (work c archive)) []
  have select := selectLink.drawRun selection (m := start) (s := setup [] [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_|_)|(_|u)) h
      · cases h
      · rfl
      · rfl
      · cases u; rfl)
  have load := mounted (Work := Work) retainedSource (by nofun) retained (fun _ => []) ctx [] [] raw
    (work c []) selected
  rw [List.append_nil] at load
  have walk := peelSkel_walk_exec c ctx lo hi report rows guard [] []
  simp only [List.append_nil] at walk
  let skelRev := (batch rowSkeleton rows).reverse
  let exactSigned := (PostPeelSignedArchiveCm.stream (rows.map result)).reverse
  have hRawEq : batch (Ready.raw lo hi) rows = raw := by
    simp [raw, batch, List.flatMap_map]
  rw [hRawEq] at walk
  have peelStep := machineLink.subrun walk (m := setup raw [] []) (s := setup [] skelRev exactSigned)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|u)) h
      · rfl
      · cases h
      · cases u; rfl)
  obtain ⟨postPaid, hPost, hPostLe⟩ := postPeel_exec c ctx lo hi report original rows B hFit
    (setup [] skelRev exactSigned) rfl rfl
  let done := Function.update (setup [] skelRev exactSigned) expandedPort
    (stream (rows.map Ready.expanded)).reverse
  have hAll : block.Exec start done [] _ :=
    select.seq (((load.seq peelStep).seq hPost).draw)
  have hSelFee := qualified_fee_le original clean field lo hi B.origCount B.rawW size hFit.origCount hFit.origRawW
  have hMountFee : FullExpandedFrameLedgerCm.mountFee raw ≤ capMountFee B := by
    have hRawL : raw.length ≤ B.retCount * (B.rawW + 1) := by
      rw [← hRawEq]
      exact (batch_width_le _ rows B.rawW hFit.rowRawW).trans (Nat.mul_le_mul_right _ hFit.retCount)
    simp only [FullExpandedFrameLedgerCm.mountFee, capMountFee]
    omega
  have hPeelFee := peelAllRowsFee_le hFit
  have hTotalLe : QualifiedRetainedMainCm.fee entries + 1 +
      ((FullExpandedFrameLedgerCm.mountFee raw + 1 + (peelAllRowsFee lo hi ctx rows + 1)) + 1 + postPaid) ≤
      ledgersWorkCap B := by
    dsimp only [entries]
    simp only [ledgersWorkCap, capSelectFee]
    omega
  have hExpOut : done expandedPort = (stream (rows.map Ready.expanded)).reverse := by simp [done]
  have hSigOut : done signedPort = exactSigned := by
    have hNe : signedPort ≠ expandedPort := by nofun
    simp [done, hNe]; rfl
  have hCntOut : done countPort = Compact.bin (clean.count true) := by
    have hNe : countPort ≠ expandedPort := by nofun
    simp only [done, Function.update_of_ne hNe]
    exact count
  have hSrcOut : done (.inl (.inl QualifiedRetainedMainCm.outputPort)) = (batch (Ready.raw lo hi) rows).reverse := by
    have hNe : (Sum.inl (.inl QualifiedRetainedMainCm.outputPort) : Port) ≠ expandedPort := by nofun
    simpa [done, hNe, setup, bank, raw, batch, List.flatMap_map] using selected
  exact ⟨done, _, hAll, hTotalLe, hExpOut, hSigOut, hCntOut, hSrcOut⟩

private theorem foldr_max_ge {α : Type} (f : α → ℕ) (xs : List α) {x : α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).foldr max 0 := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact le_max_left _ _
    · exact (ih hy).trans (le_max_right _ _)

theorem produced_with_origin {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (original : List (ReachedRow N)) (clean : List Bool)
    (rows : List (Ready (N:=N) c field report limit))
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (signedTape : Store InitialMainSignedLedgerCm.Port Cell)
    (size : original.length=clean.length)
    (measured : c.erasure WideQualifiedMaskCm.maskPort = bits clean)
    (kept : rows.map Ready.source = DescendantExpandedSparseCm.selected original clean)
    (signed : signedTape CappedPrivateDescendantBatchCm.descendantPort =
      (batch (ReachedRow.output field lo hi) original).reverse) :
    let initial := QualifiedRetainedMainCm.bank c.erasure signedTape (CompletedPrivatePrefixCm.bank [] [] [] 0)
    let start := bank initial (fun _=>[]) (ExpandedFrameWalkCm.bank (place ctx [] []) (work c [])) []
    ∃ (done : Store Port Cell) (spent : ℕ), block.Exec start done [] spent ∧
      done expandedPort = (stream (rows.map Ready.expanded)).reverse ∧
      done signedPort = (PostPeelSignedArchiveCm.stream (rows.map result)).reverse ∧
      done countPort = Compact.bin (clean.count true) ∧
      done (.inl (.inl QualifiedRetainedMainCm.outputPort)) = (batch (Ready.raw lo hi) rows).reverse := by
  intro initial start
  obtain ⟨selection, tapeSel, count⟩ := QualifiedRetainedMainCm.mounted c.erasure signedTape original clean
    field lo hi size signed measured
  let entries := (original.map (ReachedRow.output field lo hi)).zip clean
  let retained := QualifiedRetainedMainCm.bank c.erasure signedTape (RetainedSignedMainFramesCm.output entries)
  have filtered : RetainedSignedMainFramesCm.retained entries = rows.map (Ready.raw lo hi) := by
    change DescendantExpandedSparseCm.selected (original.map (ReachedRow.output field lo hi)) clean = _
    rw [selected_map, ← kept, List.map_map]
    rfl
  let raw := batch id (rows.map (Ready.raw lo hi))
  have selected : retained QualifiedRetainedMainCm.outputPort = raw.reverse := by
    change retained QualifiedRetainedMainCm.outputPort =
      (RetainedSignedMainFramesCm.framed (RetainedSignedMainFramesCm.retained entries)).reverse at tapeSel
    rw [tapeSel, filtered]
    simp [raw, RetainedSignedMainFramesCm.framed]
  let setup (src frames archive : List Cell) :=
    bank retained (fun _ => []) (ExpandedFrameWalkCm.bank (place ctx src frames) (work c archive)) []
  have select := selectLink.drawRun selection (m := start) (s := setup [] [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_|_)|(_|u)) h
      · cases h
      · rfl
      · rfl
      · cases u; rfl)
  have load := mounted (Work := Work) retainedSource (by nofun) retained (fun _ => []) ctx [] [] raw
    (work c []) selected
  rw [List.append_nil] at load
  have walk := peelSkel_walk_exec c ctx lo hi report rows guard [] []
  simp only [List.append_nil] at walk
  let skelRev := (batch rowSkeleton rows).reverse
  let exactSigned := (PostPeelSignedArchiveCm.stream (rows.map result)).reverse
  have hRawEq : batch (Ready.raw lo hi) rows = raw := by
    simp [raw, batch, List.flatMap_map]
  rw [hRawEq] at walk
  have peelStep := machineLink.subrun walk (m := setup raw [] []) (s := setup [] skelRev exactSigned)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|(_|u)) h
      · rfl
      · cases h
      · cases u; rfl)
  let visMax := (rows.map fastParityRowVisits).foldr max 0
  let B0 : LedgersBounds := {
    origCount := original.length
    retCount := rows.length
    rawW := 0
    ctxW := 0
    jobW := 0
    outW := 0
    oidW := 0
    skelW := (rows.map fun r => width (rowSkeleton r)).foldr max 0
    wideLen := 0
    narrowLen := 0
    wideCells := 0
    narrowCells := 0
    peelLimit := 0
    reportLen := 0
    outEntries := 0
    atomCap := (rows.map fun r => (ExpandedSignedSplitCm.atomPart (result r).entries).length).foldr max 0
    ratEntries := 0
    ordCap := ((rows.flatMap fun r => ExpandedSignedSplitCm.atomPart (result r).entries).map
      fun a => a.1.ordinal.size).foldr max 0
    atomExpCap := 0
    ratKeyCap := 0
    ratExpCap := 0
    baseSz := c.probes.base.size
    wideBaseSz := c.probes.wideBase.size
    wideBase := c.probes.wideBase
    arcLen := c.probes.archive.length
    arcW := (c.probes.archive.map fun x => width (CorrectedPublicLowerDemandCm.frame x)).foldr max 0
    mixedTreeW := width c.probes.mixed.tree
    mixedCostMax := 0
    mixedStepsMax := 0
    maxFlagLen := 0
    expFrameW := max ((rows.map fun r => width (ExpandedLedgerSurveyCm.frame (Ready.expanded r))).foldr max 0) visMax
  }
  have hVisLe : visMax ≤ capRowVisits B0 := by
    simp only [capRowVisits, B0]
    have : visMax ≤ max ((rows.map fun r => width (ExpandedLedgerSurveyCm.frame (Ready.expanded r))).foldr max 0) visMax :=
      le_max_right _ _
    omega
  obtain ⟨postPaid, hPost, _⟩ := postPeel_exec_raw c ctx lo hi report original rows B0 visMax
    le_rfl le_rfl le_rfl le_rfl le_rfl
    (fun x hx => foldr_max_ge (fun y => width (CorrectedPublicLowerDemandCm.frame y)) c.probes.archive hx)
    le_rfl
    (fun r hr => foldr_max_ge (fun x => width (rowSkeleton x)) rows hr)
    (fun r hr => foldr_max_ge (fun x => (ExpandedSignedSplitCm.atomPart (result x).entries).length) rows hr)
    (fun r hr a ha => foldr_max_ge (fun y : ExpandedSignedSplitCm.SignedAtom => y.1.ordinal.size)
      (rows.flatMap fun x => ExpandedSignedSplitCm.atomPart (result x).entries)
      (List.mem_flatMap.mpr ⟨r, hr, ha⟩))
    (fun r hr => (foldr_max_ge (fun x => width (ExpandedLedgerSurveyCm.frame (Ready.expanded x))) rows hr).trans
      (le_max_left _ _))
    (fun r hr => foldr_max_ge fastParityRowVisits rows hr)
    hVisLe (setup [] skelRev exactSigned) rfl rfl
  let done := Function.update (setup [] skelRev exactSigned) expandedPort
    (stream (rows.map Ready.expanded)).reverse
  have hAll : block.Exec start done [] _ :=
    select.seq (((load.seq peelStep).seq hPost).draw)
  have hExpOut : done expandedPort = (stream (rows.map Ready.expanded)).reverse := by simp [done]
  have hSigOut : done signedPort = exactSigned := by
    have hNe : signedPort ≠ expandedPort := by nofun
    simp [done, hNe]; rfl
  have hCntOut : done countPort = Compact.bin (clean.count true) := by
    have hNe : countPort ≠ expandedPort := by nofun
    simp only [done, Function.update_of_ne hNe]
    exact count
  have hSrcOut : done (.inl (.inl QualifiedRetainedMainCm.outputPort)) = (batch (Ready.raw lo hi) rows).reverse := by
    have hNe : (Sum.inl (.inl QualifiedRetainedMainCm.outputPort) : Port) ≠ expandedPort := by nofun
    simpa [done, hNe, setup, bank, raw, batch, List.flatMap_map] using selected
  exact ⟨done, _, hAll, hExpOut, hSigOut, hCntOut, hSrcOut⟩

theorem produced {N field limit : ℕ} (c : MixedMainFrameCallbackCm.Resident) (ctx : T)
    (lo hi : ℕ) (report : List Bool) (original : List (ReachedRow N)) (clean : List Bool)
    (rows : List (Ready (N:=N) c field report limit))
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (signedTape : Store InitialMainSignedLedgerCm.Port Cell)
    (size : original.length=clean.length)
    (measured : c.erasure WideQualifiedMaskCm.maskPort = bits clean)
    (kept : rows.map Ready.source = DescendantExpandedSparseCm.selected original clean)
    (signed : signedTape CappedPrivateDescendantBatchCm.descendantPort =
      (batch (ReachedRow.output field lo hi) original).reverse) :
    let initial := QualifiedRetainedMainCm.bank c.erasure signedTape (CompletedPrivatePrefixCm.bank [] [] [] 0)
    let start := bank initial (fun _=>[]) (ExpandedFrameWalkCm.bank (place ctx [] []) (work c [])) []
    ∃ (done : Store Port Cell) (spent : ℕ), block.Exec start done [] spent ∧
      done expandedPort = (stream (rows.map Ready.expanded)).reverse ∧
      done signedPort = (PostPeelSignedArchiveCm.stream (rows.map result)).reverse ∧
      done countPort = Compact.bin (clean.count true) := by
  obtain ⟨done,spent,run,frames,archive,count,_⟩ :=
    produced_with_origin c ctx lo hi report original clean rows guard signedTape size measured kept signed
  exact ⟨done,spent,run,frames,archive,count⟩

theorem counts {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (rows : List (Ready (N:=N) c field report limit)) :
    (rows.map Ready.expanded).length = (rows.map result).length := by
  simp

/-! ### `Rate` Theorem for `ledgersWorkCap` -/

private theorem walk_price_rate_gen {X : ℕ → Type} {a b : ℝ} (p : T) {m n : Cost X}
    (hm : Rate a m) (hn : Rate b n) :
    Rate (b + 3 * a) (fun N x => Walk.price p (m N x) (n N x)) := by
  have ha : 0 ≤ a := hm.sign
  have hb : 0 ≤ b := hn.sign
  have h3a : a + (a + a) = 3 * a := by ring
  have hArg : Rate a (fun N x => 600 * (m N x + 1)) :=
    (Rate.c 600).left (hm.add ((Rate.c 1).widen ha))
  have hCub : Rate (3 * a) (fun N x => TreeIO.cubic p (600 * (m N x + 1))) :=
    (TreeIO.cubic_rate p hArg).widen (le_of_eq h3a)
  have hUnit : Rate (3 * a) (fun N x => Walk.unit p (m N x)) := by
    have h12 : Rate (3 * a) (fun N x => 12 * m N x) :=
      ((Rate.c 12).left hm).widen (by linarith)
    exact (hCub.add h12).add ((Rate.c 6).widen (by linarith))
  have hT1 : Rate (b + 3 * a) (fun N x => n N x * (Walk.unit p (m N x) + 2)) :=
    hn.mul (hUnit.add ((Rate.c 2).widen (by linarith)))
  have hT2 : Rate (b + 3 * a) (fun N x => n N x * m N x) :=
    (hn.mul hm).widen (by linarith)
  have hOne : Rate (b + 3 * a) (fun (_ : ℕ) (_ : X _) => 1) := (Rate.c (X := X) 1).widen (by linarith)
  unfold Walk.price
  exact ((hT1.add hOne).add hOne).add (hT2.add hOne)

theorem ledgersWorkCap_rate {X : ℕ → Type} (B : ∀ N, X N → LedgersBounds) (a b η : ℝ)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (h2b : 2 * b ≤ a) (hb3η : b + 3 * η ≤ a)
    (hOrig : Rate b (fun N x => (B N x).origCount))
    (hRet : Rate b (fun N x => (B N x).retCount))
    (hRawW : Rate 0 (fun N x => (B N x).rawW))
    (hCtxW : Rate η (fun N x => (B N x).ctxW))
    (hJobW : Rate 0 (fun N x => (B N x).jobW))
    (hOutW : Rate 0 (fun N x => (B N x).outW))
    (hOidW : Rate 0 (fun N x => (B N x).oidW))
    (hSkelW : Rate 0 (fun N x => (B N x).skelW))
    (hWideLen : Rate b (fun N x => (B N x).wideLen))
    (hNarLen : Rate b (fun N x => (B N x).narrowLen))
    (hWideCells : Rate b (fun N x => (B N x).wideCells))
    (hNarCells : Rate b (fun N x => (B N x).narrowCells))
    (hPeelLim : Rate 0 (fun N x => (B N x).peelLimit))
    (hRepLen : Rate 0 (fun N x => (B N x).reportLen))
    (hOutEnt : Rate 0 (fun N x => (B N x).outEntries))
    (hAtomCap : Rate 0 (fun N x => (B N x).atomCap))
    (hRatEnt : Rate 0 (fun N x => (B N x).ratEntries))
    (hOrdCap : Rate 0 (fun N x => (B N x).ordCap))
    (hAtomExp : Rate 0 (fun N x => (B N x).atomExpCap))
    (hRatKey : Rate 0 (fun N x => (B N x).ratKeyCap))
    (hRatExp : Rate 0 (fun N x => (B N x).ratExpCap))
    (hBaseSz : Rate 0 (fun N x => (B N x).baseSz))
    (hWideBaseSz : Rate 0 (fun N x => (B N x).wideBaseSz))
    (hWideBase : Rate b (fun N x => (B N x).wideBase))
    (hArcLen : Rate b (fun N x => (B N x).arcLen))
    (hArcW : Rate 0 (fun N x => (B N x).arcW))
    (hMixTreeW : Rate η (fun N x => (B N x).mixedTreeW))
    (hMixCost : Rate η (fun N x => (B N x).mixedCostMax))
    (hMixSteps : Rate η (fun N x => (B N x).mixedStepsMax))
    (hMaxFlag : Rate 0 (fun N x => (B N x).maxFlagLen))
    (hExpFrameW : Rate 0 (fun N x => (B N x).expFrameW)) :
    Rate a (fun N x => ledgersWorkCap (B N x)) := by
  have ha : 0 ≤ a := by linarith
  have hba : b ≤ a := by linarith
  have hηa : η ≤ a := by linarith
  have hQ : Rate b (fun N x => capQ (B N x)) := hRet.right hAtomCap
  have hQSz : Rate 0 (fun N x => (capQ (B N x)).size) := hQ.size
  have hArcSz : Rate 0 (fun N x => (B N x).arcLen.size) := hArcLen.size
  have hOrig1Sz : Rate 0 (fun N x => ((B N x).origCount + 1).size) :=
    (hOrig.add ((Rate.c 1).widen hb)).size
  have hW : Rate 0 (fun N x => capW (B N x)) :=
    (((hArcLen.add hQ).add hWideBase).add ((Rate.c 1).widen hb)).size
  have hWSz : Rate 0 (fun N x => (capW (B N x)).size) := hW.size
  have hOrdW : Rate 0 (fun N x => capOrdersW (B N x)) :=
    (((Rate.c 4).left hBaseSz).add ((Rate.c 4).left hWideBaseSz)).add (Rate.c 3)
  have hSmallCtxW : Rate η (fun N x => capSmallCtxW (B N x)) :=
    ((hOrdW.widen hη).add hMixTreeW).add ((Rate.c 1).widen hη)
  have hM1 : Rate 0 (fun N x => capM1 (B N x)) := by
    have hIn : Rate 0 (fun N x => 40 * (B N x).baseSz + 40 * (B N x).wideBaseSz + 15 * (capQ (B N x)).size + 180) :=
      ((((Rate.c 40).left hBaseSz).add ((Rate.c 40).left hWideBaseSz)).add
        ((Rate.c 15).left hQSz)).add (Rate.c 180)
    have h1 : Rate 0 (fun N x => 2 * ((B N x).atomCap * (40 * (B N x).baseSz + 40 * (B N x).wideBaseSz + 15 * (capQ (B N x)).size + 180))) :=
      (Rate.c 2).left (hAtomCap.left hIn)
    exact ((((h1.add hSkelW).add ((Rate.c 4).left hBaseSz)).add
      ((Rate.c 4).left hWideBaseSz)).add ((Rate.c 4).left hQSz)).add (Rate.c 90)
  have hM2 : Rate 0 (fun N x => capM2 (B N x)) :=
    (hArcW.add ((Rate.c 15).left hArcSz)).add (Rate.c 25)
  have hM3 : Rate 0 (fun N x => capM3 (B N x)) := by
    have hW1 : Rate 0 (fun N x => capW (B N x) * (15 * (capW (B N x)).size + 45)) :=
      hW.left (((Rate.c 15).left hWSz).add (Rate.c 45))
    exact ((((Rate.c 40).left hArcW).add hW1).add
      ((Rate.c 15).left hArcSz)).add (((Rate.c 4).left hWSz).add (Rate.c 90))
  have hM4 : Rate 0 (fun N x => capM4 (B N x)) := by
    have hW1 : Rate 0 (fun N x => capW (B N x) * (15 * (capW (B N x)).size + 45)) :=
      hW.left (((Rate.c 15).left hWSz).add (Rate.c 45))
    have hIn : Rate 0 (fun N x => 150 * (B N x).baseSz + 40 * (B N x).wideBaseSz + 15 * (B N x).ordCap +
        15 * (capQ (B N x)).size + 2 * (capW (B N x) * (15 * (capW (B N x)).size + 45)) + 300) :=
      ((((((Rate.c 150).left hBaseSz).add ((Rate.c 40).left hWideBaseSz)).add
        ((Rate.c 15).left hOrdCap)).add ((Rate.c 15).left hQSz)).add ((Rate.c 2).left hW1)).add (Rate.c 300)
    have h1 : Rate 0 (fun N x => 2 * ((B N x).atomCap * (150 * (B N x).baseSz + 40 * (B N x).wideBaseSz + 15 * (B N x).ordCap +
        15 * (capQ (B N x)).size + 2 * (capW (B N x) * (15 * (capW (B N x)).size + 45)) + 300))) :=
      (Rate.c 2).left (hAtomCap.left hIn)
    exact (((((h1.add hSkelW).add ((Rate.c 4).left hBaseSz)).add
      ((Rate.c 4).left hWideBaseSz)).add ((Rate.c 4).left hWSz)).add ((Rate.c 4).left hQSz)).add (Rate.c 90)
  have hRowVis : Rate η (fun N x => capRowVisits (B N x)) := by
    have hA1 : Rate 0 (fun N x => 85 * ((B N x).baseSz + (B N x).wideBaseSz + (B N x).ordCap + 1)) :=
      (Rate.c 85).left (((hBaseSz.add hWideBaseSz).add hOrdCap).add (Rate.c 1))
    have hA2 : Rate η (fun N x => (B N x).mixedCostMax + (B N x).mixedStepsMax + 525 * (B N x).atomExpCap + 120) := by
      have h3 : Rate 0 (fun N x => 525 * (B N x).atomExpCap + 120) :=
        ((Rate.c 525).left hAtomExp).add (Rate.c 120)
      exact ((hMixCost.add hMixSteps).add (h3.widen hη)).mono (Filter.Eventually.of_forall fun N x => by omega)
    have hA3 : Rate 0 (fun N x => 22 * (B N x).maxFlagLen + 100) :=
      ((Rate.c 22).left hMaxFlag).add (Rate.c 100)
    have hFl : Rate η (fun N x => (B N x).atomCap * (85 * ((B N x).baseSz + (B N x).wideBaseSz + (B N x).ordCap + 1) +
        ((B N x).mixedCostMax + (B N x).mixedStepsMax + 525 * (B N x).atomExpCap + 120) + 22 * (B N x).maxFlagLen + 100) + 12) := by
      have hSum := ((hA1.widen hη).add hA2).add (hA3.widen hη)
      exact (hAtomCap.left hSum).add ((Rate.c 12).widen hη)
    have hRt : Rate 0 (fun N x => (B N x).ratEntries * ((B N x).ratKeyCap + 525 * (B N x).ratExpCap + 110) + 10) := by
      have hIn : Rate 0 (fun N x => (B N x).ratKeyCap + 525 * (B N x).ratExpCap + 110) :=
        (hRatKey.add ((Rate.c 525).left hRatExp)).add (Rate.c 110)
      exact (hRatEnt.left hIn).add (Rate.c 10)
    have hTail : Rate 0 (fun N x => 40 * (B N x).expFrameW + 80) :=
      ((Rate.c 40).left hExpFrameW).add (Rate.c 80)
    exact (hFl.add (hRt.widen hη)).add (hTail.widen hη)
  have hM5 : Rate η (fun N x => capM5 (B N x)) := by
    have h1 : Rate 0 (fun N x => (B N x).atomCap * ((B N x).arcW + 2)) :=
      hAtomCap.left (hArcW.add (Rate.c 2))
    exact ((((hRowVis.add (hSkelW.widen hη)).add (h1.widen hη)).add hSmallCtxW).add
      (hExpFrameW.widen hη)).add ((Rate.c 10).widen hη)
  -- `capSelectFee` : `Rate b`
  have hSel : Rate b (fun N x => capSelectFee (B N x)) := by
    have hIn : Rate 0 (fun N x => 5 * (B N x).rawW + 2 * ((B N x).origCount + 1).size + 25) :=
      (((Rate.c 5).left hRawW).add ((Rate.c 2).left hOrig1Sz)).add (Rate.c 25)
    exact (hOrig.right hIn).add ((Rate.c 25).widen hb)
  -- `capMountFee` : `Rate b`
  have hMount : Rate b (fun N x => capMountFee (B N x)) := by
    have h1 : Rate b (fun N x => (B N x).retCount * ((B N x).rawW + 1)) :=
      hRet.right (hRawW.add (Rate.c 1))
    exact ((Rate.c 4).left h1).add ((Rate.c 10).widen hb)
  -- `capPeelAllFee` : `Rate a`
  have hPeelAll : Rate a (fun N x => capPeelAllFee (B N x)) := by
    let rRow := max b (3 * η)
    have hbr : b ≤ rRow := le_max_left _ _
    have h3ηr : 3 * η ≤ rRow := le_max_right _ _
    have h0r : 0 ≤ rRow := le_trans hb hbr
    have hηr : η ≤ rRow := by linarith
    have hUnwrap : Rate (3 * η) (fun N x => TreeIO.cubic unwrap
        (40 * ((B N x).ctxW + (B N x).rawW + 1) + 40 * (B N x).rawW + 45)) := by
      have h1 : Rate η (fun N x => 40 * ((B N x).ctxW + (B N x).rawW + 1)) :=
        (Rate.c 40).left ((hCtxW.add (hRawW.widen hη)).add ((Rate.c 1).widen hη))
      have h2 : Rate 0 (fun N x => 40 * (B N x).rawW + 45) :=
        ((Rate.c 40).left hRawW).add (Rate.c 45)
      have hArg : Rate η (fun N x => 40 * ((B N x).ctxW + (B N x).rawW + 1) + 40 * (B N x).rawW + 45) :=
        (h1.add (h2.widen hη)).mono (Filter.Eventually.of_forall fun N x => by omega)
      exact (TreeIO.cubic_rate unwrap hArg).widen (by linarith)
    have hJobB : Rate 0 (fun N x => TreeIO.cubic RetainedMainSignedJobCm.program
        (40 * (B N x).rawW + 40 * (B N x).jobW + 60)) := by
      have hArg : Rate 0 (fun N x => 40 * (B N x).rawW + 40 * (B N x).jobW + 60) :=
        (((Rate.c 40).left hRawW).add ((Rate.c 40).left hJobW)).add (Rate.c 60)
      exact (TreeIO.cubic_rate RetainedMainSignedJobCm.program hArg).widen (by norm_num)
    have hProjB : Rate 0 (fun N x => TreeIO.cubic (T.pair (.mk T.arg.snd (.literal (.bit false))) .nil)
        (40 * (B N x).jobW + 40 * (B N x).jobW + 45)) := by
      have hArg : Rate 0 (fun N x => 40 * (B N x).jobW + 40 * (B N x).jobW + 45) :=
        (((Rate.c 40).left hJobW).add ((Rate.c 40).left hJobW)).add (Rate.c 45)
      exact (TreeIO.cubic_rate _ hArg).widen (by norm_num)
    have hFstB : Rate 0 (fun N x => TreeIO.cubic fstOnly (40 * (B N x).jobW + 40 * (B N x).oidW + 45)) := by
      have hArg : Rate 0 (fun N x => 40 * (B N x).jobW + 40 * (B N x).oidW + 45) :=
        (((Rate.c 40).left hJobW).add ((Rate.c 40).left hOidW)).add (Rate.c 45)
      exact (TreeIO.cubic_rate fstOnly hArg).widen (by norm_num)
    have hSplitB : Rate 0 (fun N x => TreeIO.cubic ExpandedSignedSplitCm.program
        (40 * (B N x).outW + 40 * (B N x).skelW + 70 * (B N x).outEntries + 60)) := by
      have hArg : Rate 0 (fun N x => 40 * (B N x).outW + 40 * (B N x).skelW + 70 * (B N x).outEntries + 60) :=
        ((((Rate.c 40).left hOutW).add ((Rate.c 40).left hSkelW)).add
          ((Rate.c 70).left hOutEnt)).add (Rate.c 60)
      exact (TreeIO.cubic_rate ExpandedSignedSplitCm.program hArg).widen (by norm_num)
    have hPeelGate : Rate b (fun N x => 5 * (B N x).wideCells +
        Walk.price OrderedPhysicalPeelCm.program (B N x).peelLimit ((B N x).wideLen + (B N x).narrowLen) + 15) := by
      have hWalk : Rate b (fun N x => Walk.price OrderedPhysicalPeelCm.program
          (B N x).peelLimit ((B N x).wideLen + (B N x).narrowLen)) :=
        Walk.price_rate OrderedPhysicalPeelCm.program hPeelLim (hWideLen.add hNarLen)
      have h5W : Rate b (fun N x => 5 * (B N x).wideCells) := (Rate.c 5).left hWideCells
      exact (h5W.add hWalk).add ((Rate.c 15).widen hb)
    have hRowRate : Rate rRow (fun N x => capPeelRowFee (B N x)) := by
      have hPart1 : Rate rRow (fun N x => 2 * (B N x).rawW + 2 * (B N x).ctxW) :=
        (((Rate.c 2).left hRawW).widen h0r).add (((Rate.c 2).left hCtxW).widen hηr)
      have hPart2 : Rate rRow (fun N x => 4 * (B N x).rawW + 3 * (B N x).narrowCells) :=
        (((Rate.c 4).left hRawW).widen h0r).add (((Rate.c 3).left hNarCells).widen hbr)
      have hPart3 : Rate 0 (fun N x => 12 * (B N x).jobW + 12 * (B N x).outW + 5 * (B N x).reportLen +
          6 * (B N x).oidW + 5 * (B N x).skelW + 150) :=
        ((((((Rate.c 12).left hJobW).add ((Rate.c 12).left hOutW)).add
          ((Rate.c 5).left hRepLen)).add ((Rate.c 6).left hOidW)).add ((Rate.c 5).left hSkelW)).add (Rate.c 150)
      have hTot := (((((((hPart1.add (hUnwrap.widen h3ηr)).add hPart2).add (hJobB.widen h0r)).add
        (hProjB.widen h0r)).add (hPeelGate.widen hbr)).add (hFstB.widen h0r)).add
        (hSplitB.widen h0r)).add (hPart3.widen h0r)
      exact hTot.mono (Filter.Eventually.of_forall fun N x => by simp only [capPeelRowFee]; omega)
    have hMul := hRet.mul hRowRate
    have hSumR : b + rRow ≤ a := by
      simp only [rRow, add_max]
      exact max_le (by linarith) (by linarith)
    exact ((hMul.widen hSumR).add ((Rate.c 1).widen ha)).mono
      (Filter.Eventually.of_forall fun N x => by simp [capPeelAllFee])
  -- `capPostPeelWork` : `Rate a`
  have hPost : Rate a (fun N x => capPostPeelWork (B N x)) := by
    have hSkelTL : Rate b (fun N x => (B N x).retCount * ((B N x).skelW + 1)) :=
      hRet.right (hSkelW.add (Rate.c 1))
    have hArcTL : Rate b (fun N x => (B N x).arcLen * ((B N x).arcW + 1)) :=
      hArcLen.right (hArcW.add (Rate.c 1))
    have hArcTW : Rate b (fun N x => (B N x).arcLen * ((B N x).arcW + 1) + 1) :=
      hArcTL.add ((Rate.c 1).widen hb)
    have hProbeTW : Rate (max b η) (fun N x => capOrdersW (B N x) + ((B N x).arcLen * ((B N x).arcW + 1) + 1) +
        (B N x).mixedTreeW + 2) := by
      have h0m : 0 ≤ max b η := le_trans hb (le_max_left _ _)
      exact (((hOrdW.widen h0m).add (hArcTW.widen (le_max_left _ _))).add
        (hMixTreeW.widen (le_max_right _ _))).add ((Rate.c 2).widen h0m)
    have hMarksL : Rate b (fun N x => (B N x).retCount * ((B N x).atomCap + 1)) :=
      hRet.right (hAtomCap.add (Rate.c 1))
    have hQCountW : Rate 0 (fun N x => capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) :=
      (hOrdW.add ((Rate.c 4).left hQSz)).add (Rate.c 2)
    have hWTreeW : Rate 0 (fun N x => 4 * (capW (B N x)).size + 1) :=
      ((Rate.c 4).left hWSz).add (Rate.c 1)
    have hCompWB : Rate 0 (fun N x => TreeIO.cubic computeWProgram
        (40 * ((capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) + 4 * (B N x).arcLen.size + 2) +
          40 * (4 * (capW (B N x)).size + 1) + 200 * (capW (B N x) + 1) ^ 2 + 40)) := by
      have hSq : Rate 0 (fun N x => 200 * (capW (B N x) + 1) ^ 2) :=
        (Rate.c 200).left ((hW.add (Rate.c 1)).pow 2)
      have h1 : Rate 0 (fun N x => 40 * ((capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) + 4 * (B N x).arcLen.size + 2)) :=
        (Rate.c 40).left ((hQCountW.add ((Rate.c 4).left hArcSz)).add (Rate.c 2))
      have hArg : Rate 0 (fun N x => 40 * ((capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) + 4 * (B N x).arcLen.size + 2) +
          40 * (4 * (capW (B N x)).size + 1) + 200 * (capW (B N x) + 1) ^ 2 + 40) :=
        ((h1.add ((Rate.c 40).left hWTreeW)).add hSq).add (Rate.c 40)
      exact (TreeIO.cubic_rate computeWProgram hArg).widen (by norm_num)
    have hTableL : Rate b (fun N x => (B N x).arcLen * (capW (B N x) + (B N x).arcW + 3)) :=
      hArcLen.right ((hW.add hArcW).add (Rate.c 3))
    have hReqsL : Rate b (fun N x => capQ (B N x) * (2 * capW (B N x) + 3)) :=
      hQ.right (((Rate.c 2).left hW).add (Rate.c 3))
    have hRepL : Rate b (fun N x => capQ (B N x) * (capW (B N x) + (B N x).arcW + 3)) :=
      hQ.right ((hW.add hArcW).add (Rate.c 3))
    have hBundL : Rate b (fun N x => (B N x).retCount * ((B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3)) := by
      have hIn : Rate 0 (fun N x => (B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3) :=
        (hSkelW.add (hAtomCap.left (hArcW.add (Rate.c 2)))).add (Rate.c 3)
      exact hRet.right hIn
    have hBundCost : Rate b (fun N x => (B N x).retCount *
        ((B N x).skelW + 4 + (B N x).atomCap * (capW (B N x) + (B N x).arcW + 5)) +
        (B N x).retCount * ((B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3) + 2) := by
      have hIn : Rate 0 (fun N x => (B N x).skelW + 4 + (B N x).atomCap * (capW (B N x) + (B N x).arcW + 5)) :=
        (hSkelW.add (Rate.c 4)).add (hAtomCap.left ((hW.add hArcW).add (Rate.c 5)))
      exact ((hRet.right hIn).add hBundL).add ((Rate.c 2).widen hb)
    have hExpSL : Rate b (fun N x => (B N x).retCount * ((B N x).expFrameW + 1)) :=
      hRet.right (hExpFrameW.add (Rate.c 1))
    have hWP1 : Rate b (fun N x => Walk.price marksAndCountProgram (capM1 (B N x)) (B N x).retCount) :=
      Walk.price_rate marksAndCountProgram hM1 hRet
    have hWP2 : Rate b (fun N x => Walk.price countArchiveProgram (capM2 (B N x)) (B N x).arcLen) :=
      Walk.price_rate countArchiveProgram hM2 hArcLen
    have hWP3 : Rate b (fun N x => Walk.price formatTableProgram (capM3 (B N x)) (B N x).arcLen) :=
      Walk.price_rate formatTableProgram hM3 hArcLen
    have hWP4 : Rate b (fun N x => Walk.price requestsProgram (capM4 (B N x)) (B N x).retCount) :=
      Walk.price_rate requestsProgram hM4 hRet
    have hWP5 : Rate (b + 3 * η) (fun N x => Walk.price fastParityProgram (capM5 (B N x)) (B N x).retCount) :=
      walk_price_rate_gen fastParityProgram hM5 hRet
    have hLkp : Rate b (fun N x => BitTape.Lookup.price (capW (B N x)) (B N x).arcW (capQ (B N x)) (B N x).arcLen) := by
      have hSReq : Rate b (fun N x => BitTape.Lookup.sortRequests (capW (B N x)) (capQ (B N x))) := by
        have h1 : Rate b (fun N x => 3 * (capQ (B N x) * (2 * capW (B N x) + 3)) + 3) :=
          ((Rate.c 3).left hReqsL).add ((Rate.c 3).widen hb)
        exact (hW.left h1).add ((Rate.c 1).widen hb)
      have hMrg : Rate b (fun N x => (capQ (B N x) + (B N x).arcLen + 1) * (10 * (capW (B N x) + (B N x).arcW) + 30)) :=
        ((hQ.add hArcLen).add ((Rate.c 1).widen hb)).right (((Rate.c 10).left (hW.add hArcW)).add (Rate.c 30))
      have hSRep : Rate b (fun N x => BitTape.Lookup.sortReplies (capW (B N x)) (B N x).arcW (capQ (B N x))) := by
        have h1 : Rate b (fun N x => 3 * (capQ (B N x) * (capW (B N x) + (B N x).arcW + 3)) + 3) :=
          ((Rate.c 3).left hRepL).add ((Rate.c 3).widen hb)
        exact (hW.left h1).add ((Rate.c 1).widen hb)
      exact (((hSReq.add hMrg).add hSRep).add hReqsL).add ((Rate.c 5).widen hb)
    -- Combine all terms of `capPostPeelWork` at `Rate a`
    have hMba : max b η ≤ a := max_le hba hηa
    have hBase : Rate a (fun N x =>
        (B N x).retCount * ((B N x).skelW + 1) +
        (capOrdersW (B N x) + ((B N x).arcLen * ((B N x).arcW + 1) + 1) + (B N x).mixedTreeW + 2) +
        capOrdersW (B N x) + ((B N x).arcLen * ((B N x).arcW + 1) + 1) +
        (B N x).arcLen * ((B N x).arcW + 1) + (B N x).arcLen + (B N x).mixedTreeW +
        (B N x).retCount * ((B N x).atomCap + 1) +
        (capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) +
        (4 * (capW (B N x)).size + 1) + (B N x).arcLen.size + (capQ (B N x)).size +
        (B N x).arcLen * (capW (B N x) + (B N x).arcW + 3) +
        capQ (B N x) * (2 * capW (B N x) + 3) +
        capQ (B N x) * (capW (B N x) + (B N x).arcW + 3) +
        (B N x).retCount * ((B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3) +
        ((B N x).retCount * ((B N x).skelW + 4 + (B N x).atomCap * (capW (B N x) + (B N x).arcW + 5)) +
          (B N x).retCount * ((B N x).skelW + (B N x).atomCap * ((B N x).arcW + 2) + 3) + 2) +
        capSmallCtxW (B N x) + (B N x).retCount * ((B N x).expFrameW + 1) + 1) := by
      exact (((((((((((((((((((hSkelTL.widen hba).add (hProbeTW.widen hMba)).add (hOrdW.widen ha)).add
        (hArcTW.widen hba)).add (hArcTL.widen hba)).add (hArcLen.widen hba)).add (hMixTreeW.widen hηa)).add
        (hMarksL.widen hba)).add (hQCountW.widen ha)).add (hWTreeW.widen ha)).add (hArcSz.widen ha)).add
        (hQSz.widen ha)).add (hTableL.widen hba)).add (hReqsL.widen hba)).add (hRepL.widen hba)).add
        (hBundL.widen hba)).add (hBundCost.widen hba)).add (hSmallCtxW.widen hηa)).add
        (hExpSL.widen hba)).add ((Rate.c 1).widen ha)
    have hBig : Rate a (fun N x =>
        Walk.price marksAndCountProgram (capM1 (B N x)) (B N x).retCount +
        Walk.price countArchiveProgram (capM2 (B N x)) (B N x).arcLen +
        TreeIO.cubic computeWProgram
          (40 * ((capOrdersW (B N x) + 4 * (capQ (B N x)).size + 2) + 4 * (B N x).arcLen.size + 2) +
            40 * (4 * (capW (B N x)).size + 1) + 200 * (capW (B N x) + 1) ^ 2 + 40) +
        Walk.price formatTableProgram (capM3 (B N x)) (B N x).arcLen +
        Walk.price requestsProgram (capM4 (B N x)) (B N x).retCount +
        BitTape.Lookup.price (capW (B N x)) (B N x).arcW (capQ (B N x)) (B N x).arcLen +
        Walk.price fastParityProgram (capM5 (B N x)) (B N x).retCount) :=
      ((((((hWP1.widen hba).add (hWP2.widen hba)).add (hCompWB.widen ha)).add
        (hWP3.widen hba)).add (hWP4.widen hba)).add (hLkp.widen hba)).add (hWP5.widen hb3η)
    have hComb := ((Rate.c 200).left hBase).add hBig
    exact hComb.mono (Filter.Eventually.of_forall fun N x => by
      simp only [capPostPeelWork]
      omega)
  -- Final sum `ledgersWorkCap`
  have hFinal := (((hSel.widen hba).add (hMount.widen hba)).add hPeelAll).add
    (((Rate.c 2).left hPost).add ((Rate.c 5).widen ha))
  exact hFinal.mono (Filter.Eventually.of_forall fun N x => by simp only [ledgersWorkCap]; omega)

end PrivateMixedLedgersCm

#print axioms PrivateMixedLedgersCm.produced
#print axioms PrivateMixedLedgersCm.produced_with_origin
#print axioms PrivateMixedLedgersCm.produced_with_origin_fast
#print axioms PrivateMixedLedgersCm.ledgersWorkCap_rate
