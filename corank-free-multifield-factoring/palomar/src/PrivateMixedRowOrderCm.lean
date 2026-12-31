/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedLedgersCm
public import BitYLocalAccess
import all BitYLocalAccess
import all ExpandedSignedParityCm
import all ExpandedPublicFrameCm
import all BandPointCm
import all CompactIndexedShellScanCm

@[expose] public section

/-! The two ledgers use the same retained ordinals. The signed row's
identity comes from the original reached Main receipt. -/
noncomputable section
namespace PrivateMixedRowOrderCm

open BitTape BitXCode
open InitialMainSignedLedgerCm (ReachedRow)
open ReachedMixedLedgerCm (Ready)
open PrivateMixedLedgersCm (result)
open WideCompletionGateCm (eligible)
open OrderedPhysicalPeelCm (identity_preserved)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 100000

variable {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}

theorem original_identity (r : Ready (N:=N) c field report limit) :
    r.signed.identity = .pair (num r.source.index) (num r.source.index) := by
  have exact := r.valid
  cases h : r.source.answer <;> simp [ReachedRow.sparse,h] at exact
  rw [← exact]
  rfl

theorem row_identity (r : Ready (N:=N) c field report limit) :
    (result r).identity = .pair (num r.source.index) (num r.source.index) := by
  exact (identity_preserved r.signed (eligible report c.wide++c.narrow)).trans (original_identity r)

theorem ordinal (r : Ready (N:=N) c field report limit) : (result r).ordinal=r.source.index :=
  BitYLocal.num_inj (T.pair.inj (row_identity r)).2

theorem original_frame (r : Ready (N:=N) c field report limit) :
    r.expanded.expanded.original =
      .pair (num (result r).ordinal) (BitYPrivate.rowTree r.source.row.original) := by
  rw [ordinal r]
  rfl

theorem exact_count (original : List (ReachedRow N)) (clean : List Bool)
    (rs : List (Ready (N:=N) c field report limit))
    (shape : original.length=clean.length)
    (selected : rs.map Ready.source=DescendantExpandedSparseCm.selected original clean) :
    (rs.map result).length=clean.count true ∧
      (ExpandedLedgerSurveyCm.rows (rs.map Ready.expanded)).length=clean.count true := by
  have count := DescendantExpandedSparseCm.selected_count original clean shape
  rw [← selected,List.length_map] at count
  simp [ExpandedLedgerSurveyCm.rows,count]

theorem shared_ordinals (rs : List (Ready (N:=N) c field report limit)) :
    (rs.map result).map (·.ordinal)=rs.map (fun r=>r.source.index) ∧
      (rs.map Ready.expanded).map (fun r=>r.expanded.original) =
        (rs.map (fun r=>.pair (num (result r).ordinal) (BitYPrivate.rowTree r.source.row.original))) := by
  constructor
  · rw [List.map_map]
    exact List.map_congr_left (fun r _=>ordinal r)
  · rw [List.map_map]
    exact List.map_congr_left (fun r _=>original_frame r)

end PrivateMixedRowOrderCm

#print axioms PrivateMixedRowOrderCm.shared_ordinals
