/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedLedgersCm
public import SelectedPeeledParityCm

@[expose] public section

/-! Tie the physical solver's canonical row positions to the signed
tape written by the same retained walk. -/
noncomputable section
namespace PrivateMixedSelectedParityCm

open BitTape
open ReachedMixedLedgerCm (Ready)
open ExpandedLedgerSurveyCm (rows row)
open ExpandedSignedSplitCm (rationalPart)
open SelectedRationalRootsCm (selectedEntries)
open PrintedPublicMatrixLayout (exponentVector)
open SparseSequentialProducts (coordinates)
open SelectedPeeledParityCm (ArchiveOnly)

set_option maxRecDepth 28000
set_option maxHeartbeats 4400000

theorem selected {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (inventory : List (Ready (N:=N) c field report limit)) (archive : ∀ r ∈ c.probes.archive, ArchiveOnly r)
    (dep : Fin (rows (inventory.map Ready.expanded)).length → ZMod 2)
    (null : (PrivateLedgerColumnCm.matrix (rows (inventory.map Ready.expanded))).transpose.mulVec dep = 0) :
    ∀ k, Even (exponentVector (selectedEntries ((inventory.map PrivateMixedLedgersCm.result).map
      (fun r => rationalPart r.entries)) (some (coordinates dep))) k) := by
  let records := inventory.map Ready.expanded
  let table := rows records
  have size : table.length = inventory.length := by simp [table,rows,records]
  let actual (i : Fin table.length) := inventory.get (Fin.cast size i)
  let signed := fun i => PrivateMixedLedgersCm.result (actual i)
  have row_at (i : Fin table.length) : table.get i = row (actual i).expanded := by
    have inRaw : i.val < inventory.length := i.isLt.trans_eq size
    have inMap : i.val < ((inventory.map Ready.expanded).map row).length := by
      simpa only [List.length_map] using inRaw
    change ((inventory.map Ready.expanded).map row)[i.val]'inMap = row (inventory[i.val]'inRaw).expanded
    rw [List.getElem_map,List.getElem_map]
  have exact (i : Fin table.length) (key : FifthSignedSourceWord.RationalKey) :
      Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.rational key) ∈ table.get i ↔
        (exponentVector (rationalPart (signed i).entries) key : ZMod 2) ≠ 0 := by
    rw [row_at]
    exact SelectedPeeledParityCm.row_exact (signed i) (RetainedMainSignedJobCm.identity (actual i).source) true
      (actual i).terms (SelectedPeeledParityCm.flags_only (actual i).reached archive) key
  have merged : (List.finRange table.length).map actual = inventory := by
    apply List.ext_getElem
    · simpa only [List.length_map, List.length_finRange] using size
    · intro i h₁ h₂
      simp [actual]
  have paid := SelectedPeeledParityCm.kernel records signed dep null exact
  change ∀ k, Even (exponentVector (selectedEntries ((List.finRange table.length).map
    (fun i => rationalPart (signed i).entries)) (some (coordinates dep))) k) at paid
  have view : (List.finRange table.length).map (fun i => rationalPart (signed i).entries) =
      (inventory.map PrivateMixedLedgersCm.result).map (fun r => rationalPart r.entries) := by
    rw [← merged, List.map_map, List.map_map]
    rfl
  rwa [view] at paid

end PrivateMixedSelectedParityCm

#print axioms PrivateMixedSelectedParityCm.selected
