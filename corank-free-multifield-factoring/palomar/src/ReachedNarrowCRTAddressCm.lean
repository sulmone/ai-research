/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedCRTCertificateCm
public import Batteries.Tactic.OpenPrivate
import all ReachedSignedEndpointCm
import all ExpandedSignedParityCm
import all ExpandedPublicFrameCm

@[expose] public section

/-! The marked dependency uses the physical kept ordinal to index the
retained inventory. The CRT fibre instead indexes original raw draws. -/
noncomputable section
namespace ReachedNarrowCRTAddressCm

open BitTape KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open ReachedMixedLedgerCm (Ready)
open PrivateMixedCRTCertificateCm (Inventory table view)
open PrivateMixedCRTCertificateCm (table_length)
open ExpandedLedgerSurveyCm (rows row)
open SparseSequentialProducts (coordinates)
open SelectedRationalRootsCm (chosen)
open Wave3GCRTPhysicalCertificate (privateSelection slotOf)
open Wave3GCRTEndpointCertificate (Certificate absoluteSlot)
open private chosenMap chosenIndices from ReachedSignedEndpointCm
open scoped Classical BigOperators

set_option maxRecDepth 28500
set_option maxHeartbeats 5100000

variable {u v raw field limit : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}

theorem certificate (rs : Inventory (u:=u) (v:=v) (c:=c) (field:=field) (report:=report) (limit:=limit))
    (ends : Fin raw → Classes u v) (visited : Finset (Fin raw))
    (slot : Fin (table rs).length → Fin raw) (ordered : StrictMono slot)
    (seen : ∀ i : Fin (table rs).length, slot i ∈ visited)
    (endNorm : ∀ i : Fin (table rs).length,
      ((view rs i).source.row.original.endpoint.a : A u v) = (canonical (ends (slot i))).norm)
    (dep : Fin (table rs).length → ZMod 2) (mark : Fin (table rs).length) (marked : dep mark=1)
    (null : (PrivateLedgerColumnCm.matrix (table rs)).transpose.mulVec dep=0)
    (pub : A u v) (square : pub^2 = ((chosen rs (some (coordinates dep))).map
      (fun r => (r.source.row.original.endpoint.a : A u v))).prod) :
    let selected := (chosen (List.finRange (table rs).length) (some (coordinates dep))).filterMap (slotOf (fun _=>true) slot)
    ∃ cert : Certificate ends (↥(privateSelection (fun _=>true) dep)),
      cert.publicRoot=pub ∧ cert.visited=visited ∧ selected.Pairwise (·<·) ∧
      ∀ i, i ∈ selected ↔ ∃ k, absoluteSlot cert k=i := by
  intro selected
  let key := fun i : Fin (table rs).length =>
    (ExpandedRelationParityCm.keys (view rs i).expanded.expanded).map Nat.pred
  have written (i : Fin (table rs).length) :
      (table rs).get i = PrivateParityColumnCm.tags true (key i) := by
    have inRaw : i.val < rs.length := i.isLt.trans_eq (table_length rs)
    have inMap : i.val < ((rs.map Ready.expanded).map row).length := by
      simpa only [List.length_map] using inRaw
    change ((rs.map Ready.expanded).map row)[i.val]'inMap = _
    rw [List.getElem_map,List.getElem_map]
    exact ExpandedRelationParityCm.marker_shape (view rs i).expanded.expanded
  have enumerated : (List.finRange (table rs).length).map (view rs) = rs := by
    apply List.ext_getElem
    · simpa only [List.length_map,List.length_finRange] using table_length rs
    · intro i h₁ h₂
      simp [view]
  let picked := (List.finRange (table rs).length).filter (fun i => decide (dep i=1))
  have read : chosen rs (some (coordinates dep)) = picked.map (view rs) := by
    have same := congrArg (fun ys => chosen ys (some (coordinates dep))) enumerated.symm
    rw [chosenMap] at same
    exact same.trans (congrArg (List.map (view rs)) (chosenIndices dep))
  rw [read,List.map_map] at square
  let norm := fun i : Fin (table rs).length => ((canonical (ends (slot i))).norm : A u v)
  have product : (picked.map ((fun r => (r.source.row.original.endpoint.a : A u v)) ∘ view rs)).prod =
      (picked.map norm).prod := by
    apply congrArg List.prod
    exact List.map_congr_left (fun i _ => endNorm i)
  rw [product] at square
  have noDup := (List.nodup_finRange (table rs).length).filter (fun i => decide (dep i=1))
  have labels : picked.toFinset=privateSelection (fun _=>true) dep := by
    ext i
    simp [picked,privateSelection]
  rw [← List.prod_toFinset norm noDup,labels,← Finset.prod_coe_sort] at square
  exact ReachedCRTCompactCm.table_certificate (table rs) (fun _=>true) key written mark rfl dep marked null slot
    (fun {_ _} _ _ eq => ordered.injective eq)
    (fun step _ _=>ordered step) visited (fun i _=>seen i) pub square

end ReachedNarrowCRTAddressCm

#print axioms ReachedNarrowCRTAddressCm.certificate
