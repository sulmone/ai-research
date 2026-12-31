/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTSelectionCm
public import ReachedNarrowCRTAddressCm
public import ReachedCRTClassDebitCm
public import Batteries.Tactic.OpenPrivate
public import PrivateMixedCRTCertificateCm
import all ReachedCRTCompactCm
import all ReachedSignedEndpointCm

@[expose] public section

/-! Transfer the fixed public selection to the reached driver output on
a full endpoint-class fibre. The changing coordinates are the private
scalar payloads attached to the original chronological slots. -/
noncomputable section
namespace ReachedNarrowCRTFibreCm

open BitTape BitXCode KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open KalaiCompositeAmbient (endpointClasses)
open PrivateChronological (canonPair canonPair_norm)
open PrivateCanonicalProduct (PairCode)
open PrivateVirtualUniform (prob prob_mono)
open ReachedCRTCompactCm (Captured archive scalarAt)
open ReachedNarrowCRTSelectionCm (Aligned)
open Wave3GCRTEndpointCertificate (Certificate Fibre absoluteSlot)
open Wave3GCRTPhysicalCertificate (privateSelection slotOf)
open PrivateMixedCRTCertificateCm (table view)
open PrivateMixedDriverTailCm (Ledger)
open InitialMainSignedLedgerCm (ReachedRow)
open SparseSequentialProducts (coordinates)
open SelectedRationalRootsCm (chosen)
open PrivateMixedCRTCertificateCm (table_length)
open private returned from ReachedCRTCompactCm
open private chosenMap from ReachedSignedEndpointCm
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 100000

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {ends : Fin raw → Classes u v}

def ids (address : ℕ → ℕ) (l : Ledger (u*v)) : List ℕ :=
  l.origins.map (fun r => address r.index)

theorem ids_order {start : Classes u v} {t : Fibre start ends} {address : ℕ → ℕ} {l : Ledger (u*v)}
    (a : Aligned start t address l) : (ids address l).Pairwise (·<·) := by
  have h := congrArg (List.map Prod.fst) a.payload
  simp only [archive,List.map_map,Function.comp_def] at h
  unfold ids
  exact h ▸ a.ascending

omit [Fact (2<u)] [Fact (2<v)] in
private theorem id_view (address : ℕ → ℕ) (l : Ledger (u*v)) (i : Fin (table l.retained).length) :
    (ids address l)[i.val]'(by simpa only [ids,Ledger.origins,List.length_map,table_length] using i.isLt) =
      (address (view l.retained i).source.index) := by
  simp only [ids,Ledger.origins,List.map_map,List.getElem_map]
  rfl

private theorem inside {start : Classes u v} {t : Fibre start ends} {address : ℕ → ℕ} {l : Ledger (u*v)}
    (a : Aligned start t address l) (r : _ ) (mem : r ∈ l.retained) :
    address r.source.index < raw := by
  obtain ⟨capture,_,same,_⟩ := ReachedNarrowCRTSelectionCm.position a r.source
    (List.mem_map_of_mem mem)
  exact same ▸ capture.slot.isLt

/-- The accepted reduced endpoint identifies its full representative
and norm on every member of the fibre. The checked sparse dependency
then certifies the selected chronological slot sequence. -/
theorem selected {start : Classes u v} {t : Fibre start ends}
    (address : ℕ → ℕ) (l : Ledger (u*v))
    (a : Aligned start t address l) (unit : IsUnit ((canonical start).norm : A u v))
    (visited : Finset (Fin raw))
    (seen : ∀ r ∈ l.origins, ∃ i ∈ visited, i.val=address r.index)
    (dep : Fin (table l.retained).length → ZMod 2) (mark : Fin (table l.retained).length)
    (marked : dep mark=1) (null : (PrivateLedgerColumnCm.matrix (table l.retained)).transpose.mulVec dep=0)
    (pub : A u v) (pubSquare : pub^2 = ((chosen l.retained (some (coordinates dep))).map
      (fun r => (r.source.row.original.endpoint.a : A u v))).prod) :
    ∃ cert : Certificate ends (↥(privateSelection (fun _=>true) dep)),
      cert.publicRoot=pub ∧ cert.visited=visited ∧
      (chosen (ids address l) (some (coordinates dep))).Pairwise (·<·) ∧
      ∀ i, i ∈ chosen (ids address l) (some (coordinates dep)) ↔ ∃ j, absoluteSlot cert j=i := by
  have index := inside a
  let slot (i : Fin (table l.retained).length) : Fin raw :=
    ⟨(address (view l.retained i).source.index),index _ (List.get_mem _ _)⟩
  have ordered : StrictMono (fun i => (address (view l.retained i).source.index)) := by
    intro i j step
    change (address (view l.retained i).source.index) < (address (view l.retained j).source.index)
    rw [←id_view address l i,←id_view address l j]
    exact List.pairwise_iff_getElem.mp (ids_order a) i.val j.val _ _ step
  have visitedSlot (i : Fin (table l.retained).length) : slot i ∈ visited := by
    obtain ⟨j,member,eq⟩ := seen (view l.retained i).source
      (List.mem_map_of_mem (List.get_mem _ _))
    have same : j=slot i := Fin.ext eq
    exact same ▸ member
  have norm (i : Fin (table l.retained).length) :
      ((view l.retained i).source.row.original.endpoint.a : A u v) =
        (canonical (ends (slot i))).norm := by
    obtain ⟨c,_,addr,payload⟩ := ReachedNarrowCRTSelectionCm.position a (view l.retained i).source
      (List.mem_map_of_mem (List.get_mem _ _))
    have equal : c.slot=slot i := Fin.ext addr
    rw [←payload,ReachedNarrowCRTSelectionCm.endpoint start unit c,equal]
    rfl
  obtain ⟨cert,root,visitedEq,chronology,literal⟩ := ReachedNarrowCRTAddressCm.certificate
    l.retained ends visited slot ordered visitedSlot norm dep mark marked null pub pubSquare
  let reply : Pick.Answer := some (coordinates dep)
  let selectedFin := (chosen (List.finRange (table l.retained).length) reply).filterMap
    (slotOf (fun _=>true) slot)
  have enumerate : (List.finRange (table l.retained).length).map
      (fun i=> (slot i).val) = ids address l := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_finRange,ids,Ledger.origins,table_length]
    · intro i h₁ h₂
      rw [List.getElem_map,List.getElem_finRange]
      exact (id_view address l (Fin.cast _ ⟨i,_⟩)).symm
  have selectedOrder : chosen (ids address l) reply=selectedFin := by
    rw [←enumerate,chosenMap]
    change _ = (chosen (List.finRange (table l.retained).length) reply).filterMap (fun i=>some (slot i).val)
    rw [List.filterMap_eq_map_iff_forall_eq_some.mpr (fun _ _ => rfl)]
  rw [selectedOrder]
  exact ⟨cert,root,visitedEq,chronology,literal⟩

private theorem chosen_mem (xs : List ℕ) (votes : List (ℕ × ZMod 2)) (i : ℕ)
    (mem : i ∈ Pick.chosen xs votes) : i ∈ xs := by
  induction xs generalizing votes with
  | nil => simp [Pick.chosen] at mem
  | cons x xs ih =>
    cases votes with
    | nil => simp [Pick.chosen] at mem
    | cons v vs =>
      by_cases hit : v.2=1
      · simp only [Pick.chosen,List.zip_cons_cons,List.filterMap_cons,hit,ite_true,List.mem_cons] at mem
        exact List.mem_cons.mpr (mem.imp id (fun h=> ih vs h))
      · simp only [Pick.chosen,List.zip_cons_cons,List.filterMap_cons,hit,ite_false] at mem
        exact List.mem_cons_of_mem _ (ih vs mem)

variable [NeZero (u*v)]

/-- The complete checked output, at the Compact flag on the actual
narrow driver carrier. -/
def wins (out : Store ReachedBandPrivateDriverCm.Tape Cell) : Prop :=
  out (ReachedBandPrivateDriverCm.compactAt .flag) = [.bit true]

theorem half (start : Classes u v) [Fintype (Fibre start ends)] [Nonempty (Fibre start ends)]
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (budget : ℕ)
    (address : ℕ → ℕ) (reference : Ledger (u*v)) (anchor : Fibre start ends)
    (aligned : Aligned start anchor address reference)
    (unit : IsUnit ((canonical start).norm : A u v))
    (visited : Finset (Fin raw))
    (presents : ∀ r ∈ reference.origins, ∃ i ∈ visited, i.val=address r.index)
    (dep : Fin (table reference.retained).length → ZMod 2) (mark : Fin (table reference.retained).length)
    (marked : dep mark=1)
    (kernel : (PrivateLedgerColumnCm.matrix (table reference.retained)).transpose.mulVec dep=0)
    (pub : A u v) (norm : pub^2 = ((chosen reference.retained (some (coordinates dep))).map
      (fun r => (r.source.row.original.endpoint.a : A u v))).prod)
    (early : Fibre start ends → Prop) (out : Fibre start ends → Store ReachedBandPrivateDriverCm.Tape Cell)
    (covered : ∀ t, blocked start ends visited t → early t)
    (earlyReturn : ∀ t, early t → wins (out t))
    (live : ∀ t, ¬early t → ∃ (l : Ledger (u*v)) (_ : Aligned start t address l),
      ids address l=ids address reference ∧
      out t (ReachedBandPrivateDriverCm.compactAt .flag)=
        [Cell.bit ((Compare.Guard.answer budget
          (PrivateMixedRecoveryTailCm.scalarRoot ((canonPair start).a : A u v) l.origins
            (some (coordinates dep))) pub).isSome)]) :
    (1:ℝ)/2 ≤ prob (fun t => wins (out t)) := by
  obtain ⟨cert,root,seen,ordered,lit⟩ := selected address reference aligned unit visited presents dep mark marked kernel pub norm
  let reply : Pick.Answer := some (coordinates dep)
  let rowSlot : ℕ → Option ℕ := some
  let liveLedger (t : Fibre start ends) (h : ¬early t) := (live t h).choose
  let data (t : Fibre start ends) (h : ¬early t) := (live t h).choose_spec.choose
  let records (t : Fibre start ends) := if h : ¬early t then (data t h).records else []
  have coveredCert (t) : blocked start ends cert.visited t → early t := by
    rw [seen]
    exact covered t
  have order : ((chosen (ids address reference) reply).filterMap rowSlot).Pairwise (·<·) := by
    simpa only [rowSlot,List.filterMap_some] using ordered
  have exactSlots (i : ℕ) : i ∈ ((chosen (ids address reference) reply).filterMap rowSlot) ↔
      ∃ k, absoluteSlot cert k=i := by simpa only [rowSlot,List.filterMap_some] using lit i
  have observed (t) (h : ¬early t) : ∀ i, (cert.source i).val ∈ (records t).map (fun r=>r.slot.val) := by
    intro i
    have pick : (cert.source i).val ∈ chosen (ids address reference) reply := (lit _).mpr ⟨i,rfl⟩
    have existsID : (cert.source i).val ∈ ids address reference :=
      chosen_mem (ids address reference) (reply.getD []) _ pick
    have fix := (live t h).choose_spec.choose_spec.1
    have liveID : (cert.source i).val ∈ ids address (liveLedger t h) := by
      rw [fix]
      exact existsID
    obtain ⟨r,hr,addr⟩ := List.mem_map.mp liveID
    obtain ⟨c,hc,haddr,_⟩ := ReachedNarrowCRTSelectionCm.position (data t h) r hr
    simp only [records,dite_eq_left h]
    exact List.mem_map.mpr ⟨c,hc,haddr.trans addr⟩
  have lower := Wave3GCRTReducedSwitch.selected_half cert start odd cop budget
    (ids address reference) rowSlot reply early (fun t=>archive (records t))
    (fun t i=>scalarAt i (archive (records t))) coveredCert order exactSlots
    (fun t h => returned cert start t (fun bad=>h (coveredCert t bad)) (records t)
      (by simp only [records,dite_eq_left h]; exact (data t h).ascending) (observed t h))
  refine lower.trans (prob_mono (fun t good=>?_))
  by_cases h : early t
  · exact earlyReturn t h
  · have hit := good.resolve_left h
    simp only [root,records,dite_eq_left h] at hit
    have fix := (live t h).choose_spec.choose_spec.1
    have scalar := ReachedNarrowCRTSelectionCm.private_root (data t h) (ids address reference) fix reply
    change (Compare.Guard.answer budget
      (SelectedRationalRootsCm.privateRoot ((canonPair start).a : A u v)
        ((ids address reference).map (fun i=>(some i).bind (fun j=>scalarAt j (archive (data t h).records)))) reply) pub).isSome at hit
    rw [←scalar] at hit
    unfold wins
    rw [(live t h).choose_spec.choose_spec.2,hit]

end ReachedNarrowCRTFibreCm

#print axioms ReachedNarrowCRTFibreCm.selected
#print axioms ReachedNarrowCRTFibreCm.half
