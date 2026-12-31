/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedCRTCertificateCm
public import ReachedNarrowDriverCm
public import Batteries.Tactic.OpenPrivate
import all ReachedCRTCompactCm
import all PrivateMixedRecoveryTailCm

@[expose] public section

/-! Match the reached private scalar input against the fixed endpoint
classes, original chronological slots and exact sparse reply. -/
noncomputable section
namespace ReachedNarrowCRTSelectionCm

open BitTape BitXCode
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open KalaiCompositeAmbient (endpointClasses)
open PrivateChronological (canonPair canonPair_class canonPair_norm)
open PrivateCanonicalProduct (PairCode)
open ReachedCRTCompactCm (Captured archive scalarAt)
open Wave3GCRTEndpointCertificate (Fibre)
open InitialMainSignedLedgerCm (ReachedRow)
open PrivateMixedDriverTailCm (Ledger)
open NativeMixedLedger (Family)
open MainInternalChildLoop (Outcome)
open private lookup from ReachedCRTCompactCm
open scoped Classical

set_option maxRecDepth 38500
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 100000

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {ends : Fin raw → Classes u v}

theorem endpoint (start : Classes u v) {t : Fibre start ends}
    (unit : IsUnit ((canonical start).norm : A u v)) (r : Captured start t) :
    r.row.endpoint = PairCode.ofAccepted (canonPair (ends r.slot)) := by
  have ok := ReachedCRTCompactCm.endpoint_verified start (t r.slot).val
    (classEquiv.symm start) r.draw (classEquiv.apply_symm_apply start) r.classAt unit r.row r.reached
  have endClass : start * (t r.slot).val ^ 2 = ends r.slot := by
    simpa only [canonical_represents, Function.comp_apply] using (t r.slot).property
  have written := ok.1
  rwa [PrivateChronologicalAdaptive.endPair, canonPair_class, canonPair_class, endClass] at written

theorem endpoints_equal (start : Classes u v) {t w : Fibre start ends}
    (unit : IsUnit ((canonical start).norm : A u v))
    (r : Captured start t) (s : Captured start w) (sameSlot : r.slot=s.slot) :
    r.row.endpoint=s.row.endpoint := by rw [endpoint start unit r, endpoint start unit s, sameSlot]

structure Aligned (start : Classes u v) (t : Fibre start ends)
    (address : ℕ → ℕ) (l : Ledger (u*v)) where
  records : List (Captured start t)
  ascending : (records.map (fun r=>r.slot.val)).Pairwise (·<·)
  payload : archive records = l.origins.map (fun r => (address r.index,r.row.original))

theorem position {start : Classes u v} {t : Fibre start ends} {address : ℕ → ℕ} {l : Ledger (u*v)}
    (a : Aligned start t address l) (r : ReachedRow (u*v)) (mem : r ∈ l.origins) :
    ∃ c ∈ a.records, c.slot.val=address r.index ∧ c.row=r.row.original := by
  have found : (address r.index,r.row.original) ∈ archive a.records := by
    rw [a.payload]
    exact List.mem_map.mpr ⟨r,mem,rfl⟩
  obtain ⟨c,hc,h⟩ := List.mem_map.mp found
  exact ⟨c,hc,congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem payload_scalar {start : Classes u v} {t : Fibre start ends} {address : ℕ → ℕ} {l : Ledger (u*v)}
    (a : Aligned start t address l) (r : ReachedRow (u*v)) (mem : r ∈ l.origins) :
    scalarAt (address r.index) (archive a.records) = some r.row.original.scalar := by
  refine lookup (archive a.records) ?_ (address r.index,r.row.original) ?_
  · simpa only [archive,List.map_map,Function.comp_def] using a.ascending
  · rw [a.payload]
    exact List.mem_map.mpr ⟨r,mem,rfl⟩

theorem read_scalars {start : Classes u v} {t : Fibre start ends} {address : ℕ → ℕ} {l : Ledger (u*v)}
    (a : Aligned start t address l) (ids : List ℕ) (fixed : l.origins.map (fun r=>address r.index)=ids) :
    l.origins.map (fun r=>some r.row.original.scalar) =
      ids.map (fun i=> scalarAt i (archive a.records)) := by
  rw [←fixed,List.map_map]
  exact List.map_congr_left (fun r h=> (payload_scalar a r h).symm)

theorem private_root {start : Classes u v} {t : Fibre start ends} {address : ℕ → ℕ} {l : Ledger (u*v)}
    (a : Aligned start t address l) (ids : List ℕ) (fixed : l.origins.map (fun r=>address r.index)=ids)
    (reply : Pick.Answer) :
    PrivateMixedRecoveryTailCm.scalarRoot ((canonPair start).a : A u v) l.origins reply =
      SelectedRationalRootsCm.privateRoot ((canonPair start).a : A u v)
        (ids.map (fun i => (some i).bind (fun j=>scalarAt j (archive a.records)))) reply := by
  rw [PrivateMixedRecoveryTailCm.scalarRoot, read_scalars a ids fixed]
  rfl

variable [NeZero (u*v)]

omit [Fact (2<u)] [Fact (2<v)] in
/-- A live row return uses the same reply for both roots. This rewrites
the real driver outcome to the guard whose success is counted. -/
theorem chosen_guard {k : ℕ} {F : Family (u*v) k} {f : T}
    (l : Ledger (u*v)) (p : PrivateMixedRationalTailCm.Caps)
    (A q : ℕ) (qPos : 0<q) (seed : ZMod (u*v))
    (slots : List (ResidentRecipeQueueCm.Source (u*v) k F f)) (fair : Stream)
    (cursor : ℕ) (quota : q ≤ l.count) (reply : Pick.Answer)
    (same : DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le qPos quota) l.countFits fair cursor=reply)
    (valid : reply.isSome=true) (r pub : ZMod (u*v))
    (rational : (PrivateMixedRationalTailCm.eval p F l.signed reply).1 = .row r)
    (fields : MultiFieldFoldCm.outcome A
      (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply) r = .row pub) :
    (PrivateMixedDriverTailCm.chosen l p A q qPos seed slots fair cursor).answer =
      Compare.Guard.answer A (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply) pub := by
  simp only [PrivateMixedDriverTailCm.chosen,dite_eq_left quota,same,valid,ite_true,
    PrivateMixedDriverTailCm.Exit.answer,PrivateMixedRecoveryTailCm.result,rational,fields,
    MultiFieldFactorCm.result,LedgerOrderedAnswerCm.result]

omit [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)] in
theorem physical_flag {k : ℕ} {F : Family (u*v) k} {f : T} (big : 1<u*v)
    (before out : Store ReachedBandPrivateDriverCm.Tape Cell) (coins : List Bool) (paid : ℕ)
    (_executed : (ReachedNarrowDriverCm.block (F:=F) (f:=f) big).Exec before out coins paid)
    (answer : Option ℕ)
    (printed : ∀ i, out (ReachedBandPrivateDriverCm.compactAt i)=Compact.output (u*v) answer i) :
    (out (ReachedBandPrivateDriverCm.compactAt .flag) = [.bit true]) ↔ answer.isSome := by
  rw [printed]
  change [Cell.bit answer.isSome]=[.bit true] ↔ answer.isSome
  simp

end ReachedNarrowCRTSelectionCm

#print axioms ReachedNarrowCRTSelectionCm.endpoint
#print axioms ReachedNarrowCRTSelectionCm.private_root
#print axioms ReachedNarrowCRTSelectionCm.chosen_guard
#print axioms ReachedNarrowCRTSelectionCm.physical_flag
