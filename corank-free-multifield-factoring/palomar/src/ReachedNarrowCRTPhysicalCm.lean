/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTFibreCm
public import PrivateMixedErasureDriverCm

public section

/-! Bind the continued narrow driver and its real Compact answer to the
fixed fibre event, and average that event over the raw class vector. -/
noncomputable section
namespace ReachedNarrowCRTPhysicalCm

open BitTape BitXCode KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open KalaiCompositeAmbient (endpointClasses)
open PrivateChronological (canonPair canonPair_class)
open PrivateVirtualUniform (prob)
open Wave3GCRTEndpointCertificate (Fibre)
open ReachedCRTCompactCm (Captured)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTFibreCm (ids wins)
open ReachedBandPrivateDriverCm (Tape Bands Erasure bandFailure erasureBand compactAt tagAt)
open NativeMixedLedger (Family)
open PrivateMixedDriverTailCm (Ledger)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (frames)
open PrivateMixedCRTCertificateCm (table)
open SelectedRationalRootsCm (chosen)
open SparseSequentialProducts (coordinates)
open MainInternalChildLoop (Outcome)
open PrivateMixedErasureDriverCm (start)
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 100000

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
variable {ends : Fin raw → Classes u v}

/-- On the live branch every visited guarded reduction that returned
an endpoint excludes the corresponding CRT obstruction. -/
theorem unblocked (start : Classes u v) (t : Fibre start ends) (visited : Finset (Fin raw))
    (unit : IsUnit ((canonical start).norm : A u v))
    (visitedEndpoint : ∀ i ∈ visited, ∃ r : Captured start t, r.slot=i) :
    ¬ blocked start ends visited t := by
  rintro (bad | ⟨i, hi, obstruct⟩)
  · exact bad unit
  obtain ⟨r,rfl⟩ := visitedEndpoint i hi
  have good := ReachedCRTCompactCm.endpoint_verified start (t r.slot).val
    (classEquiv.symm start) r.draw (classEquiv.apply_symm_apply start) r.classAt unit r.row r.reached
  apply good.2.1
  have classEq : start * (t r.slot).val ^ 2 = ends r.slot := by
    simpa only [canonical_represents,Function.comp_apply] using (t r.slot).property
  simpa only [PrivateChronologicalAdaptive.Bad, PrivateChronologicalAdaptive.endPair, canonPair_class,
    classEq, PrivateChronological.canonPair_norm] using obstruct

variable [NeZero (u*v)]

omit [Fact (2<u)] [Fact (2<v)] in
/-- Execute the actual reached narrow driver and observe the guard
answer, retaining the consumed fair prefix and band store. -/
theorem live {k C : ℕ} (big : 1<u*v) (F : Family (u*v) k) (f : T)
    (l : Ledger (u*v)) (p : PrivateMixedRationalTailCm.Caps) (seed : A u v)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source (u*v) k F f))
    (budget q solverLimit M : ℕ) (qPos : 0<q) (fair : Stream) (cursor : ℕ)
    (band : Store Bands Cell) (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell) (wide firstMiss : List Cell)
    (first later : List Certificate) {eraseCost : ℕ}
    (clear : band bandFailure=[])
    (readFirst : band (.inl PrivateSeededPairedBandsCm.firstKeyPort)=(frames first).reverse)
    (readLater : band (.inl PrivateSeededPairedBandsCm.laterKeyPort)=(frames later).reverse)
    (sameBand : ∀ i, mask (.inl (.inl i))=band (.inl i))
    (keptBand : ∀ i, l.resident.erasure (erasureBand i)=band (.inl i))
    (erased : WideErasureUseCm.block.Exec (WideQualifiedMaskCm.bank mask requests
      (WideCompletionGateCm.bank wide (frames (first++later)).reverse firstMiss [] []) [])
      l.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F f C) (solveFits : PrivateMixedDriverTailCm.SolveFit l solverLimit)
    (recoverFits : PrivateMixedDriverTailCm.RecoverFit l p slots big M)
    (quota : q ≤ l.count) (reply : Pick.Answer)
    (sameReply : DescendantExpandedSparseCm.sparseAnswer l.records
      (Nat.lt_of_lt_of_le qPos quota) l.countFits fair cursor=reply)
    (valid : reply.isSome=true) (r pub : A u v)
    (rational : (PrivateMixedRationalTailCm.eval p F l.signed reply).1 = .row r)
    (fields : MultiFieldFoldCm.outcome budget
      (PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply) r=.row pub) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let driver := start l s q (fun _=>[]) (fun _=>[])
    let output := Compare.Guard.answer budget (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply) pub
    let coins := PrivateMixedDriverTailCm.drawBits l q fair cursor
    ∃ out paid, (ReachedNarrowDriverCm.block (F:=F) (f:=f) big).Exec
      (ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver) out coins paid ∧
      Draw.Covers fair cursor coins ∧
      (∀ i,out (compactAt i)=Compact.output (u*v) output i) ∧
      (∀ i,out (.inl i)=band i) ∧
      ∀ d, output=some d → BitXHeap.Safe (u*v) d := by
  obtain ⟨out,paid,ran,cover,_,compact,bandOut,safe⟩ := ReachedNarrowDriverCm.continued big F f
    l p seed c slots budget q solverLimit M qPos fair cursor band mask requests wide firstMiss first later
    clear readFirst readLater sameBand keptBand erased ready solveFits recoverFits
  have result := ReachedNarrowCRTSelectionCm.chosen_guard l p budget q qPos seed slots fair cursor
    quota reply sameReply valid r pub rational fields
  refine ⟨out,paid,ran,cover,?_,bandOut,?_⟩
  · intro i
    simpa only [result] using compact i
  · simpa only [result] using safe

/-- Fixed public data and exact physically published live results over a
fibre. The reference ledger supplies the single marked dependency. -/
structure Receipt (start : Classes u v) (ends : Fin raw → Classes u v) (budget : ℕ)
    (out : Fibre start ends → Store Tape Cell) where
  reference : Ledger (u*v)
  anchor : Fibre start ends
  address : ℕ → ℕ
  aligned : Aligned start anchor address reference
  unit : IsUnit ((canonical start).norm : A u v)
  visited : Finset (Fin raw)
  presents : ∀ r ∈ reference.origins, ∃ i ∈ visited, i.val=address r.index
  dep : Fin (table reference.retained).length → ZMod 2
  mark : Fin (table reference.retained).length
  marked : dep mark=1
  kernel : (PrivateLedgerColumnCm.matrix (table reference.retained)).transpose.mulVec dep=0
  pub : A u v
  norm : pub^2 = ((chosen reference.retained (some (coordinates dep))).map
    (fun r => (r.source.row.original.endpoint.a : A u v))).prod
  early : Fibre start ends → Prop
  earlyReturn : ∀ t, early t → wins (out t)
  visitedEndpoint : ∀ t, ¬early t → ∀ i ∈ visited, ∃ r : Captured start t, r.slot=i
  compared : ∀ t, ¬early t → ∃ (l : Ledger (u*v)) (_ : Aligned start t address l),
    ids address l=ids address reference ∧
    ∀ i, out t (compactAt i)=Compact.output (u*v) (Compare.Guard.answer budget
      (PrivateMixedRecoveryTailCm.scalarRoot ((canonPair start).a : A u v) l.origins
        (some (coordinates dep))) pub) i

theorem receipt_half (start : Classes u v) [Fintype (Fibre start ends)] [Nonempty (Fibre start ends)]
    (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (budget : ℕ)
    (out : Fibre start ends → Store Tape Cell) (r : Receipt start ends budget out) :
    (1:ℝ)/2 ≤ prob (fun t => wins (out t)) := by
  apply ReachedNarrowCRTFibreCm.half start odd cop budget r.address r.reference r.anchor r.aligned r.unit
    r.visited r.presents r.dep r.mark r.marked r.kernel r.pub r.norm r.early out
  · intro t blocked
    by_contra h
    exact unblocked start t r.visited r.unit (r.visitedEndpoint t h) blocked
  · exact r.earlyReturn
  · intro t h
    obtain ⟨l,a,same,compare⟩ := r.compared t h
    exact ⟨l,a,same,compare .flag⟩

/-- Average the reached Compact success flag under the raw uniform draw
law, charging only the endpoint classes with a reached receipt. -/
theorem averaged (start : Classes u v) (odd : Odd (u*v)) (cop : u.Coprime (3*v)) (budget : ℕ)
    (admitted : (Fin raw → Classes u v) → Prop)
    (out : (Fin raw → Classes u v) → Store Tape Cell)
    (accepted : ∀ ends, admitted ends → ∀ [Nonempty (Fibre start ends)],
      Nonempty (Receipt start ends budget (fun t=>out (fun i=>(t i).val)))) :
    (1/2:ℝ)*prob (fun t => admitted (endpointClasses start t)) ≤
      prob (fun t => admitted (endpointClasses start t) ∧ wins (out t)) := by
  apply ReachedCRTClassDebitCm.half start admitted (fun t=>wins (out t))
  intro ends finite nonempty h
  obtain ⟨r⟩ := accepted ends h
  exact receipt_half start odd cop budget _ r

end ReachedNarrowCRTPhysicalCm

#print axioms ReachedNarrowCRTPhysicalCm.unblocked
#print axioms ReachedNarrowCRTPhysicalCm.live
#print axioms ReachedNarrowCRTPhysicalCm.receipt_half
#print axioms ReachedNarrowCRTPhysicalCm.averaged
