/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTPublicReturnCm
public import ReachedNarrowCRTDependencyCm
public import ReachedNarrowCRTPhysicalCm

@[expose] public section

/-! Construct a class-fibre receipt from the actual continued Compact
returns, one marked sparse reply and the common public transcript. -/
noncomputable section
namespace ReachedNarrowCRTLiveReceiptCm

open BitTape BitXCode KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open NativeMixedLedger (Family)
open PrivateMixedDriverTailCm (Ledger chosen)
open InitialMainSignedLedgerCm (ReachedRow)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTFibreCm (ids wins)
open ReachedNarrowCRTPublicCm (Common publicResult)
open ReachedNarrowCRTPhysicalCm (Receipt)
open ReachedBandPrivateDriverCm (Tape compactAt)
open Wave3GCRTEndpointCertificate (Fibre)
open ReachedCRTCompactCm (Captured)
open SparseSequentialProducts (coordinates)
open ExpandedLedgerSurveyCm (rows)
open PrivateChronological (canonPair)
open DescendantExpandedSparseCm (sparseAnswer sparseCoins)
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 8100000
set_option synthInstance.maxSize 130000

structure Published {N k : ℕ} [NeZero N] (F : Family N k) (f : T) (big : 1<N)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (budget q : ℕ) (positive : 0<q)
    (seed : ZMod N) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (fair : Stream) (cursor : ℕ) (out : Store Tape Cell) where
  before : Store Tape Cell
  coins : List Bool
  work : ℕ
  ran : (ReachedNarrowDriverCm.block (F:=F) (f:=f) big).Exec before out coins work
  covered : Draw.Covers fair cursor coins
  wire : ∀ i,out (compactAt i)=Compact.output N (chosen l p budget q positive seed slots fair cursor).answer i

variable {u v raw k : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {ends : Fin raw → Classes u v}

structure Member (start : Classes u v) (t : Fibre start ends) (address : ℕ → ℕ)
    (reference : Ledger (u*v)) (F : Family (u*v) k) (f : T) (big : 1<u*v)
    (p : PrivateMixedRationalTailCm.Caps) (budget q : ℕ) (positive : 0<q)
    (slots : List (ResidentRecipeQueueCm.Source (u*v) k F f))
    (commonFair : Stream) (commonCursor : ℕ) (out : Store Tape Cell) where
  ledger : Ledger (u*v)
  original : Aligned start t address ledger
  common : Common reference ledger
  fair : Stream
  cursor : ℕ
  publicCoins : Draw.Covers fair cursor (sparseCoins reference.records reference.count commonFair commonCursor)
  published : Published F f big ledger p budget q positive ((canonPair start).a : A u v) slots fair cursor out

theorem receipt (start : Classes u v) (address : ℕ → ℕ)
    (reference : Ledger (u*v)) (anchor : Fibre start ends)
    (original : Aligned start anchor address reference)
    (unit : IsUnit ((canonical start).norm : A u v))
    (visited : Finset (Fin raw))
    (presents : ∀ r ∈ reference.origins, ∃ i ∈ visited,i.val=address r.index)
    (F : Family (u*v) k) (f : T) (big : 1<u*v) (p : PrivateMixedRationalTailCm.Caps)
    (budget q : ℕ) (positive : 0<q) (quota : q≤reference.count)
    (slots : List (ResidentRecipeQueueCm.Source (u*v) k F f))
    (fair : Stream) (cursor : ℕ)
    (accepted : (sparseAnswer reference.records (Nat.lt_of_lt_of_le positive quota)
      reference.countFits fair cursor).isSome=true)
    (pub : A u v)
    (root : publicResult reference p F budget (ResidentRecipeRecoveryMountCm.ready slots)
      (sparseAnswer reference.records (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)=.row pub)
    (square : pub^2=((SelectedRationalRootsCm.chosen reference.retained
      (sparseAnswer reference.records (Nat.lt_of_lt_of_le positive quota) reference.countFits fair cursor)).map
      (fun r=>(r.source.row.original.endpoint.a : A u v))).prod)
    (early : Fibre start ends→Prop) (out : Fibre start ends→Store Tape Cell)
    (earlyReturn : ∀ t,early t→wins (out t))
    (visitedEndpoint : ∀ t,¬early t→∀ i∈visited,∃ r : Captured start t,r.slot=i)
    (ran : ∀ t,¬early t→Nonempty (Member start t address reference F f big p budget q positive slots fair cursor (out t))) :
    Nonempty (Receipt start ends budget out) := by
  obtain ⟨dep,mark,marked,kernel,reply⟩ :=
    ReachedNarrowCRTDependencyCm.live reference q positive quota fair cursor accepted
  refine ⟨{
    reference := reference
    anchor := anchor
    address := address
    aligned := original
    unit := unit
    visited := visited
    presents := presents
    dep := dep
    mark := mark
    marked := marked
    kernel := kernel
    pub := pub
    norm := ?_
    early := early
    earlyReturn := earlyReturn
    visitedEndpoint := visitedEndpoint
    compared := ?_
  }⟩
  · rw [reply] at square
    exact square
  · intro t notEarly
    obtain ⟨seen⟩ := ran t notEarly
    have same := ReachedNarrowCRTPublicCm.inventory seen.common
    have slotsSame : ids address seen.ledger=ids address reference := by
      have h := congrArg (List.map address) same.2.2.1
      simpa only [ids,List.map_map,Function.comp_def] using h.symm
    have count : reference.count=seen.ledger.count := same.2.2.2
    have enough : q ≤ seen.ledger.count := count ▸ quota
    have commonReply : sparseAnswer seen.ledger.records (Nat.lt_of_lt_of_le positive enough)
        seen.ledger.countFits seen.fair seen.cursor = some (coordinates dep) :=
      (ReachedNarrowCRTPublicReturnCm.same_sparse_replay seen.common
        (Nat.lt_of_lt_of_le positive quota) (Nat.lt_of_lt_of_le positive enough)
        fair seen.fair cursor seen.cursor seen.publicCoins).symm.trans reply
    have shared : publicResult seen.ledger p F budget (ResidentRecipeRecoveryMountCm.ready slots)
        (some (coordinates dep))=.row pub := by
      unfold publicResult
      rw [←same.1]
      have rootAt := root
      rw [reply] at rootAt
      exact rootAt
    have guard := ReachedNarrowCRTPublicReturnCm.guard seen.ledger p budget q positive
      ((canonPair start).a : A u v) slots seen.fair seen.cursor enough _ commonReply rfl pub shared
    refine ⟨seen.ledger,seen.original,slotsSame,?_⟩
    intro i
    have written := seen.published.wire i
    rw [guard] at written
    exact written

end ReachedNarrowCRTLiveReceiptCm

#print axioms ReachedNarrowCRTLiveReceiptCm.receipt
