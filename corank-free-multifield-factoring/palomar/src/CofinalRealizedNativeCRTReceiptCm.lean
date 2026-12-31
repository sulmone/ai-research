/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeCRTOutputCm
public import CofinalPublicForwardClockCm
public import ReachedNarrowDriverCm
public import ReachedNarrowCRTSelectedDepositCm

@[expose] public section

/-! Deposit the actual bounded public run in the sign-fibre receipt.
The checked comparison sees the Compact result of that same run. -/
noncomputable section
namespace CofinalRealizedNativeCRTReceiptCm

open BitTape BitXCode Finset
open NativeMixedLedger (Family)
open PrivateMixedDriverTailCm (Ledger)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTFibreCm (ids wins)
open ReachedNarrowCRTPublicCm (Common publicResult)
open ReachedNarrowCRTPhysicalCm (Receipt)
open ReachedNarrowCRTSelectedDepositCm (Root)
open ReachedBandPrivateDriverCm (compactAt)
open Wave3GCRTEndpointCertificate (Fibre)
open ReachedCRTCompactCm (Captured)
open SparseSequentialProducts (coordinates)
open PrivateChronological (canonPair)
open KalaiCompositeRow (Classes canonical)
open KalaiCompositeHalving RamifiedTranslation
open DescendantExpandedSparseCm (sparseAnswer sparseCoins)
open CofinalNativeCRTOutputCm (mount)
open CofinalPublicWinningTailCm (Checked Landing Full)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8600000

variable {u v raw k : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {ends : Fin raw→Classes u v}

structure Member (C : Checked) (land : Landing C) (clock : ℕ) (word : List Bool)
    (start : Classes u v) (t : Fibre start ends) (address : ℕ→ℕ)
    (reference : Ledger (u*v)) (F : Family (u*v) k) (body : T)
    (p : PrivateMixedRationalTailCm.Caps) (budget q : ℕ) (positive : 0<q)
    (slots : List (ResidentRecipeQueueCm.Source (u*v) k F body))
    (commonFair : Stream) (commonCursor : ℕ) (out : Store Compact.Stack Cell) where
  ledger : Ledger (u*v)
  original : Aligned start t address ledger
  common : Common reference ledger
  fair : Stream
  cursor : ℕ
  publicCoins : Draw.Covers fair cursor (sparseCoins reference.records reference.count commonFair commonCursor)
  state : Store (Full C) Cell
  used : List Bool
  tail : List Bool
  work : ℕ
  consumed : word=used++tail
  fits : work ≤ clock
  ran : Draw.Runs C.raw.rule land.pc land.store C.raw.done state used work
  observed : ∀ i,state (.inl i)=out i
  written : ∀ i,out i=Compact.output (u*v)
    (PrivateMixedDriverTailCm.chosen ledger p budget q positive ((canonPair start).a : A u v)
      slots fair cursor).answer i

theorem Member.read_win {C : Checked} {land : Landing C} {clock : ℕ} {word : List Bool}
    {start : Classes u v} {t : Fibre start ends} {address : ℕ→ℕ}
    {reference : Ledger (u*v)} {F : Family (u*v) k} {body : T}
    {p : PrivateMixedRationalTailCm.Caps} {budget q : ℕ} {positive : 0<q}
    {slots : List (ResidentRecipeQueueCm.Source (u*v) k F body)}
    {commonFair : Stream} {commonCursor : ℕ} {out : Store Compact.Stack Cell}
    (m : Member C land clock word start t address reference F body p budget q positive slots commonFair commonCursor out)
    (winner : wins (mount out)) :
    (CofinalPublicWinningTailCm.finish C land clock).read word=some (true,m.tail) := by
  have shown := m.observed .flag
  rw [(CofinalNativeCRTOutputCm.winner out).mp winner] at shown
  exact (congrArg (CofinalPublicWinningTailCm.finish C land clock).read m.consumed).trans
    (CofinalPublicForwardClockCm.winner C land clock m.ran m.fits shown m.tail)

theorem receipt (C : Checked) (clock : ℕ) (start : Classes u v) (address : ℕ → ℕ)
    (reference : Ledger (u*v)) (anchor : Fibre start ends)
    (original : Aligned start anchor address reference)
    (unit : IsUnit ((canonical start).norm : A u v))
    (visited : Finset (Fin raw))
    (presents : ∀ r ∈ reference.origins, ∃ i ∈ visited,i.val=address r.index)
    (F : Family (u*v) k) (f : T) (p : PrivateMixedRationalTailCm.Caps)
    (budget q : ℕ) (positive : 0<q) (quota : q ≤ reference.count)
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
    (land : Fibre start ends→Landing C) (word : Fibre start ends→List Bool)
    (early : Fibre start ends→Prop) (out : Fibre start ends→Store Compact.Stack Cell)
    (earlyReturn : ∀ t,early t→wins (mount (out t)))
    (visitedEndpoint : ∀ t,¬early t→∀ i∈visited,∃ r : Captured start t,r.slot=i)
    (ran : ∀ t,¬early t→Nonempty (Member C (land t) clock (word t) start t address reference
      F f p budget q positive slots fair cursor (out t))) :
    Nonempty (Receipt start ends budget (fun t=>mount (out t))) := by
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
    rw [CofinalNativeCRTOutputCm.mounted]
    have written := seen.written i
    rw [guard] at written
    exact written

end CofinalRealizedNativeCRTReceiptCm

#print axioms CofinalRealizedNativeCRTReceiptCm.Member.read_win
#print axioms CofinalRealizedNativeCRTReceiptCm.receipt
