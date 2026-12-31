/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOddTwoPassRationalReceiptCm
public import CofinalLiveRationalFrontierCm
public import CofinalReachedColumnOriginsCm
public import WideDirectReturnedColumnsCm
public import WideAuxHandoffCm
public import Batteries.Tactic.OpenPrivate
import all WideNarrowPeelingCm

@[expose] public section

/-! The physical Wide book contributes its own exact rational requests
to Narrow. The accepted original Main mask and the reached two-pass
history together bound every remaining rational prime. -/
noncomputable section
namespace CofinalActualBookRationalOrderCm

open BitTape Filter
open CappedPrivateDescendantDemandCm (Record)
open WideReachedQueueBookCm (Book outcome)
open WideReachedQueueArchiveCm (Item items)
open WideCompletionGateCm (eligible qualified)
open WideAuxNumericScheduleCm (Rates mount)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open CofinalOddLiveRationalOrderCm (History rule_parent eventual)
open AuxiliaryPrintedScales (alphabet)
open Coppersmith (kappa_u)
open PairedBandRuleSemanticsCm (Allowed Covered OrderedCoverage)
open PhysicalSignedPeelingCm (StampedAtom)
open OrderedPhysicalPeelCm (Rule peeled)
open ReachedNarrowMultiRuleFramesCm (Multi rules)
open HistoryDemandClosureCm (MainOffered)
open PrivateMixedDriverTailCm (Ledger)
open InitialMainSignedLedgerCm (ReachedRow)
open ReachedMixedLedgerCm (Ready)
open CofinalTypedTerminalAtomCm (Corrected)
open FifthOwnRationalPopulation (rationalCutoff)
open private prepend from WideNarrowPeelingCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9700000
set_option synthInstance.maxSize 180000

def receipt {N : ℕ} (x : Item N) : WideNarrowReceiptCm.Receipt N :=
  ⟨x.occurrence,x.ordinal,x.prime,x.reply,x.raw.right⟩

theorem signed {N : ℕ} (x : Item N) : (receipt x).signed=x.raw := by rfl

def augmented {N : ℕ} (main : List (Record N)) (xs : List (Item N)) :=
  main++xs.map (fun x=>(receipt x).record)

abbrev Ceiling (r : Rates) (N : ℕ) :=
  ∀ f : BitTape.Public.Field N,
    f.d=ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate r.base) N →
    ∀ p occurrence ordinal coins tail w,
      (mount r f).top p coins=some (.row w,tail) →
      ∀ q e,(Sum.inl (.prime q),e)∈(WideAuxSignedCm.rule occurrence ordinal p w).2 →
        q ≤ alphabet kappa_u (103/100) N

theorem eventual_ceiling (r : Rates) (positive : 0<(r.base:ℝ))
    (rad : (r.rational:ℝ)=RetimedWideGeometryCm.rationalCap) :
    ∀ᶠ N : ℕ in atTop,Ceiling r N := WideAuxHandoffCm.narrow r positive rad

private theorem augmented_has {N : ℕ} {c : RelaxedDispatchCm.Mount N} {x : Item N} {w : Word}
    (main : List (Record N)) (xs : List (Item N)) (found : x∈xs) (received : x.reply=.row w)
    {used tail : List Bool} (returned : c.top x.prime used=some (.row w,tail))
    {p : ℕ} {z : ℤ} (inRule : (Sum.inl (.prime p),z)∈(WideAuxSignedCm.rule x.occurrence x.ordinal x.prime w).2)
    (positive : 0<p) : MainOffered (augmented main xs) p := by
  let h : WideNarrowPeelingCm.Hit c x.occurrence := ⟨x.ordinal,x.prime,w,used,tail,returned⟩
  have same : (receipt x).record=h.receipt.record := by
    simp only [receipt,WideNarrowReceiptCm.Receipt.record,received,h,WideNarrowPeelingCm.Hit.receipt]
  obtain ⟨row,present,needed⟩ := WideNarrowPeelingCm.source_demand h main inRule positive
  refine ⟨row,?_,needed⟩
  rcases List.mem_append.mp present with saved|new
  · exact List.mem_append_left _ saved
  · have eq := List.mem_singleton.mp new
    subst row
    exact List.mem_append_right _ (same ▸ List.mem_map_of_mem found)

theorem ordered_book {N base top occurrence ordinal : ℕ}
    (r : Rates) (f : BitTape.Public.Field N)
    (degree : f.d=ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate r.base) N)
    (cap : Ceiling r N) (ps : List ℕ) (book : Book (mount r f) ps)
    (main : List (Record N)) (ms : List Multi)
    (history : History (augmented main (items occurrence ordinal ps (outcome (mount r f) ps book))) base top [] ms)
    (topFits : alphabet kappa_u (103/100) N ≤ top) (origin : ℕ) (report : List Bool) :
    OrderedCoverage base
      (eligible report (WideReachedQueueArchiveCm.rules (items occurrence ordinal ps (outcome (mount r f) ps book)))++
        rules origin ms) := by
  apply prepend _ _ _ (CofinalOddLiveRationalOrderCm.ordered_narrow history origin)
  intro rule paid
  have all : rule∈WideReachedQueueArchiveCm.rules
      (items occurrence ordinal ps (outcome (mount r f) ps book)) := by
    unfold eligible at paid
    split at paid
    · cases paid
    · exact paid
  obtain ⟨x,atQueue,returnedRule⟩ := List.mem_filterMap.mp all
  cases received : x.reply with
  | failed => simp [WideReachedQueueArchiveCm.Item.rule,received] at returnedRule
  | factor d proper => simp [WideReachedQueueArchiveCm.Item.rule,received] at returnedRule
  | row w =>
    have same : WideAuxSignedCm.rule x.occurrence x.ordinal x.prime w=rule :=
      Option.some.inj (by simpa only [WideReachedQueueArchiveCm.Item.rule,received] using returnedRule)
    rw [←same]
    obtain ⟨_,reader⟩ := WideReachedQueueBookCm.book_read (mount r f) ps book
    obtain ⟨used,tail,read⟩ := WideDirectReturnedColumnsCm.item_read ps occurrence ordinal reader x atQueue
    rw [received] at read
    intro entry inspected
    rcases entry with ⟨(k|a),z⟩
    · cases k with
      | sign => exact Or.inl trivial
      | denominator => exact Or.inl trivial
      | prime p =>
        by_cases small : p ≤ base
        · exact Or.inl small
        · have enough := cap f degree x.prime x.occurrence x.ordinal used tail w read p z inspected
          have requestSource := augmented_has main _ atQueue received read inspected (by omega)
          obtain ⟨m,present,parent⟩ := eventual history p (Or.inl requestSource)
            (Nat.lt_of_not_ge small) (enough.trans topFits)
          obtain ⟨replacement,remaining,key⟩ := rule_parent (i:=origin) present
          exact Or.inr ⟨replacement,remaining,by rw [key,parent]⟩
    · exact Or.inl trivial

private theorem selected_slot {A : Type} (rs : List A) (mask : List Bool) (r : A)
    (selected : r∈DescendantExpandedSparseCm.selected rs mask) :
    ∃ j : ℕ,rs[j]?=some r ∧ mask[j]?=some true := by
  induction rs generalizing mask with
  | nil => simp [DescendantExpandedSparseCm.selected] at selected
  | cons a rs ih =>
    cases mask with
    | nil => simp [DescendantExpandedSparseCm.selected] at selected
    | cons b bs =>
      cases b with
      | false =>
        have rest : r∈DescendantExpandedSparseCm.selected rs bs := by
          simpa [DescendantExpandedSparseCm.selected] using selected
        obtain ⟨j,source,keep⟩ := ih bs rest
        exact ⟨j+1,by simpa only [List.getElem?_cons_succ] using source,
          by simpa only [List.getElem?_cons_succ] using keep⟩
      | true =>
        have next : r∈a::DescendantExpandedSparseCm.selected rs bs := by
          simpa [DescendantExpandedSparseCm.selected] using selected
        rcases List.mem_cons.mp next with rfl|rest
        · exact ⟨0,rfl,rfl⟩
        · obtain ⟨j,source,keep⟩ := ih bs rest
          exact ⟨j+1,by simpa only [List.getElem?_cons_succ] using source,
          by simpa only [List.getElem?_cons_succ] using keep⟩

def mainRecords {N : ℕ} (l : Ledger N) : List (Record N) :=
  l.original.map (fun r=>(r.index,r.answer))

structure MainReceipt {N : ℕ} (l : Ledger N) (base : ℕ)
    (wideCerts narrowCerts : List PrivateCompletionMaskCm.Certificate) : Prop where
  numbered : l.original.map ReachedRow.index=List.range' 0 l.original.length
  stock : ∀ t∈mainRecords l,CofinalMainStockReceiptCm.StockRecord (rationalCutoff N) t.2
  mask : l.mask=SuccessfulDescendantMaskCm.mask (mainRecords l) (qualified l.report wideCerts narrowCerts)
    base (rationalCutoff N)

theorem original {N base : ℕ} (l : Ledger N) (xs : List (Item N)) (ms : List Multi)
    (actual : MainReceipt l base (WideReachedQueueArchiveCm.certificates xs) (ms.map Multi.certificate))
    (wideRead : l.resident.wide=WideReachedQueueArchiveCm.rules xs)
    (narrowRead : l.resident.narrow=rules l.resident.probes.base ms)
    (r : Ready (N:=N) l.resident l.windows.field l.report l.peelLimit) (retained : r∈l.retained) :
    ∀ e∈r.signed.entries,Covered base (eligible l.report l.resident.wide++l.resident.narrow) e.1 := by
  have source : r.source∈DescendantExpandedSparseCm.selected l.original l.mask := by
    rw [←l.selected]
    exact List.mem_map_of_mem retained
  obtain ⟨j,atSlot,accepted⟩ := selected_slot l.original l.mask r.source source
  have jlt : j<l.original.length := (List.getElem?_eq_some_iff.mp atSlot).1
  have numbering := congrArg (fun xs : List ℕ=>xs[j]?) actual.numbered
  rw [List.getElem?_map,atSlot,List.getElem?_range' jlt] at numbering
  have index : r.source.index=j := by simpa using numbering
  have stable := r.valid
  cases returned : r.source.answer with
  | failed =>
    rw [ReachedRow.sparse,returned] at stable
    cases stable
  | factor d proper =>
    rw [ReachedRow.sparse,returned] at stable
    cases stable
  | row data =>
    rw [ReachedRow.sparse,returned] at stable
    have exactRow : InitialMainSignedRowCm.signedRow l.windows.field j data=r.signed := by
      rw [←index]
      exact Option.some.inj stable
    have stored : (mainRecords l)[j]?=some (j,.row data) := by
      simp only [mainRecords,List.getElem?_map,atSlot,Option.map_some,index,returned]
    have acceptedStock := actual.stock _ (List.mem_iff_getElem?.mpr ⟨j,stored⟩)
    rw [actual.mask] at accepted
    have wideTarget : ∀ c∈WideReachedQueueArchiveCm.certificates xs,∃ r∈l.resident.wide,r.1=.prime c.1 := by
      rw [wideRead]
      exact fun _ seen=>WideReachedQueueArchiveCm.rule_target xs seen
    have narrowTarget : ∀ c∈ms.map Multi.certificate,∃ r∈l.resident.narrow,r.1=.prime c.1 := by
      intro c seen
      obtain ⟨m,used,rfl⟩ := List.mem_map.mp seen
      rw [narrowRead]
      exact rule_parent used
    rw [←exactRow]
    exact CofinalLiveRationalFrontierCm.original (mainRecords l) _ _ l.report l.resident.wide
      l.resident.narrow wideTarget narrowTarget data stored acceptedStock accepted

theorem no_high {N base top occurrence ordinal : ℕ}
    (rates : Rates) (f : BitTape.Public.Field N)
    (degree : f.d=ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate rates.base) N)
    (cap : Ceiling rates N) (ps : List ℕ) (book : Book (mount rates f) ps) (l : Ledger N)
    (first later : List Multi) (out : Store NarrowOddHistoryTwoPassCm.Tape Cell)
    (mounted : CofinalOddTwoPassRationalReceiptCm.Finished
      (augmented (mainRecords l) (items occurrence ordinal ps (outcome (mount rates f) ps book))) base top first later out)
    (topFits : alphabet kappa_u (103/100) N ≤ top)
    (wideRead : l.resident.wide=WideReachedQueueArchiveCm.rules (items occurrence ordinal ps (outcome (mount rates f) ps book)))
    (narrowRead : l.resident.narrow=rules l.resident.probes.base (first++later))
    (main : MainReceipt l base
      (WideReachedQueueArchiveCm.certificates (items occurrence ordinal ps (outcome (mount rates f) ps book)))
      ((first++later).map Multi.certificate))
    (r : Ready (N:=N) l.resident l.windows.field l.report l.peelLimit) (retained : r∈l.retained) :
    ∀ e∈(peeled r.signed (eligible l.report l.resident.wide++l.resident.narrow)).entries,Allowed base e.1 := by
  have sequence : OrderedCoverage base (eligible l.report l.resident.wide++l.resident.narrow) := by
    rw [wideRead,narrowRead]
    exact ordered_book rates f degree cap ps book (mainRecords l) (first++later) mounted.coverage
      topFits l.resident.probes.base l.report
  exact PairedBandRuleSemanticsCm.no_remaining_descendants base _ r.signed.entries
    (original l _ (first++later) main wideRead narrowRead r retained) sequence

theorem no_high_flag {N base : ℕ} {c : MixedMainFrameCallbackCm.Resident} {field limit : ℕ}
    {report : List Bool} (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    (closed : ∀ e∈(peeled r.signed (eligible report c.wide++c.narrow)).entries,Allowed base e.1)
    (p : ℕ) (high : base<p) :
    SparseParityRuns.weight id (Wave3GCRTParityLabels.code (.prime p)) r.expanded.expanded.terms=0 := by
  by_contra used
  obtain ⟨z,hit⟩ := CofinalReachedColumnOriginsCm.rational_origin r corrected (.prime p) used
  exact (Nat.not_le_of_gt high) (closed (.inl (.prime p),z) hit)

end CofinalActualBookRationalOrderCm

#print axioms CofinalActualBookRationalOrderCm.eventual_ceiling
#print axioms CofinalActualBookRationalOrderCm.ordered_book
#print axioms CofinalActualBookRationalOrderCm.original
#print axioms CofinalActualBookRationalOrderCm.no_high
#print axioms CofinalActualBookRationalOrderCm.no_high_flag
