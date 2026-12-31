/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMatchedJoinCm
public import BulkMarkedBatchJoinCm
public import Batteries.Tactic.OpenPrivate
import all BulkMarkedBatchJoinCm

public section

/-! Use the actual ordinary bulk report emitter and its radix result
as the lookup side of the source regrouping. -/
noncomputable section
namespace BulkMatchedOrdinaryCm

open BitTape BitXCode BitTape.Packing
open BandShellRequestsCm (Request Label labels)
open BulkMarkedReportBatchCm (Report)
open ExpandedRadixRecoveryCm (injection)
open private restore inverts from BulkMarkedBatchJoinCm

set_option maxRecDepth 35000
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 100000

abbrev Batch := BulkMarkedBatchJoinCm.Tape
abbrev Tape := Batch ⊕ (Walk.Port ⊕ NarrowSourceRepliesCm.Tape)

@[expose] def bank (ordinary : Store Batch Cell) (source : Store Walk.Port Cell) (paired : Store NarrowSourceRepliesCm.Tape Cell) :
    Store Tape Cell := Sum.elim ordinary (Sum.elim source paired)

private def batchLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def regroupPort : BulkMatchedJoinCm.Tape→Tape
  | .inl p=>.inl (BulkMarkedBatchJoinCm.joinPort p)
  | .inr p=>.inr p

private def regroup := injection regroupPort (by
  rintro (i|p) (j|q) h
  · have equal := (inverts i).symm.trans ((congrArg restore (Sum.inl.inj h)).trans (inverts j))
    exact congrArg Sum.inl (Option.some.inj equal)
  · cases h
  · cases h
  · cases h; rfl)

def block := (batchLink.subcall BulkMarkedBatchJoinCm.block).seq (regroup.subcall BulkMatchedJoinCm.block)
@[expose] def resultAt : Tape := .inr (.inr NarrowSourceRepliesPairCm.ledgerAt)

@[expose] def drained (s : Store Batch Cell) : Store Batch Cell
  | .inr (.inl .result)=>[]
  | p=>s p

private theorem original (w : ℕ) (ordinary : List Report) (needed : List Label) (i : BulkMarkedRadixCm.Tape) :
    BulkMarkedBatchJoinCm.done w ordinary needed (BulkMarkedBatchJoinCm.joinPort i) =
      BulkMarkedRadixCm.done w (BulkMarkedBatchJoinCm.entries ordinary) needed i := by
  rcases i with i|b
  · cases i <;> rfl
  · cases b <;> rfl

private theorem retained (w : ℕ) (ordinary : List Report) (needed : List Label) (i : BulkMarkedRadixCm.Tape) :
    drained (BulkMarkedBatchJoinCm.done w ordinary needed) (BulkMarkedBatchJoinCm.joinPort i) =
      BulkMatchedJoinCm.drained (BulkMarkedRadixCm.done w (BulkMarkedBatchJoinCm.entries ordinary) needed) i := by
  rcases i with i|b
  · cases i <;> rfl
  · cases b <;> rfl

theorem reached (w b M U : ℕ) (ordinary : List Report) (source : List Request)
    (total : NarrowSourceRepliesFencesCm.span source<2^w)
    (fences : ∀ j∈NarrowSourceRepliesFencesCm.boundedJobs w 0 source (by simpa using total),
      NarrowSourceRepliesFencesCm.room j≤U ∧
      TreeIO.width (NarrowSourceRepliesFencesCm.input j)≤U ∧
      TreeIO.width (NarrowSourceRepliesFencesCm.context j)≤U ∧
      TreeIO.width (NarrowSourceRepliesFencesCm.endContext j)≤U ∧ (NarrowSourceRepliesFencesCm.output j).length≤U)
    (fits : ∀ r∈ordinary, r.width=w ∧ BulkMarkedReportBatchCm.visits r≤M ∧
      TreeIO.width (BulkMarkedReportBatchCm.input r)≤M ∧ TreeIO.width (num w)≤M ∧
      (BulkMarkedReportBatchCm.output r).length≤M)
    (queryFit : ∀ l∈source.flatMap labels,BulkMarkedDictionaryCm.key l<2^w)
    (entryFit : ∀ e∈BulkMarkedBatchJoinCm.entries ordinary,
      BulkMarkedDictionaryCm.key e.tag<2^w ∧ (TreeIO.word e.witness.tree).length≤b)
    (prior : List Cell) :
    let needed := source.flatMap labels
    let es := BulkMarkedBatchJoinCm.entries ordinary
    let sourceState := Walk.place (batch BandShellRequestsCm.input source) (.pair (num 0) (num w)) []
    let old := NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] prior
    ∃ items paid, items.map NarrowSourceRepliesCm.Item.source=source ∧
      (∀ s∈items,s.good) ∧ NarrowSourceRepliesCm.exactHits w es 0 items ∧
      block.Exec (bank (BulkMarkedBatchJoinCm.start w ordinary needed) sourceState old)
        (bank (drained (BulkMarkedBatchJoinCm.done w ordinary needed))
          (Walk.place [] (.pair (num (NarrowSourceRepliesFencesCm.span source)) (num w)) [])
          (NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] []
            ((NarrowSourceRepliesCm.archive items).reverse++prior))) paid := by
  intro needed es sourceState old
  have ticketCount : needed.length≤2^w := by
    change (source.flatMap labels).length≤2^w
    rw [List.length_flatMap]
    exact total.le
  obtain ⟨joined,actual⟩ := BulkMarkedBatchJoinCm.reached w b M ordinary needed fits queryFit ticketCount entryFit
  let recorded := BulkMarkedBatchJoinCm.done w ordinary needed
  have a := batchLink.subrun joined (m:=bank (BulkMarkedBatchJoinCm.start w ordinary needed) sourceState old)
    (s:=bank recorded sourceState old) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · rw [batchLink.forward i (.inl i) rfl] at h
        cases h
      · rfl)
  obtain ⟨items,fee,origin,matched,coverage,paired⟩ :=
    BulkMatchedJoinCm.reached w b U es source total fences (fun e h=>(entryFit e h).2) prior
  let forward := Walk.place [] (.pair (num (NarrowSourceRepliesFencesCm.span source)) (num w)) []
  let output := NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] []
    ((NarrowSourceRepliesCm.archive items).reverse++prior)
  have b' := regroup.subrun paired (m:=bank recorded sourceState old) (s:=bank (drained recorded) forward output)
    (by rintro (i|p); exact (original w ordinary needed i).symm; cases p <;> rfl)
    (by rintro (i|p); exact (retained w ordinary needed i).symm; cases p <;> rfl) (by
      rintro ((r|(r|z))|p) h
      · rfl
      · cases r <;> first | rfl | (exfalso; exact (show False from by
          change regroup.fromSlot (regroupPort (.inl (.inl .result)))=none at h
          rw [regroup.forward _ _ rfl] at h
          cases h))
      · rfl
      · change regroup.fromSlot (regroupPort (.inr p))=none at h
        rw [regroup.forward _ _ rfl] at h
        cases h)
  exact ⟨items,_,origin,matched,coverage,a.seq b'⟩

end BulkMatchedOrdinaryCm

#print axioms BulkMatchedOrdinaryCm.reached
