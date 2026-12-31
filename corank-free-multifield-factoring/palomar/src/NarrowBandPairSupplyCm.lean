/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandTargetLookupCm

public section

/-! Mount one target lookup directly on the reached pair ledger. Only
the pair log is consumed on the original bulk carrier. -/
noncomputable section
namespace NarrowBandPairSupplyCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowSourceRepliesCm (Item archive)
open NarrowBandTargetRowsCm (Job rows)
open NarrowBandTargetLookupCm (replies)

set_option maxRecDepth 35500
set_option maxHeartbeats 6700000
set_option synthInstance.maxSize 100000

abbrev Bulk := BulkMatchedOrdinaryCm.Tape
abbrev Target := NarrowBandTargetLookupCm.Tape
abbrev Tape := Bulk ⊕ (Walk.Port ⊕ Target)

@[expose] def bank (bulk : Store Bulk Cell) (format : Store Walk.Port Cell) (targets : Store Target Cell) :
    Store Tape Cell := Sum.elim bulk (Sum.elim format targets)

@[expose] def resultAt : Tape := .inr (.inr NarrowBandTargetLookupCm.resultAt)

@[expose] def drained (bulk : Store Bulk Cell) : Store Bulk Cell :=
  fun p=>if p=BulkMatchedOrdinaryCm.resultAt then [] else bulk p

private def flushPort : Bool→Tape
  | false=>.inl BulkMatchedOrdinaryCm.resultAt
  | true=>.inr (.inl .src)

private def orient := injection flushPort (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)
private def emit := injection (fun p : Walk.Port=>(.inr (.inl p) : Tape))
  (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))

private def targetPort : Target→Tape
  | .inl .values=>.inr (.inl .src)
  | p=>.inr (.inr p)

private def lookup := injection targetPort (by
  rintro (a|a) (b|b) h
  · cases a <;> cases b <;> cases h <;> rfl
  · cases a <;> cases h
  · cases b <;> cases h
  · cases h; rfl)

private theorem off {I : Type} (link : Link I Tape) (p : Tape) (no : link.fromSlot p=none)
    (i : I) (on : link.toSlot i=some p) : False := by
  rw [link.forward i p on] at no
  cases no

def block := ((orient.subcall PrivateRowChronologyCm.flush).seq
  (emit.subcall NarrowBandTargetRowsCm.block)).seq (lookup.subcall NarrowBandTargetLookupCm.block)

@[expose] def parked (look : Store Target Cell) : Store Target Cell
  | .inl .values=>[]
  | p=>look p

@[expose] def start (bulk : Store Bulk Cell) (w : ℕ) (targets : List ℕ) :=
  bank bulk (Walk.place [] (num w) []) (parked (NarrowBandTargetLookupCm.start w [] targets))

@[expose] def done (bulk : Store Bulk Cell) (w : ℕ) (items : List Item) (targets : List ℕ) :=
  let look := NarrowBandTargetLookupCm.done w items targets
  bank (drained bulk) (Walk.place (look (.inl .values)) (num w) []) (parked look)

@[expose] def price (w b M : ℕ) (items : List Item) (targets : List ℕ) :=
  (archive items).length+1+1+NarrowBandTargetRowsCm.price M items.length+1+
    NarrowBandTargetLookupCm.price w b items targets

theorem reached (bulk : Store Bulk Cell) (w b M : ℕ) (jobs : List Job) (targets : List ℕ)
    (actual : bulk BulkMatchedOrdinaryCm.resultAt=(archive (jobs.map Job.item)).reverse)
    (fit : ∀ j∈jobs, j.width=w ∧ NarrowBandTargetRowsCm.room j≤M ∧ TreeIO.width (NarrowBandTargetRowsCm.input j)≤M ∧
      TreeIO.width (NarrowBandTargetRowsCm.context j)≤M ∧ (NarrowBandTargetRowsCm.output j).length≤M)
    (queryFit : ∀ p∈targets,p<2^w) (count : targets.length≤2^w)
    (entryFit : ∀ r∈rows (jobs.map Job.item),r.1<2^w ∧ r.2.length≤b) :
    block.Exec (start bulk w targets) (done bulk w (jobs.map Job.item) targets)
      (price w b M (jobs.map Job.item) targets) := by
  let items := jobs.map Job.item
  let saved := archive items
  let request := parked (NarrowBandTargetLookupCm.start w [] targets)
  let forward := bank (drained bulk) (Walk.place saved (num w) []) request
  let encoded := bank (drained bulk) (Walk.place (BitTape.input w (rows items)) (num w) []) request
  have orientRun := orient.subrun (PrivateRowChronologyCm.flush_exec saved [])
    (m:=start bulk w targets) (s:=forward) (by intro i; cases i; exact actual.symm; rfl)
    (by
      intro i
      cases i
      · change []=drained bulk BulkMatchedOrdinaryCm.resultAt
        simp [drained]
      · change saved++[]=saved
        exact List.append_nil _)
    (by
      rintro (i|(i|i)) no
      · by_cases used : i=BulkMatchedOrdinaryCm.resultAt
        · subst i
          exact False.elim (off orient _ no false rfl)
        · simp [forward,start,bank,drained,used]
      · cases i <;> first | rfl | exact False.elim (off orient _ no true rfl)
      · rfl)
  have input : saved=batch NarrowBandTargetRowsCm.input jobs := by
    simp only [saved,items,archive,batch,List.flatMap_map]
    rfl
  have emitRun := emit.subrun (NarrowBandTargetRowsCm.reached jobs w M fit)
    (m:=forward) (s:=encoded)
    (by
      intro i
      change Walk.place (batch NarrowBandTargetRowsCm.input jobs) (num w) [] i = Walk.place saved (num w) [] i
      rw [input])
    (fun _=>rfl) (by
      rintro (i|(i|i)) no
      · rfl
      · exact False.elim (off emit _ no i rfl)
      · rfl)
  have read := lookup.subrun (NarrowBandTargetLookupCm.reached w b items targets queryFit count entryFit)
    (m:=encoded) (s:=done bulk w items targets)
    (by rintro (i|b); cases i <;> rfl; cases b <;> rfl)
    (by rintro (i|b); cases i <;> rfl; cases b <;> rfl)
    (by
      rintro (i|(i|(i|b))) no
      · rfl
      · cases i <;> first | rfl | exact False.elim (off lookup _ no (.inl .values) rfl)
      · cases i with
        | edges => exact False.elim (off lookup _ no (.inl .edges) rfl)
        | values => rfl
        | result => exact False.elim (off lookup _ no (.inl .result) rfl)
        | oldEdges => exact False.elim (off lookup _ no (.inl .oldEdges) rfl)
        | oldValues => exact False.elim (off lookup _ no (.inl .oldValues) rfl)
        | buffer => exact False.elim (off lookup _ no (.inl .buffer) rfl)
      · exact False.elim (off lookup _ no (.inr b) rfl))
  simpa only [block,price,saved,items,List.length_map,Nat.add_assoc] using (orientRun.seq emitRun).seq read

theorem result (bulk : Store Bulk Cell) (w : ℕ) (items : List Item) (targets : List ℕ) :
    done bulk w items targets resultAt=BitTape.output w (replies w items targets) := by rfl

end NarrowBandPairSupplyCm

#print axioms NarrowBandPairSupplyCm.reached
#print axioms NarrowBandPairSupplyCm.result
