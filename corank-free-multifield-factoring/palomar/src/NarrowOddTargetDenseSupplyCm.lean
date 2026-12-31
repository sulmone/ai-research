/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddTargetLookupCm
public import NarrowBandTargetDenseMountCm

public section

/-! Mount the stable certificate lookup and exact dense target stream on
the live reverse source certificate journal. -/
noncomputable section
namespace NarrowOddTargetDenseSupplyCm

open BitTape BitXCode BitTape.Packing
open NarrowOddTargetRowsCm (Job input raw rows)
open NarrowOddTargetLookupCm (slots table replies)
open PrivateCompletionMaskCm (Certificate)
open ExpandedRadixRecoveryCm (injection)

set_option autoImplicit false
set_option maxRecDepth 37500
set_option maxHeartbeats 8100000

abbrev LookupTape := NarrowOddTargetLookupCm.Tape
abbrev Dense := NarrowBandTargetDenseCm.Tape
abbrev Tape := Walk.Port⊕(LookupTape⊕(Dense⊕Unit))

@[expose] def bank (source : Store Walk.Port Cell) (lookup : Store LookupTape Cell)
    (dense : Store Dense Cell) (journal : List Cell) : Store Tape Cell :=
  Sum.elim source (Sum.elim lookup (Sum.elim dense (fun _=>journal)))

@[expose] def journalAt : Tape := .inr (.inr (.inr ()))
@[expose] def outputAt : Tape := .inr (.inr (.inl NarrowBandTargetDenseCm.resultAt))
@[expose] def fenceAt : Tape := .inr (.inr (.inl NarrowBandTargetDenseCm.fenceAt))
@[expose] def requestAt : Tape := .inr (.inl (.inl .edges))
@[expose] def widthAt : Tape := .inl .ctx

private def orient := injection (fun b : Bool=>if b then (.inl .src : Tape) else journalAt) (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)
private def encode := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def lookupPort : LookupTape→Tape
  | .inl .values => .inl .src
  | p => .inr (.inl p)
private def lookupLink := injection lookupPort (by
  rintro (i|i) (j|j) h
  · cases i <;> cases j <;> cases h <;> rfl
  · cases i <;> cases h
  · cases j <;> cases h
  · cases h; rfl)
private def densePort (p : Dense) : Tape :=
  if p=NarrowBandTargetDenseCm.hitsAt then .inr (.inl (.inl .result))
  else .inr (.inr (.inl p))
private def denseLink := injection densePort (by
  intro i j h
  unfold densePort at h
  split_ifs at h <;> first | cases h <;> simp_all | simp_all)

private theorem off {I : Type} (l : Link I Tape) (p : Tape) (h : l.fromSlot p=none)
    (i : I) (on : l.toSlot i=some p) : False := by
  rw [l.forward i p on] at h
  cases h

def block := (((orient.subcall PrivateRowChronologyCm.flush).seq
  (encode.subcall NarrowOddTargetRowsCm.block)).seq
  (lookupLink.subcall NarrowOddTargetLookupCm.block)).seq
  (denseLink.subcall NarrowBandTargetDenseCm.block)

@[expose] def prepare (w : ℕ) (targets : List ℕ) (journal : List Cell) :=
  bank (Walk.place [] (num w) []) (NarrowOddTargetLookupCm.start w [] targets)
    (NarrowBandTargetDenseMountCm.standby w targets) journal

@[expose] def initial (w : ℕ) (targets : List ℕ) (framed : List T) := prepare w targets (batch id framed).reverse

@[expose] def parked (k : Store LookupTape Cell) : Store LookupTape Cell :=
  fun p=>if p=(.inl .values : LookupTape) ∨ p=.inl .result then [] else k p

@[expose] def final (w : ℕ) (cs : List (Option Certificate)) (targets : List ℕ) :=
  let looked := NarrowOddTargetLookupCm.done w cs targets
  bank (Walk.place (looked (.inl .values)) (num w) []) (parked looked)
    (NarrowBandTargetDenseCm.done (NarrowOddTargetLookupCm.slots cs targets)) []

theorem reached (w b M : ℕ) (jobs : List Job) (framed : List T) (targets : List ℕ)
    (exactFrames : framed=jobs.map NarrowOddTargetRowsCm.input)
    (fit : ∀ j∈jobs,j.width=w ∧ NarrowOddTargetRowsCm.room j ≤ M ∧ TreeIO.width (NarrowOddTargetRowsCm.input j) ≤ M ∧
      TreeIO.width (NarrowOddTargetRowsCm.context j) ≤ M ∧ (NarrowOddTargetRowsCm.output j).length ≤ M)
    (queryFit : ∀ p∈targets,p<2^w) (count : targets.length<2^w)
    (entryFit : ∀ r∈rows (jobs.map Job.certificate),r.1<2^w ∧ r.2.length ≤ b)
    (denseFit : ∀ t∈NarrowOddTargetLookupCm.slots (jobs.map Job.certificate) targets,TreeIO.width (t.getD .nil) ≤ b) :
    ∃ work,block.Exec (initial w targets framed) (final w (jobs.map Job.certificate) targets) work := by
  let cs := jobs.map Job.certificate
  let data := batch NarrowOddTargetRowsCm.input jobs
  let prior := NarrowOddTargetLookupCm.start w [] targets
  let fences := NarrowBandTargetDenseMountCm.standby w targets
  let forward := bank (Walk.place data (num w) []) prior fences []
  let tableInput := bank (Walk.place (BitTape.input w (rows cs)) (num w) []) prior fences []
  let looked := NarrowOddTargetLookupCm.done w cs targets
  let stored := bank (Walk.place (looked (.inl .values)) (num w) [])
    (fun p=>if p=(.inl .values : LookupTape) then [] else looked p) fences []
  have dataExact : batch id framed=data := by
    simp only [exactFrames,data,batch,List.flatMap_map,id_eq]
  have a := orient.subrun (PrivateRowChronologyCm.flush_exec data []) (m:=initial w targets framed) (s:=forward)
    (by intro i; cases i; exact congrArg List.reverse dataExact.symm; rfl)
    (by intro i; cases i; rfl; exact List.append_nil _)
    (by
      rintro (i|(i|(i|u))) h
      · cases i <;> first | rfl | exact (off orient _ h true rfl).elim
      · rfl
      · rfl
      · cases u
        exact (off orient _ h false rfl).elim)
  have b' := encode.subrun (NarrowOddTargetRowsCm.reached jobs w M fit) (m:=forward) (s:=tableInput)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · exact (off encode _ h i rfl).elim
      · rfl)
  have c := lookupLink.subrun (NarrowOddTargetLookupCm.reached w b cs targets queryFit count.le entryFit)
    (m:=tableInput) (s:=stored)
    (by rintro (i|i); cases i <;> rfl; cases i <;> rfl)
    (by rintro (i|i); cases i <;> rfl; cases i <;> rfl)
    (by
      rintro (i|((i|i)|_)) h
      · cases i <;> first | rfl | exact (off lookupLink _ h (.inl .values) rfl).elim
      · cases i with
        | values => rfl
        | edges => exact (off lookupLink _ h (.inl .edges) rfl).elim
        | oldEdges => exact (off lookupLink _ h (.inl .oldEdges) rfl).elim
        | oldValues => exact (off lookupLink _ h (.inl .oldValues) rfl).elim
        | buffer => exact (off lookupLink _ h (.inl .buffer) rfl).elim
        | result => exact (off lookupLink _ h (.inl .result) rfl).elim
      · cases i <;> first | rfl | exact (off lookupLink _ h (.inr _) rfl).elim
      · rfl)
  have count' : 0+(NarrowOddTargetLookupCm.slots cs targets).length<2^w := by
    simpa only [NarrowOddTargetLookupCm.slots,List.length_map,Nat.zero_add] using count
  have dense := NarrowBandTargetDenseCm.reached w 0 b (NarrowOddTargetLookupCm.slots cs targets) count' denseFit
  have payload : looked (.inl .result)=BitTape.output w (NarrowBandTargetDenseCm.sparse 0 (NarrowOddTargetLookupCm.slots cs targets)) := by
    rw [NarrowOddTargetLookupCm.ticketStream]
    rfl
  have beforeFencesAll : ∀ (ts : List ℕ) (i : ℕ), NarrowBandTargetDenseCm.fences i (ts.map (fun _=>none))=
      NarrowBandTargetDenseCm.fences i (NarrowOddTargetLookupCm.slots cs ts) := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons q qs ih =>
      intro i
      simp only [List.map_cons,NarrowOddTargetLookupCm.slots,NarrowBandTargetDenseCm.fences]
      exact congrArg (List.cons (i+1,[])) (ih (i+1))
  have beforeFences := beforeFencesAll targets 0
  have d := denseLink.subrun dense (m:=stored) (s:=final w cs targets)
    (by
      rintro ((i|i)|i)
      · cases i with
        | edges =>
          simpa [stored,Link.get,denseLink,injection,densePort,fences,bank,
            NarrowBandTargetDenseMountCm.standby,NarrowBandTargetDenseMountCm.targetFences,
            NarrowBandTargetDenseCm.start,NarrowBandTargetDenseCm.bank,NarrowBandTargetDenseCm.hitsAt,
            BulkMatchedSelectCm.bank,BulkMatchedSelectCm.repliesAt,
            Merge.setup,Merge.bank] using congrArg (BitTape.output w) beforeFences.symm
        | values => exact payload.symm
        | _ => rfl
      · cases i <;> rfl
      · cases i <;> rfl)
    (by rintro ((i|i)|i); cases i <;> rfl; cases i <;> rfl; cases i <;> rfl)
    (by
      rintro (i|((p|p)|(i|u))) h
      · rfl
      · cases p <;> first | rfl | exact (off denseLink _ h NarrowBandTargetDenseCm.hitsAt rfl).elim
      · cases p <;> rfl
      · by_cases hit : i=NarrowBandTargetDenseCm.hitsAt
        · subst i; rfl
        · exact (off denseLink _ h i (by simp [denseLink,injection,densePort,hit])).elim
      · cases u; rfl)
  exact ⟨_,((a.seq b').seq c).seq d⟩

theorem framed (w : ℕ) (cs : List (Option Certificate)) (targets : List ℕ) :
    final w cs targets outputAt=batch id ((NarrowOddTargetLookupCm.slots cs targets).map (fun s=>s.getD .nil)) := by
  simp only [final,outputAt,bank,Sum.elim_inr,Sum.elim_inl,NarrowBandTargetDenseCm.done,
    NarrowBandTargetDenseCm.bank,NarrowBandTargetDenseCm.resultAt,NarrowBandTargetDenseCm.stream,
    ite_true,batch,List.flatMap_map,id_eq]

end NarrowOddTargetDenseSupplyCm

#print axioms NarrowOddTargetDenseSupplyCm.reached
#print axioms NarrowOddTargetDenseSupplyCm.framed
