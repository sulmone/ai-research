/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddSourceQueueCm
public import NarrowBulkJoinInputCm
import all NarrowBulkJoinInputCm
import all BulkMarkedBatchJoinCm

public section

/-! Use the existing ordinary lookup once and retain its installed table.
The all-hit queue consumes its original lookup result and source fences
and writes the actual source certificates on one reverse journal. -/
noncomputable section
namespace NarrowOddOrdinarySupplyCm

open BitTape BitXCode BitTape.Packing
open TreeIO (word)
open BandShellRequestsCm (Request labels)
open BandArchiveRationalParityCm (Archive)
open NarrowSourceRepliesFencesCm (span boundedJobs)
open NarrowOddSourceQueueCm (Trace certs)
open ExpandedRadixRecoveryCm (injection)

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8400000

abbrev Native := BulkMatchedOrdinaryCm.Tape
abbrev Queue := NarrowOddSourceLapCm.Tape
abbrev Tape := Native⊕Queue

@[expose] def fenceAt : Native := .inr (.inl .src)
@[expose] def repliesAt : Native := .inl BulkMarkedBatchJoinCm.resultPort
@[expose] def certificateAt : Tape := .inr NarrowOddSourceLapCm.journalAt

@[expose] def bank (native : Store Native Cell) (q : Store Queue Cell) : Store Tape Cell := Sum.elim native q

@[expose] def initial (native : Store Native Cell) (prior : List Cell) :=
  bank native (NarrowOddSourceLapCm.state [] [] prior)

private def bulkLink := injection (fun p : BulkMarkedBatchJoinCm.Tape=>(.inl (.inl p):Tape))
  (fun _ _ h=>Sum.inl.inj (Sum.inl.inj h))
private def fenceLink := injection (fun p : Walk.Port=>(.inl (.inr (.inl p)):Tape))
  (fun _ _ h=>Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))

private def queuePort (p : Queue) : Tape :=
  if p=NarrowOddSourceLapCm.fenceAt then .inl fenceAt
  else if p=NarrowOddSourceLapCm.repliesAt then .inl repliesAt
  else .inr p

private def queueLink := injection queuePort (by
  intro p q h
  unfold queuePort at h
  split_ifs at h <;> first | cases h <;> simp_all | simp_all)

def block := ((bulkLink.subcall BulkMarkedBatchJoinCm.block).seq
  (fenceLink.subcall NarrowOddSourceFencesCm.block)).seq
  (queueLink.subcall NarrowOddSourceLapCm.block)

@[expose] def stopped (n : Store Native Cell) : Store Native Cell :=
  fun p=>if p=fenceAt ∨ p=repliesAt then [] else n p

private theorem off {I : Type} (l : Link I Tape) (p : Tape) (h : l.fromSlot p=none)
    (i : I) (on : l.toSlot i=some p) : False := by
  rw [l.forward i p on] at h
  cases h

@[expose] def nativeState (lookup : Store BulkMarkedBatchJoinCm.Tape Cell) (source : Store Walk.Port Cell) (prior : List Cell) :=
  BulkMatchedOrdinaryCm.bank lookup source (NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] prior)

theorem reached (w b M U O W S B : ℕ) (ordinary : List BulkMarkedReportBatchCm.Report)
    (source : List Request) (prior : List Cell) {hs : List (List Archive)} {work : ℕ}
    (trace : Trace w b O W S B (BulkMarkedBatchJoinCm.entries ordinary) 0 source hs work)
    (total : span source<2^w)
    (fences : ∀ j∈boundedJobs w 0 source (by simpa using total),
      NarrowOddSourceFencesCm.fullRoom j ≤ U ∧ TreeIO.width (NarrowSourceRepliesFencesCm.input j) ≤ U ∧
      TreeIO.width (NarrowSourceRepliesFencesCm.context j) ≤ U ∧
      TreeIO.width (NarrowSourceRepliesFencesCm.endContext j) ≤ U ∧
      (NarrowOddSourceFencesCm.output j).length ≤ U)
    (fits : ∀ r∈ordinary,r.width=w ∧ BulkMarkedReportBatchCm.visits r ≤ M ∧
      TreeIO.width (BulkMarkedReportBatchCm.input r) ≤ M ∧ TreeIO.width (num w) ≤ M ∧
      (BulkMarkedReportBatchCm.output r).length ≤ M)
    (queryFit : ∀ l∈source.flatMap labels,BulkMarkedDictionaryCm.key l<2^w)
    (entryFit : ∀ e∈BulkMarkedBatchJoinCm.entries ordinary,
      BulkMarkedDictionaryCm.key e.tag<2^w ∧ (word e.witness.tree).length ≤ b)
    (nonzero : 1 ≤ O) :
    let needed := source.flatMap labels
    let done := stopped (nativeState (BulkMarkedBatchJoinCm.done w ordinary needed)
      (Walk.place [] (.pair (num (span source)) (num w)) []) [])
    ∃ paid,block.Exec (initial (NarrowBulkJoinInputCm.before w ordinary source []) prior)
      (initial done ((batch id (certs source hs)).reverse++prior)) paid := by
  intro needed done
  have count : needed.length≤2^w := by
    change (source.flatMap labels).length≤2^w
    rw [List.length_flatMap]
    exact total.le
  obtain ⟨looked,read⟩ := BulkMarkedBatchJoinCm.reached w b M ordinary needed fits queryFit count entryFit
  let n₀ := BulkMarkedBatchJoinCm.done w ordinary needed
  let src := Walk.place (batch BandShellRequestsCm.input source) (.pair (num 0) (num w)) []
  let full := Walk.place (BitTape.output w (NarrowOddSourceFencesCm.fences w 0 source))
    (.pair (num (span source)) (num w)) []
  let afterLookup := initial (nativeState n₀ src []) prior
  let staged := initial (nativeState n₀ full []) prior
  have a := bulkLink.subrun looked (m:=initial (NarrowBulkJoinInputCm.before w ordinary source []) prior)
    (s:=afterLookup) (fun _=>rfl) (fun _=>rfl) (by
      rintro ((i|(i|i))|_) h
      · exact (off bulkLink _ h i rfl).elim
      · rfl
      · rfl
      · rfl)
  have emission := NarrowOddSourceFencesCm.reached w 0 U source (by simpa using total) fences
  simp only [Nat.zero_add] at emission
  have b' := fenceLink.subrun emission (m:=afterLookup) (s:=staged)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro ((i|(i|i))|_) h
      · rfl
      · exact (off fenceLink _ h i rfl).elim
      · rfl
      · rfl)
  have q := NarrowOddSourceQueueCm.reached trace prior (by simpa using total)
    (fun e h=>(entryFit e h).2) nonzero
  have field : n₀ BulkMarkedBatchJoinCm.resultPort =
      BitTape.output w (NarrowSourceRepliesCm.replies w (BulkMarkedBatchJoinCm.entries ordinary) 0 source) := read
  have aNe : NarrowOddSourceLapCm.repliesAt≠NarrowOddSourceLapCm.fenceAt := by nofun
  have bNe : NarrowOddSourceLapCm.fenceAt≠NarrowOddSourceLapCm.repliesAt := aNe.symm
  have c := queueLink.subrun q (m:=staged) (s:=initial done ((batch id (certs source hs)).reverse++prior)) (by
    intro p
    by_cases fence : p=NarrowOddSourceLapCm.fenceAt
    · subst p
      simp [Link.get,queueLink,injection,queuePort,staged,initial,bank,nativeState,
        fenceAt,full,NarrowOddSourceLapCm.state,NarrowOddSourceLapCm.bank,NarrowOddSourceLapCm.fenceAt,
        BulkMatchedOrdinaryCm.bank,BulkMatchedSelectCm.bank,BulkMatchedSelectCm.fenceAt,Merge.setup,Merge.bank,Walk.place,Walk.bank]
    · by_cases reply : p=NarrowOddSourceLapCm.repliesAt
      · subst p
        simp only [Link.get,queueLink,injection,queuePort,aNe,ite_true,staged,initial,bank,
          Sum.elim_inl,nativeState,NarrowOddSourceLapCm.state,NarrowOddSourceLapCm.bank,
          BulkMatchedOrdinaryCm.bank,BulkMatchedSelectCm.bank,
          BulkMatchedSelectCm.repliesAt,Merge.setup,Merge.bank]
        exact field.symm
      · simp only [Link.get,queueLink,injection,queuePort,fence,reply,ite_false,staged,initial,bank,Sum.elim_inr]
        rcases p with (i|i)
        · rcases i with i|i
          · cases i <;> first | rfl | exact (fence rfl).elim | exact (reply rfl).elim
          · cases i <;> rfl
        · rcases i with i|(i|u)
          · cases i <;> rfl
          · cases i <;> rfl
          · cases u; rfl)
    (by
      intro p
      by_cases f : p=NarrowOddSourceLapCm.fenceAt
      · subst p
        simp [Link.get,queueLink,injection,queuePort,initial,bank,done,stopped,
          NarrowOddSourceLapCm.state,NarrowOddSourceLapCm.bank,NarrowOddSourceLapCm.fenceAt,
          BulkMatchedSelectCm.bank,BulkMatchedSelectCm.fenceAt,Merge.setup,Merge.bank]
      · by_cases r : p=NarrowOddSourceLapCm.repliesAt
        · subst p
          simp [Link.get,queueLink,injection,queuePort,initial,bank,done,stopped,aNe,
            NarrowOddSourceLapCm.state,NarrowOddSourceLapCm.bank,NarrowOddSourceLapCm.repliesAt,
            NarrowOddSourceLapCm.fenceAt,BulkMatchedSelectCm.bank,BulkMatchedSelectCm.repliesAt,
            BulkMatchedSelectCm.fenceAt,Merge.setup,Merge.bank]
        · simp [Link.get,queueLink,injection,queuePort,f,r,initial,bank])
    (by
      rintro (p|p) no
      · by_cases f : p=fenceAt
        · subst p
          exact (off queueLink _ no NarrowOddSourceLapCm.fenceAt (by simp [queueLink,injection,queuePort])).elim
        · by_cases r : p=repliesAt
          · subst p
            exact (off queueLink _ no NarrowOddSourceLapCm.repliesAt
              (by simp [queueLink,injection,queuePort,aNe])).elim
          · simp only [staged,initial,bank,Sum.elim_inl,done,stopped,f,r,or_self,ite_false]
            rcases p with i|(i|i)
            · rfl
            · cases i <;> first | rfl | exact (f rfl).elim
            · rfl
      · by_cases f : p=NarrowOddSourceLapCm.fenceAt
        · subst p; rfl
        · by_cases r : p=NarrowOddSourceLapCm.repliesAt
          · subst p; rfl
          · exact (off queueLink _ no p (by simp [queueLink,injection,queuePort,f,r])).elim)
  exact ⟨_,(a.seq b').seq c⟩

end NarrowOddOrdinarySupplyCm

#print axioms NarrowOddOrdinarySupplyCm.reached
