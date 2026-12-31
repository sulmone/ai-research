/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHistoryEvidenceCm
public import ReachedNarrowMultiRuleFramesCm
public import PairedBandOrdinalCm
public import BitYLocalAccess
import all BitYLocalAccess
import all NarrowOddCertificateCommitCm

@[expose] public section

/-! The actual dense commit trace emits the matched multiarchive list in
the same order to the certificate and corrected history tapes. -/
noncomputable section
namespace NarrowOddCommittedHistoryCm

open BitTape BitXCode BitTape.Packing
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)
open ReachedNarrowMultiRuleFramesCm (Multi certificates)
open NarrowOddTargetRowsCm (raw)
open NarrowOddCertificateSurveyCm (archives rows)
open NarrowOddTargetCommitQueueCm (Commits Trace)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedPrivateSurveyCm (Public)
open PairedBandOrdinalCm (archiveAt)

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 172000

private theorem record_inj : Function.Injective record := by
  intro a b same
  apply Prod.ext
  · exact BitYLocal.num_inj ((T.pair.inj same).1)
  · exact (T.pair.inj same).2

private theorem raw_inj : Function.Injective raw := by
  intro a b eq
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some c => cases eq
  | some a =>
    cases b with
    | none => cases eq
    | some b => exact congrArg some (record_inj eq)

private theorem archive_rows (xs : List NarrowOddCertificateSurveyCm.Item) :
    (rows xs).map archiveAt=(archives xs).map some := by
  simp only [rows,archives,List.map_map]
  rfl

private theorem stream_append (p q : List Public) : stream (p++q)=stream p++stream q := by
  simp only [stream,batch,List.map_append,List.flatMap_append]

private theorem certificates_append (m n : List Multi) :
    certificates (m++n)=certificates m++certificates n := by
  simp only [certificates,PrivateCompletionDictionaryCm.frames,List.map_append,batch,List.flatMap_append]

structure Added (slot : List (Option Certificate)) (initial final keys nextKeys : List Cell) where
  kept : List Multi
  corrected : List Public
  dense : kept.map Multi.certificate=slot.filterMap id
  sameArchives : corrected.map archiveAt=(kept.flatMap Multi.archives).map some
  archiveTape : final=(stream corrected).reverse++initial
  keyTape : nextKeys=(certificates kept).reverse++keys

private theorem one {book : T} {r : T} {old new keys nextKeys : List Cell} {work : ℕ}
    (actual : Commits book r old new keys nextKeys work) (slot : Option Certificate) (wire : raw slot=r) :
    Nonempty (Added [slot] old new keys nextKeys) := by
  cases actual with
  | miss ledger keys =>
    have eq : slot=none := raw_inj wire
    subst slot
    exact ⟨⟨[],[],rfl,rfl,rfl,rfl⟩⟩
  | hit source bulk xs prior keys same resident =>
    let m : Multi := ⟨source,bulk⟩
    have eq : slot=some m.certificate := raw_inj wire
    subst slot
    refine ⟨⟨[m],rows xs,rfl,?_,?_,?_⟩⟩
    · rw [archive_rows,same]
      simp [m,Multi.archives]
    · rw [stream_append,List.reverse_append]
    · simp [certificates,PrivateCompletionDictionaryCm.frames,batch,m,Multi.certificate,Multi.archives,NarrowOddCertificateCommitCm.certificate]

private def combine {a b : List (Option Certificate)} {old mid new keys midKeys nextKeys : List Cell}
    (first : Added a old mid keys midKeys) (rest : Added b mid new midKeys nextKeys) :
    Added (a++b) old new keys nextKeys where
  kept := first.kept++rest.kept
  corrected := first.corrected++rest.corrected
  dense := by rw [List.map_append,List.filterMap_append,first.dense,rest.dense]
  sameArchives := by rw [List.map_append,List.flatMap_append,List.map_append,first.sameArchives,rest.sameArchives]
  archiveTape := by
    calc new = (stream rest.corrected).reverse++mid := rest.archiveTape
      _ = (stream rest.corrected).reverse++((stream first.corrected).reverse++old) :=
        congrArg ((stream rest.corrected).reverse++·) first.archiveTape
      _ = (stream (first.corrected++rest.corrected)).reverse++old := by rw [stream_append,List.reverse_append,List.append_assoc]
  keyTape := by
    calc nextKeys = (certificates rest.kept).reverse++midKeys := rest.keyTape
      _ = (certificates rest.kept).reverse++((certificates first.kept).reverse++keys) :=
        congrArg ((certificates rest.kept).reverse++·) first.keyTape
      _ = (certificates (first.kept++rest.kept)).reverse++keys := by rw [certificates_append,List.reverse_append,List.append_assoc]

theorem reached {book : T} {rs : List T} {old new keys nextKeys : List Cell} {work : ℕ}
    (actual : Trace book rs old new keys nextKeys work) (slots : List (Option Certificate))
    (input : slots.map raw=rs) : Nonempty (Added slots old new keys nextKeys) := by
  induction actual generalizing slots with
  | done old keys =>
    cases slots with
    | nil => exact ⟨⟨[],[],rfl,rfl,rfl,rfl⟩⟩
    | cons s ss => cases input
  | @next r rs old mid new keys midKeys nextKeys work rest hit following ih =>
    cases slots with
    | nil => cases input
    | cons s ss =>
      obtain ⟨head,tail⟩ := List.cons.inj input
      obtain ⟨a⟩ := one hit s head
      obtain ⟨b⟩ := ih ss tail
      exact ⟨combine a b⟩

theorem target {slots : List (Option Certificate)} {old new keys nextKeys : List Cell}
    (actual : Added slots old new keys nextKeys) {q : ℕ} {cert : Certificate}
    (found : some cert∈slots) (parent : cert.1=q) :
    ∃ m∈actual.kept,m.source.parent=q := by
  have mem : cert∈slots.filterMap id := List.mem_filterMap.mpr ⟨some cert,found,rfl⟩
  rw [←actual.dense] at mem
  obtain ⟨m,inside,eq⟩ := List.mem_map.mp mem
  exact ⟨m,inside,(congrArg Prod.fst eq).trans parent⟩

theorem reached_target {cs : List (Option Certificate)} {ts : List ℕ}
    {old new keys nextKeys : List Cell}
    (actual : Added (ts.map (fun q=>NarrowOddTargetLookupCm.first q cs)) old new keys nextKeys)
    (q : ℕ) (issued : q∈ts) (paid : ∃ cert,NarrowOddTargetLookupCm.first q cs=some cert) :
    ∃ m∈actual.kept,m.source.parent=q := by
  obtain ⟨cert,hit⟩ := paid
  have first := List.find?_some (show (cs.filterMap id).find? (fun c=>c.1==q)=some cert from hit)
  have stored : NarrowOddTargetLookupCm.first q cs∈ts.map (fun q=>NarrowOddTargetLookupCm.first q cs) :=
    List.mem_map_of_mem issued
  rw [hit] at stored
  exact target actual stored (beq_iff_eq.mp first)

end NarrowOddCommittedHistoryCm

#print axioms NarrowOddCommittedHistoryCm.reached
#print axioms NarrowOddCommittedHistoryCm.reached_target
