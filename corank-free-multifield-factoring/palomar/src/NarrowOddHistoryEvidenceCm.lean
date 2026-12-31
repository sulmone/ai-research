/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHistoryCallbackCm
import all NarrowOddCertificateCommitCm

@[expose] public section

/-! Relate the actual reverse source journal to typed complete certificates,
and construct the target commit trace in original target ticket order. -/
noncomputable section
namespace NarrowOddHistoryEvidenceCm

open BitTape BitXCode BitTape.Packing
open BandShellRequestsCm (Request)
open BandArchiveRationalParityCm (Archive)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)
open NarrowOddLiveCommitCm (wanted found chosen)
open NarrowOddTargetRowsCm (raw)
open NarrowOddCertificateSurveyCm (Item archives rows)
open CorrectedArchiveLedgerAppendCm (stream)

set_option autoImplicit false
set_option maxRecDepth 37500
set_option maxHeartbeats 7800000

def proposal (s : Request) (hits : List Archive) : Option Certificate :=
  if wanted s=found s hits then some (NarrowOddCertificateCommitCm.certificate s.archive (chosen s hits))
  else none

def options : List Request→List (List Archive)→List (Option Certificate)
  | s::ss,hs::hss => proposal s hs :: options ss hss
  | _,_ => []

theorem proposal_raw (s : Request) (hits : List Archive) :
    raw (proposal s hits)=NarrowOddSourceLapCm.output s hits := by
  by_cases ready : wanted s=found s hits <;>
    simp [raw,proposal,NarrowOddSourceLapCm.output,NarrowOddCertificateCommitCm.selectedTree,ready]

theorem source_frames (ss : List Request) (hs : List (List Archive)) :
    (options ss hs).map raw=NarrowOddSourceQueueCm.certs ss hs := by
  induction ss generalizing hs with
  | nil => rfl
  | cons s ss ih =>
    cases hs with
    | nil => rfl
    | cons h hs =>
      simp only [options,List.map_cons,proposal_raw,ih,NarrowOddSourceQueueCm.certs]

theorem exact_archive (ss : List Request) (hs : List (List Archive)) (c : Certificate)
    (seen : some c∈options ss hs) :
    ∃ s∈ss,∃ hits∈hs,wanted s=found s hits ∧
      c=NarrowOddCertificateCommitCm.certificate s.archive (chosen s hits) := by
  induction ss generalizing hs with
  | nil => cases seen
  | cons s tail ih =>
    cases hs with
    | nil => cases seen
    | cons hits rest =>
      rcases List.mem_cons.mp seen with head|later
      · by_cases enough : wanted s=found s hits
        · have same : c=NarrowOddCertificateCommitCm.certificate s.archive (chosen s hits) := by
            simpa [options,proposal,enough] using head
          exact ⟨s,List.mem_cons_self,hits,List.mem_cons_self,enough,same⟩
        · simp [options,proposal,enough] at head
      · obtain ⟨a,source,data,present,ready,same⟩ := ih rest later
        exact ⟨a,List.mem_cons_of_mem _ source,data,List.mem_cons_of_mem _ present,ready,same⟩

structure Ready (book : T) (c : Certificate) where
  source : Archive
  bulk : List Archive
  selected : List Item
  pair : c=NarrowOddCertificateCommitCm.certificate source bulk
  exactArchives : archives selected=source::bulk
  resident : ∀ it∈selected,book=CorrectedArchiveBookMountCm.savedBook it.job

def readable (slots : List (Option Certificate)) := slots.map raw

theorem trace (book : T) (slots : List (Option Certificate)) (old : List CorrectedPrivateSurveyCm.Public)
    (keys : List Cell) (ready : ∀ c,some c∈slots→Nonempty (Ready book c)) :
    ∃ new nextKeys work,NarrowOddTargetCommitQueueCm.Trace book (readable slots)
      (stream old).reverse (stream new).reverse keys nextKeys work := by
  induction slots generalizing old keys with
  | nil => exact ⟨old,keys,0,.done _ _⟩
  | cons slot rest ih =>
    have later : ∀ c,some c∈rest→Nonempty (Ready book c) :=
      fun c h=>ready c (List.mem_cons_of_mem _ h)
    cases slot with
    | none =>
      obtain ⟨new,nextKeys,work,done⟩ := ih old keys later
      exact ⟨new,nextKeys,_,.next (.miss _ _) done⟩
    | some c =>
      obtain ⟨r⟩ := ready c List.mem_cons_self
      let expanded := old++rows r.selected
      let logged := (segment (record c)).reverse++keys
      obtain ⟨new,nextKeys,work,done⟩ := ih expanded logged later
      have step : ∃ paid,NarrowOddTargetCommitQueueCm.Commits book
          (record c) (stream old).reverse (stream expanded).reverse keys logged paid := by
        refine ⟨NarrowOddLedgerCommitCm.price c book r.selected,?_⟩
        have one := NarrowOddTargetCommitQueueCm.Commits.hit r.source r.bulk r.selected old keys
          r.exactArchives r.resident
        simpa only [expanded,logged,r.pair] using one
      obtain ⟨paid,one⟩ := step
      exact ⟨new,nextKeys,_,.next one done⟩

theorem target_frames (w : ℕ) (cs : List (Option Certificate)) (targets : List ℕ) :
    NarrowOddTargetDenseSupplyCm.final w cs targets NarrowOddTargetDenseSupplyCm.outputAt =
      batch id (readable (targets.map (fun q=>NarrowOddTargetLookupCm.first q cs))) := by
  rw [NarrowOddTargetDenseSupplyCm.framed]
  simp only [NarrowOddTargetLookupCm.slots,readable,raw,List.map_map,Function.comp_def]

end NarrowOddHistoryEvidenceCm

#print axioms NarrowOddHistoryEvidenceCm.source_frames
#print axioms NarrowOddHistoryEvidenceCm.exact_archive
#print axioms NarrowOddHistoryEvidenceCm.trace
#print axioms NarrowOddHistoryEvidenceCm.target_frames
