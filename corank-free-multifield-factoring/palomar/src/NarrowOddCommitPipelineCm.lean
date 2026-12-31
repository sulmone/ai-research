/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddLedgerCommitCm
import all NarrowOddCertificateCommitCm

public section

/-! The actual odd selection and both ledger updates share one reached
certificate tape. The paid no-match branch writes neither ledger. -/
noncomputable section
namespace NarrowOddCommitPipelineCm

open BitTape BitXCode BitTape.Packing
open BandShellRequestsCm (Request input)
open BandArchiveRationalParityCm (Archive)
open NarrowOddLiveCommitCm (chosen found wanted start ScanFits)
open NarrowOddSourceNeedCm (terms)
open NarrowOddCertificateSurveyCm (Item archives rows)
open NarrowOddLedgerCommitCm (Tape bank state)
open CorrectedArchiveLedgerAppendCm (stream)
open PrivateCompletionDictionaryCm (record)
open TreeIO (tape)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 7000000

private def selectLink : Link Walk.Port Tape :=
  ExpandedRadixRecoveryCm.injection Sum.inl (fun _ _ h=>Sum.inl.inj h)

def block := (selectLink.subcall NarrowOddLiveCommitCm.block).seq NarrowOddLedgerCommitCm.block

@[expose] def initial (s : Request) (hits : List Archive) (book : T) (ledger keys : List Cell) :=
  bank (Walk.place (NarrowOddHitSelectCm.stream hits) (input s) []) [] (tape book) ledger keys

@[expose] def Fits (s : Request) (hits : List Archive) (W M B : ℕ) :=
  (∀ e∈terms s,e.1.size ≤ W) ∧ ScanFits M s.archive (wanted s) (start s) hits ∧
    NarrowOddCertificateCommitCm.CollectFits B s.archive (wanted s) (found s hits) [] (chosen s hits)

private theorem select (s : Request) (hits : List Archive) (book : T)
    (ledger keys : List Cell) (W M B : ℕ) (fits : Fits s hits W M B) :
    (selectLink.subcall NarrowOddLiveCommitCm.block).Exec (initial s hits book ledger keys)
      (state (NarrowOddCertificateCommitCm.selectedTree s.archive (chosen s hits) (wanted s) (found s hits))
        book ledger keys)
      (NarrowOddLiveCommitCm.price s hits W M B) := by
  apply selectLink.subrun (NarrowOddLiveCommitCm.reached s hits W M B fits.1 fits.2.1 fits.2.2)
  · intro i
    rfl
  · intro i
    rfl
  · rintro (i|i) h
    · have bad := selectLink.forward i (.inl i) rfl
      rw [h] at bad
      cases bad
    · cases i <;> rfl

theorem accepted (s : Request) (hits : List Archive) (book : T)
    (old : List CorrectedPrivateSurveyCm.Public) (keys : List Cell) (xs : List Item) (W M B : ℕ)
    (fits : Fits s hits W M B)
    (complete : wanted s=found s hits)
    (exactArchives : archives xs=s.archive::chosen s hits)
    (resident : ∀ it∈xs,book=CorrectedArchiveBookMountCm.savedBook it.job) :
    let c := NarrowOddCertificateCommitCm.certificate s.archive (chosen s hits)
    block.Exec (initial s hits book (stream old).reverse keys)
      (state .nil book (stream (old++rows xs)).reverse ((segment (record c)).reverse++keys))
      (NarrowOddLiveCommitCm.price s hits W M B+1+NarrowOddLedgerCommitCm.price c book xs) := by
  intro c
  have a := select s hits book (stream old).reverse keys W M B fits
  rw [NarrowOddCertificateCommitCm.selectedTree,ite_eq_left complete] at a
  have b := NarrowOddLedgerCommitCm.committed s.archive (chosen s hits) xs book exactArchives resident old keys
  exact a.seq b

theorem reached_covered (s : Request) (hits : List Archive) (book : T)
    (old : List CorrectedPrivateSurveyCm.Public) (keys : List Cell) (xs : List Item) (W M B : ℕ)
    (fits : Fits s hits W M B)
    (bounded : ∀ pe∈s.archive.algebraic.factors,pe.1 ≤ s.upper)
    (available : ∀ p∈NarrowOddShellParityCm.odd s.lower s.archive,p∈hits.map Archive.parent)
    (exactArchives : archives xs=s.archive::chosen s hits)
    (resident : ∀ it∈xs,book=CorrectedArchiveBookMountCm.savedBook it.job) :
    let c := NarrowOddCertificateCommitCm.certificate s.archive (chosen s hits)
    block.Exec (initial s hits book (stream old).reverse keys)
      (state .nil book (stream (old++rows xs)).reverse ((segment (record c)).reverse++keys))
      (NarrowOddLiveCommitCm.price s hits W M B+1+NarrowOddLedgerCommitCm.price c book xs) ∧
      ((chosen s hits).map Archive.parent).toFinset=NarrowOddShellParityCm.odd s.lower s.archive := by
  intro c
  obtain ⟨same,counts⟩ := NarrowOddLiveCommitCm.covered s hits bounded available
  exact ⟨accepted s hits book old keys xs W M B fits counts exactArchives resident,same⟩

theorem rejected (s : Request) (hits : List Archive) (book : T) (ledger keys : List Cell) (W M B : ℕ)
    (fits : Fits s hits W M B) (missing : wanted s≠found s hits) :
    block.Exec (initial s hits book ledger keys)
      (bank (Walk.bank [] [] [] [] []) [] (tape book) ledger keys)
      (NarrowOddLiveCommitCm.price s hits W M B+1+5) := by
  have a := select s hits book ledger keys W M B fits
  rw [NarrowOddCertificateCommitCm.selectedTree,ite_eq_right missing] at a
  exact a.seq (NarrowOddLedgerCommitCm.missed book ledger keys)

end NarrowOddCommitPipelineCm

#print axioms NarrowOddCommitPipelineCm.reached_covered
#print axioms NarrowOddCommitPipelineCm.rejected
