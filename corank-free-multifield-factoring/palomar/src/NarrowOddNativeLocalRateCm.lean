/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHistoryCallbackCm
public import Batteries.Tactic.OpenPrivate
import all NarrowAllHitChronologyCm
import all NarrowBandCommitQueueCm
import all NarrowOddTargetCommitQueueCm
import all NarrowOddHitSelectCm
import all NarrowOddLiveCommitCm
import all NarrowBulkJoinInputCm
import all PairedBandLedgerCm
import all PairedBandKeyCm

@[expose] public section

/-! Separate per-request formatting from the work linear in all reached
ordinary hits. Only selected certificates enter the target commit. -/
noncomputable section
namespace NarrowOddNativeLocalRateCm

open Filter BitTape BitTape.Packing BitXCode BitYBackend
open TreeIO (width)
open BandShellRequestsCm (Request)
open BandArchiveRationalParityCm (Archive)
open NarrowOddLiveCommitCm (wanted found chosen start header FeeInit FeePrepare)
open NarrowOddHitSelectCm (keepList final required)
open NarrowOddCertificateCommitCm (context)
open private packer from NarrowAllHitChronologyCm
open private project from NarrowBandCommitQueueCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6200000

variable {X : ℕ → Type}

theorem chosen_le (s : Request) (hits : List Archive) : (chosen s hits).length ≤ wanted s := by
  let requested := (SparseParityRuns.flags id (NarrowOddSourceNeedCm.terms s)).filter
    (BandLowerDependenciesCm.within s.lower s.upper)
  have real : ((chosen s hits).map Archive.parent).toFinset.card=(chosen s hits).length := by
    have h := List.toFinset_card_of_nodup (NarrowOddHitSelectCm.unique (start s) hits)
    rw [List.length_map] at h
    exact h
  have sub : ((chosen s hits).map Archive.parent).toFinset⊆requested.toFinset := by
    intro p present
    have picked : p∈(keepList (start s) hits).map Archive.parent := List.mem_toFinset.mp present
    have need : required (NarrowOddSourceNeedCm.initial s) p :=
      ((NarrowOddHitSelectCm.keeps (start s) hits).mp picked).1
    have tagged := (NarrowOddSourceNeedCm.read_need s.lower s.upper p
      (SparseParityRuns.flags id (NarrowOddSourceNeedCm.terms s))).mp need
    exact List.mem_toFinset.mpr (List.mem_filter.mpr tagged)
  rw [←real]
  exact ((Finset.card_le_card sub).trans (List.toFinset_card_le requested)).trans
    (NarrowOddSourceNeedCm.count_need s.lower s.upper _).ge

private theorem bill_rate (p : T) (a b : ∀ N,X N→T) (flag : ∀ N,X N→Bool) (n : Cost X)
    (input : Rate 0 (fun N x=>width (a N x))) (output : Rate 0 (fun N x=>width (b N x))) (time : Rate 0 n) :
    Rate 0 (fun N x=>TreeIO.bill p (a N x) (b N x) (flag N x) (n N x)) := by
  apply ((((input.add output).add time).add (Rate.c 2)).pow (TreeIO.each p).choose).mono
  exact Eventually.of_forall fun N x=>(Nat.le_add_right _ 2).trans
    ((TreeIO.each p).choose_spec (a N x) (b N x) (flag N x) (n N x))

theorem target_local_rate (r : ∀ N,X N→T) (room : Rate 0 (fun N x=>width (r N x))) :
    Rate 0 (fun N x=>NarrowOddTargetCommitQueueCm.fee (r N x) 0) := by
  let c := Rate.c (X:=X)
  have pair : Rate 0 (fun N x=>width (.pair (r N x) .nil)) := by
    simpa only [TreeIO.pair_width,TreeIO.nil_width] using (room.add (c 1)).add (c 1)
  have format := bill_rate project (fun N x=>.pair (r N x) .nil) r (fun _ _=>false) (fun _ _=>6) pair room (c 6)
  apply ((((c 2).left room).add format).add (c 14)).mono
  exact Eventually.of_forall fun N x=>by
    unfold NarrowOddTargetCommitQueueCm.fee
    split <;> omega

def localFee (s : Request) (hits : List Archive) (w W B : ℕ) :=
  4*w+2*width (BandShellRequestsCm.input s)+FeeInit s W+FeePrepare s hits+
    NarrowOddCertificateCommitCm.price B s.archive (wanted s) (found s hits) (chosen s hits)+
    width (NarrowOddSourceLapCm.output s hits)+22

def hitFee (w b M S n : ℕ) := BulkMatchedCollectAllCm.charge w b n+
  NarrowAllHitChronologyCm.price M n+Walk.price NarrowOddLiveCommitCm.scanProgram S n

theorem source_split (s : Request) (hits : List Archive) (w b M W S B : ℕ) :
    NarrowOddSourceLapCm.price w b M W S B s hits = localFee s hits w W B+hitFee w b M S hits.length := by
  unfold NarrowOddSourceLapCm.price BulkMatchedCollectAllCm.fee BulkMatchedPayloadCm.fee
    NarrowOddLiveCommitCm.price localFee hitFee
  have words : (TreeIO.word (BandShellRequestsCm.input s)).length=width (BandShellRequestsCm.input s) := rfl
  simp [words]
  omega

theorem hit_rate {a : ℝ} (w b M S count : Cost X) (tickets : Rate 0 w) (bytes : Rate 0 b)
    (frames : Rate 0 M) (state : Rate 0 S) (hits : Rate a count) :
    Rate a (fun N x=>hitFee (w N x) (b N x) (M N x) (S N x) (count N x)) := by
  let c := Rate.c (X:=X)
  have harvest := (hits.right ((((c 5).left tickets).add ((c 2).left bytes)).add (c 32))).add ((c 1).widen hits.sign)
  have order : Rate a (fun N x=>NarrowAllHitChronologyCm.price (M N x) (count N x)) := by
    apply (Walk.price_rate packer.code (packer.fee_rate frames) hits).mono
    exact Eventually.of_forall fun N x=>by unfold NarrowAllHitChronologyCm.price Walk.price; omega
  exact (harvest.add order).add (Walk.price_rate NarrowOddLiveCommitCm.scanProgram state hits)

theorem local_rate (s : ∀ N,X N→Request) (hits : ∀ N,X N→List Archive) (w W B : Cost X)
    (wRate : Rate 0 w) (writeRoom : Rate 0 B)
    (wantedRate : Rate 0 (fun N x=>wanted (s N x)))
    (raw : Rate 0 (fun N x=>width (BandShellRequestsCm.input (s N x))))
    (initHeader : Rate 0 (fun N x=>width (header (s N x).archive (wanted (s N x)) (start (s N x)))))
    (initTime : Rate 0 (fun N x=>NarrowOddLiveCommitCm.initVisits (s N x) (W N x)))
    (finalHeader : Rate 0 (fun N x=>width (header (s N x).archive (wanted (s N x)) (final (start (s N x)) (hits N x)))))
    (fresh : Rate 0 (fun N x=>width (context (s N x).archive (wanted (s N x)) (found (s N x) (hits N x)) [])))
    (finished : Rate 0 (fun N x=>width (context (s N x).archive (wanted (s N x)) (found (s N x) (hits N x))
      (chosen (s N x) (hits N x)).reverse)))
    (result : Rate 0 (fun N x=>width (NarrowOddSourceLapCm.output (s N x) (hits N x)))) :
    Rate 0 (fun N x=>localFee (s N x) (hits N x) (w N x) (W N x) (B N x)) := by
  let c := Rate.c (X:=X)
  have retained := wantedRate.mono (Eventually.of_forall fun N x=>chosen_le (s N x) (hits N x))
  have init := bill_rate NarrowOddLiveCommitCm.initProgram (fun N x=>BandShellRequestsCm.input (s N x))
    (fun N x=>header (s N x).archive (wanted (s N x)) (start (s N x))) (fun _ _=>false)
    (fun N x=>NarrowOddLiveCommitCm.initVisits (s N x) (W N x)) raw initHeader initTime
  have prep := bill_rate NarrowOddLiveCommitCm.prepareProgram
    (fun N x=>header (s N x).archive (wanted (s N x)) (final (start (s N x)) (hits N x)))
    (fun N x=>context (s N x).archive (wanted (s N x)) (found (s N x) (hits N x)) [])
    (fun _ _=>false) (fun _ _=>24) finalHeader fresh (c 24)
  have commitTime : Rate 0 (fun N x=>NarrowOddCertificateCommitCm.visits (s N x).archive
      (wanted (s N x)) (found (s N x) (hits N x)) (chosen (s N x) (hits N x))) := by
    apply ((((c 76).left wantedRate.size).add ((c 30).left retained)).add (c 220)).mono
    exact Eventually.of_forall fun N x=>by
      unfold NarrowOddCertificateCommitCm.visits
      have bound := min_le_left (wanted (s N x)).size (found (s N x) (hits N x)).size
      omega
  have written := bill_rate NarrowOddCertificateCommitCm.commitProgram
    (fun N x=>context (s N x).archive (wanted (s N x)) (found (s N x) (hits N x))
      (chosen (s N x) (hits N x)).reverse)
    (fun N x=>NarrowOddSourceLapCm.output (s N x) (hits N x)) (fun _ _=>false)
    (fun N x=>NarrowOddCertificateCommitCm.visits (s N x).archive (wanted (s N x)) (found (s N x) (hits N x))
      (chosen (s N x) (hits N x))) finished result commitTime
  have walk := Walk.price_rate NarrowOddCertificateCommitCm.collectProgram writeRoom retained
  have room := ((((c 4).left wRate).add ((c 2).left raw)).add init).add prep
  have once := (((room.add walk).add written).add result).add (c 40)
  apply once.mono
  exact Eventually.of_forall fun N x=>by
    dsimp only [localFee,FeeInit,FeePrepare,NarrowOddCertificateCommitCm.price,NarrowOddSourceLapCm.output]
    omega

theorem source_rate {a : ℝ} (s : ∀ N,X N→Request) (hits : ∀ N,X N→List Archive) (w b M W S B : Cost X)
    (small : Rate 0 (fun N x=>localFee (s N x) (hits N x) (w N x) (W N x) (B N x)))
    (perHit : Rate a (fun N x=>hitFee (w N x) (b N x) (M N x) (S N x) (hits N x).length)) :
    Rate a (fun N x=>NarrowOddSourceLapCm.price (w N x) (b N x) (M N x) (W N x) (S N x) (B N x)
      (s N x) (hits N x)) := by
  simpa only [source_split] using (small.widen perHit.sign).add perHit

end NarrowOddNativeLocalRateCm

#print axioms NarrowOddNativeLocalRateCm.chosen_le
#print axioms NarrowOddNativeLocalRateCm.target_local_rate
#print axioms NarrowOddNativeLocalRateCm.local_rate
#print axioms NarrowOddNativeLocalRateCm.source_rate
