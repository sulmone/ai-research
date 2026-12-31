/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddLiveCommitCm
public import NarrowSourceRepliesCostsCm
public import NarrowReportMissCm
public import FiniteExpectation
import all FiniteExpectation
import all NarrowOddCertificateCommitCm
import all NarrowOddHitSelectCm

@[expose] public section

/-! An actual selector miss is exactly a missing odd key. Pay the
finite union on a single reached word using the measured need count,
which is bounded by the number of original issued tickets. -/
noncomputable section
namespace NarrowOddSelectorMissCm

open BitTape BitXCode Finset Filter
open FiniteExpectation (Law)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request address labels Label)
open NarrowOddLiveCommitCm (chosen found wanted start)
open NarrowOddShellParityCm (odd)
open NarrowOddSourceNeedCm (initial)
open NarrowOddCertificateCommitCm (selectedTree certificate)
open FifthPrintedGateWiring (Report)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 168000

def needed (s : Request) := odd s.lower s.archive

def seen (as : List Archive) := (as.map Archive.parent).toFinset

def miss (s : Request) (as : List Archive) : Prop :=
  selectedTree s.archive (chosen s as) (wanted s) (found s as) = .nil

theorem found_exact (s : Request) (hs : List Archive)
    (bounded : ∀ pe ∈ s.archive.algebraic.factors, pe.1 ≤ s.upper) :
    found s hs = (needed s ∩ seen hs).card := by
  have same : ((chosen s hs).map Archive.parent).toFinset = needed s ∩ seen hs := by
    ext p
    rw [List.mem_toFinset, Finset.mem_inter]
    change p ∈ (NarrowOddHitSelectCm.keepList (start s) hs).map Archive.parent ↔ _
    rw [NarrowOddHitSelectCm.keeps]
    have required : NarrowOddHitSelectCm.required (start s) p ↔ p ∈ needed s :=
      NarrowOddSourceNeedCm.keys s bounded p
    rw [required, seen, List.mem_toFinset]
  have measured := congrArg Finset.card same
  change ((List.map Archive.parent (NarrowOddHitSelectCm.keepList (start s) hs)).toFinset).card =
    (needed s ∩ seen hs).card at measured
  rw [List.toFinset_card_of_nodup (NarrowOddHitSelectCm.unique (start s) hs), List.length_map] at measured
  exact (NarrowOddLiveCommitCm.count_selected s hs).trans measured

theorem both_counts (s : Request) (hs : List Archive)
    (bounded : ∀ pe ∈ s.archive.algebraic.factors, pe.1 ≤ s.upper) :
    wanted s = found s hs ↔ ∀ p ∈ needed s, p ∈ seen hs := by
  rw [show wanted s = (needed s).card from NarrowOddSourceNeedCm.measured s bounded,
    found_exact s hs bounded]
  constructor
  · intro same p neededP
    have sub : needed s ∩ seen hs ⊆ needed s := fun _ h => (Finset.mem_inter.mp h).1
    have shape := Finset.eq_of_subset_of_card_le sub same.le
    exact (Finset.mem_inter.mp (shape.symm ▸ neededP)).2
  · intro all
    have eq : needed s ∩ seen hs = needed s := by
      ext p
      exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, all p h⟩⟩
    exact (congrArg Finset.card eq).symm

theorem miss_iff (s : Request) (hs : List Archive)
    (bounded : ∀ pe ∈ s.archive.algebraic.factors, pe.1 ≤ s.upper) :
    miss s hs ↔ ∃ p ∈ needed s, p ∉ seen hs := by
  unfold miss selectedTree
  by_cases eq : wanted s = found s hs
  · rw [ite_eq_left eq]
    constructor
    · intro impossible
      change T.pair (num s.archive.parent)
        (BitYPrivate.listTree Archive.tree (s.archive :: chosen s hs)) = .nil at impossible
      cases impossible
    · rintro ⟨p, h, absent⟩
      exact (absent ((both_counts s hs bounded).mp eq p h)).elim
  · rw [ite_eq_right eq]
    constructor
    · intro _
      by_contra all
      apply eq
      apply (both_counts s hs bounded).mpr
      intro p h
      by_contra no
      exact all ⟨p, h, no⟩
    · intro _
      rfl

theorem issued (s : Request) (bounded : ∀ pe ∈ s.archive.algebraic.factors, pe.1 ≤ s.upper)
    (p : ℕ) (required : p ∈ needed s) : address s p ∈ labels s := by
  have above := ((NarrowOddShellParityCm.mem_iff s.archive s.lower p).mp required).1
  obtain ⟨e, inside⟩ := NarrowOddShellParityCm.tag_origin required
  apply List.mem_map_of_mem
  exact (BandLowerDependenciesCm.prime_mem s.lower s.upper p _).mpr ⟨above, bounded (p, e) inside, e, inside⟩

theorem measured_tickets (s : Request) (bounded : ∀ pe ∈ s.archive.algebraic.factors, pe.1 ≤ s.upper) :
    wanted s ≤ (labels s).length := by
  have withinIssued : needed s ⊆ ((labels s).map Label.prime).toFinset := by
    intro p required
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨address s p, issued s bounded p required, rfl⟩)
  rw [show wanted s = (needed s).card from NarrowOddSourceNeedCm.measured s bounded]
  have counted := (Finset.card_le_card withinIssued).trans (List.toFinset_card_le ((labels s).map Label.prime))
  simpa only [List.length_map] using counted

theorem reached_tickets {w i : ℕ} {s : Request} {entries : List BulkMarkedRadixCm.Entry} {hs : List Archive}
    (same : (NarrowSourceRepliesCm.localReplies w entries i s).map Prod.snd =
      hs.map (TreeIO.word ∘ Archive.tree)) : hs.length ≤ (labels s).length := by
  have counted := congrArg List.length same
  simp only [List.length_map] at counted
  rw [← counted]
  exact NarrowSourceRepliesCostsCm.local_count w entries i s

private theorem union_bound {Ω K : Type} (law : Law Ω) (ts : Finset K)
    (bad : K → Ω → Prop) :
    law.prob (fun w => ∃ k ∈ ts, bad k w) ≤ ∑ k ∈ ts, law.prob (bad k) := by
  unfold Law.prob
  rw [← law.mean_sum]
  apply law.mono
  intro w _
  by_cases loss : ∃ k ∈ ts, bad k w
  · rw [if_pos loss]
    obtain ⟨k, inSet, badHere⟩ := loss
    have lower := Finset.single_le_sum (s := ts)
      (f := fun j => if bad j w then (1 : ℝ) else 0)
      (fun j _ => by split <;> norm_num) inSet
    rw [if_pos badHere] at lower
    exact lower
  · rw [if_neg loss]
    exact Finset.sum_nonneg (fun j _ => by split <;> norm_num)

theorem same_word {Ω : Type} (law : Law Ω) (s : Request) (hits : Ω → List Archive) (δ : ℝ)
    (bounded : ∀ pe ∈ s.archive.algebraic.factors, pe.1 ≤ s.upper)
    (localMiss : ∀ p ∈ needed s, law.prob (fun w => p ∉ seen (hits w)) ≤ δ) :
    law.prob (fun w => miss s (hits w)) ≤ (wanted s : ℝ) * δ := by
  have inclusion : law.prob (fun w => miss s (hits w)) ≤
      law.prob (fun w => ∃ p ∈ needed s, p ∉ seen (hits w)) := by
    apply law.prob_mono
    intro w _ failed
    exact (miss_iff s (hits w) bounded).mp failed
  have combined := inclusion.trans (union_bound law (needed s) (fun p w => p ∉ seen (hits w)))
  have debit := combined.trans (Finset.sum_le_sum localMiss)
  rw [Finset.sum_const, nsmul_eq_mul] at debit
  rw [show wanted s = (needed s).card from NarrowOddSourceNeedCm.measured s bounded]
  exact debit

theorem stock_debit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) :
    ∀ᶠ y : ℕ in atTop, ∀ (N : ℕ) {Ω : Type} (law : Law Ω) (s : Request)
      (hits : Ω → List Archive) (argument : ℕ → ℕ),
      (∀ pe ∈ s.archive.algebraic.factors, pe.1 ≤ s.upper) →
      (∀ p ∈ needed s, 0 < argument p ∧ argument p ≤ N^3 ∧ SmoothIntervals.smooth y (argument p)) →
      (∀ p ∈ needed s,
        law.prob (fun w => p ∉ seen (hits w)) ≤
          (NarrowReportMissCm.reader rh grh N y (argument p)).mean
            (NarrowReportMissCm.missed y (argument p))) →
      law.prob (fun w => miss s (hits w)) ≤ (wanted s : ℝ) * ((6 * (N.size : ℝ)) / (2 : ℝ) ^ (128 * N.size)) := by
  filter_upwards [NarrowReportMissCm.uniform rh grh lpp] with y recognition
  intro N Ω law s hits argument bounded fits compare
  apply same_word law s hits _ bounded
  intro p neededP
  obtain ⟨positive, cube, smooth⟩ := fits p neededP
  exact (compare p neededP).trans (recognition N (argument p) positive cube smooth)

end NarrowOddSelectorMissCm

#print axioms NarrowOddSelectorMissCm.found_exact
#print axioms NarrowOddSelectorMissCm.miss_iff
#print axioms NarrowOddSelectorMissCm.stock_debit
