/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddSelectorMissCm
public import NarrowOddActualSourceCoverageCm

@[expose] public section

/-! The stock clean event already asks for every shell key on its one
supported coefficient word. Carry that event into the reached selector
and the stable dense target, without a new independence hypothesis. -/
noncomputable section
namespace NarrowOddSameWordCleanHitCm

open BitTape Finset
open BandShellRequestsCm (Request address)
open BandArchiveRationalParityCm (Archive)
open BulkMarkedRadixCm (Entry)
open StrongConcentration (total)
open Wave3GAnchorRetention (cleanBit)
open Wave3GPhysicalSourceObs (observe ordinary tags)
open NarrowNonemptyShellDebit (shell)
open NarrowNativeShellCoverageCm (Source)
open PrivateCompletionMaskCm (Certificate)
open NarrowOddHistoryEvidenceCm (options)
open FiniteExpectation (Law)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

theorem same_word (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {n Q r lower upper target w b M W D B i work : ℕ} (f : FieldIncidences.Form (n+2))
    (points : Finset (ℕ×ℕ)) (xs : List (Option ℤ))
    (ready : (ℕ×ℕ) → Option ℤ → Prop) (missing : (ℕ×ℕ) → ℕ → List (Option ℤ) → Prop)
    (sources : List Request) (bulk : List Entry) (hits : List (List Archive))
    (trace : NarrowOddSourceQueueCm.Trace w b M W D B bulk i sources hits work)
    (bounded : ∀ src∈sources,∀ pe∈src.archive.algebraic.factors,pe.1 ≤ src.upper)
    (lowerOnTape : ∀ src∈sources,src.lower=lower)
    (mountSource : ∀ v∈points,∀ z,observe (Q:=Q) (r:=r) f v xs=some z →
      ordinary upper (some z) → ready v (some z) →
      Nonempty (Source (MainParentChildIncidences.tapeForm Q r f xs) lower upper target v sources))
    (mountBulk : ∀ v∈points,∀ z,observe (Q:=Q) (r:=r) f v xs=some z →
      ∀ src : Source (MainParentChildIncidences.tapeForm Q r f xs) lower upper target v sources,
      ∀ q∈tags (shell lower upper) (some z),¬missing v q xs →
        ∃ e∈bulk,e.tag=address src.request q)
    (stock : 0<total points (cleanBit (observe (Q:=Q) (r:=r) f)
      (fun v z=>ordinary upper z ∧ ready v z ∧ (tags (shell lower upper) z).Nonempty)
      (fun _ z=>tags (shell lower upper) z) missing) xs) :
    ∃ c,NarrowOddTargetLookupCm.first target (options sources hits)=some c := by
  obtain ⟨src,present,parent,paid⟩ :=
    NarrowOddShellWitnessCm.all rh grh f points xs ready missing sources bulk mountSource mountBulk stock
  have exactCutoff : ∀ p∈NarrowOddShellParityCm.odd src.lower src.archive,
      address src p∈BandShellRequestsCm.labels src ∧ ∃ e∈bulk,e.tag=address src p :=
    fun p required=>paid p ((lowerOnTape src present) ▸ required)
  exact NarrowOddActualSourceCoverageCm.target_present trace bounded ⟨src,present,parent,exactCutoff⟩

theorem transfer {Ω : Type} (law : Law Ω) (q : ℕ)
    (source : Ω→List Request) (hits : Ω→List (List Archive))
    (clean reportGap : Ω→Prop)
    (realized : ∀ w∈law.support,clean w → ¬reportGap w →
      ∃ c,NarrowOddTargetLookupCm.first q (options (source w) (hits w))=some c) :
    law.prob (fun w=>NarrowOddTargetLookupCm.first q (options (source w) (hits w))=none)≤
      law.prob (fun w=>¬clean w)+law.prob reportGap := by
  apply le_trans _ (law.union (fun w=>¬clean w) reportGap)
  apply law.prob_mono
  intro w inside absent
  by_cases stock : clean w
  · by_cases gap : reportGap w
    · exact Or.inr gap
    · obtain ⟨c,found⟩ := realized w inside stock gap
      rw [absent] at found
      cases found
  · exact Or.inl stock

end NarrowOddSameWordCleanHitCm

#print axioms NarrowOddSameWordCleanHitCm.same_word
#print axioms NarrowOddSameWordCleanHitCm.transfer
