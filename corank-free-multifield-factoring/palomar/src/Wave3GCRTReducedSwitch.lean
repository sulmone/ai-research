/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTEndpointCertificate
public import Wave3GCRTItineraryPort

@[expose] public section

noncomputable section

namespace Wave3GCRTReducedSwitch

open Finset BitTape
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateChronological PrivateChronologicalScalars
open PrivateChronologicalAdaptive (Verified)
open PrivateVirtualUniform Wave3GCRTEndpointCertificate
open scoped Classical BigOperators

set_option maxRecDepth 35000
set_option maxHeartbeats 13000000
set_option synthInstance.maxSize 8500

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {S X : Type} [Fintype S]
variable {ends : Fin raw→Classes u v}
variable (C : Certificate ends S)

/-- A checked sparse selection can supply its absolute slots as an
ordered list. The mark, parity, and recovered norm square then give
the arithmetic certificate directly. -/
def fromSlots (selected : List (Fin raw)) (seen : Finset (Fin raw))
    (covered : ∀ i∈selected,i∈seen) (unique : selected.Nodup)
    (mark : Fin raw) (marked : mark∈selected) (parity : Even selected.length)
    (pub : A u v) (square : pub^2=(selected.map
      (fun i=>((canonical (ends i)).norm : A u v))).prod) :
    Certificate ends (↥selected.toFinset) where
  source := ⟨Subtype.val,Subtype.val_injective⟩
  visited := seen
  covered := fun i=>covered i.val (List.mem_toFinset.mp i.property)
  mark := ⟨mark,List.mem_toFinset.mpr marked⟩
  parity := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup unique]
    exact parity
  publicRoot := pub
  normSquare := by
    change pub^2=(∏ i : ↥selected.toFinset,((canonical (ends i.val)).norm : A u v))
    rw [Finset.prod_coe_sort selected.toFinset (fun i : Fin raw=>((canonical (ends i)).norm : A u v)),
      List.prod_toFinset _ unique]
    exact square

/-- The CRT theorem for the exact selected scalar input. The public
arithmetic certificate only fixes the even marked private slots and
the recovered root's squared norm product. -/
theorem selected_half (start : Classes u v) [Fintype (Fibre start ends)]
    [Nonempty (Fibre start ends)] (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (budget : ℕ) (rows : List X) (slot : X→Option ℕ) (reply : Pick.Answer)
    (early : Fibre start ends→Prop)
    (archive : Fibre start ends→List (ℕ×PrivateChronological.Row (u*v)))
    (scalar : Fibre start ends→ℕ→Option (A u v))
    (covered : ∀ t,blocked start ends C.visited t→early t)
    (ordered : ((SelectedRationalRootsCm.chosen rows reply).filterMap slot).Pairwise (·<·))
    (exactSlots : ∀ a,a∈((SelectedRationalRootsCm.chosen rows reply).filterMap slot) ↔
      ∃ i : S,absoluteSlot C i=a)
    (returned : ∀ t,¬early t →
      ((archive t).map Prod.fst).Pairwise (·<·) ∧
      (∀ i : S,(C.source i).val∈(archive t).map Prod.fst) ∧
      (∀ p∈archive t,∃ i : Fin raw,i.val=p.1 ∧ Verified (canonPair start) (canonPair (t i).val) p.2) ∧
      ∀ p∈archive t,scalar t p.1=some p.2.scalar) :
    let privateRoot t := SelectedRationalRootsCm.privateRoot ((canonPair start).a:ZMod (u*v))
      (rows.map (fun row=>(slot row).bind (scalar t))) reply
    (1:ℝ)/2 ≤ prob (fun t => early t ∨
      (Compare.Guard.answer budget (privateRoot t) C.publicRoot).isSome) := by
  intro z
  by_cases hasLive : ∃ t : Fibre start ends, ¬early t
  · obtain ⟨t,live⟩ := hasLive
    have good : ¬blocked start ends C.visited t := fun h=>live (covered t h)
    have startUnit : IsUnit ((canonical start).norm : A u v) := by
      by_contra h
      exact good (.inl h)
    have endUnit (i : S) : IsUnit ((canonical (ends (C.source i))).norm : A u v) := by
      by_contra h
      exact good (.inr ⟨C.source i,C.covered i,.inr h⟩)
    have pubUnit : IsUnit C.publicRoot := (isUnit_pow_iff (by decide : 2≠0)).mp
      (C.normSquare.symm ▸ Finset.prod_induction _ IsUnit (fun _ _=>IsUnit.mul) isUnit_one (fun i _=>endUnit i))
    let abstract := compareValue C.source (blocked start ends C.visited) (rowValue C start)
    have count := actual_class_fibre_half (Fact.out : 2<u) (Fact.out : 2<v) cop
      (canonical start) (canonical ∘ ends) C.source C.mark
      (blocked start ends C.visited) (rowValue C start) C.parity startUnit endUnit C.publicRoot C.normSquare
    have lower : (1:ℝ)/2 ≤ prob (fun t=>blocked start ends C.visited t ∨ separates C.publicRoot (abstract t)) :=
      LiteralLateFibre.half_of_count _ _ count
    refine lower.trans (prob_mono (fun witness hit=>?_))
    by_cases h : early witness
    · exact .inl h
    · have unblocked : ¬blocked start ends C.visited witness := fun bad=>h (covered witness bad)
      obtain ⟨sorted,seen,correct,lookup⟩ := returned witness h
      obtain ⟨value,fold,sign,square⟩ :=
        archive_fold C start witness unblocked _ (archive witness) ordered sorted exactSlots seen correct
      have product : z witness=value :=
        Wave3GCRTSelectedScalars.selected_private_root rows slot (canonPair start).a
          (archive witness) (scalar witness) reply lookup value fold
      have sameSquare : C.publicRoot^2=(abstract witness)^2 := by
        rw [←square]
        rcases sign with eq|eq <;> simp [eq,abstract]
      right
      rw [product,Wave3GReachedCRTSwitch.guard_private_sign budget odd pubUnit square.symm sign]
      exact (CRTSignSwitchCm.guard_iff_separates budget C.publicRoot _ sameSquare).mpr
        (hit.resolve_left unblocked)
  · have always (t : Fibre start ends) : early t := by
      by_contra h
      exact hasLive ⟨t,h⟩
    have eq : (fun t=>early t ∨ (Compare.Guard.answer budget (z t) C.publicRoot).isSome=true) =
        fun _=>True := by
      funext t
      exact propext (iff_true_intro (.inl (always t)))
    rw [eq,NativeProbeFiniteCoupling.prob_const]
    norm_num [indicator]

end Wave3GCRTReducedSwitch

#print axioms Wave3GCRTReducedSwitch.fromSlots
#print axioms Wave3GCRTReducedSwitch.selected_half
