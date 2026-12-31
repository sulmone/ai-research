/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTSelectedScalars
public import SelectedItineraryRootsCm
import all AlignedItineraryCm

@[expose] public section

noncomputable section

namespace Wave3GCRTItineraryPort

open BitTape
open MainInternalChildLoop (Outcome)
open PrivateChronologicalPlan
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateChronologicalAdaptive (Verified)
open PrivateVirtualUniform
open Wave3GReachedCRTSwitch (Fibre)
open scoped Classical

set_option maxRecDepth 35000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 8500

/-- The factor tape of the selected itinerary uses the canonical
guard result. Its value is independent of the filed carry. -/
theorem factor_port {N : ℕ} [NeZero N] (budget width : ℕ)
    (reply : Pick.Answer) (rational carry : ZMod N) (y : Outcome N (ZMod N))
    (p : Store SelectedItineraryRootsCm.Public Cell)
    (s : Store SelectedItineraryRootsCm.Private Cell) :
    let out := SelectedItineraryRootsCm.bank p s
      (AlignedItineraryCm.sharedBank (AlignedItineraryCm.start width reply [] [])
        (MultiFieldFactorCm.output budget rational carry y))
    (out SelectedItineraryRootsCm.factorSlot).head?.isSome =
      (MultiFieldFactorCm.result budget rational y).isSome := by
  change (((MultiFieldFactorCm.result budget rational y).map (Pick.Scalar.num N.size)).getD []).head?.isSome =
    (MultiFieldFactorCm.result budget rational y).isSome
  cases MultiFieldFactorCm.result budget rational y with
  | none => rfl
  | some d =>
    have positive : 0<N.size := by
      have h := Nat.lt_size_self N
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,pow_zero] at h
      exact (NeZero.ne N) (by omega)
    have size := BitTape.Mod.Update.num_length N.size d
    cases h : Pick.Scalar.num N.size d with
    | nil => rw [h,List.length_nil] at size; omega
    | cons b bs => simp [h]

section ExactPort

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable {FieldIndex PRow B X : Type} {K Atom Probe : FieldIndex→Type}
variable [∀j,Field (K j)] [∀j,NumberField (K j)] [∀j,Fintype (Probe j)]
variable {ends : Fin raw→Classes u v}
variable (P : CheckedPlan (FieldIndex:=FieldIndex) (Row:=PRow) (B:=B) (K:=K)
    (Atom:=Atom) (Probe:=Probe) ends)

/-- The same fixed selected dependency is used by both scalar
reconstruction and the field itinerary. In the certified row branch,
at least half the original raw fibre wins through an early divisor or
the actual populated physical factor slot. -/
theorem half_on_factor_port (start : Classes u v) [Fintype (Fibre start ends)]
    [Nonempty (Fibre start ends)] (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (budget width : ℕ) (pub : A u v) (pubSquare : pub^2=P.publicRoot^2)
    (publicRows : List X) (slot : X→Option ℕ)
    (reply : Pick.Answer) (itineraryRows : List MultiFieldAlignmentCm.Row)
    (jobs : List (AlignedItineraryCm.Job (u*v) itineraryRows reply)) (base : A u v)
    (recovered : MultiFieldFoldCm.outcome budget (jobs.reverse.map AlignedItineraryCm.Job.packet) base
      = .row pub)
    (early : Fibre start ends→Prop)
    (archive : Fibre start ends→List (ℕ × PrivateChronological.Row (u*v)))
    (scalar : Fibre start ends→ℕ→Option (A u v))
    (p : Fibre start ends→Store SelectedItineraryRootsCm.Public Cell)
    (s : Fibre start ends→Store SelectedItineraryRootsCm.Private Cell)
    (carry : Fibre start ends→A u v)
    (covered : ∀ t,blocked start ends P.visited t→early t)
    (ordered : ((SelectedRationalRootsCm.chosen publicRows reply).filterMap slot).Pairwise (·<·))
    (literally : ∀ a, a∈((SelectedRationalRootsCm.chosen publicRows reply).filterMap slot) ↔
      ∃ i : Selected P, absoluteSlot P i=a)
    (returned : ∀ t,¬early t →
      ((archive t).map Prod.fst).Pairwise (·<·) ∧
      (∀ i∈P.visited,i.val∈(archive t).map Prod.fst) ∧
      (∀ p∈archive t,∃ i : Fin raw, i.val=p.1 ∧
        Verified (PrivateChronological.canonPair start)
          (PrivateChronological.canonPair (t i).val) p.2) ∧
      ∀ p∈archive t,scalar t p.1=some p.2.scalar) :
    (1:ℝ)/2 ≤ prob (fun t =>
      let z := SelectedRationalRootsCm.privateRoot ((PrivateChronological.canonPair start).a:ZMod (u*v))
        (publicRows.map (fun row=>(slot row).bind (scalar t))) reply
      let out := SelectedItineraryRootsCm.bank (p t) (s t)
        (AlignedItineraryCm.sharedBank (AlignedItineraryCm.start width reply [] [])
          (MultiFieldFactorCm.output budget z (carry t)
            (MultiFieldFoldCm.outcome budget (jobs.reverse.map AlignedItineraryCm.Job.packet) base)))
      early t ∨ (out SelectedItineraryRootsCm.factorSlot).head?.isSome) := by
  have lower := Wave3GCRTSelectedScalars.selected_half P start odd cop budget pub pubSquare
    publicRows slot reply early archive scalar covered ordered literally returned
  refine lower.trans (prob_mono (fun t won=>?_))
  simp only [recovered]
  exact won.imp_right (fun hit => by
    let z := SelectedRationalRootsCm.privateRoot ((PrivateChronological.canonPair start).a:ZMod (u*v))
      (publicRows.map (fun row=>(slot row).bind (scalar t))) reply
    have eq := factor_port budget width reply z (carry t) (.row pub) (p t) (s t)
    change _ = (Compare.Guard.answer budget z pub).isSome at eq
    exact eq.trans hit)

end ExactPort

end Wave3GCRTItineraryPort

#print axioms Wave3GCRTItineraryPort.factor_port
#print axioms Wave3GCRTItineraryPort.half_on_factor_port
