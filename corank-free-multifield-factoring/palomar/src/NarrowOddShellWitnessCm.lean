/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddBulkDictionaryCm
public import NarrowNativeShellCoverageCm

@[expose] public section

/-! The checked clean source event makes every required odd tag
available in the actual bulk dictionary. Its old one-hit export
therefore need not be strengthened into a new probability event. -/
noncomputable section
namespace NarrowOddShellWitnessCm

open Finset
open StrongConcentration (total)
open Wave3GAnchorRetention (cleanBit)
open Wave3GPhysicalSourceObs (observe ordinary tags)
open NarrowNonemptyShellDebit (shell shell_mem)
open NarrowNativeShellCoverageCm (Source witness same_norm)
open NarrowOddShellParityCm (odd)
open BandShellRequestsCm (Request address labels)
open BulkMarkedRadixCm (Entry)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 37500
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 171000

theorem all (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {n Q r lower upper target : ℕ} (f : FieldIncidences.Form (n+2))
    (points : Finset (ℕ×ℕ)) (xs : List (Option ℤ))
    (ready : (ℕ×ℕ)→Option ℤ→Prop) (missing : (ℕ×ℕ)→ℕ→List (Option ℤ)→Prop)
    (sources : List Request) (bulk : List Entry)
    (mountSource : ∀ v∈points,∀ z,observe (Q:=Q) (r:=r) f v xs=some z →
      ordinary upper (some z) → ready v (some z) →
      Nonempty (Source (MainParentChildIncidences.tapeForm Q r f xs)
        lower upper target v sources))
    (mountBulk : ∀ v∈points,∀ z,observe (Q:=Q) (r:=r) f v xs=some z →
      ∀ src : Source (MainParentChildIncidences.tapeForm Q r f xs) lower upper target v sources,
      ∀ q∈tags (shell lower upper) (some z),¬missing v q xs →
        ∃ e∈bulk,e.tag=address src.request q)
    (hit : 0<total points (cleanBit (observe (Q:=Q) (r:=r) f)
      (fun v z=>ordinary upper z ∧ ready v z ∧ (tags (shell lower upper) z).Nonempty)
      (fun _ z=>tags (shell lower upper) z) missing) xs) :
    ∃ s∈sources,s.archive.parent=target ∧
      ∀ p∈odd lower s.archive,address s p∈labels s ∧ ∃ e∈bulk,e.tag=address s p := by
  obtain ⟨v,inside,⟨raw,good,_⟩,clean⟩ :=
    witness points (observe (Q:=Q) (r:=r) f) _ _ missing xs hit
  cases seen : observe (Q:=Q) (r:=r) f v xs with
  | none=>
    rw [seen] at raw
    exact False.elim raw
  | some z=>
    rw [seen] at raw good clean
    obtain ⟨src⟩ := mountSource v inside z seen raw good
    refine ⟨src.request,src.kept,src.parent,?_⟩
    intro p used
    obtain ⟨above,one⟩ := (NarrowOddShellParityCm.mem_iff _ _ _).mp used
    obtain ⟨exp,found⟩ := NarrowOddShellParityCm.tag_origin used
    have verified := (BitPrivatePointInput.accept_test rh grh _ _ _).mp src.checked
    obtain ⟨prime,high,_⟩ := verified.2.1 (p,exp) found
    have label : address src.request p∈labels src.request := by
      apply List.mem_map.mpr
      refine ⟨p,?_,rfl⟩
      exact (BandLowerDependenciesCm.prime_mem _ _ _ _).mpr
        ⟨src.lo.symm ▸ above,src.hi.symm ▸ high,exp,found⟩
    have value := same_norm f v xs seen
    have measured := MainInternalRecognizedSearch.checkedExponent p upper _ _ verified
    rw [src.point,←value] at measured
    have counted : z.natAbs.factorization p≠0 := by
      intro absent
      rw [measured,absent,Nat.cast_zero] at one
      exact zero_ne_one one
    have primeFactor : p∈z.natAbs.primeFactors := Finsupp.mem_support_iff.mpr counted
    have payable : p∈tags (shell lower upper) (some z) := by
      exact Finset.mem_inter.mpr ⟨shell_mem.mpr ⟨prime,above,high⟩,primeFactor⟩
    exact ⟨label,mountBulk v inside z seen src p payable (clean p payable)⟩

end NarrowOddShellWitnessCm

#print axioms NarrowOddShellWitnessCm.all
