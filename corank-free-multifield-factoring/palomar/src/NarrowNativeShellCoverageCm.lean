/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowNonemptyShellDebit
public import NarrowBandTargetCoverageCm

@[expose] public section

/-! Transport a nonempty clean shell witness to the original native
target ticket, using the same field coefficients and source point. -/
noncomputable section
namespace NarrowNativeShellCoverageCm

open Finset
open StrongConcentration (total)
open Wave3GAnchorRetention (cleanBit)
open Wave3GPhysicalSourceObs (observe ordinary tags)
open NarrowNonemptyShellDebit (shell shell_mem)
open BandShellRequestsCm (Request address labels)
open BulkMarkedRadixCm (Entry)
open NarrowSourceRepliesCm (Item exactHits)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 5600000

theorem witness {I F A J : Type*} (points : Finset I) (obs : I → F → A)
    (ready : I → A → Prop) (active : I → A → Finset J) (missing : I → J → F → Prop)
    (x : F) (positive : 0 < total points (cleanBit obs ready active missing) x) :
    ∃ i ∈ points, ready i (obs i x) ∧ ∀ j ∈ active i (obs i x), ¬ missing i j x := by
  by_contra unavailable
  have noBit (i : I) (inside : i ∈ points) :
      cleanBit obs ready active missing i x ≤ 0 := by
    have no : ¬ (ready i (obs i x) ∧ ¬ ∃ j ∈ active i (obs i x), missing i j x) := by
      intro live
      exact unavailable ⟨i, inside, live.1, fun j hj hm => live.2 ⟨j, hj, hm⟩⟩
    exact (ite_eq_right no).le
  have zero : total points (cleanBit obs ready active missing) x ≤ 0 := Finset.sum_nonpos noBit
  exact (not_lt_of_ge zero) positive

theorem same_norm {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ × ℕ)
    (xs : List (Option ℤ)) {z : ℤ}
    (seen : observe (Q := Q) (r := r) f v xs = some z) :
    z.natAbs = FieldIncidences.norm (MainParentChildIncidences.tapeForm Q r f xs) v := by
  by_cases complete : xs = VectorCoefficientLaw.listed (Wave3GPhysicalFibreTape.decode (n+2) xs)
  · have value : Wave3GAncestorLaw.evaluation (Q := Q) (r := r) f v
        (Wave3GPhysicalFibreTape.decode (n+2) xs) = z :=
      Option.some.inj (by simpa only [observe, ite_eq_left complete] using seen)
    exact congrArg Int.natAbs value.symm
  · have impossible : (none : Option ℤ) = some z := by
      simpa only [observe, ite_eq_right complete] using seen
    cases impossible

structure Source {d : ℕ} (field : FieldIncidences.Form d) (lower upper target : ℕ)
    (v : ℕ × ℕ) (sources : List Request) where
  request : Request
  kept : request ∈ sources
  parent : request.archive.parent = target
  point : request.archive.point = v
  lo : request.lower = lower
  hi : request.upper = upper
  checked : BitPrivatePointInput.acceptTest upper (FieldIncidences.norm field request.archive.point)
    request.archive.algebraic.factors = true

theorem covered (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {n Q r lower upper target : ℕ} (f : FieldIncidences.Form (n+2))
    (points : Finset (ℕ × ℕ)) (xs : List (Option ℤ))
    (ready : (ℕ × ℕ) → Option ℤ → Prop) (missing : (ℕ × ℕ) → ℕ → List (Option ℤ) → Prop)
    (sources : List Request) (bulk : List Entry)
    (mountSource : ∀ v ∈ points, ∀ z, observe (Q := Q) (r := r) f v xs = some z →
      ordinary upper (some z) → ready v (some z) →
      Nonempty (Source (MainParentChildIncidences.tapeForm Q r f xs)
        lower upper target v sources))
    (mountBulk : ∀ v ∈ points, ∀ z, observe (Q := Q) (r := r) f v xs = some z →
      ∀ s : Source (MainParentChildIncidences.tapeForm Q r f xs) lower upper target v sources,
      ∀ q ∈ tags (shell lower upper) (some z), ¬ missing v q xs →
        ∃ e ∈ bulk, e.tag = address s.request q)
    (hit : 0 < total points (cleanBit (observe (Q := Q) (r := r) f)
      (fun v z => ordinary upper z ∧ ready v z ∧ (tags (shell lower upper) z).Nonempty)
      (fun _ z => tags (shell lower upper) z) missing) xs) :
    ∃ s ∈ sources, s.archive.parent = target ∧ ∃ l ∈ labels s, ∃ e ∈ bulk, e.tag = l := by
  obtain ⟨v, hV, allowed, clean⟩ :=
    witness points (observe (Q := Q) (r := r) f) _ _ missing xs hit
  obtain ⟨raw, good, active⟩ := allowed
  cases atV : observe (Q := Q) (r := r) f v xs with
  | none =>
    rw [atV] at raw
    exact False.elim raw
  | some z =>
    rw [atV] at raw good active clean
    obtain ⟨q, wanted⟩ := active
    obtain ⟨bounded, prime, divides⟩ := Wave3GPhysicalSourceObs.tag_data (shell lower upper) z q wanted
    obtain ⟨_, lo, hi⟩ := shell_mem.mp bounded
    obtain ⟨s⟩ := mountSource v hV z atV raw good
    have norm := same_norm f v xs atV
    have hitNorm : q ∣ FieldIncidences.norm (MainParentChildIncidences.tapeForm Q r f xs) s.request.archive.point := by
      rw [s.point, ← norm]
      exact divides
    have issued := BandShellRequestsCm.every_shell_factor rh grh _ s.request s.checked prime
      (s.lo.symm ▸ lo) (s.hi.symm ▸ hi) hitNorm
    obtain ⟨entry, listed, key⟩ := mountBulk v hV z atV s q wanted (clean q wanted)
    exact ⟨s.request, s.kept, s.parent, address s.request q, issued, entry, listed, key⟩

end NarrowNativeShellCoverageCm

#print axioms NarrowNativeShellCoverageCm.witness
#print axioms NarrowNativeShellCoverageCm.same_norm
#print axioms NarrowNativeShellCoverageCm.covered
