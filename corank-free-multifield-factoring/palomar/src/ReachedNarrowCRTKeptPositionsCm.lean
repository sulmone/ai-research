/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealPrivatePrefixCm
public import ReachedNarrowCRTSelectionCm

@[expose] public section

/-! The stopped private reader exposes the same kept raw coordinates
on a complete endpoint fibre, even when some public rows are equal. -/
noncomputable section
namespace ReachedNarrowCRTKeptPositionsCm

open BitTape
open FairStoppedSuffix FairStoppedSuffix.Reader
open KalaiClassLaw (Reduced)
open KalaiCompositeRow (Classes canonical classEquiv)
open KalaiCompositeHalving RamifiedTranslation
open ReachedCRTCompactCm (Captured)
open Wave3GCRTEndpointCertificate (Fibre)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPrivateHistoryPlanCm (History)
open NumericPrivatePlanLawCm (screen)
open MainPrivateScreenReports (State)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 6900000

/-- Exactly one Boolean is recorded for each completed raw screen.
Only the real screen's consumed public bits occur in this trace. -/
inductive Recorded (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N : ℕ}
    (seed : Reduced N) : {n : ℕ} → (Fin n → Reduced N) → List Bool → List Bool → List Bool → Prop
  | done (draws : Fin 0 → Reduced N) (tail : List Bool) : Recorded rh grh seed draws tail [] tail
  | step {n : ℕ} {draws : Fin (n+1) → Reduced N} {r : PrivateChronological.Row N}
      {before after tail flags : List Bool} {positive : 0 < r.endpoint.a}
      {report : Option (State r.endpoint.a)}
      (endpoint : BitTape.Private.Endpoint.result seed (draws 0) = .accepted r)
      (seen : (screen rh grh r positive).read before = some (report,after))
      (next : Recorded rh grh seed (fun i => draws i.succ) after flags tail) :
        Recorded rh grh seed draws before (report.isSome :: flags) tail

theorem recorded (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N n : ℕ}
    (seed : Reduced N) (draws : Fin n → Reduced N) (state : History)
    {bits tail : List Bool} {done : History}
    (read : (screens rh grh seed draws state).read bits = some (.complete done,tail)) :
    ∃ flags, Recorded rh grh seed draws bits flags tail := by
  induction n generalizing state bits tail done with
  | zero =>
    have equal : bits = tail := (Prod.mk.inj (Option.some.inj read)).2
    subst tail
    exact ⟨[], .done draws bits⟩
  | succ n ih =>
    cases seen : BitTape.Private.Endpoint.result seed (draws 0) with
    | factor d => simp [screens, seen, Reader.read] at read
    | accepted r =>
      by_cases positive : 0 < r.endpoint.a
      · simp only [screens, seen, dite_eq_left positive, Reader.execute_bind] at read
        cases hit : (screen rh grh r positive).read bits with
        | none => rw [hit] at read; cases read
        | some pair =>
          obtain ⟨report, next⟩ := pair
          rw [hit] at read
          obtain ⟨flags, after⟩ := ih (fun i => draws i.succ) (state.record r report) read
          exact ⟨report.isSome :: flags, .step seen hit after⟩
      · simp [screens, seen, dite_eq_right positive, Reader.read] at read

theorem common (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N n : ℕ}
    (seed : Reduced N) {left right : Fin n → Reduced N} {bits fa fb ta tb : List Bool}
    (a : Recorded rh grh seed left bits fa ta) (b : Recorded rh grh seed right bits fb tb)
    (endpoint : ∀ i {x y : PrivateChronological.Row N},
      BitTape.Private.Endpoint.result seed (left i) = .accepted x →
      BitTape.Private.Endpoint.result seed (right i) = .accepted y → x.endpoint = y.endpoint) :
    fa = fb ∧ ta = tb := by
  induction a generalizing fb tb with
  | done left bits =>
    cases b
    exact ⟨rfl,rfl⟩
  | @step n left x bits after tail flags posA reportA seenA readA nextA ih =>
    cases b with
    | @step n right y bits afterB tailB flagsB posB reportB seenB readB nextB =>
      have same := endpoint 0 seenA seenB
      rcases x with ⟨ep,sx⟩
      rcases y with ⟨eq,sy⟩
      change ep = eq at same
      subst eq
      have matchReader : screen rh grh (N := N) ⟨ep,sx⟩ posA =
          screen rh grh (N := N) ⟨ep,sy⟩ posB := rfl
      rw [← matchReader, readA] at readB
      obtain ⟨sameReport, sameCut⟩ := Prod.mk.inj (Option.some.inj readB)
      subst afterB
      subst reportB
      obtain ⟨sameFlags, sameTail⟩ := ih nextB (fun i {_ _} hx hy => endpoint i.succ hx hy)
      exact ⟨congrArg (List.cons reportA.isSome) sameFlags, sameTail⟩

def positions (flags : List Bool) (cap : ℕ) : List ℕ :=
  ((flags.zipIdx.filter Prod.fst).map Prod.snd).take cap

theorem fibre {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (startClass : Classes u v)
    {ends : Fin raw → Classes u v} (unit : IsUnit ((canonical startClass).norm : A u v))
    (left right : Fibre startClass ends) {bits fa fb ta tb : List Bool}
    (a : Recorded rh grh (classEquiv.symm startClass) (fun i => classEquiv.symm (left i).val) bits fa ta)
    (b : Recorded rh grh (classEquiv.symm startClass) (fun i => classEquiv.symm (right i).val) bits fb tb)
    (cap : ℕ) : positions fa cap = positions fb cap ∧ ta = tb := by
  have eq := common rh grh (classEquiv.symm startClass) a b (by
    intro i x y seenX seenY
    let xAt : Captured startClass left :=
      ⟨i, classEquiv.symm (left i).val, classEquiv.apply_symm_apply _, x, seenX⟩
    let yAt : Captured startClass right :=
      ⟨i, classEquiv.symm (right i).val, classEquiv.apply_symm_apply _, y, seenY⟩
    exact ReachedNarrowCRTSelectionCm.endpoints_equal startClass unit xAt yAt rfl)
  exact ⟨congrArg (fun fs => positions fs cap) eq.1, eq.2⟩

end ReachedNarrowCRTKeptPositionsCm

#print axioms ReachedNarrowCRTKeptPositionsCm.recorded
#print axioms ReachedNarrowCRTKeptPositionsCm.fibre
