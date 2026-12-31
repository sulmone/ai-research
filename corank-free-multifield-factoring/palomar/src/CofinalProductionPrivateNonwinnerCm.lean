/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGuardedIdealFloorCm
public import CofinalIdealPrivatePrefixCm

@[expose] public section

/-! The production class steps never reject a properly reached
endpoint. Reached factors are proper without a shared-unit premise. -/
noncomputable section
namespace CofinalProductionPrivateNonwinnerCm

open BitTape
open FairStoppedSuffix FairStoppedSuffix.Reader
open KalaiClassLaw (Reduced disc)
open KalaiCompositeRow (Classes classEquiv)
open PrivateCanonicalProduct (PairCode)
open CofinalIdealPrivatePrefixCm (screens resume Result)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalGuardedIdealFloorCm (original priced)
open CofinalIdealWinningFloorCm (Seeded seedWins readEvent)
open CofinalBoundedPrivatePlanCm (same_on_admitted)
open ReachedPrivatePlanAgreement (fixed)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenArray64 (visitRoom)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6100000

private theorem guard_safe {N a d : ℕ} (positive : 0<a) (small : a<N)
    (hit : PrivateChronological.guard N a = some d) : BitXHeap.Safe N d := by
  obtain ⟨same,_⟩ := PrivateChronological.guard_factor hit
  have notOne : a.gcd N ≠ 1 := by
    intro h
    simp [PrivateChronological.guard,h] at hit
  have gcdPositive := Nat.gcd_pos_of_pos_left N positive
  subst d
  exact ⟨by omega, (Nat.gcd_le_left N positive).trans_lt small, Nat.gcd_dvd_right _ _⟩

private theorem small_form {N : ℕ} (large : 4<N) (x : Reduced N) : x.a<N := by
  by_contra! h
  have estimate := (Nat.pow_le_pow_left h 2).trans x.leading_square_bound
  rw [pow_two] at estimate
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right large (by omega))) estimate

theorem safe_factor {N : ℕ} (large : 4<N) {I J : Reduced N} {d : ℕ}
    (hit : Private.Endpoint.result I J = .factor d) : BitXHeap.Safe N d := by
  have positive : 0<N := by omega
  let _ := MainFivePrivateClasses.quadraticDomain positive
  have negative : disc N<0 := by unfold disc; omega
  obtain ⟨K,exactEndpoint,_⟩ := PrivateCanonicalProduct.exactEndpoint negative I J
  unfold Private.Endpoint.result PrivateChronological.step PrivateChronological.stepCore at hit
  dsimp only at hit
  rw [exactEndpoint] at hit
  cases first : PrivateChronological.guard N (PairCode.ofAccepted J).a with
  | some e =>
    have same : e=d := by simpa only [first,PrivateChronological.Slot.factor.injEq] using hit
    subst d
    exact guard_safe J.positive (small_form large J) first
  | none =>
    cases second : PrivateChronological.guard N (PairCode.ofAccepted K).a with
    | none =>
      simp only [first,second,reduceCtorEq] at hit
    | some e =>
      have same : e=d := by simpa only [first,second,PrivateChronological.Slot.factor.injEq] using hit
      subst d
      exact guard_safe K.positive (small_form large K) second

theorem never_false (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N n : ℕ}
    (large : 4<N) (seed : Reduced N) (draws : Fin n → Reduced N) (history : History)
    {bits tail : List Bool} (read : (screens rh grh seed draws history).read bits = some (.early false,tail)) :
    False := by
  induction n generalizing history bits with
  | zero => cases read
  | succ n ih =>
    cases h : Private.Endpoint.result seed (draws 0) with
    | factor d =>
      simp [screens,h,safe_factor large h,Reader.read] at read
    | accepted r =>
      obtain ⟨K,shape⟩ := Private.Endpoint.endpoint seed (draws 0) (by omega) h
      have positive : 0<r.endpoint.a := by
        rw [shape]
        exact K.positive
      simp only [screens,h,dite_eq_left positive,Reader.execute_bind] at read
      cases hit : (NumericPrivatePlanLawCm.screen rh grh r positive).read bits with
      | none => rw [hit] at read; cases read
      | some p =>
        obtain ⟨reply,rest⟩ := p
        rw [hit] at read
        exact ih (fun i => draws i.succ) (history.record r reply) read

private theorem read_total {X : Type} (r : Reader X) (bits : List Bool) (fits : r.depth ≤ bits.length) :
    ∃ a tail, r.read bits=some (a,tail) := by
  induction r generalizing bits with
  | done a => exact ⟨a,bits,rfl⟩
  | draw l r left right =>
    cases bits with
    | nil => simp [Reader.depth] at fits
    | cons bit tail =>
      have bound : max l.depth r.depth ≤ tail.length := by
        simpa only [Reader.depth,List.length_cons,Nat.add_le_add_iff_right] using fits
      cases bit with
      | false => exact left tail ((le_max_left _ _).trans bound)
      | true => exact right tail ((le_max_right _ _).trans bound)

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

/-- An admitted ideal nonwinner leaves a completed private history
and a false read on precisely the reached production public suffix.
There is no extra private exhaustion bin on admitted words. -/
theorem public_loss {fuel : ℕ} (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (finish : Reduced (u*v) → History → Reader Bool)
    (fits : ∀ seed (draws : Fin (raw (u*v) B ζ) → Reduced (u*v)),
      (fixed (priced (u:=u) (v:=v) B ζ rh grh finish seed) draws).depth ≤ fuel)
    (x : Seeded (Classes u v) (raw (u*v) B ζ) fuel)
    (admission : visitRoom B ζ x.1 x.2.1)
    (lost : ¬seedWins classEquiv.symm (original (u:=u) (v:=v) B ζ rh grh finish) x) :
    ∃ history after tail,
      (screens rh grh (classEquiv.symm x.1)
        (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) =
          some (.complete history,after) ∧
      (finish (classEquiv.symm x.1) history).read after = some (false,tail) := by
  let selected : Reduced (u*v) := classEquiv.symm x.1
  let draws : Fin (raw (u*v) B ζ) → Reduced (u*v) := fun i => classEquiv.symm (x.2.1 i)
  let data : Fin (raw (u*v) B ζ + 1) → Reduced (u*v) := Fin.cons selected draws
  let bits := List.ofFn x.2.2
  have room : visitRoom B ζ (classEquiv (data 0)) (fun i => classEquiv (data i.succ)) := by
    simpa only [data,selected,draws,Fin.cons_zero,Fin.cons_succ,Equiv.apply_symm_apply] using admission
  have eq := same_on_admitted (u:=u) (v:=v) B ζ rh grh finish data room
  change fixed (priced (u:=u) (v:=v) B ζ rh grh finish selected) draws =
    fixed (original (u:=u) (v:=v) B ζ rh grh finish selected) draws at eq
  have enough : (fixed (priced (u:=u) (v:=v) B ζ rh grh finish selected) draws).depth ≤ bits.length := by
    simpa only [bits,List.length_ofFn] using fits selected draws
  obtain ⟨answer,tail,actual⟩ := read_total _ bits enough
  rw [eq] at actual
  have falseAnswer : answer=false := by
    cases answer with
    | false => rfl
    | true =>
      exact (lost ⟨true,tail,actual,rfl⟩).elim
  subst answer
  rw [original,CofinalIdealPrivatePrefixCm.fixed_body,Reader.execute_bind] at actual
  cases seenPrivate : (screens rh grh selected draws empty).read bits with
  | none => rw [seenPrivate] at actual; cases actual
  | some pair =>
    obtain ⟨status,after⟩ := pair
    rw [seenPrivate] at actual
    cases status with
    | early answer =>
      cases answer with
      | false =>
        have up : 3 ≤ u := Nat.succ_le_of_lt (Fact.out : 2<u)
        have vp : 3 ≤ v := Nat.succ_le_of_lt (Fact.out : 2<v)
        have large : 4<u*v := (by decide : 4<3*3).trans_le (Nat.mul_le_mul up vp)
        exact (never_false rh grh large selected draws empty seenPrivate).elim
      | true => cases actual
    | complete history => exact ⟨history,after,tail,rfl,actual⟩

end CofinalProductionPrivateNonwinnerCm

#print axioms CofinalProductionPrivateNonwinnerCm.safe_factor
#print axioms CofinalProductionPrivateNonwinnerCm.never_false
#print axioms CofinalProductionPrivateNonwinnerCm.public_loss
