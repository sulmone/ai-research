/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAuxPaidPoolCm
import all FreshAuxReachedLawCm

@[expose] public section

/-! Share one selected rational address across independent coefficient
draws. Repeat independent groups to debit target misses. -/
noncomputable section
namespace GroupedAuxFairCm

open Real Filter IntegerInputScales FairStoppedSuffix FairStoppedSuffix.Reader
open FiniteExpectation FifthIncoming OriginalFieldLaw
open FifthOwnRationalPopulation (timeTop)
open MainInternalChildLoop (Outcome)
open FreshAuxPaidPoolCm (pool all_bad complementary amplify)
open scoped Classical Topology

set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

abbrev Address := ℕ × ℕ
abbrev Coefficients := SharedRootDrawCm.Coefficients

def words (N n : ℕ) : Reader Coefficients :=
  RoughDyadicCoefficientCursor.vectorReader (SharedRootDrawCm.noise N) N.size (n+2)

def group (N M n count : ℕ) [NeZero N] : Reader (Option (Address × List Coefficients)) :=
  (FreshAddressTapeCm.reader N M).bind fun out =>
    match out with
    | .row a => (pool (words N n) count).bind (fun xs => .done (some (a,xs)))
    | _ => .done none

def hit (test : Address → Coefficients → Prop) (x : Option (Address × List Coefficients)) : Prop :=
  ∃ a xs, x = some (a,xs) ∧ ∃ w ∈ xs, test a w

def selected {N : ℕ} (good : Address → Prop) : Outcome N Address → ℝ
  | .row a => if good a then 1 else 0
  | _ => 0

theorem address_mean {N M n : ℕ} [NeZero N] (positive : 0<N.size)
    (correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime)
    (room : 0<envSize M) (good : Address → Prop) :
    (FreshAddressTapeCm.reader N M).mean (selected good) =
      PhysicalRationalEpochTape.live M N.size *
        (PhysicalUnmarkedLaw.rational M room).prob (fun a => good a ∧ IsUnit (a.1 : ZMod N)) := by
  let f := fun t : FreshAuxReachedLawCm.Raw => if good t.1 then (1:ℝ) else 0
  have charged := FreshAuxReachedLawCm.exact_mean (M:=M) (n:=n) positive correct room f
  have one : (FreshAuxReachedLawCm.reader N M n).mean (fun t => t.elim 0 f) =
      (FreshAddressTapeCm.reader N M).mean (selected good) := by
    rw [FreshAuxReachedLawCm.reader,mean_bind]
    apply congrArg (FreshAddressTapeCm.reader N M).mean
    funext q
    cases q with
    | failed => rfl
    | factor d proper => rfl
    | row a =>
      rw [mean_bind]
      change (words N n).mean (fun _ => if good a then (1:ℝ) else 0) = (if good a then 1 else 0)
      exact (words N n).mean_const _
  rw [one,jointMean] at charged
  have equality :
      (PhysicalUnmarkedLaw.rational M room).mean (fun a =>
        (SharedRootDrawCm.coefficientLaw N n positive).mean (fun w =>
          if IsUnit (a.1 : ZMod N) then f (a,w) else 0)) =
        (PhysicalUnmarkedLaw.rational M room).prob (fun a => good a ∧ IsUnit (a.1 : ZMod N)) := by
    unfold Law.prob
    apply (PhysicalUnmarkedLaw.rational M room).congr
    intro a _
    by_cases g : good a <;> by_cases unit : IsUnit (a.1 : ZMod N) <;>
      simp [f,g,unit,Law.mean_const]
  rwa [equality] at charged

private theorem coefficient_mean (N n : ℕ) (positive : 0<N.size) (f : Coefficients → ℝ) :
    (words N n).mean f = (SharedRootDrawCm.coefficientLaw N n positive).mean f := by
  simpa only [words,SharedRootDrawCm.coefficientLaw,OriginalFiniteCoefficientLaw.original] using
    (RoughDyadicCoefficientCursor.mean_eq _ _ _ (SharedRootDrawCm.noise_pos N) f)

private theorem inside (N n count : ℕ) (a : Address) (test : Address → Coefficients → Prop) :
    (pool (words N n) count).mean (fun xs => if hit test (some (a,xs)) then (1:ℝ) else 0) =
      1-(1-(words N n).mean (fun x => if test a x then (1:ℝ) else 0))^count := by
  let r := pool (words N n) count
  have identify (xs : List Coefficients) : ¬ hit test (some (a,xs)) ↔ ∀ w∈xs, ¬test a w := by
    simp [hit]
  have miss :
      r.mean (fun xs => if ¬hit test (some (a,xs)) then (1:ℝ) else 0) =
        ((words N n).mean (fun x => if ¬test a x then (1:ℝ) else 0))^count := by
    let indicator : List Coefficients → ℝ := fun xs =>
      @ite ℝ (∀ w∈xs, ¬test a w) (@List.decidableBAll _ _ (fun _ => Classical.propDecidable _) xs) 1 0
    have same : (fun xs => if ¬hit test (some (a,xs)) then (1:ℝ) else 0) = indicator := by
      funext xs
      by_cases h : ∀ w∈xs, ¬test a w
      · unfold indicator
        rw [ite_eq_left ((identify xs).mpr h),ite_eq_left h]
      · unfold indicator
        rw [ite_eq_right (fun bad => h ((identify xs).mp bad)),ite_eq_right h]
    have sameBit : (fun x => @ite ℝ (¬test a x) (Classical.propDecidable _) 1 0) =
        (fun x => if ¬test a x then (1:ℝ) else 0) := by
      funext x
      exact congrArg (fun b => @ite ℝ (¬test a x) b 1 0) (Subsingleton.elim _ _)
    rw [same,←sameBit]
    exact all_bad (words N n) (fun x => ¬test a x) count
  rw [complementary (words N n) (test a), complementary r (fun xs => hit test (some (a,xs)))] at miss
  linarith only [miss]

theorem per_group {N M n count : ℕ} [NeZero N] (good : Address → Prop)
    (test : Address → Coefficients → Prop)
    (paid : ∀ a, good a → (1-(words N n).mean (fun x => if test a x then (1:ℝ) else 0))^count≤1/2) :
    (1/2:ℝ)*(FreshAddressTapeCm.reader N M).mean (selected good) ≤
      (group N M n count).mean (fun x => if hit test x then (1:ℝ) else 0) := by
  rw [mul_comm (1/2:ℝ),←Reader.mean_mul,group,mean_bind]
  apply PrintedDovetailRound.mean_mono (FreshAddressTapeCm.reader N M)
  intro outcome
  cases outcome with
  | failed => simp [selected, mean, hit]
  | factor d safe => simp [selected, mean, hit]
  | row a =>
    rw [mean_bind]
    simp only [mean,selected]
    rw [inside]
    by_cases keep : good a
    · rw [ite_eq_left keep, one_mul]
      linarith only [paid a keep]
    · rw [ite_eq_right keep, zero_mul]
      have nn := PrintedDovetailRound.mean_mono (words N n) (f:=fun _=>0)
        (g:=fun x=>if test a x then (1:ℝ) else 0) (fun _=>by split <;> norm_num)
      have cap := PrintedDovetailRound.mean_mono (words N n) (g:=fun _=>1)
        (f:=fun x=>if test a x then (1:ℝ) else 0) (fun _=>by split <;> norm_num)
      rw [mean_const] at nn cap
      exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr cap) (sub_le_self 1 nn))

end GroupedAuxFairCm

#print axioms GroupedAuxFairCm.address_mean
#print axioms GroupedAuxFairCm.per_group
