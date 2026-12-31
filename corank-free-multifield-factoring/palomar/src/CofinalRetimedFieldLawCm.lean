/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAuxReachedLawCm
public import RetimedMainExactSetupCm

public section

/-! The reached Main slot uses the same rational address reader and
its installed retimed coefficient width. -/
noncomputable section
namespace CofinalRetimedFieldLawCm

open FairStoppedSuffix FairStoppedSuffix.Reader FiniteExpectation Real
open FifthIncoming OriginalRationalFieldDraw
open MainInternalChildLoop (Outcome)
open GuardedPublicDependency (guardUnit guardUnit_ok)
open scoped Classical

set_option maxRecDepth 24500
set_option maxHeartbeats 4600000

abbrev Raw := (ℕ × ℕ) × SharedRootDrawCm.Coefficients

def reader (N M n σ : ℕ) [NeZero N] : Reader (Option Raw) :=
  (FreshAddressTapeCm.reader N M).bind fun out => match out with
    | .row address =>
      (RoughDyadicCoefficientCursor.vectorReader σ N.size (n+2)).bind
        (fun xs => .done (some (address, xs)))
    | _ => .done none

private def payoff (N n σ : ℕ) (noise : 0<σ) (positive : 0 < N.size) (f : Raw → ℝ) :
    Option (ℕ × ℕ) → ℝ
  | none => 0
  | some address => (OriginalFiniteCoefficientLaw.vectors σ N.size noise positive (n+2)).mean (fun xs => f (address, xs))

private def address : Outcome N (ℕ × ℕ) → Option (ℕ × ℕ)
  | .row q => some q
  | _ => none

@[expose] def guarded (N : ℕ) (p : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  p.filter (fun q => decide (IsUnit (q.1 : ZMod N)))

theorem exact_mean {N M n σ : ℕ} [NeZero N] (noise : 0<σ) (positive : 0 < N.size)
    (correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime)
    (environment : 0 < envSize M)
    (f : Raw → ℝ) :
    (reader N M n σ).mean (fun x => x.elim 0 f) =
      PhysicalRationalEpochTape.live M N.size *
        (OriginalFieldLaw.joint (PhysicalUnmarkedLaw.rational M environment)
          (fun _ => OriginalFiniteCoefficientLaw.vectors σ N.size noise positive (n+2))).mean
          (fun x => if IsUnit (x.1.1 : ZMod N) then f (x.1, x.2) else 0) := by
  let test := NativeLiteralPrimeTest.test
  let qCount := N.size^3
  let rCount := N.size^2
  let p := payoff N n σ noise positive f
  have values : (reader N M n σ).mean (fun x => x.elim 0 f) =
      (FreshAddressTapeCm.reader N M).mean (fun out => p (address out)) := by
    rw [reader, mean_bind]
    apply congrArg (FreshAddressTapeCm.reader N M).mean
    funext out
    cases out with
    | failed => rfl
    | factor d safe => rfl
    | row a =>
      rw [mean_bind]
      simpa only [FairStoppedSuffix.Reader.mean, Option.elim_some, p, payoff, address,
        OriginalFiniteCoefficientLaw.original] using
        (RoughDyadicCoefficientCursor.mean_eq _ _ _ noise (fun xs => f (a, xs)))
  rw [values, FreshAddressTapeCm.reader, RoughRationalPacketPrefix.mean_eq]
  have evaluate (t : PhysicalRationalBits.DrawBits M qCount rCount) :
      address (RoughRationalPacketPrefix.evaluated (N := N) test t) =
        guarded N (PhysicalRationalBits.drawBits test M qCount rCount t) := by
    unfold RoughRationalPacketPrefix.evaluated PhysicalRationalBits.drawBits
    cases q : PhysicalRationalBits.prime test M qCount t.1 with
    | none => rfl
    | some Q =>
      simp only [Option.bind_some]
      by_cases unit : IsUnit (Q : ZMod N)
      · obtain ⟨proof, safe⟩ := guardUnit_ok unit
        simp only [safe]
        cases PhysicalRationalBits.offset M rCount t.2 <;> simp [address, guarded, Option.filter, unit]
      · cases result : guardUnit (Q : ZMod N) with
        | ok proof => exact (unit (proof.property ▸ proof.val.isUnit)).elim
        | error bad =>
          cases bad <;> cases PhysicalRationalBits.offset M rCount t.2 <;>
            simp [PhysicalFieldSetup.stopFailure, address, guarded, Option.filter, unit]
  have same : (fun t : PhysicalRationalBits.DrawBits M qCount rCount =>
      p (address (RoughRationalPacketPrefix.evaluated (N := N) test t))) =
      (fun t => (p ∘ guarded N) (PhysicalRationalBits.drawBits test M qCount rCount t)) :=
    funext (fun t => congrArg p (evaluate t))
  change OriginalRationalFieldExecution.uniform
    (fun t : PhysicalRationalBits.DrawBits M qCount rCount =>
      p (address (RoughRationalPacketPrefix.evaluated (N := N) test t))) = _
  rw [same, PhysicalRationalBits.draw_law test correct M qCount rCount (p ∘ guarded N), finiteLaw environment]
  simp only [Function.comp_apply, guarded, Option.filter_none, p, payoff, mul_zero, add_zero,
    PhysicalRationalEpochTape.live, qCount, rCount, OriginalFieldLaw.jointMean]
  congr 1
  have collapse := PhysicalUnmarkedLaw.rationalMean M environment
    (fun Q r => (OriginalFiniteCoefficientLaw.vectors σ N.size noise positive (n+2)).mean
      (fun xs => if IsUnit (Q : ZMod N) then f ((Q, r), xs) else 0))
  rw [show _ = _ from collapse]
  unfold originalMean
  apply congrArg (· / envSize M)
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : IsUnit (Q : ZMod N)
  · simp [Option.filter, h]
  · simp [Option.filter, h, Law.mean_const]

theorem actual_read {N M n σ Q r : ℕ} [NeZero N]
    {word middle tail : List Bool} {xs : SharedRootDrawCm.Coefficients}
    (addressRead : (FreshAddressTapeCm.reader N M).read word=some (.row (Q,r),middle))
    (coefficients : RoughDyadicCoefficientCursor.run σ N.size (n+2) middle=some (xs,tail)) :
    (reader N M n σ).read word=some (some ((Q,r),xs),tail) := by
  simp only [reader,execute_bind,addressRead,RoughDyadicCoefficientCursor.read_eq,coefficients,Reader.read]

@[expose] def rawOf (point : PhysicalRootedLaw.Tape) : Raw := (point.1,point.2)

theorem main_mean {N n : ℕ} [NeZero N] (B : ℚ) (large : 64≤N.size)
    (degree : n+2=Wave3GPrivateTenMainInputs.degree N)
    (correct : ∀ q,NativeLiteralPrimeTest.test q=true ↔ q.Prime)
    (environment : 0<envSize (Wave3GPrivateTenMainInputs.fieldHeight N)) (pay : Raw→ℝ) :
    (reader N (Wave3GPrivateTenMainInputs.fieldHeight N) n (RetimedMainExactSetupCm.sigma N B)).mean
      (fun x=>x.elim 0 pay) =
    PhysicalRationalEpochTape.live (Wave3GPrivateTenMainInputs.fieldHeight N) N.size *
      (Wave3GPrivateTenMainInputs.law N B large environment).mean
        (fun x=>if IsUnit (x.1.1 : ZMod N) then pay (rawOf x) else 0) := by
  simpa only [rawOf,RetimedMainExactSetupCm.sigma,degree,Wave3GPrivateTenMainInputs.law] using
    (exact_mean (N:=N) (M:=Wave3GPrivateTenMainInputs.fieldHeight N) (n:=n)
      (Wave3GPrivateTenMainInputs.sigma_pos B large)
      ((by decide : 0<64).trans_le large) correct environment pay)

theorem main_debit {N n : ℕ} [NeZero N] (B : ℚ) (large : 64≤N.size)
    (degree : n+2=Wave3GPrivateTenMainInputs.degree N)
    (correct : ∀ q,NativeLiteralPrimeTest.test q=true ↔ q.Prime)
    (environment : 0<envSize (Wave3GPrivateTenMainInputs.fieldHeight N))
    (pay : Raw→ℝ) (positive : ∀ x,0≤pay x) :
    (reader N (Wave3GPrivateTenMainInputs.fieldHeight N) n (RetimedMainExactSetupCm.sigma N B)).mean
      (fun x=>x.elim 0 pay) ≤
        (Wave3GPrivateTenMainInputs.law N B large environment).mean (fun x=>pay (rawOf x)) := by
  let L := Wave3GPrivateTenMainInputs.law N B large environment
  have live := PhysicalRationalEpochRate.live_bounds (Wave3GPrivateTenMainInputs.fieldHeight N) N.size
  have smaller : L.mean (fun x=>if IsUnit (x.1.1 : ZMod N) then pay (rawOf x) else 0)≤
      L.mean (fun x=>pay (rawOf x)) := by
    apply L.mono
    intro x _
    split
    · exact le_rfl
    · exact positive (rawOf x)
  rw [main_mean B large degree correct environment pay]
  exact (mul_le_mul_of_nonneg_left smaller live.1).trans (mul_le_of_le_one_left
    (L.mean_nonneg (fun x _=>positive (rawOf x))) live.2)

end CofinalRetimedFieldLawCm

#print axioms CofinalRetimedFieldLawCm.exact_mean
#print axioms CofinalRetimedFieldLawCm.actual_read
#print axioms CofinalRetimedFieldLawCm.main_debit
