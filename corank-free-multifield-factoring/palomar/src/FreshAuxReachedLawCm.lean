/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAddressTapeCm
public import PhysicalRationalEpochRate
public import SharedRootDrawCm
import all PhysicalRationalEpochRate

public section

/-! The address reader and Brown's coefficient reader consume one fair
prefix per auxiliary slot. Address exhaustion has an exact live mass. -/
noncomputable section
namespace FreshAuxReachedLawCm

open FairStoppedSuffix FairStoppedSuffix.Reader FiniteExpectation Real
open FifthIncoming OriginalRationalFieldDraw
open MainInternalChildLoop (Outcome)
open GuardedPublicDependency (guardUnit guardUnit_ok)
open scoped Classical

set_option maxRecDepth 24500
set_option maxHeartbeats 4600000

abbrev Raw := (ℕ × ℕ) × SharedRootDrawCm.Coefficients

def reader (N M n : ℕ) [NeZero N] : Reader (Option Raw) :=
  (FreshAddressTapeCm.reader N M).bind fun out => match out with
    | .row address =>
      (RoughDyadicCoefficientCursor.vectorReader (SharedRootDrawCm.noise N) N.size (n+2)).bind
        (fun xs => .done (some (address, xs)))
    | _ => .done none

private def payoff (N n : ℕ) (positive : 0 < N.size) (f : Raw → ℝ) :
    Option (ℕ × ℕ) → ℝ
  | none => 0
  | some address => (SharedRootDrawCm.coefficientLaw N n positive).mean (fun xs => f (address, xs))

private def address : Outcome N (ℕ × ℕ) → Option (ℕ × ℕ)
  | .row q => some q
  | _ => none

@[expose] def guarded (N : ℕ) (p : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  p.filter (fun q => decide (IsUnit (q.1 : ZMod N)))

theorem exact_mean {N M n : ℕ} [NeZero N] (positive : 0 < N.size)
    (correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime)
    (environment : 0 < envSize M)
    (f : Raw → ℝ) :
    (reader N M n).mean (fun x => x.elim 0 f) =
      PhysicalRationalEpochTape.live M N.size *
        (OriginalFieldLaw.joint (PhysicalUnmarkedLaw.rational M environment)
          (fun _ => SharedRootDrawCm.coefficientLaw N n positive)).mean
          (fun x => if IsUnit (x.1.1 : ZMod N) then f (x.1, x.2) else 0) := by
  let test := NativeLiteralPrimeTest.test
  let qCount := N.size^3
  let rCount := N.size^2
  let p := payoff N n positive f
  have values : (reader N M n).mean (fun x => x.elim 0 f) =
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
        SharedRootDrawCm.coefficientLaw, OriginalFiniteCoefficientLaw.original] using
        (RoughDyadicCoefficientCursor.mean_eq _ _ _ (SharedRootDrawCm.noise_pos N) (fun xs => f (a, xs)))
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
    (fun Q r => (SharedRootDrawCm.coefficientLaw N n positive).mean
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

end FreshAuxReachedLawCm

#print axioms FreshAuxReachedLawCm.exact_mean
