/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshProbeTapeCm
public import PhysicalProbeSourceLaw
public import CofinalIdealWinningFloorCm
import all PhysicalProbeSourceLaw

@[expose] public section

/-! The actual compact probe reader pays its finite-family debit on
the unread public suffix of each reached admitted field. -/
noncomputable section
namespace CofinalIdealProbeLossCm

open Filter
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open NativeProbeRejectionTable (Bad)
open BitYProbeCount (Correct)
open FairStoppedSuffix (Reader)
open FairStoppedSuffix.Reader
open PrivateVirtualUniform (indicator prob)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4900000

theorem mean {N k : ℕ} {n : FieldSlot k → ℕ}
    (P : (i : FieldSlot k) → Proposal N (n i)) (ok : Correct)
    {c : ℝ} (cp : 0 < c) {β : FieldSlot k → Option ProbeExceptionalMass.Zero}
    (source : ∀ i, NativeProbeIdealField.Analytic (P i) (LateUniformProbeFamily.width N) c (β i))
    (large : 2048 ≤ N.size) (slots : k ≤ N.size) (degrees : ∀ i, 2 * (n i + 2) ≤ N.size)
    (coefficients : ∀ i t, ((P i).form t).natAbs ≤ N) :
    (FreshProbeTapeCm.reader P ok).mean (fun out => indicator (Bad (LateUniformProbeFamily.Good P) out)) ≤ 1/64 := by
  change (RoughProbeFamilyReader.run P NativeLiteralPrimeTest.test ok).mean _ ≤ _
  rw [RoughProbeFamilyReader.run_mean]
  change prob (fun t : LateUniformProbeFamily.Tape P =>
    Bad (LateUniformProbeFamily.Good P) (LateUniformProbeFamily.run P t)) ≤ _
  exact PrivateVirtualUniform.prob_transfer_le
    (LateUniformProbeFamily.finitePrice P cp source large slots degrees coefficients)

theorem eventual {c : ℝ} (cp : 0 < c) (source : PhysicalProbeSourceLaw.Sources c) :
    ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ} {n : FieldSlot k → ℕ}
      (P : (i : FieldSlot k) → Proposal N (n i)) (ok : Correct),
      k ≤ N.size → (∀ i, 2 * (n i + 2) ≤ N.size) → (∀ i, Odd (n i + 2)) →
      (∀ i t, ((P i).form t).natAbs ≤ N) →
        (FreshProbeTapeCm.reader P ok).mean (fun out => indicator (Bad (LateUniformProbeFamily.Good P) out)) ≤ 1/64 := by
  filter_upwards [NativeProbePrintedBudget.eventuallyWide c,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2048] with N wide large
  intro k n P ok slots degrees odd coefficients
  have localSource (i : FieldSlot k) :
      ∃ β, NativeProbeIdealField.Analytic (P i) (LateUniformProbeFamily.width N) c β := by
    have room := wide (P i) (LateUniformProbeFamily.width N)
    obtain ⟨β, stark, lo⟩ := source (P i) (LateUniformProbeFamily.width N) (odd i) room
    exact ⟨β, ⟨odd i, room, stark, lo⟩⟩
  choose β bound using localSource
  exact mean P ok cp bound large slots degrees coefficients

private theorem dependent_stage {A : Type*} {B : A → Type*} (before : Reader A)
    (next : ∀ a, Reader (B a)) (admit : A → Prop) (miss : ∀ a, B a → Prop) (price : ℝ)
    (paid : ∀ a, admit a → (next a).mean (fun b => indicator (miss a b)) ≤ price) :
    (before.bind (fun a => (next a).bind (fun b => .done (admit a ∧ miss a b)))).mean indicator ≤
      price * before.mean (fun a => indicator (admit a)) := by
  rw [Reader.mean_bind, mul_comm price, ← Reader.mean_mul]
  apply PrintedDovetailRound.mean_mono
  intro a
  rw [Reader.mean_bind]
  by_cases ha : admit a
  · simpa [ha, Reader.mean, indicator] using paid a ha
  · simp [ha, Reader.mean, indicator, Reader.mean_const]

/-- The public prefix may choose a different reached proposal family.
The remaining fair word still charges 1/64 of admitted mass. -/
theorem after_prefix {A : Type*} {N k : ℕ} {n : FieldSlot k → ℕ}
    (before : Reader A) (P : A → (i : FieldSlot k) → Proposal N (n i))
    (ok : Correct) (admit : A → Prop)
    (paid : ∀ a, admit a →
      (FreshProbeTapeCm.reader (P a) ok).mean
        (fun out => indicator (Bad (LateUniformProbeFamily.Good (P a)) out)) ≤ 1/64) :
    (before.bind (fun a => (FreshProbeTapeCm.reader (P a) ok).bind
      (fun out => .done (admit a ∧ Bad (LateUniformProbeFamily.Good (P a)) out)))).mean
      indicator ≤ (1/64 : ℝ) * before.mean (fun a => indicator (admit a)) :=
  dependent_stage (B := fun a => Option (LateUniformProbeFamily.Tuple (P a)))
    before (fun a => FreshProbeTapeCm.reader (P a) ok)
    admit (fun a => Bad (LateUniformProbeFamily.Good (P a))) (1/64) paid

end CofinalIdealProbeLossCm

#print axioms CofinalIdealProbeLossCm.eventual
#print axioms CofinalIdealProbeLossCm.after_prefix
