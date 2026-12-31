/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGuardedIdealFloorCm

@[expose] public section

/-! Charge the actual CRT comparison in the guarded private plan's
finite experiment. The observer at the common public leaf can publish
early factors on individual members of the same endpoint fibre. -/
noncomputable section
namespace CofinalGuardedIdealCRTCm

open BitTape
open KalaiClassLaw (Reduced)
open KalaiCompositeRow (Classes classEquiv)
open KalaiCompositeAmbient (endpointClasses)
open FairStoppedSuffix (Reader)
open AdaptiveClassDraw (ideal)
open ReachedPrivatePlanAgreement (fixed)
open PrivateVirtualUniform (prob)
open CofinalPrivateHistoryPlanCm (History)
open CofinalIdealWinningFloorCm (Seeded leaf seedWins crt_half leaf_and reconstruction_charge)
open CofinalGuardedIdealFloorCm (original priced)
open ReachedCRTAdaptiveReblockCm (Draws)
open ReachedNarrowCRTFibreCm (wins)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenArray64 (visitRoom)
open BatchStageTraceCm (Phase)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 7500000

variable {u v n fuel : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u*v)]

structure View (u v n fuel : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u*v)]
    (budget : ℕ) where
  Public : Type
  visible : Classes u v → Draws u v n → Reader Public
  ready : Classes u v → Draws u v n → Public → Prop
  answer : Classes u v → Draws u v n → Public → Store ReachedBandPrivateDriverCm.Tape Cell
  fits : ∀ start ends, (visible start ends).depth ≤ fuel
  receipt : ∀ start ends, ∀ [Nonempty (Wave3GCRTEndpointCertificate.Fibre start ends)],
    ∀ a, ready start ends a → Nonempty (ReachedNarrowCRTPhysicalCm.Receipt start ends budget
      (fun t => answer start (fun i => (t i).val) a))

abbrev Sample (u v n fuel : ℕ) [Fact (2 < u)] [Fact (2 < v)] :=
  Seeded (Classes u v) n fuel

variable {budget : ℕ}

def View.admitted (r : View u v n fuel budget) : Sample u v n fuel → Prop :=
  leaf r.visible (fun start t => r.ready start (endpointClasses start t))

def View.returned (r : View u v n fuel budget) : Sample u v n fuel → Prop :=
  leaf r.visible (fun start t a => wins (r.answer start t a))

theorem price (r : View u v n fuel budget) (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (admit spill failed : Sample u v n fuel → Prop)
    (inside : ∀ x, r.admitted x → admit x)
    (clock : prob spill ≤ (3/50 : ℝ) * prob admit)
    (covered : ∀ x, admit x ∧ failed x → (r.admitted x ∧ ¬r.returned x) ∨ spill x) :
    prob (fun x => admit x ∧ failed x) ≤ Wave3GConstantBatch.phasePrice .reconstruction * prob admit := by
  apply reconstruction_charge admit r.admitted r.returned spill failed inside _ clock covered
  have half := crt_half fuel budget odd cop r.visible r.ready r.answer r.fits
    (fun start ends _ a ha => r.receipt start ends a ha)
  apply half.trans_eq
  apply congrArg prob
  funext x
  exact propext (leaf_and r.visible (fun start t => r.ready start (endpointClasses start t))
    (fun start t a => wins (r.answer start t a)) x)

theorem floor [Nonempty (Reduced (u*v))]
    (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (finish : Reduced (u*v) → History → Reader Bool)
    (fits : ∀ seed (t : Fin (raw (u*v) B ζ) → Reduced (u*v)),
      (fixed (priced (u := u) (v := v) B ζ rh grh finish seed) t).depth ≤ fuel)
    (r : View u v (raw (u*v) B ζ) fuel budget) (odd : Odd (u*v)) (cop : u.Coprime (3*v))
    (admit spill : Sample u v (raw (u*v) B ζ) fuel → Prop)
    (visits : ∀ x, admit x → visitRoom B ζ x.1 x.2.1)
    (failed : Phase → Sample u v (raw (u*v) B ζ) fuel → Prop)
    (lower : ℝ) (admission : lower ≤ prob admit)
    (covers : ∀ x, admit x →
      ¬seedWins (classEquiv (u := u) (v := v)).symm (original (u := u) (v := v) B ζ rh grh finish) x →
        ∃ p, failed p x)
    (before : ∀ p, p ≠ .reconstruction →
      prob (fun x => admit x ∧ failed p x) ≤ Wave3GConstantBatch.phasePrice p * prob admit)
    (inside : ∀ x, r.admitted x → admit x)
    (clock : prob spill ≤ (3/50 : ℝ) * prob admit)
    (last : ∀ x, admit x ∧ failed .reconstruction x → (r.admitted x ∧ ¬r.returned x) ∨ spill x) :
    (1/25 : ℝ) * lower ≤ ideal (CofinalBoundedPrivatePlanCm.plan (u := u) (v := v) B ζ rh grh finish) := by
  apply CofinalGuardedIdealFloorCm.floor B ζ rh grh finish fits admit visits failed lower admission covers
  intro p
  by_cases eq : p = .reconstruction
  · subst p
    exact price r odd cop admit spill (failed .reconstruction) inside clock last
  · exact before p eq

end CofinalGuardedIdealCRTCm

#print axioms CofinalGuardedIdealCRTCm.price
#print axioms CofinalGuardedIdealCRTCm.floor
