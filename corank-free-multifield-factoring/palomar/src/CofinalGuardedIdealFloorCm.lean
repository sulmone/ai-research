/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalBoundedPrivatePlanCm
public import CofinalIdealWinningFloorCm

@[expose] public section

/-! The guard preserves the ideal success event on the admitted class
arrays used for the phase debits. -/
noncomputable section
namespace CofinalGuardedIdealFloorCm

open BitTape
open KalaiClassLaw (Reduced)
open KalaiCompositeRow (Classes classEquiv)
open FairStoppedSuffix (Reader)
open AdaptiveClassDraw (ideal)
open ReachedPrivatePlanAgreement (fixed)
open PrivateVirtualUniform (prob)
open CofinalPrivateHistoryPlanCm (History body empty)
open CofinalIdealWinningFloorCm (Seeded seedWins readEvent)
open Wave3GPrivateTenCenteredVisit (raw capVisits)
open Wave3GPrivateTenArray64 (visitRoom)
open CofinalBoundedPrivatePlanCm (mark)
open CofinalQuotaGuardPlanCm (guarded)
open BatchStageTraceCm (Phase)
open scoped Classical

set_option maxRecDepth 35500
set_option maxHeartbeats 6300000

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def original (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (finish : Reduced (u*v)→History→Reader Bool) (seed : Reduced (u*v)) :=
  body rh grh seed (finish seed) (raw (u*v) B ζ) empty

def priced (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (finish : Reduced (u*v)→History→Reader Bool) (seed : Reduced (u*v)) :=
  guarded (mark (u:=u) (v:=v) seed) (capVisits (u*v) B ζ)
    (original (u:=u) (v:=v) B ζ rh grh finish seed) (fun _=>0)

theorem same_win {fuel : ℕ} (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (finish : Reduced (u*v)→History→Reader Bool) (x : Seeded (Classes u v) (raw (u*v) B ζ) fuel)
    (fits : visitRoom B ζ x.1 x.2.1) :
    seedWins (classEquiv (u:=u) (v:=v)).symm (priced (u:=u) (v:=v) B ζ rh grh finish) x ↔
      seedWins (classEquiv (u:=u) (v:=v)).symm (original (u:=u) (v:=v) B ζ rh grh finish) x := by
  let coordinate := (classEquiv (u:=u) (v:=v)).symm
  let data : Fin (raw (u*v) B ζ+1)→Reduced (u*v) := Fin.cons (coordinate x.1) (fun i=>coordinate (x.2.1 i))
  have whole : visitRoom B ζ (classEquiv (data 0)) (fun i=>classEquiv (data i.succ)) := by
    simpa only [data,coordinate,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,
      Equiv.apply_symm_apply] using fits
  have fixedEq := CofinalBoundedPrivatePlanCm.same_on_admitted (u:=u) (v:=v) B ζ rh grh finish data whole
  change readEvent (fixed (CofinalBoundedPrivatePlanCm.plan (u:=u) (v:=v) B ζ rh grh finish) data)
      (fun b=>b=true) (List.ofFn x.2.2) ↔
    readEvent (fixed (CofinalPrivateHistoryPlanCm.plan rh grh (u*v) (raw (u*v) B ζ) finish) data)
      (fun b=>b=true) (List.ofFn x.2.2)
  rw [fixedEq]

theorem floor {fuel : ℕ} [Nonempty (Reduced (u*v))]
    (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (finish : Reduced (u*v)→History→Reader Bool)
    (fits : ∀ seed (t : Fin (raw (u*v) B ζ)→Reduced (u*v)),
      (fixed (priced (u:=u) (v:=v) B ζ rh grh finish seed) t).depth≤fuel)
    (admit : Seeded (Classes u v) (raw (u*v) B ζ) fuel→Prop)
    (visitsFit : ∀ x,admit x → visitRoom B ζ x.1 x.2.1)
    (failed : Phase→Seeded (Classes u v) (raw (u*v) B ζ) fuel→Prop)
    (lower : ℝ) (admission : lower ≤ prob admit)
    (covers : ∀ x,admit x →
      ¬seedWins (classEquiv (u:=u) (v:=v)).symm (original (u:=u) (v:=v) B ζ rh grh finish) x →
        ∃ p,failed p x)
    (prices : ∀ p,prob (fun x=>admit x ∧ failed p x)≤Wave3GConstantBatch.phasePrice p*prob admit) :
    (1/25:ℝ)*lower ≤ ideal (CofinalBoundedPrivatePlanCm.plan (u:=u) (v:=v) B ζ rh grh finish) := by
  change (1/25:ℝ)*lower ≤ ideal (.ask (priced (u:=u) (v:=v) B ζ rh grh finish))
  apply CofinalIdealWinningFloorCm.winning_floor (classEquiv (u:=u) (v:=v)).symm
    (priced (u:=u) (v:=v) B ζ rh grh finish) fits admit failed lower admission _ prices
  intro x valid rejected
  apply covers x valid
  intro won
  exact rejected ((same_win (u:=u) (v:=v) B ζ rh grh finish x (visitsFit x valid)).2 won)

end CofinalGuardedIdealFloorCm

#print axioms CofinalGuardedIdealFloorCm.same_win
#print axioms CofinalGuardedIdealFloorCm.floor
