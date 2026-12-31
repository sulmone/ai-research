/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalClockedTransportCm
public import CofinalClockedPanelCm
public import ScheduledCompositeBatchCm
public import Link1AcceptedClosure

@[expose] public section

/-! The core's admitted winning traces and the preliminary controller
share the exact schedule-dependent clock. -/
noncomputable section
namespace CofinalScheduledWinsCm

open BitTape Filter Real IntegerInputScales Coppersmith
open AdaptiveClassDraw (Plan ideal)
open KalaiClassLaw (Reduced)
open ScheduledNativeClockCm (generator cutoff gen)
open CofinalClockedBoundedCm (Checked)
open CofinalClockedTransportCm (Replay)

set_option maxRecDepth 34000
set_option maxHeartbeats 5800000

def coefficient (k : ℕ) : ℝ := BitYCutoffCm.coefficient (gen k)

def AdmittedWins (C : Checked) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (slack : ℝ) (N k : ℕ) : Prop :=
  3≤KalaiOuterAcceptance.scale N ∧
    ∃ (raw fuel : ℕ) (tree : Plan (Reduced N) (raw+1)),
      (1/100:ℝ)*exp (-(slack/2)*H N) ≤ ideal tree ∧
      ∀ m, fuel ≤ m → ∀ x : Fin m→Bool,
        (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N) tree (List.ofFn x)).1=true →
          Replay generator C N k (List.ofFn x)

theorem chance (C : Checked) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (slack : ℝ) (positive : 0<slack) (k : ℕ)
    (winning : ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
      AdmittedWins C rh grh slack N k) :
    CofinalClockedPanelCm.Wins (ScheduledCompositeBatchCm.batch (C.batch generator)) slack k := by
  let target := fun N => (3/400:ℝ)*exp (-(slack/2)*H N)
  have bounded : ∀ᶠ N : ℕ in atTop,target N≤3/4 := by
    filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N large
    have exponential : exp (-(slack/2)*H N)≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) large)
    have scaled := mul_le_mul_of_nonneg_left exponential (by norm_num : (0:ℝ)≤3/400)
    exact scaled.trans (by norm_num)
  have core : ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
      target N≤(C.batch generator).engine.chance N k := by
    filter_upwards [winning,CofinalClockedTransportCm.physical (f:=cutoff) rh grh] with N has retain
    intro composite admitted
    obtain ⟨large,raw,fuel,tree,floor,replay⟩ := has composite admitted
    have scaled := mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ)≤3/4)
    rw [←mul_assoc,show (3/4:ℝ)*(1/100)=3/400 by norm_num] at scaled
    exact scaled.trans (retain admitted.2.1 large generator C k raw fuel tree replay)
  have combined := ScheduledCompositeBatchCm.composite_floor rh grh (C.batch generator) k target bounded core
  refine ⟨3/800,by norm_num,?_⟩
  filter_upwards [combined] with N has composite
  have mass : (3/800:ℝ)*exp (-(slack/2)*H N)=target N/2 := by unfold target;ring
  rw [mass]
  exact has composite

theorem challenge (C : Checked) (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (scheduled : ∀ slack : ℝ,0<slack → ∃ k : ℕ,0<k ∧ coefficient k<C_m+slack/4 ∧
      ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
        AdmittedWins C rh (Link1AcceptedClosure.production_character_grh grh) slack N k) :
    ChallengeShapeAudit.CoppersmithGoal := by
  apply CofinalClockedPanelCm.challenge (ScheduledCompositeBatchCm.batch (C.batch generator)) rh grh coefficient
    (fun k=>BitYCutoffCm.f_limit (gen k))
  intro slack positive
  obtain ⟨k,kpos,outer,won⟩ := scheduled slack positive
  exact ⟨k,kpos,outer,chance C rh (Link1AcceptedClosure.production_character_grh grh) slack positive k won⟩

end CofinalScheduledWinsCm

#print axioms CofinalScheduledWinsCm.chance
#print axioms CofinalScheduledWinsCm.challenge
