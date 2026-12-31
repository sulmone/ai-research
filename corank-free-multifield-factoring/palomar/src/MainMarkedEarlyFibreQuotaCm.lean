/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyFibreParentMeanCm
public import MainMarkedCounterBudgetCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm

@[expose] public section

/-! The counted rational carrier and its actual early ordinary
mean pay the exact fast report and rank inverses. -/
noncomputable section
namespace MainMarkedEarlyFibreQuotaCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (rationalCutoff mesh)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base stop)
open MainRoutedSchedule (levelBits)
open OriginalSignedRootTape (finiteMean)
open private stock_geometry low_small from MainRetimedPlanRateCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30500
set_option maxHeartbeats 7100000

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ) ≤ B) (bhi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q Q r : ℕ} [Fact q.Prime] (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → 1 ≤ j → j<6 → 2<q → q ≤ 2^e → LatePrivateCutoffs.units B N<q → 2^e' < q →
      (∀ p : ℕ,p.Prime → p ≤ y → ¬p∣N) →
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q,admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (_big : 64 ≤ N.size),
      let f := family.form Q r
      let T := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let μ := finiteMean N.size (sigma N B) T (MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) f s)
      ¬MainMarkedAddressBudgetCm.bad q y M V (mesh N) Q r s →
      let fast := BitPrivateNumberSchedule.high N e
      let rd := (1/4096:ℝ)*exp (-((6/10000:ℝ)*H N))
      let ad := (15/16:ℝ)*exp (-((333/1000:ℝ)*H N))
      let S := childBox q y M V Q r s
      fast=true ∧ 0 < ad ∧ 0 < rd ∧
      1 ≤ (LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.alg B fast) N:ℝ)*ad ∧
      8 ≤ (LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.raw B fast) N:ℝ)*rd*ad ∧
      ((V:ℝ)^2/q)*rd/2 ≤ (S.card:ℝ) ∧ (S.card:ℝ)*ad ≤ μ := by
  filter_upwards [MainMarkedEarlyFibreParentMeanCm.reached rh grh blo bhi,
    MainMarkedRationalScaleCm.relative rh blo,MainMarkedEarlyLevelCm.geometry bhi,stock_geometry,
    MainMarkedCounterBudgetCm.capacities blo (by norm_num : (0:ℝ)<1/4096) (by norm_num : (0:ℝ)<15/16),
    eventually_gt_atTop (0:ℕ)]
    with N mean relative schedule stock quotas N0
  intro n q Q r prime j e e' M V y deg j1 j6 q2 qcap above active rough hQ hr s adm b irr mon bd family big f T μ good fast rd ad S
  obtain ⟨eq,eq',drop,top,room,yLower,yl,yh,eRatio,yV,vY⟩ := schedule j j6
  change e=levelBits N j at eq
  have six : levelBits N 6 ≤ e := eq.symm ▸ (stock.2.2 j (by omega)).1
  have high : fast=true := by
    by_contra no
    exact (not_le_of_gt stock.1) (six.trans (low_small N0 (Bool.eq_false_iff.mpr no)))
  have elo : base N B ≤ e := by
    have baseStop : base N B ≤ stop N := by
      unfold stop base
      apply Nat.ceil_mono
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bhi.trans (by norm_num))
        (Nat.cast_nonneg (α:=ℚ) (FifthWindowCase.timeBits N))) (by norm_num)
    exact baseStop.trans (stock.2.1.trans six)
  have pop : childReference q y M V/2 ≤ (S.card:ℝ) := le_of_not_gt (fun low=>good (Or.inl low))
  have rBound : ((V:ℝ)^2/q)*rd/2 ≤ (S.card:ℝ) :=
    (div_le_div_of_nonneg_right (relative e q elo top prime.out above) (by norm_num)).trans pop
  have aBound : (S.card:ℝ)*ad ≤ μ :=
    (mean (q:=q) (Q:=Q) (r:=r) j deg j1 j6 q2 qcap above active rough hQ hr s adm
      irr mon bd family big good).2.1
  have cap := quotas true
  refine ⟨high,by unfold ad; positivity,by unfold rd; positivity,?_,?_,rBound,aBound⟩
  · rw [high]
    exact cap.1
  · rw [high]
    exact cap.2

end MainMarkedEarlyFibreQuotaCm

#print axioms MainMarkedEarlyFibreQuotaCm.reached
