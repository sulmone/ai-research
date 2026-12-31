/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRegularNumeralsCm
public import MainMarkedUniformRegularClassificationCm
public import MainMarkedRegularMaskMountCm
public import MainMarkedLateFibreQuotaCm
public import MainMarkedEarlyFibreQuotaCm
public import MainMarkedRegularArgumentsCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm

@[expose] public section

/-! The actual supported regular Main reader's failure has the
measured own-statistic or charged child-erasure cause. -/
noncomputable section
namespace MainMarkedExactRegularCm

open Filter Finset Real IntegerInputScales
open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open FifthWindowCase (topBits)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma sigma_pos)
open OriginalFiniteCoefficientLaw (vectors)
open MainRetimedMarkedReserveCm (plan level)
open MainRetimedCutRecurrenceCm (base floor_eq)
open MainRoutedSchedule (levelBits)
open MainMarkedSafeReaderStepCm (safeReaderBad)
open MainMarkedLateTotalErasureCm (Key)
open MainMarkedErasureExchangeCm (badNat)
open MainMarkedLateStepCm (own center)
open MainMarkedLateParentPaymentCm (loss)
open MainInternalDepthFirst (budgetScale)
open MainHybridFrameDebitCm (failed)
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open private stock_geometry from MainRetimedPlanRateCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 10200000

theorem implies (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (lpp : LPPPointCountFibres) {ε : ℝ} (ep : 0 < ε) (models : TargetTriples ε)
    {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {k p : ℕ} [Fact p.Prime] (a : PhysicalRootedLaw.Tape→Setting k N) (z : PhysicalRootedLaw.Tape)
      (h j : ℕ) (s : ZMod p),
      let c := plan N B
      let b₀ := a z
      let e := level N B (j+1)
      let e' := level N B (j+2)
      let kids := fun (q : Key B N e')=>safeReaderBad B a h (j+1) q.val
      let M := fieldHeight N
      b₀.s.n+2=degree N → 2 < p → p ≤ 2^e → 2^e' < p → LatePrivateCutoffs.units B N < p → e'≠base N B →
      (∀ q : ℕ,q.Prime → q ≤ rationalCutoff N → ¬q∣N) →
      (_geometry : MainHybridParityCm.Geometry b₀) →
      b₀.s.Q=z.1.1 → b₀.s.r=z.1.2 → b₀.s.xs=z.2 →
      ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=b₀.s.n+2 →
      ∀ (family : BaseFamily N b₀.s.n M b),b₀.s.f=family.form b₀.s.Q b₀.s.r →
      ∀ big : 64 ≤ N.size,
      b₀.s.xs∈(vectors (sigma N B) N.size (sigma_pos B big) ((by decide : 0 < 64).trans_le big) (b₀.s.n+2)).support →
      marked b₀.s.Q b₀.s.r b₀.s.f s b₀.s.xs →
      1/(budgetScale N:ℝ) < (MainHybridFairReaderCm.inner c b₀ (h+1) j p s).mean failed →
      own (N:=N) B e e' b₀.s.Q b₀.s.r b₀.s.f s b₀.s.xs ∨
        center (N:=N) B e e' b₀.s.Q b₀.s.r b₀.s.f s/4 <
          loss B N e e' b₀.s.Q b₀.s.r b₀.s.f s b₀.s.xs (badNat kids z.1.1 z.1.2 z.2) := by
  have loQ : (9508/10000:ℚ) ≤ B :=
    (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo)
  obtain ⟨C,gate⟩ := MainMarkedUniformRegularClassificationCm.implies rh
    (Link1AcceptedClosure.production_character_grh grh) lpp ep models
  filter_upwards [MainMarkedRegularNumeralsCm.reached lo hi C,MainMarkedRegularArgumentsCm.reached rh lo,
    MainMarkedEarlyFibreQuotaCm.reached rh grh lo hi,MainMarkedLateFibreQuotaCm.reached rh grh lo hi,
    MainMarkedOctaveLevelCm.geometry loQ hi,MainMarkedEarlyLevelCm.geometry hi,stock_geometry,eventually_gt_atTop 0]
    with N numerals arguments early late later levels stock positive
  intro k p prime a z h j s c b₀ e e' kids M deg p2 range entered above regular rough geometry Qeq req xeq
    b irr mon bd family form big supported mark failure
  let r := c.later b₀ p s h (j+1)
  let mask := MainMarkedRegularMaskMountCm.mask B e' a h (j+1) z
  let K := MainHybridMarkedCleanCm.clean r s mask
  let μ := center (N:=N) B e e' b₀.s.Q b₀.s.r b₀.s.f s
  let fast := BitPrivateNumberSchedule.high N e
  let rd := (1/4096:ℝ)*exp (-((6/10000:ℝ)*H N))
  let ad := (15/16:ℝ)*exp (-(MainMarkedSmoothPriceCm.loss fast*H N))
  let m := own (N:=N) B e e' b₀.s.Q b₀.s.r b₀.s.f s b₀.s.xs
  by_cases ownBad : m
  · exact Or.inl ownBad
  have noAddress : ¬MainMarkedAddressBudgetCm.bad p (rationalCutoff N) M (width N B e)
      (FifthOwnRationalPopulation.mesh N) b₀.s.Q b₀.s.r s := fun bad=>ownBad (Or.inl bad)
  have elo : base N B ≤ e := by
    have pp : (2^base N B:ℕ)<p := by rwa [floor_eq,Wave3GMainRetimedStop.cutoff]
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (pp.trans_le range)).le
  have ⟨etop,ep⟩ : e ≤ topBits N ∧ e ≤ levelBits N 1 := by
    by_cases j6 : 6 ≤ j+1
    · have r := later (j+1) j6 regular
      exact ⟨r.2.2.2.1,r.2.2.2.2.1⟩
    · have r := levels (j+1) (lt_of_not_ge j6)
      have eq : e=levelBits N (j+1) := r.1
      exact ⟨r.2.2.2.1,eq.symm ▸ (stock.2.2 (j+1) (by omega)).2 (by omega)⟩
  obtain ⟨base,baseMin,sub,rationalMin,live,gap⟩ := numerals b₀ h (j+1) p s
  have cap : e' ≤ levelBits N 1 := of_decide_eq_true live
  have mounted := MainMarkedRegularMaskMountCm.same_loss B e e' a h (j+1) z b₀.s.f s
  let X := PhysicalFiniteSampler.decode (b₀.s.n+2) b₀.s.xs
  have wordLen := (LateMainSourceWordSupport.word (sigma_pos B big) ((by decide : 0<64).trans_le big) (b₀.s.n+2) supported).1
  have obs := MainMarkedRegularObservationsCm.reached B b₀ h (j+1) s geometry wordLen mark mask
  have frameRoot := obs.2.2
  have pointBounds (v : FieldIncidences.Point) (hv : v∈K) :
      (r.task true v).a ≤ N^3 ∧ (r.task true v).b ≤ N^3 := by
    have rv := MainHybridMarkedGateCm.ordinary_subset r s prime.out geometry.Q geometry.r frameRoot
      (MainHybridMarkedCleanCm.subset r s mask hv)
    have point := MainInternalSearchRanks.subset prime.out s rv
    have actual := arguments e deg elo etop above (range.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ep))
      family b₀.s.Q geometry.Q b₀.s.r geometry.r s big b₀.s.xs supported (form ▸ mark) v point
    constructor
    · change b₀.s.r*v.2-b₀.s.Q*v.1≤N^3
      simpa only [AuxiliaryExecutedArguments.rational,AuxiliaryExecutedArguments.height,one_dvd,ite_true,Nat.div_one] using actual.1
    · simp only [Request.task,ite_true,BitPrivateInternalInput.norm_eq]
      change FieldIncidences.norm (MainParentChildIncidences.tapeForm b₀.s.Q b₀.s.r b₀.s.f b₀.s.xs) v/p≤N^3
      rw [form]
      exact actual.2
  have fit : 0<ad ∧ 0<rd ∧
      1 ≤ (LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.alg B fast) N:ℝ)*ad ∧
      8 ≤ (LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.raw B fast) N:ℝ)*rd*ad ∧
      ((r.s.V:ℝ)^2/r.s.q)*rd/2 ≤ ((MainHybridMarkedGateCm.rationalPoints r s).card:ℝ) ∧
      ((MainHybridMarkedGateCm.rationalPoints r s).card:ℝ)*ad ≤ μ := by
    by_cases lateLevel : 6 ≤ j+1
    · have win := late (j+1) deg lateLevel p2 range above entered regular rough geometry.Q geometry.r s mark.1
        irr mon bd family big noAddress
      rw [←form] at win
      exact win
    · obtain ⟨fastOn,ad0,rd0,aPay,rPay,size,lower⟩ :=
        early (j+1) deg (Nat.succ_pos _) (lt_of_not_ge lateLevel) p2 range above entered rough geometry.Q geometry.r s mark.1
          irr mon bd family big noAddress
      rw [←form] at lower
      have exactAd : ad=(15/16:ℝ)*exp (-((333/1000:ℝ)*H N)) := by
        unfold ad MainMarkedSmoothPriceCm.loss
        rw [ite_eq_left fastOn]
      rw [exactAd]
      exact ⟨ad0,rd0,aPay,rPay,size,lower⟩
  obtain ⟨ad0,rd0,aPay,rPay,size,lower⟩ := fit
  have runtime := MainMarkedRegularMaskMountCm.runtime (B:=B) (e':=e') a h (j+1) z cap
  have intrinsic := MainMarkedRegularMaskMountCm.intrinsic (B:=B) (e':=e') a h (j+1) z
  have regularCut : (c.cut (j+1)).next≠c.schedule.terminal := by
    change e'≠Wave3GPrivateTenMainInputs.base N B
    rw [←floor_eq]
    exact regular
  have conclusion := gate B b₀ h j s geometry positive wordLen mark mask range entered regularCut
    base gap baseMin sub rationalMin live runtime intrinsic pointBounds rd ad ad0 rd0 aPay rPay size lower failure
  right
  have eq : loss B N e e' b₀.s.Q b₀.s.r b₀.s.f s b₀.s.xs mask =
      loss B N e e' b₀.s.Q b₀.s.r b₀.s.f s b₀.s.xs (badNat kids z.1.1 z.1.2 z.2) := by
    rw [Qeq,req,xeq]
    exact mounted
  rw [←eq]
  exact conclusion.resolve_left ownBad

end MainMarkedExactRegularCm

#print axioms MainMarkedExactRegularCm.implies
