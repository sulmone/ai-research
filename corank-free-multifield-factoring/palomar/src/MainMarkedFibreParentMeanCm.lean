/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOrdinaryCenterFieldCm
public import MainMarkedAddressBudgetCm
public import MainMarkedOrdinaryAnchorCm
public import MainMarkedOctaveLevelCm
public import MainMarkedOctaveShapeCm
public import MainMarkedReferenceGrowthCm

@[expose] public section

/-! The reached late ordinary Main mean pays the reciprocal weight
used in the child-load theorem and the physical parent debit. -/
noncomputable section
namespace MainMarkedFibreParentMeanCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (rationalCutoff mesh)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma)
open MainRetimedMarkedReserveCm (level step)
open MainRetimedCutRecurrenceCm (base)
open MainMarkedOctaveNormalizationCm (anchor ordinary population)
open Wave3GMainRetimedSite (siteOf radius)
open Wave3GMainRetimedIdealPair (AxisBounds)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open OriginalSignedRootTape (finiteMean)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 8100000

def constant : ℝ := 1/(4*AuxiliaryOuterBand.factor 1)

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ)  ≤  B) (bhi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q Q r : ℕ} [Fact q.Prime] (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → 6 ≤ j → 2 < q → q ≤ 2^e → LatePrivateCutoffs.units B N < q → 2^e' < q → e'≠base N B →
      (∀ p : ℕ,p.Prime → p ≤ y → ¬p∣N) →
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (_big : 64 ≤ N.size),
      let f := family.form Q r
      let T := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let μ := finiteMean N.size (sigma N B) T (MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) f s)
      ¬MainMarkedAddressBudgetCm.bad q y M V (mesh N) Q r s →
      constant*(population N e B q*ordinary N e e' B q) ≤ μ := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le blo
  have lb : (9508/10000:ℚ) ≤ B :=
    (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using blo)
  filter_upwards [MainMarkedOctaveLevelCm.geometry lb bhi,MainMarkedOrdinaryCenterFieldCm.center rh grh bp
      (AuxiliaryOuterBand.factor 1),MainMarkedDensityEnvelopeCm.envelope rh grh,MainMarkedReferenceGrowthCm.rational rh blo,
    MainMarkedReferenceGrowthCm.products rh blo bhi,MainMarkedOctaveShapeCm.reached rh bp,
    MainMarkedOrdinaryAnchorCm.compare rh grh,MainMarkedRationalGeometryCm.reached rh blo,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1000]
    with N schedule center envelope growth densityLower shape comparison rationals time
  intro n q Q r prime j e e' M V y deg j6 q2 qcap above entered regular rough hQ hr s adm b irr mon bd family big f T μ good
  let fast := BitPrivateNumberSchedule.high N e
  have geom := schedule j j6 regular
  obtain ⟨next,elo,later,top,first,drop,yl,yh,yv,eh⟩ := geom
  change e'=step N B e fast at next
  let Y := FifthHighBoxes.E e'
  let S := childBox q y M V Q r s
  let m := population N e B q
  let K := AuxiliaryOuterBand.factor 1
  let o : Mode e e' 1 zero_lt_one := .ordinary
  let h := fun v=> (FifthSourceUnit.step Q r v).natAbs
  let X := fun v=>radius B N n q (h v) v
  let a := ordinary N e e' B q
  let d := fun v=>ref o.ask ⌊X v⌋₊ (h v)
  have q0 := prime.out.pos
  have mL : exp ((96/100:ℝ)*H N) ≤ m := growth e q elo top prime.out above qcap
  have m0 : 0 < m := (exp_pos _).trans_le mL
  have H0 : 0  ≤  H N := by linarith only [time]
  have pop : m/2 ≤ (S.card:ℝ) := le_of_not_gt (fun low=>good (Or.inl low))
  have close : ((FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S).card:ℝ) ≤ 
      m^2/sqrt (ShortDescent.angleBins N:ℝ) := by
    rw [←FifthChildRationalGrid.meshEq N]
    exact le_of_not_gt (fun many=>good (Or.inr many))
  have many : 1 < S.card := by
    by_contra! small
    have small' : (S.card:ℝ) ≤ 1 := by exact_mod_cast small
    have cap : m ≤ 2 := by linarith only [pop,small']
    have too := (le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mpr (mL.trans cap)
    linarith only [too,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have nonempty := card_pos.mp (zero_lt_one.trans many)
  obtain ⟨v₀,hv₀⟩ := show S.Nonempty from nonempty
  have gp := rationals e q elo top prime.out above
    (qcap.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) first))
  have V0 : 0 < V := Nat.pow_pos (by decide)
  have M0 : 0 < M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have h0 : 0 < M*V := Nat.mul_pos M0 V0
  have hlo : (M:ℝ)*V/8 ≤ ((M*V:ℕ):ℝ) := by rw [Nat.cast_mul]; exact div_le_self (by positivity) (by norm_num)
  have Ylo : (24/25:ℝ)*H N ≤ levelY e' := by
    rw [show levelY e'=Y by simp [levelY,Y,FifthHighBoxes.E,log_pow]]
    exact (mul_le_mul_of_nonneg_right (by norm_num) H0).trans yl
  have Yhi : levelY e' ≤ FifthOwnRationalPopulation.workScale N := by
    simpa only [levelY,Y,FifthHighBoxes.E,Nat.cast_pow,Nat.cast_ofNat,log_pow] using yh
  have anchorShape := shape e q (M*V) fast (0,V) later top (next ▸ yl) (next ▸ yh) (next ▸ yv)
    q0 qcap h0 hlo le_rfl V0 (Nat.zero_le _) (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl
  have localShape (v : ℕ×ℕ) (hv : v∈S) : h v ≤ N ∧ 2 ≤ X v ∧ AxisBounds N e e' (X v) := by
    let pt := pointData s hQ hr hv
    let loc := siteOf pt
    have den := (Nat.zero_le _).trans_lt pt.below
    have hx := shape e q loc.h fast v later top (next ▸ yl) (next ▸ yh) (next ▸ yv)
      q0 qcap loc.pos loc.low loc.high den pt.below.le loc.left loc.right
    have Xeq : X v=MainRetimedMarkedAxisCm.axis N B (degree N) q loc.h v := by
      unfold X radius MainRetimedMarkedAxisCm.axis
      rw [deg]
      rfl
    exact ⟨hx.1,by rw [Xeq]; exact hx.2.1,by rw [Xeq,next]; exact hx.2.2.2.2⟩
  obtain ⟨b₀,b0,refCap,refSum⟩ := envelope B e e' deg q0 hQ hr s big Ylo Yhi nonempty localShape
  have growthProduct : exp ((2/1000:ℝ)*H N) ≤ m*b₀ := by
    let pt := pointData s hQ hr hv₀
    let loc := siteOf pt
    have den := (Nat.zero_le _).trans_lt pt.below
    have hw : (loc.h:ℝ) ≤ (M:ℝ)*V := by exact_mod_cast loc.high
    have hl := log_le_log (Nat.cast_pos.mpr loc.pos) hw
    rw [log_mul (Nat.cast_pos.mpr M0).ne' (Nat.cast_pos.mpr V0).ne'] at hl
    have logH : log (loc.h:ℝ) ≤ 2*FifthOwnRationalPopulation.workScale N := by
      have W0 : 0 ≤ FifthOwnRationalPopulation.workScale N := ((by positivity : (0:ℝ) ≤ (968/1000:ℝ)*H N)).trans (yl.trans yh)
      linarith only [hl,gp.profile.logMMax,gp.profile.logVMax,W0]
    have w := densityLower n j q loc.h deg j6 prime.out above (next ▸ entered) qcap (next ▸ regular) elo top loc.pos loc.high logH v₀ den pt.below.le loc.left loc.right
    have ws : exp ((2/1000:ℝ)*H N) ≤ m*d v₀ := by
      change exp ((2/1000:ℝ)*H N) ≤ m*FixedContentBand.dens e' ⌊MainRetimedMarkedAxisCm.axis N B (n+2) q loc.h v₀⌋₊ 1
      rw [next]
      exact w
    exact ws.trans (mul_le_mul_of_nonneg_left (refCap v₀ hv₀) m0.le)
  have center' := center e fast deg q2 qcap later top (next ▸ yl) (next ▸ yh) (next ▸ yv) gp.vFits rough hQ hr s adm
    irr mon bd family big b₀ b0 many m0 pop growthProduct close (next ▸ refSum) (next ▸ refCap)
  have each (v : ℕ×ℕ) (hv : v∈S) : a ≤ K*d v := by
    have w := comparison B e e' deg q0 big anchorShape.1 (pointData s hQ hr hv) Ylo Yhi (localShape v hv).2.1
      anchorShape.2.1 (localShape v hv).2.2 (next.symm ▸ anchorShape.2.2.2.2)
    exact w
  have sum := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,←mul_sum] at sum
  have a0 : 0 ≤ a := refNonneg o.ask ⌊anchor N e B q⌋₊ (M*V)
  have Kp : 0 < K := (exp_pos _).trans_le (le_max_left _ _)
  have μLo : (15/16:ℝ)*(∑v∈S,d v) ≤ μ := by
    change (15/16:ℝ)*(∑v∈S,d v) ≤ finiteMean N.size (sigma N B) T
      (MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) f s)
    dsimp only [d,o]
    rw [next]
    exact center'.1
  have head := mul_le_mul_of_nonneg_right pop a0
  have p2 : (m*a)/(2*K) ≤ ∑v∈S,d v := (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (by nlinarith only [head,sum])
  have scalar : constant ≤ (15/16:ℝ)/(2*K) := by
    change (1:ℝ)/(4*K) ≤ (15/16:ℝ)/(2*K)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [Kp.le]
  have smaller : constant*(m*a) ≤ (15/16:ℝ)*((m*a)/(2*K)) := by
    exact (mul_le_mul_of_nonneg_right scalar (mul_nonneg m0.le a0)).trans_eq (by ring)
  exact smaller.trans ((mul_le_mul_of_nonneg_left p2 (by norm_num)).trans μLo)

end MainMarkedFibreParentMeanCm

#print axioms MainMarkedFibreParentMeanCm.reached
