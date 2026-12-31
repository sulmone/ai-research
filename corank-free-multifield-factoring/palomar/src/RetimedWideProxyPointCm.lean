/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorProxy
public import Wave3GMainFloorTypical
public import RetimedWideOrdinarySiteCm
public import RetimedWideSeparatedResidualCm

@[expose] public section

/-! Pointwise positive proxy and typical value on the actual
retimed ordinary radial grid. -/
noncomputable section
namespace RetimedWideProxyPointCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales OriginalUniformSignedScales ActualFieldDegree
open FifthOwnRationalPopulation (rootScale workScale)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open scoped Classical Topology

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def proxy (δ : ℝ) (N e h : ℕ) (X : ℝ) (m : ℕ) : ℝ :=
  (test (.ordinary (e:=e))).read m-RetimedWideSeparatedResidualCm.residual δ N e h X m

theorem point (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B W Yc dc K : ℝ} (lo : 95/100≤B) (hi : B≤24/25) (geom : Window B W Yc)
    (cutDegree : 0<dc) (cap : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y Q r : ℕ,
      let δ := degreeRate B
      let M := height δ N
      let V := alphabet δ W N
      let e := bits dc Yc N
      n+2=degree δ N → 0<q → 0<p → log (q:ℝ)≤K*H N → Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q, ∀ v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
      let X := AuxiliaryPointDensity.radius δ N q Q r v
      let h := (FifthSourceUnit.step Q r v).natAbs
      let a := ref (.ordinary (e:=e)) ⌊X⌋₊ h
      0<a ∧ workScale N/150≤log X-log (h:ℝ) ∧
      ∀ m : ℕ, |RetimedWideSeparatedResidualCm.residual δ N e h X m|≤1 ∧
        0≤proxy δ N e h X m ∧ proxy δ N e h X m≤exp (9000*L N)*a ∧
        (¬OriginalMainScalarTypical.bad N h X m →
          |proxy δ N e h X m-a|≤(D N)^(-(1/4:ℝ))*a) := by
  let δ := degreeRate B
  have dp : 0<δ := by unfold δ degreeRate; positivity
  have du : δ<2 := by unfold δ degreeRate; linarith only [hi]
  filter_upwards [RetimedWideOrdinarySiteCm.point rh lo hi geom cutDegree cap,
    Wave3GMainFloorProxy.cap rh 1 (by norm_num),Wave3GMainFloorTypical.typical rh grh 1 (by norm_num),
    (ActualFieldDegree.scale dp).1.eventually (gt_mem_nhds du),
    FifthOwnRationalPopulation.scaleTop.eventually_gt_atTop 0,
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    OriginalMainProxyRadial.sizePrice,Ltop.eventually_ge_atTop 16] with
    N site clamp typical degreeLimit rootPos Hpos size L16
  intro n q p y Q r d M V e deg qp pp qcap hQ hr s v hv X h a
  obtain ⟨hp,hN,Xp,YL,YU,crop,length,reference,spectral,spread,bounds⟩ :=
    site q p y Q r qp pp qcap hQ hr s v hv
  let mode : Mode 0 e 1 (by norm_num) := .ordinary
  let Y := levelY e
  have Ypos : 0<Y := (mul_pos (by norm_num : (0:ℝ)<47/50) Hpos).trans_le YL
  have degreeR : (n:ℝ)+2=(degree δ N:ℝ) := by exact_mod_cast deg
  have degreeBound : (n:ℝ)+2≤2048*rootScale N := by
    rw [degreeR]
    exact (((div_lt_iff₀ rootPos).mp degreeLimit).le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) rootPos.le))
  have pLog (p : ℕ) (pos : 0<p) (hi : p≤2^0) : log (p:ℝ)≤7*Y := by
    have upper : p≤1 := by simpa only [pow_zero] using hi
    have one : p=1 := by omega
    rw [one,Nat.cast_one,log_one]
    exact mul_nonneg (by norm_num) Ypos.le
  have strict : (workScale N+rootScale N*Y)/10≤15*log X-33*log (h:ℝ)-
      15*log (PhysicalProgressionMargin.parent (test mode.ask):ℝ) := by
    change _≤15*log X-33*log (h:ℝ)-15*log ((1:ℕ):ℝ)
    simpa only [Nat.cast_one,log_one,mul_zero,sub_zero] using spectral
  have ap := (exp_pos _).trans_le reference
  refine ⟨ap,spread,fun m => ?_⟩
  have total := clamp n 0 e h X mode hp Xp YL YU crop bounds m
  have views := typical n 0 e h X mode hp hN Xp degreeBound YL YU length pLog strict bounds m
  have close : Wave3GMainRetimedFarPair.score N n e h X mode.ask =
      RetimedWideSeparatedResidualCm.residual δ N e h X := by
    simp only [Wave3GMainRetimedFarPair.score,RetimedWideSeparatedResidualCm.residual,degreeR]
    rfl
  have massCap : 2*(h.size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
    have hs : (h.size:ℝ)≤exp (3*L N) := (Nat.cast_le.mpr (Nat.size_le_size hN)).trans size
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (exp_pos _).le).trans
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_add,exp_le_exp]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),L16]
  simp only [close] at total views
  have u : |RetimedWideSeparatedResidualCm.residual δ N e h X m|≤1 := total.1
  have body : 0≤proxy δ N e h X m := total.2.1
  have bound : proxy δ N e h X m≤exp (9000*L N)*a :=
    total.2.2.trans (mul_le_mul_of_nonneg_right massCap ap.le)
  exact ⟨u,body,bound,views⟩

end RetimedWideProxyPointCm

#print axioms RetimedWideProxyPointCm.point
