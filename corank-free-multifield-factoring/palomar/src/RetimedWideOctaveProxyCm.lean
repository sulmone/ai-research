/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOctaveAxisCm
public import RetimedWideOrdinarySiteCm
public import Wave3GMainFloorProxy
public import Wave3GMainFloorTypical
public import RetimedWidePairAxisCm

@[expose] public section

/-! The incoming band proxy uses the reached radial grid and the
actual parent-octave test on each divided child observation. -/
noncomputable section
namespace RetimedWideOctaveProxyCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open OriginalMainCalibration (Mode)
open PhysicalPointTest
open scoped Classical Topology

set_option maxRecDepth 19000
set_option maxHeartbeats 7700000

def proxy (N n e' h : ℕ) (X : ℝ) (o : Request e') (m : ℕ) : ℝ :=
  (test o).read m-Wave3GMainRetimedFarPair.score N n e' h X o m

theorem point (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (geom : Window β W Yc)
    (cutDegree : 0<dc) (cap : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y Q r e : ℕ,
      let δ := degreeRate β
      let M := height δ N
      let V := alphabet δ W N
      let e' := bits dc Yc N
      n+2=degree δ N → 0<q → 0<p → log (q:ℝ)≤K*H N → Q∈fieldPrimes M → r∈offsets M →
      (∀ P : ℕ,0<P → P≤2^e → log (P:ℝ)≤K*H N ∧ log (P:ℝ)≤7*levelY e') →
      ∀ s : ZMod q, ∀ v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
      ∀ o : Mode e e' 1 (by norm_num),
      let X := AuxiliaryPointDensity.radius δ N q Q r v
      let h := (FifthSourceUnit.step Q r v).natAbs
      let a := ref o.ask ⌊X⌋₊ h
      workScale N/150≤log X-log (h:ℝ) ∧
      ∀ m : ℕ, |Wave3GMainRetimedFarPair.score N n e' h X o.ask m|≤1 ∧
        0≤proxy N n e' h X o.ask m ∧ proxy N n e' h X o.ask m≤exp (9000*L N)*a ∧
        (¬OriginalMainScalarTypical.bad N h X m →
          |proxy N n e' h X o.ask m-a|≤(D N)^(-(1/4:ℝ))*a) := by
  let δ := degreeRate β
  have dp : 0<δ := by unfold δ degreeRate; positivity
  have du : δ<2 := by unfold δ degreeRate; linarith only [hi]
  filter_upwards [RetimedWideOrdinarySiteCm.point rh lo hi geom cutDegree cap,
    RetimedWideOctaveAxisCm.at_site rh lo hi geom cutDegree cap,
    RetimedWidePairAxisCm.axis lo geom cutDegree (K:=K),
    Wave3GMainFloorProxy.cap rh 1 (by norm_num),Wave3GMainFloorTypical.typical rh grh 1 (by norm_num),
    (ActualFieldDegree.scale dp).1.eventually (gt_mem_nhds du),
    FifthOwnRationalPopulation.scaleTop.eventually_gt_atTop 0,
    OriginalMainProxyRadial.sizePrice,Ltop.eventually_ge_atTop 16] with
    N site octave spectral clamp typical degreeLimit rootPos size L16
  intro n q p y Q r e d M V e' deg qp pp qcap hQ hr parents s v hv mode X h a
  obtain ⟨hp,hN,Xp,YL,YU,crop,length,_,_,spread,_⟩ :=
    site q p y Q r qp pp qcap hQ hr s v hv
  have point : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip point
  have hL := AuxiliaryOriginalPair.stepLower point
  have hU : (h:ℝ)≤(M:ℝ)*V := by exact_mod_cast stepBound point
  have bU : v.2≤V := denominatorLe point.denominator
  have tU : (v.1:ℝ)/v.2≤1 := t1.trans (by norm_num)
  have axis := octave q h v.2 ((v.1:ℝ)/v.2) e qp hp hL hU bL bU t0 tU qcap
    (fun P hpP leP => (parents P hpP leP).1)
  let P := PhysicalProgressionMargin.parent (test mode.ask)
  have one : (1:ℝ)≤8*(V:ℝ)^2 := by
    have f := one_le_pow₀ (n:=2) (Nat.one_le_cast.mpr (Nat.pow_pos (by decide)) : (1:ℝ)≤V)
    linarith only [f]
  have direct := spectral q h v.2 P ((v.1:ℝ)/v.2) 1 qp hp mode.spectralParent.1 zero_lt_one
    hL hU bL bU t0 tU qcap (parents P mode.spectralParent.1 mode.spectralParent.2).1 one
  simp only [mul_one] at direct
  have degreeR : (n:ℝ)+2=(degree δ N:ℝ) := by exact_mod_cast deg
  have degreeBound : (n:ℝ)+2≤2048*rootScale N := by
    rw [degreeR]
    exact ((div_lt_iff₀ rootPos).mp degreeLimit).le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) rootPos.le)
  have ap : 0≤a := refNonneg _ _ _
  refine ⟨spread,fun m => ?_⟩
  have total := clamp n e e' h X mode hp Xp YL YU crop axis m
  have views := typical n e e' h X mode hp hN Xp degreeBound YL YU length
    (fun P hpP leP => (parents P hpP leP).2) direct axis m
  have massCap : 2*(h.size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
    have hs : (h.size:ℝ)≤exp (3*L N) := (Nat.cast_le.mpr (Nat.size_le_size hN)).trans size
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (exp_pos _).le).trans
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add,←exp_add,exp_le_exp]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),L16]
  exact ⟨total.1,total.2.1,total.2.2.trans (mul_le_mul_of_nonneg_right massCap ap),views⟩

end RetimedWideOctaveProxyCm

#print axioms RetimedWideOctaveProxyCm.point
