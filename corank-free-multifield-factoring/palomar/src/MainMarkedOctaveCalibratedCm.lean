/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveAnchorCm
public import MainMarkedOctaveShapeCm
public import MainMarkedOctaveDensityCm
public import MainMarkedReferenceGrowthCm
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm

@[expose] public section

/-! Simultaneously bound every physical reference in the marked
complete band and the exact reciprocal weights of its parent labels. -/
noncomputable section
namespace MainMarkedOctaveCalibratedCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop rationalCutoff)
open FifthWindowCase (topBits timeBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (degree fieldHeight width)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedMarkedReserveCm (step)
open MainRetimedMarkedAxisCm (axis)
open MainMarkedOctaveNormalizationCm (anchor population ordinary weight)
open Wave3GMainRetimedSite (radius siteOf)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open private time_large from MainHybridLevelGapCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31500
set_option maxHeartbeats 8500000

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ) ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ {n q Q r : ℕ}, ∀ (e P : ℕ) (fast : Bool),
      let e' := step N B e fast
      let Y := E e'
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → base N B ≤ e → stop N < e → e ≤ topBits N → e ≤ levelBits N 1 →
      4 ≤ q → q.Prime → LatePrivateCutoffs.units B N < q → q ≤ 2^e' → q ≤ 2^e →
      (968/1000:ℝ)*H N ≤ Y → Y ≤ workScale N → Y ≤ log (V:ℝ) → E e ≤ workScale N →
      ∀ (lo : 2^e' ≤ P) (hi : 2*P ≤ 2^e), Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, 64 ≤ N.size →
      let o : Mode e e' 1 zero_lt_one := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      let m := population N e B q
      ∃ b c : ℝ, 0 < b ∧ 0 ≤ c ∧ exp ((2/1000:ℝ)*H N) ≤ m*b ∧
        (∀ v∈childBox q y M V Q r s,
          let h := (FifthSourceUnit.step Q r v).natAbs
          ref o.ask ⌊radius B N n q h v⌋₊ h ≤ b) ∧
        (∀ p∈CompleteBandMoment.band P,weight N e e' B p ≤ c) ∧
        c*(m*b) = (4*AuxiliaryOuterBand.factor 1)*(D N)^(130:ℝ)/q := by
  have bp : (0:ℝ) < B := (by norm_num : (0:ℝ) < 9508/10000).trans_le blo
  let cg := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [MainMarkedOctaveShapeCm.reached rh bp,MainMarkedOctaveAnchorCm.compare rh grh,
    MainMarkedOctaveDensityCm.lower rh cg,MainMarkedOctaveNormalizationCm.normalization rh blo,
    MainMarkedReferenceGrowthCm.rational rh blo,time_large,scaleTop.eventually_ge_atTop 10000,
    timeTop.eventually_ge_atTop 1000,geometry] with N shape compare lower normalization growth large big time geo
  intro n q Q r e P fast e' Y M V y deg elo later etop initial q4 prime above qY qcap Ylo Yhi VY Ehi lo hi hQ hr s size o m
  let H₀ := M*V
  let a := ref o.ask ⌊anchor N e B q⌋₊ H₀
  let R := (D N)^(130:ℝ)
  let K := AuxiliaryOuterBand.factor 1
  let b := K*a
  let c := 4*R/(q*m*a)
  have qp : 0 < q := (by decide : 0 < 4).trans_le q4
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  have Mp : 0 < M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have Vp : 0 < V := Nat.pow_pos (by decide)
  have hP : 0 < H₀ := Nat.mul_pos Mp Vp
  have hLow : (M:ℝ)*V/8 ≤ H₀ := by dsimp only [H₀]; push_cast; exact div_le_self (by positivity) (by norm_num)
  have vb : (V:ℝ)/2 ≤ V := div_le_self (Nat.cast_nonneg _) (by norm_num)
  have Hp : 0 < H N := by linarith only [time]
  have Yp : 0 < Y := by linarith only [Ylo,time]
  have timeMid : 1000 ≤ timeBits N := (by decide : 1000 ≤ 10000).trans large
  have yEq : levelY e'=Y := by simp [levelY,Y,E,log_pow]
  have bits : 64 ≤ e' := by
    have tiny := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have cast : Y ≤ (e':ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [tiny])
    exact_mod_cast (show (64:ℝ) ≤ e' by linarith only [cast,Ylo,time])
  have qShape := shape e q H₀ fast (0,V) later etop Ylo Yhi VY qp qcap hP hLow le_rfl Vp (Nat.zero_le _) vb le_rfl
  have unitShape := shape e 1 H₀ fast (0,V) later etop Ylo Yhi VY (by decide) (Nat.pow_pos (by decide)) hP hLow le_rfl
    Vp (Nat.zero_le _) vb le_rfl
  have aL : exp (-(943/1000:ℝ)*H N) ≤ a := lower e e' P H₀ fast (anchor N e B q)
    (zero_lt_two.trans_le qShape.2.1) hP qShape.1
    ((mul_le_mul_of_nonneg_right (by norm_num : (24/25:ℝ) ≤ 968/1000) Hp.le).trans Ylo) Yhi Ehi
    (MainMarkedPairSpectralCm.parent_ratio B e fast later timeMid) qShape.2.2.1 qShape.2.2.2.1 lo hi
  have a0 : 0 < a := (exp_pos _).trans_le aL
  have mL := growth e q elo etop prime above qcap
  have m0 : 0 < m := (exp_pos _).trans_le mL
  have K0 : 0 < K := (exp_pos _).trans_le (le_max_left _ _)
  have K1 : 1 ≤ K := (one_le_exp (by norm_num : (0:ℝ) ≤ 160*8192+1)).trans (le_max_left _ _)
  have R0 : 0 ≤ R := rpow_nonneg (zero_le_one.trans geo.1) _
  have b0 : 0 < b := mul_pos K0 a0
  have joint : exp ((2/1000:ℝ)*H N) ≤ m*b := by
    have calc0 := mul_le_mul mL aL (exp_pos _).le m0.le
    rw [←exp_add] at calc0
    apply (exp_le_exp.mpr (show (2/1000:ℝ)*H N ≤ (96/100:ℝ)*H N+(-(943/1000:ℝ))*H N by
      linarith only [Hp.le])).trans
    exact calc0.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left a0.le K1) m0.le)
  have sites (v : ℕ×ℕ) (hv : v∈childBox q y M V Q r s) :
      ref o.ask ⌊radius B N n q (siteOf (pointData s hQ hr hv)).h v⌋₊ (siteOf (pointData s hQ hr hv)).h ≤ b := by
    let pt := pointData s hQ hr hv
    let p := siteOf pt
    have den := (Nat.zero_le _).trans_lt pt.below
    have side := shape e q p.h fast v later etop Ylo Yhi VY qp qcap p.pos p.low p.high den pt.below.le p.left p.right
    have x2 : 2 ≤ radius B N n q p.h v := by simpa only [radius,axis,deg] using side.2.1
    have axes : Wave3GMainRetimedIdealPair.AxisBounds N e e' (radius B N n q p.h v) := by
      simpa only [radius,axis,deg] using side.2.2.2.2
    exact compare B e e' P deg qp size qShape.1 lo hi pt (yEq.symm ▸
      (mul_le_mul_of_nonneg_right (by norm_num : (24/25:ℝ) ≤ 968/1000) Hp.le).trans Ylo)
      (yEq.symm ▸ Yhi) x2 qShape.2.1 axes qShape.2.2.2.2
  have caps (p : ℕ) (hp : p∈CompleteBandMoment.band P) : weight N e e' B p ≤ c := by
    obtain ⟨prange,pp⟩ := mem_filter.mp hp
    have pp0 := pp.pos
    have pY := (mem_Ioc.mp prange).2.trans hi
    have πα : LatePrivateCutoffs.units B N < p := above.trans ((qY.trans lo).trans_lt (mem_Ioc.mp prange).1)
    have mp := (exp_pos _).trans_le (growth e p elo etop pp πα pY)
    have pShape := shape e p H₀ fast (0,V) later etop Ylo Yhi VY pp0 pY hP hLow le_rfl Vp (Nat.zero_le _) vb le_rfl
    have op : 0 < ordinary N e e' B p := by
      unfold ordinary FixedContentBand.dens PhysicalSmoothProjection.density
      rw [Nat.cast_one,div_one]
      have pos : (1:ℝ) ≤ (⌊anchor N e B p⌋₊:ℕ) := Nat.one_le_cast.mpr (Nat.le_floor (by
        have h2 : (2:ℝ) ≤ anchor N e B p := pShape.2.1
        rw [Nat.cast_one]
        linarith only [h2]))
      exact div_pos (SmoothRatios.positive pos) (zero_lt_one.trans_le pos)
    have room : (2:ℝ)*q*p ≤ anchor N e B 1 := by
      have qLog : log (q:ℝ) ≤ Y := (log_le_log q0 (Nat.cast_le.mpr qY)).trans_eq (by simp [Y,E,log_pow])
      have pLog : log (p:ℝ) ≤ 7*Y := (log_le_log (Nat.cast_pos.mpr pp0) (Nat.cast_le.mpr pY)).trans
        ((show log ((2^e:ℕ):ℝ) ≤ E e by simp [E,log_pow]).trans (MainMarkedPairSpectralCm.parent_ratio B e fast later timeMid))
      have log2 : log 2 ≤ 1 := by simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      have Xp : 0 < anchor N e B 1 := zero_lt_two.trans_le unitShape.2.1
      apply (log_le_log_iff (by positivity) Xp).mp
      rw [log_mul (by positivity) (Nat.cast_pos.mpr pp0).ne',log_mul (by norm_num) q0.ne']
      have r := mul_le_mul_of_nonneg_right big Yp.le
      have anchorLower : rootScale N/5*Y ≤ log (anchor N e B 1) := unitShape.2.2.1
      rw [div_mul_eq_mul_div] at anchorLower
      linarith only [log2,qLog,pLog,anchorLower,r,Ylo,time]
    have paid := normalization e e' P q p elo etop bits q4 prime qY hp πα
      (pY.trans (Nat.pow_le_pow_right (by decide) initial)) room
      (yEq.symm ▸ (mul_le_mul_of_nonneg_right (by norm_num : (24/25:ℝ) ≤ 968/1000) Hp.le).trans Ylo)
      (yEq.symm ▸ Yhi) unitShape.2.2.2.2 mp op lo hi
    change weight N e e' B p*(m*a) ≤ 4*R/q at paid
    unfold c
    apply (le_div_iff₀ (by positivity : 0 < (q:ℝ)*m*a)).mpr
    have scaled := mul_le_mul_of_nonneg_right paid q0.le
    convert scaled using 1 <;> field_simp [q0.ne']
  refine ⟨b,c,b0,by dsimp only [c]; positivity,joint,?_,caps,?_⟩
  · intro v hv
    exact sites v hv
  · dsimp only [b,c,R,K]
    field_simp [a0.ne',m0.ne',q0.ne']

end MainMarkedOctaveCalibratedCm

#print axioms MainMarkedOctaveCalibratedCm.reached
