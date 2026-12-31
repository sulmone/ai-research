/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveAnchorCm
public import MainMarkedEarlyAxisCm
public import MainMarkedOctaveDensityCm
public import MainMarkedReferenceGrowthCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm

@[expose] public section

/-! Simultaneously bound every physical reference in the marked
complete band and the exact reciprocal weights of its parent labels. -/
noncomputable section
namespace MainMarkedEarlyOctaveCalibratedCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop rationalCutoff)
open FifthWindowCase (topBits timeBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (degree fieldHeight width)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedMarkedReserveCm (level theta)
open MainRetimedMarkedAxisCm (axis)
open MainMarkedOctaveNormalizationCm (anchor population ordinary weight)
open Wave3GMainRetimedSite (radius siteOf)
open Wave3GMainRetimedIdealPair (AxisBounds)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open private stock_geometry from MainRetimedPlanRateCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31500
set_option maxHeartbeats 8500000

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ) ≤ B) (bhi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ {n q Q r : ℕ}, ∀ (j P : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → 1≤j → j < 6 → base N B≤e →
      4≤q → q.Prime → LatePrivateCutoffs.units B N < q → q≤2^e' → q≤2^e →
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
  let δ := Wave3GPrivateTenMainInputs.δ
  have dp : 0<δ := by norm_num [δ,Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [MainMarkedEarlyAxisCm.axis_bounds rh blo bhi,MainMarkedOctaveAnchorCm.compare rh grh,
    MainMarkedOctaveDensityCm.lower rh cg,MainMarkedOctaveNormalizationCm.normalization rh blo,
    MainMarkedReferenceGrowthCm.rational rh blo,MainMarkedEarlyLevelCm.geometry bhi,stock_geometry,
    MainRetimedMarkedAxisCm.overhead bp,MainMarkedPairSpectralCm.lower_axis bp,MainMarkedCroppedAxisCm.cells rh,
    (ActualFieldDegree.scale dp).1.eventually (Ioi_mem_nhds (show (4/5:ℝ)<δ by norm_num [δ,Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000,geometry,
    FifthOwnRationalPopulation.workTop.eventually_gt_atTop 0,
    NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ)<1))]
    with N shape compare lower normalization growth levelGeom stock overhead below cells dim big time geo work topLim
  intro n q Q r j P e e' M V y deg j1 j6 elo q4 prime above qY qcap lo hi hQ hr s size o m
  let Y := E e'
  obtain ⟨eq,eq',drop,etop,room,Ylower,Ylo,Yhi,eRatio,VY,YV⟩ := levelGeom j j6
  have initial : e≤levelBits N 1 := by
    change e=levelBits N j at eq
    rw [eq]
    exact (stock.2.2 j (by omega)).2 j1
  have Ehi : E e≤workScale N := by
    have topAux : E (topBits N)≤workScale N := by simpa only [one_mul] using ((div_lt_iff₀ work).mp topLim).le
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr etop) (log_nonneg (by norm_num : (1:ℝ)≤2))).trans topAux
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
  have tiny : E e ≤ 7*Y := eRatio.trans (by linarith only [Yp.le])
  have yEq : levelY e'=Y := by simp [levelY,Y,E,log_pow]
  have bits : 64 ≤ e' := by
    have tiny := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have cast : Y ≤ (e':ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [tiny])
    exact_mod_cast (show (64:ℝ) ≤ e' by linarith only [cast,Ylo,time])
  have qShape := shape j j6 q H₀ (0,V) elo above qcap hP hLow le_rfl Vp (Nat.zero_le _) vb le_rfl
  have unitAxis : AxisBounds N e e' (anchor N e B 1) ∧
      rootScale N/5*Y ≤ log (anchor N e B 1) ∧ 2 ≤ anchor N e B 1 := by
    have R0 : 0<rootScale N := by linarith only [big]
    have Rp := mul_le_mul_of_nonneg_right big Yp.le
    have lowerUnit : (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (1:ℝ) ≤
        log (anchor N e B 1) := by
      have h := below (degree N) 1 H₀ V rfl (by decide) hP hLow (0,V) Vp vb le_rfl
      rw [Nat.cast_one] at h
      exact h
    have vL : rootScale N*Y≤rootScale N*log (V:ℝ) := mul_le_mul_of_nonneg_left VY R0.le
    have xL : rootScale N/5*Y≤log (anchor N e B 1) := by
      simp only [log_one,sub_zero] at lowerUnit
      rw [div_mul_eq_mul_div]
      have limb := mul_le_mul_of_nonneg_left vL (by norm_num : (0:ℝ)≤8179/10000)
      rw [←mul_assoc,←mul_assoc] at limb
      linarith only [lowerUnit,limb,work.le,mul_nonneg R0.le Yp.le]
    obtain ⟨A0,upper⟩ := overhead (degree N) 1 H₀ V rfl (by decide) hP le_rfl (0,V) Vp (Nat.zero_le _) le_rfl
    change 0<anchor N e B 1 at A0
    change log (anchor N e B 1)≤_ at upper
    have DL := ((lt_div_iff₀ R0).mp dim).le
    change (4/5:ℝ)*rootScale N≤degree N at DL
    have paid : (1000:ℝ)*workScale N≤(degree N:ℝ)*Y := by
      have t := mul_le_mul (show (800000:ℝ)≤degree N by linarith only [DL,big]) Ylower
        (show 0≤(3/1000:ℝ)*workScale N by positivity) (Nat.cast_nonneg _)
      linarith only [t,work.le]
    have xU : log (anchor N e B 1)≤(degree N:ℝ)*theta false*Y := by
      have w := mul_le_mul_of_nonneg_left YV (Nat.cast_nonneg (α:=ℝ) (degree N))
      norm_num [theta]
      nlinarith only [w,paid,upper,work.le]
    have x₂ : 2≤anchor N e B 1 := (log_le_log_iff (by norm_num : (0:ℝ)<2) A0).mp
      (by rw [div_mul_eq_mul_div] at xL; linarith only [Rp,Ylo,time,xL,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    exact ⟨cells e e' false _ A0 ((mul_le_mul_of_nonneg_right (by norm_num : (9/10:ℝ)≤968/1000) Hp.le).trans Ylo)
      Yhi tiny xL xU,xL,x₂⟩
  have aL : exp (-(943/1000:ℝ)*H N) ≤ a := lower e e' P H₀ false (anchor N e B q)
    (zero_lt_two.trans_le qShape.2.1) hP qShape.1
    ((mul_le_mul_of_nonneg_right (by norm_num : (24/25:ℝ) ≤ 968/1000) Hp.le).trans Ylo) Yhi Ehi
    tiny qShape.2.2.1 qShape.2.2.2.1 lo hi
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
    have side := shape j j6 q p.h v elo above qcap p.pos p.low p.high den pt.below.le p.left p.right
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
    have pShape := shape j j6 p H₀ (0,V) elo πα pY hP hLow le_rfl Vp (Nat.zero_le _) vb le_rfl
    have op : 0 < ordinary N e e' B p := by
      unfold ordinary FixedContentBand.dens PhysicalSmoothProjection.density
      rw [Nat.cast_one,div_one]
      have pos : (1:ℝ) ≤ (⌊anchor N e B p⌋₊:ℕ) := Nat.one_le_cast.mpr (Nat.le_floor (by
        rw [Nat.cast_one]; exact (by norm_num : (1:ℝ) ≤ 2).trans pShape.2.1))
      exact div_pos (SmoothRatios.positive pos) (zero_lt_one.trans_le pos)
    have room : (2:ℝ)*q*p ≤ anchor N e B 1 := by
      have qLog : log (q:ℝ) ≤ Y := (log_le_log q0 (Nat.cast_le.mpr qY)).trans_eq (by simp [Y,E,log_pow])
      have pLog : log (p:ℝ) ≤ 7*Y := (log_le_log (Nat.cast_pos.mpr pp0) (Nat.cast_le.mpr pY)).trans
        ((show log ((2^e:ℕ):ℝ) ≤ E e by simp [E,log_pow]).trans tiny)
      have log2 : log 2 ≤ 1 := by simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      have Xp : 0 < anchor N e B 1 := zero_lt_two.trans_le unitAxis.2.2
      apply (log_le_log_iff (by positivity) Xp).mp
      rw [log_mul (by positivity) (Nat.cast_pos.mpr pp0).ne',log_mul (by norm_num) q0.ne']
      have r := mul_le_mul_of_nonneg_right big Yp.le
      have anchorLower : rootScale N/5*Y ≤ log (anchor N e B 1) := unitAxis.2.1
      rw [div_mul_eq_mul_div] at anchorLower
      linarith only [log2,qLog,pLog,anchorLower,r,Ylo,time]
    have paid := normalization e e' P q p elo etop bits q4 prime qY hp πα
      (pY.trans (Nat.pow_le_pow_right (by decide) initial)) room
      (yEq.symm ▸ (mul_le_mul_of_nonneg_right (by norm_num : (24/25:ℝ) ≤ 968/1000) Hp.le).trans Ylo)
      (yEq.symm ▸ Yhi) unitAxis.1 mp op lo hi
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

end MainMarkedEarlyOctaveCalibratedCm

#print axioms MainMarkedEarlyOctaveCalibratedCm.reached
