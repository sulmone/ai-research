/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveReferenceCm
public import Wave3GRetimedQuotaDensity

@[expose] public section

/-! The sharp corrected Main radius bound also pays the complete
parent-band reference relative to the physical rational carrier. -/
noncomputable section
namespace MainMarkedOctaveDensityCm

open Filter Real Finset IntegerInputScales FifthHighBoxes
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale floorExpLog)
open Wave3GPrivateTenMainInputs (δ degree)
open MainRetimedMarkedReserveCm (theta)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6600000

theorem lower (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (e e' P h : ℕ) (fast : Bool) (X : ℝ),
      let Y := E e'
      0<X → 0<h → h≤N → (24/25:ℝ)*H N≤Y → Y≤workScale N → E e≤workScale N → E e≤7*Y →
      rootScale N/5*Y≤log X → log X≤(degree N:ℝ)*theta fast*Y →
      ∀ lo : 2^e'≤P,∀ hi : 2*P≤2^e,
      let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      exp (-(943/1000:ℝ)*H N)≤ref o.ask ⌊X⌋₊ h := by
  have dp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [Wave3GRetimedQuotaDensity.density rh dp (1/20000) (by norm_num),
    bandReference rh grh 2 1 (942/1000) (1/1000) (by norm_num) zero_lt_one (by norm_num),
    (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds (show δ<(819/1000:ℝ) by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 1000]
    with N density band dim large time
  intro e e' P h fast X Y Xp hp hN Ylo Yhi upper parent Xlo Xhi lo hi o
  have Hp : 0<H N := by linarith only [time]
  have Yp : 0<Y := by linarith only [Ylo,time]
  have Rp : 0<rootScale N := by linarith only [large]
  have Wp : 0<workScale N := mul_pos Rp Hp
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have eq : log ((2^e':ℕ):ℝ)=Y := by simp [Y,E,log_pow]
  have bigE : 64≤e' := by
    have a := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) e')
    change (24/25:ℝ)*H N≤(e':ℝ)*log 2 at Ylo
    exact_mod_cast (show (64:ℝ)≤e' by linarith only [a,Ylo,time])
  have heavy := mul_le_mul_of_nonneg_right large Yp.le
  have Xbig : log 2≤log X := by linarith only [Xlo,heavy,Ylo,time,log2]
  obtain ⟨Xnat,xlo,xhi⟩ := floorExpLog Xbig
  rw [exp_log Xp] at Xnat xlo xhi
  have θ0 : (0:ℝ)≤theta fast := by cases fast <;> norm_num [theta]
  have θ4 : (theta fast:ℝ)≤4 := by cases fast <;> norm_num [theta]
  have du := ((div_lt_iff₀ Rp).mp dim).le
  change (degree N:ℝ)≤(819/1000:ℝ)*rootScale N at du
  have per (p : ℕ) (hp : p∈CompleteBandMoment.allowed P h) :
      exp (-(942/1000:ℝ)*H N)≤FixedContentBand.dens e' ⌊X⌋₊ p := by
    let Z := (⌊X⌋₊:ℕ)/(p:ℝ)
    have pg := mem_filter.mp (mem_filter.mp hp).1
    have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pg.2.pos
    have Zp : 0<Z := div_pos (Nat.cast_pos.mpr Xnat) pr
    have pY := (log_le_log pr (show (p:ℝ)≤(2^e:ℕ) by exact_mod_cast (mem_Ioc.mp pg.1).2.trans hi)).trans
      ((show log ((2^e:ℕ):ℝ)≤E e by simp [E,log_pow]).trans parent)
    have zlog : log Z = log (⌊X⌋₊:ℕ)-log (p:ℝ) := log_div (Nat.cast_pos.mpr Xnat).ne' pr.ne'
    have zLarge : log 2≤log Z := by linarith only [zlog,xlo,Xlo,pY,heavy,Ylo,time,log2]
    obtain ⟨pos,low,high⟩ := floorExpLog zLarge
    rw [exp_log Zp] at pos low high
    let x := ⌊Z⌋₊
    let u := log (x:ℝ)/Y
    have uLo : rootScale N≤10*u := by
      change _≤10*(log (x:ℝ)/Y)
      rw [←mul_div_assoc,le_div_iff₀ Yp]
      nlinarith only [zlog,low,xlo,Xlo,pY,heavy,Ylo,time,log2]
    have uHi : u≤(degree N:ℝ)*theta fast := by
      apply (div_le_iff₀ Yp).mpr
      linarith only [high,zlog,xhi,Xhi,log_nonneg (Nat.one_le_cast.mpr pg.2.pos)]
    have fit : u≤(289/100:ℝ)*rootScale N := by
      have h := mul_le_mul_of_nonneg_right du θ0
      cases fast <;> norm_num [theta] at h uHi ⊢ <;> linarith only [uHi,h,Rp.le]
    have exactX : (x:ℝ)=exp (u*log ((2^e':ℕ):ℝ)) := by
      rw [eq]
      unfold u
      rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr pos)]
    have d := density e' x u bigE pos uLo fit
      (eq.symm ▸ (mul_le_mul_of_nonneg_right (by norm_num : (9/10:ℝ)≤24/25) Hp.le).trans Ylo)
      (eq.symm ▸ Yhi) exactX (theta fast:ℝ) θ0 θ4 uHi
    have ψ : SmoothRatios.Ψ (2^e') (x:ℝ)=SmoothRatios.Ψ (2^e') Z := by simp [SmoothRatios.Ψ,x]
    rw [ψ] at d
    have z2 := (log_le_log_iff (by norm_num : (0:ℝ)<2) Zp).mp zLarge
    have half : Z/2≤(x:ℝ) := by linarith only [z2,Nat.lt_floor_add_one Z]
    have slack : 2*exp (-(942/1000:ℝ)*H N)≤exp (-(δ*(theta fast:ℝ)/3+1/20000)*H N) := by
      rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
      apply exp_le_exp.mpr
      cases fast <;> norm_num [theta,δ,TenScreenSchedule.delta_10] <;> linarith only [log2,time]
    change _≤SmoothRatios.Ψ (2^e') Z/Z
    apply (le_div_iff₀ Zp).mpr
    have priced := mul_le_mul slack half (by positivity) (exp_pos _).le
    exact (show exp (-(942/1000:ℝ)*H N)*Z≤_ by nlinarith only [priced]).trans
      ((le_div_iff₀ (Nat.cast_pos.mpr pos)).mp d)
  have top : log ((2*P:ℕ):ℝ)≤2*ShortDescent.work N := by
    change _≤2*workScale N
    have h := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)))
      (Nat.cast_le.mpr hi)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
    exact (h.trans upper).trans (by linarith only [Wp.le])
  have yEq : levelY e'=Y := by simp [levelY,Y,E,log_pow]
  have bound := band e' ⌊X⌋₊ h P (fun _=>1) lo (fun _ _=>⟨le_rfl,le_rfl⟩) hp hN
    (by rw [yEq]; linarith only [Ylo,Hp.le]) top (by simpa only [neg_mul] using per)
  rw [show (942/1000:ℝ)+1/1000=943/1000 by norm_num] at bound
  simpa only [neg_mul,o,Mode.ask] using bound

end MainMarkedOctaveDensityCm

#print axioms MainMarkedOctaveDensityCm.lower
