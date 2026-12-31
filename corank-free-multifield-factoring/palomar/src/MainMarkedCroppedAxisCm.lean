/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedReferenceCm
public import Wave3GMainRetimedAxisShape

@[expose] public section

/-! Price the marked divided axis at every actual radial crop and
every parent label used by the retimed cell estimates. -/
noncomputable section
namespace MainMarkedCroppedAxisCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale floorExpLog)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree δ)
open MainRetimedMarkedReserveCm (theta)
open MainMarkedSmoothPriceCm (loss)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30500
set_option maxHeartbeats 7000000

theorem cells (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (e y : ℕ) (fast : Bool) (X : ℝ),
      let Y := E y
      0<X → (9/10:ℝ)*H N≤Y → Y≤workScale N → E e≤7*Y →
      (rootScale N/5)*Y≤log X → log X≤(degree N:ℝ)*theta fast*Y → AxisBounds N e y X := by
  have dp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [Wave3GRetimedQuotaDensity.density rh dp (1/20000) (by norm_num),
    (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds (show δ<(819/1000:ℝ) by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 1000]
    with N smooth degreeLimit large period
  intro e y fast X Y Xp Ylo Yhi eHi Xlo Xhi
  have Hp : 0<H N := by linarith only [period]
  have Yp : 0<Y := by linarith only [period,Ylo]
  have Rp : 0<rootScale N := by linarith only [large]
  have yPos : 0<((2^y:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yEq : log ((2^y:ℕ):ℝ)=Y := by simp [Y,E,log_pow]
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have y64 : 64≤y := by
    have b := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) y)
    change (9/10:ℝ)*H N≤(y:ℝ)*log 2 at Ylo
    exact_mod_cast (show (64:ℝ)≤y by linarith only [Ylo,period,b])
  have dU := ((div_lt_iff₀ Rp).mp degreeLimit).le
  change (degree N:ℝ)≤(819/1000:ℝ)*rootScale N at dU
  have θ0 : (0:ℝ)≤theta fast := by cases fast <;> norm_num [theta]
  have θ4 : (theta fast:ℝ)≤4 := by cases fast <;> norm_num [theta]
  have enough := mul_le_mul_of_nonneg_right large Yp.le
  have Xlarge : log 2≤log X := by nlinarith only [Xlo,enough,Ylo,period,log2]
  have cropped (z p : ℕ) (pp : 0<p) (cap : p≤2^e)
      (near : X/(2*(((2^y:ℕ):ℝ)^(256:ℝ)))≤(z:ℝ)) (far : (z:ℝ)≤X) :
      0<z ∧ p≤z ∧ rootScale N≤10*FixedContentBand.index y z p ∧
      FixedContentBand.index y z p≤3*rootScale N ∧ exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens y z p := by
    let Z := (z:ℝ)/p
    have zp : 0<(z:ℝ) := (div_pos Xp (by positivity)).trans_le near
    have pp' : 0<(p:ℝ) := Nat.cast_pos.mpr pp
    have p1 : (1:ℝ)≤p := Nat.one_le_cast.mpr pp
    have Zp : 0<Z := div_pos zp pp'
    have pLog : log (p:ℝ)≤E e := (log_le_log pp' (Nat.cast_le.mpr cap)).trans_eq (by simp [E,log_pow])
    have zLo := log_le_log (div_pos Xp (by positivity : (0:ℝ)<2*(((2^y:ℕ):ℝ)^(256:ℝ)))) near
    rw [log_div Xp.ne' (by positivity),log_mul (by norm_num) (rpow_pos_of_pos yPos _).ne',log_rpow yPos,yEq] at zLo
    have Zlog : log Z=log (z:ℝ)-log (p:ℝ) := log_div zp.ne' pp'.ne'
    have low : log X-log 2-263*Y≤log Z := by linarith only [zLo,pLog,eHi,Zlog]
    have high : log Z≤log X := by linarith only [Zlog,log_nonneg p1,log_le_log zp far]
    have Zlarge : log 2≤log Z := by nlinarith only [low,Xlo,enough,Ylo,period,log2]
    obtain ⟨pos,xlo,xhi⟩ := floorExpLog Zlarge
    rw [exp_log Zp] at pos xlo xhi
    let x := ⌊Z⌋₊
    let u := log (x:ℝ)/Y
    have xPos : 0<(x:ℝ) := Nat.cast_pos.mpr pos
    have lower : rootScale N≤10*u := by
      change _≤10*(log (x:ℝ)/Y)
      rw [←mul_div_assoc,le_div_iff₀ Yp]
      nlinarith only [low,Xlo,xlo,enough,Ylo,period,log2]
    have inherited : u≤log Z/Y := div_le_div_of_nonneg_right xhi Yp.le
    have top : log Z/Y≤(degree N:ℝ)*theta fast :=
      (div_le_iff₀ Yp).mpr (high.trans Xhi)
    have fit : log Z/Y≤(289/100:ℝ)*rootScale N := by
      have p := mul_le_mul_of_nonneg_right dU θ0
      cases fast <;> norm_num [theta] at p top ⊢ <;> linarith only [p,top,Rp.le]
    have id : (x:ℝ)=exp (u*log ((2^y:ℕ):ℝ)) := by
      rw [yEq]
      unfold u
      rw [div_mul_cancel₀ _ Yp.ne',exp_log xPos]
    have ref := smooth y x u y64 pos lower (inherited.trans fit) (yEq.symm ▸ Ylo) (yEq.symm ▸ Yhi) id
      (theta fast:ℝ) θ0 θ4 (inherited.trans top)
    have xSame : SmoothRatios.Ψ (2^y) (x:ℝ)=SmoothRatios.Ψ (2^y) Z := by simp [SmoothRatios.Ψ,x]
    rw [xSame] at ref
    have h2 : 2≤Z := (log_le_log_iff (by norm_num) Zp).mp Zlarge
    have half : Z/2≤(x:ℝ) := by linarith only [h2,Nat.lt_floor_add_one Z]
    have stronger : exp (-(966/1000:ℝ)*H N)*2≤exp (-(δ*(theta fast:ℝ)/3+1/20000)*H N) := by
      rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
      apply exp_le_exp.mpr
      cases fast <;> norm_num [theta,δ,TenScreenSchedule.delta_10] <;> linarith only [period,log2]
    have result : exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens y z p := by
      change _≤SmoothRatios.Ψ (2^y) Z/Z
      apply (le_div_iff₀ Zp).mpr
      have h := mul_le_mul stronger half (by positivity) (exp_pos _).le
      exact (show exp (-(966/1000:ℝ)*H N)*Z≤_ by nlinarith only [h]).trans ((le_div_iff₀ xPos).mp ref)
    have ple : p≤z := Nat.cast_le.mp ((one_le_div pp').mp ((by norm_num : (1:ℝ)≤2).trans h2))
    have exactIndex : FixedContentBand.index y z p = log Z/Y := by
      unfold FixedContentBand.index
      rw [yEq]
    have bound : (289/100:ℝ)*rootScale N≤3*rootScale N := by linarith only [Rp.le]
    exact ⟨Nat.cast_pos.mp zp,ple,by rw [exactIndex]; exact lower.trans (mul_le_mul_of_nonneg_left inherited (by norm_num)),
      by rw [exactIndex]; exact fit.trans bound,result⟩
  refine ⟨?_,cropped⟩
  intro p pp cap
  have h2 : (2:ℝ)≤X := (log_le_log_iff (by norm_num) Xp).mp Xlarge
  have half : X/2≤(⌊X⌋₊:ℝ) := by linarith only [h2,Nat.lt_floor_add_one X]
  have pow : 1≤(((2^y:ℕ):ℝ)^(256:ℝ)) :=
    one_le_rpow (Nat.one_le_cast.mpr (Nat.pow_pos (by decide))) (by norm_num)
  have near : X/(2*(((2^y:ℕ):ℝ)^(256:ℝ)))≤(⌊X⌋₊:ℝ) :=
    (div_le_div_of_nonneg_left Xp.le (by norm_num : (0:ℝ)<2) (by linarith only [pow])).trans half
  obtain ⟨_,_,lo,hi,_⟩ := cropped ⌊X⌋₊ p pp cap near (Nat.floor_le Xp.le)
  exact ⟨lo,hi⟩

end MainMarkedCroppedAxisCm

#print axioms MainMarkedCroppedAxisCm.cells
