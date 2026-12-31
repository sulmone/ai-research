module

public import MainTenRootDensityRatioCm
public import Wave3GRetimedQuotaDensity

@[expose] public section

/-! Apply the RH smoothness lower bound to the attained Main root
window using its exact target and tighter width-to-target ratio. -/
noncomputable section
namespace MainTenRootSmoothPriceCm

open Filter Real IntegerInputScales
open FifthHighBoxes (E)
open FifthOwnRationalPopulation (rootScale scaleTop workScale workTop timeTop)
open RetimedMainCallbackCm (routes)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (degree δ width)
open FifthOwnRationalPopulation (floorExpLog)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4100000

theorem density (rh : RiemannHypothesis) {B : ℚ} (bp : (0 : ℝ)<B) (small : (B : ℝ)<1) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) (X : ℝ),
      let V := width N B (levelBits N (routes i))
      let e := levelBits N (routes i+1)
      let Y := E e
      0 < X → rootScale N/2 ≤ log X/Y → (9/10 : ℝ)*H N ≤ Y → Y ≤ workScale N →
      log X ≤ ((degree N : ℝ)-1)*log (V : ℝ)+4*workScale N →
      exp (-(333/1000 : ℝ)*H N) ≤ SmoothRatios.Ψ (2^e) X/X := by
  have δp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  have deg := (ActualFieldDegree.scale δp).1.eventually
    (Ioi_mem_nhds (show (81799/100000 : ℝ)<δ by norm_num [δ,TenScreenSchedule.delta_10]))
  filter_upwards [MainTenRootDensityRatioCm.ratio bp small,deg,
    Wave3GRetimedQuotaDensity.density rh δp (1/20000) (by norm_num),
    scaleTop.eventually_ge_atTop 1000000000,timeTop.eventually_ge_atTop 1000000] with N ratio deg smooth aBig Hbig
  intro i X V e Y Xp ulo Ylo Yhi Xhi
  have AP : 0 < rootScale N := by linarith only [aBig]
  have Yp : 0 < Y := by linarith only [Ylo,Hbig]
  have log2 : log 2 ≤ 1 := by
    simpa only [show (2 : ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
  have e64 : 64≤e := by
    have t := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) e)
    unfold Y E at Ylo
    exact_mod_cast (show (64 : ℝ) ≤ e by linarith only [t,Ylo,Hbig])
  have Xbig : log 2 ≤ log X := by
    have a := (le_div_iff₀ Yp).mp ulo
    have h := mul_le_mul_of_nonneg_right (show (1000000000:ℝ)≤rootScale N by exact aBig) Yp.le
    nlinarith only [a,h,Ylo,Hbig,log2]
  obtain ⟨x0,xL,xU⟩ := floorExpLog Xbig
  rw [exp_log Xp] at x0 xL xU
  let x := ⌊X⌋₊
  let u := log (x : ℝ)/Y
  have uLower : rootScale N ≤ 10*u := by
    have a := (le_div_iff₀ Yp).mp ulo
    have h := mul_le_mul_of_nonneg_right aBig Yp.le
    change _ ≤ 10*(log (x:ℝ)/Y)
    rw [←mul_div_assoc,le_div_iff₀ Yp]
    nlinarith only [a,h,xL,Ylo,Hbig,log2]
  have uUpper := (div_le_div_of_nonneg_right xU Yp.le).trans ((ratio i).2 _ Xhi)
  have uFit : u ≤ (289/100 : ℝ)*rootScale N := uUpper.trans
    (mul_le_mul_of_nonneg_right (by norm_num [δ,TenScreenSchedule.delta_10]) AP.le)
  have lower : (81799/100000 : ℝ)*rootScale N ≤ (degree N : ℝ) := ((lt_div_iff₀ AP).mp deg).le
  have index : u ≤ (ActualFieldDegree.degree δ N : ℝ)*(12204/10000 : ℝ) := by
    change u ≤ (degree N : ℝ)*(12204/10000 : ℝ)
    have h := mul_le_mul_of_nonneg_right lower (by norm_num : (0 : ℝ)≤12204/10000)
    norm_num [δ,TenScreenSchedule.delta_10] at uUpper
    nlinarith only [h,uUpper,AP.le]
  have eqY : log ((2^e : ℕ) : ℝ) = Y := by simp [Y,E,log_pow]
  have xpos : 0 < (x : ℝ) := Nat.cast_pos.mpr x0
  have exactX : (x : ℝ) = exp (u*log ((2^e : ℕ) : ℝ)) := by
    rw [eqY]
    unfold u
    rw [div_mul_cancel₀ _ Yp.ne',exp_log xpos]
  have raw := smooth e x u e64 x0 uLower uFit (eqY.symm ▸ Ylo) (eqY.symm ▸ Yhi) exactX
    (12204/10000) (by norm_num) (by norm_num) index
  have same : SmoothRatios.Ψ (2^e) x = SmoothRatios.Ψ (2^e) X := by simp [SmoothRatios.Ψ,x]
  rw [same,neg_mul] at raw
  have half : X/2 ≤ (x : ℝ) := by
    have one := (log_le_log_iff (by norm_num : (0 : ℝ)<2) Xp).mp Xbig
    linarith only [one,Nat.lt_floor_add_one X]
  have strength : exp (-(333/1000 : ℝ)*H N)*2 ≤ exp (-((δ*(12204/10000)/3+1/20000)*H N)) := by
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
    apply exp_le_exp.mpr
    norm_num [δ,TenScreenSchedule.delta_10]
    linarith only [Hbig,log2]
  apply (le_div_iff₀ Xp).mpr
  exact (show exp (-(333/1000 : ℝ)*H N)*X ≤ exp (-((δ*(12204/10000)/3+1/20000)*H N))* (x : ℝ) from by
    have h := mul_le_mul strength half (by positivity) (exp_pos _).le
    nlinarith only [h]).trans ((le_div_iff₀ xpos).mp raw)

end MainTenRootSmoothPriceCm

#print axioms MainTenRootSmoothPriceCm.density
