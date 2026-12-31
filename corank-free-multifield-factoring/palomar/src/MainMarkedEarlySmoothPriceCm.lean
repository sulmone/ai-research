/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyFastAxisCm
public import MainMarkedEarlyAxisCm
public import Wave3GRetimedQuotaDensity

@[expose] public section

/-! The actual corrected marked radius gives the ordinary smooth
reference price on the conditioned cofactor axis. -/
noncomputable section
namespace MainMarkedEarlySmoothPriceCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale floorExpLog)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree δ fieldHeight width)
open MainRetimedCutRecurrenceCm (base)
open MainRetimedMarkedReserveCm (level)
open MainRetimedMarkedAxisCm (axis)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6700000

open MainMarkedEarlyFastAxisCm (θ)

theorem density (rh : RiemannHypothesis) {B : ℚ} (blo : (9508/10000:ℝ) ≤ B) (bhi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ j < 6,∀ q h : ℕ,∀ v : ℕ×ℕ,
      let e := level N B j
      let y := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      let X := axis N B (degree N) q h v
      base N B≤e → LatePrivateCutoffs.units B N < q → q≤2^e →
      0 < h → (M:ℝ)*V/8≤h → h≤M*V → 0 < v.2 → v.1≤v.2 → (V:ℝ)/2≤v.2 → v.2≤V →
      exp (-((333/1000:ℝ)*H N)) ≤ FixedContentBand.dens y ⌊X⌋₊ 1 := by
  have positive : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [MainMarkedEarlyFastAxisCm.reached blo bhi,MainMarkedEarlyAxisCm.axis_bounds rh blo bhi,
    MainMarkedEarlyLevelCm.geometry bhi,Wave3GRetimedQuotaDensity.density rh positive (1/20000) (by norm_num),
    (ActualFieldDegree.scale positive).1.eventually (Iio_mem_nhds (show δ<(819/1000:ℝ) by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 100,timeTop.eventually_ge_atTop 1000]
    with N radius axes levels smooth degreeLimit rLarge hLarge
  intro j j6 q h v e y M V X elo above qcap hp hlow hcap bpos ab bLow bcap
  let Y := E y
  obtain ⟨Xp,upper⟩ := radius j j6 q h v (Nat.zero_lt_of_lt above) hp hcap bpos ab bcap
  have lower := (axes j j6 q h v elo above qcap hp hlow hcap bpos ab bLow bcap).2.2.1
  obtain ⟨_,_,_,_,_,_,baseY,Yhi,_,_,_⟩ := levels j j6
  have Ylo : (9/10:ℝ)*H N≤Y := by linarith only [baseY,hLarge]
  have θ0 : (0:ℝ)≤θ := by norm_num [θ]
  have θ4 : θ≤4 := by norm_num [θ]
  have θcost : δ*θ/3+1/20000≤333/1000 := by norm_num [θ,δ,TenScreenSchedule.delta_10]
  have Rp : 0<rootScale N := by linarith only [rLarge]
  have Hp : 0<H N := by linarith only [hLarge]
  have Yp : 0<Y := by linarith only [Ylo,hLarge]
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have y64 : 64≤y := by
    have b := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) y)
    change (9/10:ℝ)*H N≤(y:ℝ)*log 2 at Ylo
    exact_mod_cast (show (64:ℝ)≤y by linarith only [Ylo,hLarge,b])
  have Xlower : rootScale N/5*Y≤log X := lower
  have Xlarge : log 2≤log X := by
    have h := mul_le_mul_of_nonneg_right rLarge Yp.le
    nlinarith only [Xlower,h,Ylo,hLarge,log2]
  obtain ⟨xpos,xlo,xhi⟩ := floorExpLog Xlarge
  rw [exp_log Xp] at xpos xlo xhi
  let x := ⌊X⌋₊
  let u := log (x:ℝ)/Y
  have ul : rootScale N≤10*u := by
    have l := mul_le_mul_of_nonneg_right rLarge Yp.le
    change _≤10*(log (x:ℝ)/Y)
    rw [←mul_div_assoc,le_div_iff₀ Yp]
    nlinarith only [l,Xlower,xlo,log2,Ylo,hLarge]
  have ut : u≤(degree N:ℝ)*θ :=
    (div_le_div_of_nonneg_right xhi Yp.le).trans ((div_le_iff₀ Yp).mpr (by exact upper))
  have dU : (degree N:ℝ)≤(819/1000:ℝ)*rootScale N := ((div_lt_iff₀ Rp).mp degreeLimit).le
  have uFit : u≤(289/100:ℝ)*rootScale N := by
    have p := mul_le_mul_of_nonneg_right dU θ0
    norm_num [θ] at p ut
    linarith only [p,ut,Rp.le]
  have eq : log ((2^y:ℕ):ℝ)=Y := by simp [Y,E,log_pow]
  have identity : (x:ℝ)=exp (u*log ((2^y:ℕ):ℝ)) := by
    rw [eq]
    unfold u
    rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr xpos)]
  have ui : u≤(ActualFieldDegree.degree δ N:ℝ)*θ := ut
  have raw := smooth y x u y64 xpos ul uFit (eq.symm ▸ Ylo) (eq.symm ▸ Yhi) identity
    θ θ0 θ4 ui
  have charge : exp (-((333/1000:ℝ)*H N))≤exp (-(δ*θ/3+1/20000)*H N) := by
    rw [neg_mul]
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right θcost Hp.le))
  simpa only [FixedContentBand.dens,PhysicalSmoothProjection.density,Nat.cast_one,div_one,x] using charge.trans raw

end MainMarkedEarlySmoothPriceCm

#print axioms MainMarkedEarlySmoothPriceCm.density
