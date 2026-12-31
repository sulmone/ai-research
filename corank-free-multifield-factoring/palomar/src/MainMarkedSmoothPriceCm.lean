/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainRetimedMarkedAxisCm
public import Wave3GRetimedQuotaDensity

@[expose] public section

/-! The actual corrected marked radius gives the ordinary smooth
reference price on the conditioned cofactor axis. -/
noncomputable section
namespace MainMarkedSmoothPriceCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale floorExpLog)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree δ fieldHeight width)
open MainRetimedCutRecurrenceCm (stop)
open MainRetimedMarkedReserveCm (step theta)
open MainRetimedMarkedAxisCm (axis)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6700000

def loss (fast : Bool) : ℝ := if fast then 333/1000 else 941/1000

private theorem calibration (fast : Bool) : (0 : ℝ) ≤ theta fast ∧ (theta fast : ℝ) ≤ 4 ∧
    δ*(theta fast:ℝ)/3+1/20000 ≤ loss fast := by
  cases fast <;> norm_num [theta,loss,δ,TenScreenSchedule.delta_10]

theorem density (rh : RiemannHypothesis) {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, ∀ d e q h : ℕ, d=degree N → stop N < e → 0<q → 0<h →
      h≤fieldHeight N*width N B e →
      ∀ v : ℕ×ℕ, 0<v.2 → v.1≤v.2 → v.2≤width N B e → ∀ fast,
      let X := axis N B d q h v
      let y := step N B e fast
      let Y := E y
      (9/10:ℝ)*H N≤Y → Y≤workScale N → rootScale N/5≤log X/Y →
      exp (-(loss fast*H N)) ≤ FixedContentBand.dens y ⌊X⌋₊ 1 := by
  have positive : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [MainRetimedMarkedAxisCm.continuation bp,
    Wave3GRetimedQuotaDensity.density rh positive (1/20000) (by norm_num),
    (ActualFieldDegree.scale positive).1.eventually (Iio_mem_nhds (show δ<(819/1000:ℝ) by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 100,timeTop.eventually_ge_atTop 1000]
    with N radius smooth degreeLimit rLarge hLarge
  intro d e q h dg late qp hp hcap v bpos ab bcap fast X y Y Ylo Yhi lower
  obtain ⟨Xp,upper⟩ := radius d e q h dg late qp hp hcap v bpos ab bcap fast
  obtain ⟨θ0,θ4,θcost⟩ := calibration fast
  have Rp : 0<rootScale N := by linarith only [rLarge]
  have Hp : 0<H N := by linarith only [hLarge]
  have Yp : 0<Y := by linarith only [Ylo,hLarge]
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have y64 : 64≤y := by
    have b := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) y)
    change (9/10:ℝ)*H N≤(y:ℝ)*log 2 at Ylo
    exact_mod_cast (show (64:ℝ)≤y by linarith only [Ylo,hLarge,b])
  have Xlower := (le_div_iff₀ Yp).mp lower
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
  have ut : u≤(d:ℝ)*theta fast :=
    (div_le_div_of_nonneg_right xhi Yp.le).trans ((div_le_iff₀ Yp).mpr (by exact upper))
  have dU : (d:ℝ)≤(819/1000:ℝ)*rootScale N := by
    rw [dg]; exact ((div_lt_iff₀ Rp).mp degreeLimit).le
  have uFit : u≤(289/100:ℝ)*rootScale N := by
    have p := mul_le_mul_of_nonneg_right dU θ0
    cases fast <;> norm_num [theta] at p ut ⊢ <;> linarith only [p,ut,Rp.le]
  have eq : log ((2^y:ℕ):ℝ)=Y := by simp [Y,E,log_pow]
  have identity : (x:ℝ)=exp (u*log ((2^y:ℕ):ℝ)) := by
    rw [eq]
    unfold u
    rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr xpos)]
  have ui : u≤(ActualFieldDegree.degree δ N:ℝ)*theta fast := by
    change u≤(degree N:ℝ)*theta fast
    rw [←dg]
    exact ut
  have raw := smooth y x u y64 xpos ul uFit (eq.symm ▸ Ylo) (eq.symm ▸ Yhi) identity
    (theta fast:ℝ) θ0 θ4 ui
  have charge : exp (-(loss fast*H N))≤exp (-(δ*(theta fast:ℝ)/3+1/20000)*H N) := by
    rw [neg_mul]
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right θcost Hp.le))
  simpa only [FixedContentBand.dens,PhysicalSmoothProjection.density,Nat.cast_one,div_one,x] using charge.trans raw

end MainMarkedSmoothPriceCm

#print axioms MainMarkedSmoothPriceCm.density
