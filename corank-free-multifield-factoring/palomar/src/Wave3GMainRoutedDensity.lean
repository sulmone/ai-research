/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRoutedSpectrum
public import TenScreenSchedule

@[expose] public section

noncomputable section
namespace Wave3GMainRoutedDensity

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open OriginalUniformSignedScales (levelY)
open OriginalMainOrdinaryWindows (smallWidth)
open TenScreenSchedule
open scoped Topology

/-- Convert the routed logarithmic bounds into the RH density
and the central-row spectral reserve on the same real endpoint. -/
theorem density_cropped (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (e : ℕ) (X logV h : ℝ),
    let d : ℝ := ActualFieldDegree.degree delta_10 N
    let Y := levelY e
    let u := log X/Y
    let f := smallWidth N.size ⌈u⌉₊
    0<X → 0<h → H N≤2*Y → logV≤workScale N → workScale N/300≤logV →
    (7/10:ℝ)*logV≤Y → Y≤logV →
    (d-1)*(logV-log 2)-300*workScale N≤log X → log X≤(d-1)*logV+4*workScale N → log h≤2*workScale N →
    rootScale N/10≤u ∧ u≤3*rootScale N ∧ Y≤20*workScale N ∧
    exp (-(42/100:ℝ)*H N)≤SmoothRatios.Ψ (2^e) X/X ∧
    4*exp (-H N)≤SmoothRatios.Ψ (2^e) X/X ∧
    (workScale N+rootScale N*Y)/20≤15*log X-33*log (h/f) := by
  have dp : 0<delta_10 := by norm_num [delta_10]
  have scale := (ActualFieldDegree.scale dp).1
  have lo := scale.eventually (lt_mem_nhds (show (4/5:ℝ)<delta_10 by norm_num [delta_10]))
  have hi := scale.eventually (gt_mem_nhds (show delta_10<(9/10:ℝ) by norm_num [delta_10]))
  filter_upwards [lo,hi,Wave3GRetimedQuotaDensity.density rh dp (1/100) (by norm_num),
    OriginalMainOrdinaryWindows.overhead,scaleTop.eventually_ge_atTop 100000000,
    workTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 1000]
    with N lo hi smooth mesh aBig Wbig Hbig
  intro e X logV h d Y u f X0 h0 yL Vu VL YL YU radL radU hcap
  have ap : 0<rootScale N := by linarith only [aBig]
  have Hp : 0<H N := by linarith only [Hbig]
  have Wp : 0<workScale N := by linarith only [Wbig]
  have Yp : 0<Y := by linarith only [yL,Hp]
  have dL : (4/5:ℝ)*rootScale N≤d := ((lt_div_iff₀ ap).mp lo).le
  have dU : d≤(9/10:ℝ)*rootScale N := ((div_lt_iff₀ ap).mp hi).le
  obtain ⟨uL,uU,uD,spec⟩ := Wave3GMainRoutedSpectrum.price_cropped aBig Wbig Hp.le h0 dL dU
    VL YL YU radL radU hcap
  have ul : rootScale N/10≤u := by linarith only [uL,ap]
  have uh : u≤3*rootScale N := by linarith only [uU,ap]
  have upperY : Y≤workScale N := YU.trans Vu
  obtain ⟨_,_,_,fp,_,_,cost,_,_⟩ := mesh u ul uh
  have fl : log (1/f)≤H N/2 := by
    let A := 512*(N.size:ℝ)^11*(⌈u⌉₊:ℝ)
    have jp : (1:ℝ)≤N.size := by
      have h := (mesh u ul uh).1
      exact Nat.one_le_cast.mpr (by omega)
    have kpos : (0:ℝ)<⌈u⌉₊ := Nat.cast_pos.mpr (mesh u ul uh).2.1
    have le : 1/f≤A := by
      change 1/(1/(128*(N.size:ℝ)*(⌈u⌉₊:ℝ)))≤_
      rw [one_div_one_div]
      dsimp only [A]
      have j11 := le_self_pow₀ jp (by decide : 11≠0)
      nlinarith only [mul_le_mul_of_nonneg_right j11 kpos.le,j11,jp,kpos.le]
    exact (log_le_log (one_div_pos.mpr fp) le).trans cost
  have e64 : 64≤e := by
    have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have pay := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg e)
    have id : Y=(e:ℝ)*log 2 := by simp [Y,levelY,log_pow]
    exact_mod_cast (show (64:ℝ)≤e by linarith only [pay,id,yL,Hbig])
  have xlog : (rootScale N/2)*Y≤log X := (le_div_iff₀ Yp).mp uL
  have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have xbig : log 2≤log X := by
    have p := mul_le_mul_of_nonneg_right (show 100000/2≤rootScale N/2 by linarith only [aBig]) Yp.le
    linarith only [p,xlog,yL,Hbig,l2]
  obtain ⟨x0,xl,xu⟩ := floorExpLog xbig
  rw [exp_log X0] at x0 xl xu
  let x := ⌊X⌋₊
  let u' := log (x:ℝ)/Y
  have u'lo : rootScale N≤10*u' := by
    change rootScale N≤10*(log (x:ℝ)/Y)
    rw [←mul_div_assoc,le_div_iff₀ Yp]
    have p := mul_le_mul_of_nonneg_right (show 1000/2≤Y by linarith only [Hbig,yL])
      ap.le
    linarith only [p,xlog,xl,l2,aBig]
  have u'le : u'≤u := div_le_div_of_nonneg_right xu Yp.le
  have u'hi : u'≤(289/100:ℝ)*rootScale N := u'le.trans (uU.trans (by linarith only [ap]))
  have hcut : (9/10:ℝ)*H N≤Y := by
    by_cases enough : (9/10:ℝ)*H N≤Y
    · exact enough
    have low := mul_le_mul_of_nonneg_left VL (show (0:ℝ)≤7/10 by norm_num)
    have Wt : 100000000*H N≤workScale N := mul_le_mul_of_nonneg_right aBig Hp.le
    linarith only [low,Wt,YL,Hp]
  have xP : 0<(x:ℝ) := Nat.cast_pos.mpr x0
  have ID : (x:ℝ)=exp (u'*Y) := by dsimp only [u']; rw [div_mul_cancel₀ _ Yp.ne',exp_log xP]
  have strong := smooth e x u' e64 x0 u'lo u'hi hcut upperY ID (3/2)
    (by norm_num) (by norm_num) (u'le.trans (by simpa only [mul_comm (3/2:ℝ)] using uD))
  rw [neg_mul] at strong
  have floorRatio : SmoothRatios.Ψ (2^e) x/(x:ℝ) =
      SmoothRatios.Ψ (2^e) X/(x:ℝ) := by simp [SmoothRatios.Ψ,x]
  rw [floorRatio] at strong
  have halfX : X/2≤(x:ℝ) := by
    have xr := (log_le_log_iff (by norm_num : (0:ℝ)<2) X0).mp xbig
    linarith only [Nat.lt_floor_add_one X,xr]
  have raw := (mul_le_mul_of_nonneg_left halfX (exp_pos _).le).trans ((le_div_iff₀ xP).mp strong)
  have divided : exp (-((delta_10*(3/2)/3+1/100)*H N))/2 ≤
      SmoothRatios.Ψ (2^e) X/X := by
    apply (le_div_iff₀ X0).mpr
    exact (le_of_eq (by ring)).trans raw
  have loss : exp (-(42/100:ℝ)*H N)≤exp (-((delta_10*(3/2)/3+1/100)*H N))/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have same : exp (-(42/100:ℝ)*H N)*2 = exp (-(42/100:ℝ)*H N+log 2) := by
      rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]
    rw [same]
    apply exp_le_exp.mpr
    norm_num [delta_10]
    linarith only [Hbig,l2]
  have weak : 4*exp (-H N)≤exp (-(42/100:ℝ)*H N) := by
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_add]
    exact exp_le_exp.mpr (by linarith only [lg,Hbig])
  refine ⟨ul,uh,upperY.trans ?_,loss.trans divided,weak.trans (loss.trans divided),spec fl fp⟩
  linarith only [Wp]

theorem density (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (e : ℕ) (X logV h : ℝ),
    let d : ℝ := ActualFieldDegree.degree delta_10 N
    let Y := levelY e
    let u := log X/Y
    let f := smallWidth N.size ⌈u⌉₊
    0<X → 0<h → H N≤2*Y → logV≤workScale N → workScale N/300≤logV →
    (7/10:ℝ)*logV≤Y → Y≤logV →
    (d-1)*(logV-log 2)≤log X → log X≤(d-1)*logV+4*workScale N → log h≤2*workScale N →
    rootScale N/10≤u ∧ u≤3*rootScale N ∧ Y≤20*workScale N ∧
    exp (-(42/100:ℝ)*H N)≤SmoothRatios.Ψ (2^e) X/X ∧
    4*exp (-H N)≤SmoothRatios.Ψ (2^e) X/X ∧
    (workScale N+rootScale N*Y)/20≤15*log X-33*log (h/f) := by
  filter_upwards [density_cropped rh,workTop.eventually_ge_atTop 0] with N law W0
  intro e X logV h d Y u f X0 h0 hY logHi logLo yLo yHi lower upper hcap
  exact law e X logV h X0 h0 hY logHi logLo yLo yHi
    ((sub_le_self _ (mul_nonneg (by norm_num) W0)).trans lower) upper hcap

end Wave3GMainRoutedDensity

#print axioms Wave3GMainRoutedDensity.density

#print axioms Wave3GMainRoutedDensity.density_cropped
