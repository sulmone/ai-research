/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorEndpoint
public import Wave3GMainRetimedStop
public import Wave3GMainRetimedSite
public import AuxiliaryUniformDensity
import all AuxiliaryUniformDensity

@[expose] public section

noncomputable section
namespace Wave3GMainFloorAxes

open Filter Real IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open AuxiliaryPrintedEndpoint AuxiliaryPrintedScales
open OriginalUniformSignedScales TenScreenSchedule
open Wave3GPrivateTenMainInputs (base degree sigma)
open Wave3GMainTerminalRoom (mainNoiseRate)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Classical Topology

set_option maxRecDepth 17800
set_option maxHeartbeats 10100000

/-- At the last active Main level the search width need only have
the prescribed logarithmic limit. The smooth bound is the exact
retimed base cutoff throughout the native radial grid. -/
theorem axes (rh : RiemannHypothesis) {B : ℚ} {w K : ℝ}
    (blo : A_10≤(B:ℝ)) (bhi : (B:ℝ)≤24/25)
    (wlo : (B:ℝ)+9/1000≤w) (whi : w≤(B:ℝ)+13/1000) (K0 : 0≤K)
    (V : ℕ→ℕ) (vscale : Tendsto (fun N=>log (V N:ℝ)/H N) atTop (𝓝 w)) :
    ∀ᶠ N : ℕ in atTop,∀ (n q h : ℕ) (v : ℕ×ℕ),
    n+2=degree N → 0<q → 0<h → 0<V N → log (q:ℝ)≤K*H N →
    (Wave3GPrivateTenMainInputs.fieldHeight N:ℝ)*(V N:ℝ)/8≤h →
    h≤Wave3GPrivateTenMainInputs.fieldHeight N*V N →
    (V N:ℝ)/2≤v.2 → v.2≤V N → v.1≤v.2 →
    let e := base N B
    let Y := levelY e
    let X := Wave3GMainRetimedSite.radius B N n q h v
    (47/50:ℝ)*H N≤Y ∧ Y≤H N ∧
    (27041/10000:ℝ)*workScale N≤log X ∧ log X≤(273/100:ℝ)*workScale N ∧
    log (h:ℝ)≤(12226/10000:ℝ)*workScale N ∧
    0<X ∧ 13≤⌊X⌋₊ ∧ (L N)^16≤log X ∧ 4≤X/(((2^e:ℕ):ℝ)^(256:ℝ)) ∧
    AxisBounds N e e X ∧
    exp (-(957/1000:ℝ)*H N)≤FixedContentBand.dens e ⌊X⌋₊ 1 ∧
    exp (-(((1/delta_10+delta_10*w+mainNoiseRate)/(3*(B:ℝ))+1/1000)*H N))≤
      FixedContentBand.dens e ⌊X⌋₊ 1 := by
  let δ := delta_10
  let Y := fun N => levelY (base N B)
  let α := 1/δ+δ*w+mainNoiseRate
  have dp : 0<δ := by norm_num [δ,delta_10]
  have bp : (0:ℝ)<B := (by norm_num [A_10] : 0<A_10).trans_le blo
  have αlow : (27041/10000:ℝ)<α := by
    unfold α δ
    norm_num [A_10,delta_10,mainNoiseRate] at blo wlo ⊢
    linarith only [blo,wlo]
  have αhigh : α<(272/100:ℝ) := by
    unfold α δ
    norm_num [delta_10,mainNoiseRate] at ⊢
    linarith only [bhi,whi]
  have αpos : 0<α := (by norm_num : (0:ℝ)<27041/10000).trans αlow
  have Yscale : Tendsto (fun N=>Y N/H N) atTop (𝓝 (B:ℝ)) := by
    apply (LatePrivateCutoffs.units_limit bp).congr
    intro N
    unfold Y levelY
    rw [Wave3GMainRetimedStop.cutoff]
  have Noise := Wave3GMainNoiseLimit.noise_scale bp
  let shift := fun N=>log (sigma N B:ℝ)-log (noise N:ℝ)
  have shiftScale : Tendsto (fun N=>shift N/workScale N) atTop (𝓝 mainNoiseRate) := by
    simpa only [shift,sub_div,sub_zero] using Noise.sub noiseCost
  have centerScale : Tendsto (fun N=>Wave3GMainFloorEndpoint.center δ (V N) N/workScale N)
      atTop (𝓝 (1/δ+δ*w)) := by
    apply ((heightScale δ dp).add ((ActualFieldDegree.scale dp).1.mul vscale)).congr
    intro N
    change log (height δ N:ℝ)/workScale N+
      ((ActualFieldDegree.degree δ N:ℝ)/rootScale N)*(log (V N:ℝ)/H N)=_
    dsimp only [Wave3GMainFloorEndpoint.center,workScale]
    ring
  let C := fun N=>Wave3GMainFloorEndpoint.center δ (V N) N+shift N
  have cScale : Tendsto (fun N=>C N/workScale N) atTop (𝓝 α) := by
    simpa only [C,add_div,α] using centerScale.add shiftScale
  let lo := fun N=>C N-cost δ K N
  let hi := fun N=>C N+cost δ K N
  have lower : Tendsto (fun N=>lo N/workScale N) atTop (𝓝 α) := by
    simpa only [lo,sub_div,sub_zero] using cScale.sub (costScale δ K dp)
  have upper : Tendsto (fun N=>hi N/workScale N) atTop (𝓝 α) := by
    simpa only [hi,add_div,add_zero] using cScale.add (costScale δ K dp)
  have Ysmall : Tendsto (fun N=>Y N/workScale N) atTop (𝓝 0) := by
    have h := Yscale.mul AuxiliaryPrintedEndpoint.timeFraction
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [timeTop.eventually_gt_atTop 0] with N Hpos
    field_simp [Hpos.ne']
  let low := fun N=>lo N-(log 2+257*Y N)
  have lowScale : Tendsto (fun N=>low N/workScale N) atTop (𝓝 α) := by
    have a := workTop.inv_tendsto_atTop.const_mul (log 2)
    have b := a.add (Ysmall.const_mul 257)
    rw [mul_zero,mul_zero,zero_add] at b
    apply (by simpa only [sub_zero,Pi.inv_apply] using lower.sub b :
      Tendsto (fun N=>lo N/workScale N-(log 2*(workScale N)⁻¹+257*(Y N/workScale N))) atTop (𝓝 α)).congr
    intro N
    unfold low
    ring
  have Ylo : (47/50:ℝ)<B := (by norm_num [A_10] : (47/50:ℝ)<A_10).trans_le blo
  have Yhi : (B:ℝ)<1 := bhi.trans_lt (by norm_num)
  have hlim : Tendsto (fun N=>(log (height δ N:ℝ)+log (V N:ℝ))/workScale N)
      atTop (𝓝 (1/δ)) := by
    have small := vscale.mul AuxiliaryPrintedEndpoint.timeFraction
    rw [mul_zero] at small
    have small' : Tendsto (fun N=>log (V N:ℝ)/workScale N) atTop (𝓝 0) := by
      apply small.congr'
      filter_upwards [timeTop.eventually_gt_atTop 0] with N Hp
      field_simp [Hp.ne']
    simpa only [add_div,add_zero] using (heightScale δ dp).add small'
  have hhi : 1/δ<(12226/10000:ℝ) := by norm_num [δ,delta_10]
  have loss : α/(3*(B:ℝ))+(1/1000:ℝ)≤957/1000 := by
    have q : α/(3*(B:ℝ))≤956/1000 := (div_le_iff₀ (mul_pos (by norm_num) bp)).mpr (by
      norm_num [A_10] at blo
      linarith only [αhigh,blo])
    linarith only [q]
  filter_upwards [lower.eventually (lt_mem_nhds αlow),upper.eventually (gt_mem_nhds αhigh),
    Yscale.eventually (lt_mem_nhds Ylo),Yscale.eventually (gt_mem_nhds Yhi),
    hlim.eventually (gt_mem_nhds hhi),workTop.eventually_ge_atTop 10000,
    timeTop.eventually_ge_atTop 1000,scaleTop.eventually_ge_atTop 100000,geometry,
    IntegerInputScales.schedule 2,eventually_gt_atTop (0:ℕ),
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_gt_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    AuxiliaryUniformDensity.density rh α B (1/1000) αpos bp (by norm_num) low hi (fun N=>base N B)
      lowScale upper Yscale]
    with N lower upper yL yU hlog Wbig Hbig rBig geo sched Np Mp large dens
  intro n q h v deg qp hp vp qlog hLo hHi bLo bHi ab e Y₀ X
  have Hpos : 0<H N := by linarith only [Hbig]
  have Wp : 0<workScale N := by linarith only [Wbig]
  have rr : 0<rootScale N := by linarith only [rBig]
  have ylo : (47/50:ℝ)*H N≤Y₀ := ((lt_div_iff₀ Hpos).mp yL).le
  have yhi : Y₀≤H N := by simpa only [one_mul] using ((div_lt_one Hpos).mp yU).le
  have yp : 0<Y₀ := (mul_pos (by norm_num) Hpos).trans_le ylo
  have hhi' : log (h:ℝ)≤(12226/10000:ℝ)*workScale N := by
    have d := log_le_log (Nat.cast_pos.mpr hp) (show (h:ℝ)≤(height δ N:ℝ)*(V N:ℝ) by exact_mod_cast hHi)
    rw [log_mul (Nat.cast_pos.mpr Mp : (0:ℝ)<height δ N).ne' (Nat.cast_pos.mpr vp : (0:ℝ)<V N).ne'] at d
    exact d.trans ((div_lt_iff₀ Wp).mp hlog).le
  have t0 : 0≤(v.1:ℝ)/v.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have t1 : (v.1:ℝ)/v.2≤1 := (div_le_one ((half_pos (Nat.cast_pos.mpr vp)).trans_le bLo)).mpr (Nat.cast_le.mpr ab)
  let X₀ := outer δ N q h v.2 ((v.1:ℝ)/v.2)
  obtain ⟨xp,bound⟩ := Wave3GMainFloorEndpoint.endpoint (δ:=δ) Np Mp qp (by decide : 0<1)
    hp vp hLo (by exact_mod_cast hHi) bLo bHi t0 t1 qlog
    (by simpa only [Nat.cast_one,log_one] using mul_nonneg K0 Hpos.le)
  simp only [Nat.cast_one,div_one] at xp bound
  have eq : X=X₀*((sigma N B:ℝ)/noise N) := by
    unfold X Wave3GMainRetimedSite.radius PhysicalOuterSpan.axis X₀ outer
    have n0 : (noise N:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    have dn : n+2=ActualFieldDegree.degree δ N := deg
    rw [←dn]
    field_simp [n0]
  have σp : (0:ℝ)<sigma N B := Nat.cast_pos.mpr (Wave3GPrivateTenMainInputs.sigma_pos B large)
  have noiseP : (0:ℝ)<noise N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Xp : 0<X := eq ▸ mul_pos xp (div_pos σp noiseP)
  have xl : lo N≤log X := by
    rw [eq,log_mul xp.ne' (div_pos σp noiseP).ne',log_div σp.ne' noiseP.ne']
    dsimp only [lo,C,shift]
    linarith only [(abs_le.mp bound).1]
  have xu : log X≤hi N := by
    rw [eq,log_mul xp.ne' (div_pos σp noiseP).ne',log_div σp.ne' noiseP.ne']
    dsimp only [hi,C,shift]
    linarith only [(abs_le.mp bound).2]
  have lHard : (27041/10000:ℝ)*workScale N≤log X :=
    ((lt_div_iff₀ Wp).mp lower).le.trans xl
  have uHard : log X≤(273/100:ℝ)*workScale N :=
    xu.trans (((div_lt_iff₀ Wp).mp upper).le.trans (by linarith only [Wbig]))
  have floor : 13≤⌊X⌋₊ := by
    apply Nat.le_floor
    apply (log_le_log_iff (by norm_num : (0:ℝ)<13) Xp).mp
    linarith only [lHard,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
  have volumePrice := mul_le_mul_of_nonneg_right rBig Hpos.le
  change 100000*H N≤workScale N at volumePrice
  have logWidth : (L N)^16≤log X := by linarith only [sched.2.2.2.2.2.2.1,lHard,volumePrice,Hpos]
  let y : ℝ := ((2^e:ℕ):ℝ)
  have y0 : 0<y := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have room : 4≤X/y^(256:ℝ) := by
    apply (log_le_log_iff (by norm_num : (0:ℝ)<4) (div_pos Xp (rpow_pos_of_pos y0 _))).mp
    rw [log_div Xp.ne' (rpow_pos_of_pos y0 _).ne',log_rpow y0]
    change log 4≤log X-256*Y₀
    linarith only [lHard,volumePrice,Hbig,yhi,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have site (x p : ℕ) (pp : 0<p) (pE : p≤2^e)
      (near : X/(2*y^(256:ℝ))≤(x:ℝ)) (far : (x:ℝ)≤X) :
      0<x ∧ p≤x ∧ rootScale N≤10*FixedContentBand.index e x p ∧
      FixedContentBand.index e x p≤3*rootScale N ∧ exp (-(957/1000:ℝ)*H N)≤FixedContentBand.dens e x p ∧
      exp (-((α/(3*(B:ℝ))+1/1000)*H N))≤FixedContentBand.dens e x p := by
    have x0 : (0:ℝ)<x := (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos y0 _))).trans_le near
    have p0 : (0:ℝ)<p := Nat.cast_pos.mpr pp
    have p1 : (1:ℝ)≤p := Nat.one_le_cast.mpr pp
    have pu : log (p:ℝ)≤Y₀ := log_le_log p0 (Nat.cast_le.mpr pE)
    have z0 : 0<(x:ℝ)/p := div_pos x0 p0
    have l := log_le_log (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos y0 _))) near
    rw [log_div Xp.ne' (by positivity),log_mul (by norm_num) (rpow_pos_of_pos y0 _).ne',log_rpow y0] at l
    have u := log_le_log x0 far
    have divLog : log ((x:ℝ)/p)=log (x:ℝ)-log (p:ℝ) := log_div x0.ne' p0.ne'
    have xlo : low N≤log ((x:ℝ)/p) := by
      change log X-(log 2+256*Y₀)≤log (x:ℝ) at l
      unfold low
      change _-(log 2+257*Y₀)≤_
      linarith only [l,xl,pu,divLog]
    have xhi : log ((x:ℝ)/p)≤hi N := by linarith only [u,xu,divLog,log_nonneg p1]
    have xlo' : (269/100:ℝ)*workScale N≤log ((x:ℝ)/p) := by
      change log X-(log 2+256*Y₀)≤log (x:ℝ) at l
      linarith only [l,lHard,pu,divLog,volumePrice,yhi,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have xhi' : log ((x:ℝ)/p)≤(273/100:ℝ)*workScale N := by
      linarith only [u,uHard,divLog,log_nonneg p1]
    have uL : rootScale N≤10*FixedContentBand.index e x p := by
      change rootScale N≤10*(log ((x:ℝ)/p)/Y₀)
      rw [←mul_div_assoc,le_div_iff₀ yp]
      have a := mul_le_mul_of_nonneg_left yhi rr.le
      change rootScale N*Y₀≤workScale N at a
      linarith only [xlo',a,Wbig]
    have uU : FixedContentBand.index e x p≤3*rootScale N := by
      change log ((x:ℝ)/p)/Y₀≤3*rootScale N
      rw [div_le_iff₀ yp]
      have a := mul_le_mul_of_nonneg_left ylo rr.le
      have te : (47/50:ℝ)*workScale N≤rootScale N*Y₀ := by unfold workScale; nlinarith only [a]
      nlinarith only [xhi',te,Wbig]
    have pl : p≤x := by
      apply Nat.cast_le.mp ((one_le_div p0).mp _)
      apply (log_le_log_iff zero_lt_one z0).mp
      rw [log_one]
      linarith only [xlo',Wbig]
    have d := dens ((x:ℝ)/p) z0 xlo xhi
    have price : exp (-(957/1000:ℝ)*H N)≤exp (-((α/(3*(B:ℝ))+1/1000)*H N)) := by
      apply exp_le_exp.mpr
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right loss Hpos.le)
    exact ⟨Nat.cast_pos.mp x0,pl,uL,uU,price.trans d,d⟩
  have f2 : (2:ℝ)≤X := (by norm_num : (2:ℝ)≤13).trans ((Nat.le_floor_iff Xp.le).mp floor)
  have half : X/2≤(⌊X⌋₊:ℝ) := by linarith only [f2,Nat.lt_floor_add_one X]
  have lower' : X/(2*y^(256:ℝ))≤(⌊X⌋₊:ℝ) := by
    have y1 : 1≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have c := one_le_rpow y1 (by norm_num : (0:ℝ)≤256)
    exact (div_le_div_of_nonneg_left Xp.le (by norm_num : (0:ℝ)<2)
      (by linarith only [c] : (2:ℝ)≤2*y^(256:ℝ))).trans half
  have far := Nat.floor_le Xp.le
  have ax : AxisBounds N e e X := by
    constructor
    · intro p pp pc
      have h := site ⌊X⌋₊ p pp pc lower' far
      exact ⟨h.2.2.1,h.2.2.2.1⟩
    · intro x p pp pc near far
      obtain ⟨x0,pl,ul,uu,b,_⟩ := site x p pp pc near far
      exact ⟨x0,pl,ul,uu,(exp_le_exp.mpr (by linarith only [Hpos])).trans b⟩
  have density := (site ⌊X⌋₊ 1 (by decide) (Nat.pow_pos (by decide)) lower' far).2.2.2.2
  exact ⟨ylo,yhi,lHard,uHard,hhi',Xp,floor,logWidth,room,ax,density⟩

end Wave3GMainFloorAxes

#print axioms Wave3GMainFloorAxes.axes
