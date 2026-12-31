/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorAxes
public import Wave3GMainFloorOuterComparison

@[expose] public section

noncomputable section
namespace Wave3GMainFloorRef

open Filter Real IntegerInputScales FifthOwnRationalPopulation FifthWindowCase FifthIncoming FifthChildAlgebra
open Wave3GPrivateTenMainInputs (base degree sigma sigma_pos)
open Wave3GMainRetimedSite (siteOf radius)
open OriginalUniformSignedScales
open TenScreenSchedule (A_10 delta_10)
open scoped Classical Topology

set_option maxRecDepth 17100
set_option maxHeartbeats 7000000

/-- The true reference at every candidate is comparable across the
actual last-active box, with the marked modulus held fixed. -/
theorem compare (rh : RiemannHypothesis) {B : ℚ} {w K : ℝ}
    (blo : A_10≤(B:ℝ)) (bhi : (B:ℝ)≤24/25)
    (wlo : (B:ℝ)+9/1000≤w) (whi : w≤(B:ℝ)+13/1000) (K0 : 0≤K)
    (V : ℕ→ℕ) (vscale : Tendsto (fun N=>log (V N:ℝ)/H N) atTop (𝓝 w)) :
    ∀ᶠ N : ℕ in atTop,∀ {n q y Q r : ℕ},n+2=degree N → 0<q → log (q:ℝ)≤K*H N →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    let e := base N B
    ∀ {s : ZMod q} {v w : ℕ×ℕ} (pv : PointData q y M (V N) Q r s v)
      (pw : PointData q y M (V N) Q r s w),
    let X := radius B N n q (siteOf pv).h v
    let X' := radius B N n q (siteOf pw).h w
    FixedContentBand.dens e ⌊X'⌋₊ 1≤exp (160*8192+1)*FixedContentBand.dens e ⌊X⌋₊ 1 := by
  have dp : 0<delta_10 := by norm_num [delta_10]
  filter_upwards [Wave3GMainFloorAxes.axes rh blo bhi wlo whi K0 V vscale,
    Wave3GMainFloorOuterComparison.compare rh 8192 (by norm_num),
    (ActualFieldDegree.scale dp).1.eventually (gt_mem_nhds (by norm_num [delta_10] : delta_10<1)),
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,scaleTop.eventually_ge_atTop 1,
    geometry,timeTop.eventually_gt_atTop 0] with N axes compare slim large a1 geo Hp
  intro n q y Q r deg qp qlog M e s v w pv pw X X'
  let a := siteOf pv
  let b := siteOf pw
  let c : ℝ := 8*(N.size:ℝ)^11*(sigma N B:ℝ)/(q:ℝ)
  have vp : 0<V N := (Nat.zero_le _).trans_lt (pv.below.trans_le a.right)
  have mp : 0<M := Nat.pos_of_mul_pos_right (a.pos.trans_le a.high)
  have cp : 0<c := div_pos (mul_pos (mul_pos (by norm_num)
    (pow_pos (Nat.cast_pos.mpr (by omega : 0<N.size)) _)) (Nat.cast_pos.mpr (sigma_pos B large)))
    (Nat.cast_pos.mpr qp)
  have rp : 0<rootScale N := by linarith only [a1]
  have dU : ((n+2:ℕ):ℝ)≤2048*rootScale N := by
    rw [deg]
    exact ((div_lt_one rp).mp slim).le.trans (by linarith only [a1])
  obtain ⟨yL,yU,_,_,_,x0,x13,_,_,ax,_⟩ := axes n q a.h v deg qp a.pos vp qlog a.low a.high a.left a.right pv.below.le
  obtain ⟨_,_,_,_,_,x'0,x'13,_,_,ax',_⟩ := axes n q b.h w deg qp b.pos vp qlog b.low b.high b.left b.right pw.below.le
  have eq : PhysicalOuterSpan.axis (n+2) c a.h a.b a.t=X := rfl
  have eq' : PhysicalOuterSpan.axis (n+2) c b.h b.b b.t=X' := rfl
  have xF : 0<⌊X⌋₊ := (by decide : 0<13).trans_le x13
  have x'F : 0<⌊X'⌋₊ := (by decide : 0<13).trans_le x'13
  have xTop := ax.outer 1 (by decide) (Nat.pow_pos (by decide))
  have diff := PhysicalOuterSpan.box (p:=1) (p':=1) a1 (by omega : 0<n+2) dU cp
    (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr vp) a.low (by exact_mod_cast a.high) b.low
    (by exact_mod_cast b.high) a.left (Nat.cast_le.mpr a.right) b.left (Nat.cast_le.mpr b.right) a.t0 a.t1 b.t0 b.t1
    (by decide) (by decide) (by decide) (by decide) (eq.symm ▸ xF) (eq'.symm ▸ x'F)
  rw [eq,eq'] at diff
  have Hwork : H N≤workScale N := le_mul_of_one_le_left Hp.le (one_le_rpow geo.1 (by norm_num))
  exact compare e ⌊X⌋₊ ⌊X'⌋₊ 1 1 (by decide) xF (by decide) x'F xTop.1 xTop.2 yL (yU.trans Hwork) diff

end Wave3GMainFloorRef

#print axioms Wave3GMainFloorRef.compare
