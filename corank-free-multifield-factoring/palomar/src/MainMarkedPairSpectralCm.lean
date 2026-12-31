/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainRetimedMarkedAxisCm
public import MainMarkedLevelGeometryCm
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm

@[expose] public section

/-! The physical divided width pays the far-pair spectral margin
after the common mark and determinant period are retained. -/
noncomputable section
namespace MainMarkedPairSpectralCm

open Real Filter IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open FifthWindowCase (timeBits boxBits)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (δ degree fieldHeight sigma sigma_pos)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedMarkedReserveCm (step theta width_reserve)
open MainRetimedMarkedAxisCm (axis)
open private box_bound from MainHybridLevelGapCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30500
set_option maxHeartbeats 7800000

theorem parent_ratio {N : ℕ} (B : ℚ) (e : ℕ) (fast : Bool) (above : stop N < e) (large : 1000≤timeBits N) :
    E e ≤ 7*E (step N B e fast) := by
  have room := width_reserve B e fast above large
  have box := box_bound e (base N B)
  have clear : (e:ℚ)≤7*step N B e fast := by
    cases fast <;> norm_num [theta] at room <;>
      linarith only [room,box,Nat.cast_nonneg (α:=ℚ) (timeBits N),Nat.cast_nonneg (α:=ℚ) (base N B)]
  have real : (e:ℝ)≤7*step N B e fast := by
    have lift := (Rat.cast_le (K:=ℝ)).mpr clear
    push_cast at lift
    exact lift
  unfold E
  nlinarith only [mul_le_mul_of_nonneg_right real (log_pos (by norm_num : (1:ℝ)<2)).le]

theorem lower_axis {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, ∀ d q h V : ℕ, d=degree N → 0<q → 0<h →
      (fieldHeight N:ℝ)*(V:ℝ)/8≤h →
      ∀ v : ℕ×ℕ, 0<v.2 → (V:ℝ)/2≤v.2 → v.2≤V →
      (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ) ≤
        log (axis N B d q h v) := by
  have dp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [Wave3GPrivateTenMainInputs.field_height_scale.eventually
      (Ioi_mem_nhds (by norm_num : (12224/10000:ℝ)<500/409)),
    (Wave3GMainNoiseLimit.noise_scale bp).eventually (Ioi_mem_nhds (by norm_num [Wave3GMainTerminalRoom.mainNoiseRate] :
      (6964/10000:ℝ)<Wave3GMainTerminalRoom.mainNoiseRate)),
    (ActualFieldDegree.scale dp).1.eventually (Ioo_mem_nhds
      (show (8179/10000:ℝ)<δ by norm_num [δ,TenScreenSchedule.delta_10])
      (show δ<(819/1000:ℝ) by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 100,timeTop.eventually_ge_atTop 10000,InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N height noise dim big time large
  intro d q h V dg qpos hpos hLow v den left right
  let W := workScale N
  let M := fieldHeight N
  let σ := sigma N B
  let t := (v.1:ℝ)/v.2
  let z := ‖EvaluationPlane.row d t‖
  let j := (N.size:ℝ)
  have Rp : 0<rootScale N := by linarith only [big]
  have Hp : 0<H N := by linarith only [time]
  have Wp : 0<W := mul_pos Rp Hp
  have dLo := ((lt_div_iff₀ Rp).mp dim.1).le
  have dHi := ((div_lt_iff₀ Rp).mp dim.2).le
  change (8179/10000:ℝ)*rootScale N≤degree N at dLo
  change (degree N:ℝ)≤(819/1000:ℝ)*rootScale N at dHi
  have dpos : 0<d := Nat.cast_pos.mp (show (0:ℝ)<d by rw [dg]; linarith only [dLo,big])
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hpos
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qpos
  have b0 : 0<(v.2:ℝ) := Nat.cast_pos.mpr den
  have V0 : 0<(V:ℝ) := Nat.cast_pos.mpr (den.trans_le right)
  have V1 : 1≤(V:ℝ) := Nat.one_le_cast.mpr (den.trans_le right)
  have M0 : 0<(M:ℝ) := by
    by_contra! neg
    have heightLow := (lt_div_iff₀ Wp).mp height
    change _<log (M:ℝ) at heightLow
    rw [le_antisymm neg (Nat.cast_nonneg _),log_zero] at heightLow
    linarith only [heightLow,Wp]
  have σ0 : 0<(σ:ℝ) := Nat.cast_pos.mpr (sigma_pos B large)
  have j0 : 0<j := Nat.cast_pos.mpr ((by decide : 0<64).trans_le large)
  have j1 : 1≤j := Nat.one_le_cast.mpr ((by decide : 1≤64).trans large)
  have z1 : 1≤z := FifthHighEndpoint.rowLower dpos t
  have z0 := zero_lt_one.trans_le z1
  have axisEq : axis N B d q h v=8*j^11*(σ/(q:ℝ))*(h:ℝ)*(v.2:ℝ)^(d-1)*z := by
    unfold axis PhysicalOuterSpan.axis
    dsimp only [j,σ,z,t]
    ring
  have axisLog : log (axis N B d q h v)=log 8+11*log j+log (σ:ℝ)-log (q:ℝ)+log (h:ℝ)+
      (d-1:ℕ)*log (v.2:ℝ)+log z := by
    rw [axisEq,log_mul (by positivity) z0.ne',log_mul (by positivity) (pow_ne_zero _ b0.ne'),
      log_mul (by positivity) h0.ne',log_mul (by positivity) (div_pos σ0 q0).ne',
      log_mul (by norm_num : (8:ℝ)≠0) (pow_ne_zero _ j0.ne'),log_div σ0.ne' q0.ne',log_pow,log_pow]
    ring
  have hl := log_le_log (show 0<(M:ℝ)*V/8 by positivity) hLow
  rw [log_div (by positivity) (by norm_num),log_mul M0.ne' V0.ne'] at hl
  have vl := log_le_log (half_pos V0) left
  rw [log_div V0.ne' (by norm_num)] at vl
  have vcost := mul_le_mul_of_nonneg_left vl (Nat.cast_nonneg (α:=ℝ) (d-1))
  have dc := mul_le_mul_of_nonneg_right dLo (log_nonneg V1)
  rw [←dg] at dc dHi
  have align : ((d-1:ℕ):ℝ)+1=d := by exact_mod_cast Nat.sub_add_cancel dpos
  have tiny : (d:ℝ)*log 2≤W/10000 := by
    have log2 : log 2≤1 := by
      simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have bigW := mul_le_mul_of_nonneg_left time Rp.le
    change rootScale N*10000≤W at bigW
    nlinarith only [dHi,bigW,mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) d),Rp.le]
  have Mb := ((lt_div_iff₀ Wp).mp height).le
  have σb := ((lt_div_iff₀ Wp).mp noise).le
  change (12224/10000:ℝ)*W≤log (M:ℝ) at Mb
  change (6964/10000:ℝ)*W≤log (σ:ℝ) at σb
  have aligned : ((d-1:ℕ):ℝ)*log (V:ℝ)+log (V:ℝ)=(d:ℝ)*log (V:ℝ) := by
    linear_combination log (V:ℝ)*align
  have dust := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le d 1) : ((d-1:ℕ):ℝ)≤d)
    (log_pos (by norm_num : (1:ℝ)<2)).le).trans tiny
  change (1915/1000:ℝ)*W+(8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ)≤log (axis N B d q h v)
  nlinarith only [axisLog,hl,vcost,dc,aligned,dust,Mb,σb,Wp.le,log_nonneg j1,log_nonneg z1]

theorem margin {N : ℕ} {Y V X h period q p : ℝ}
    (Rp : (1000000:ℝ)≤rootScale N) (Hp : 1000≤H N)
    (lowY : (968/1000:ℝ)*H N≤Y) (YV : Y≤V)
    (axis : (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*V-q≤X)
    (height : h≤(1223/1000:ℝ)*workScale N+V) (det : period≤2*V+3)
    (qcap : q≤7*Y) (pcap : p≤7*Y) :
    (workScale N+rootScale N*Y)/20 ≤ 15*X-33*(h+period)-15*p := by
  let R := rootScale N
  let W := workScale N
  have R0 : 0≤R := by dsimp only [R]; linarith only [Rp]
  have V0 : 0≤V := by linarith only [Hp,lowY,YV]
  have Y0 : 0≤Y := by linarith only [Hp,lowY]
  have Wbig : 1000000000≤W := by
    have a := mul_le_mul Rp Hp (by norm_num : (0:ℝ)≤1000) R0
    norm_num at a
    exact a
  have size := mul_le_mul_of_nonneg_left lowY R0
  change R*((968/1000:ℝ)*H N)≤R*Y at size
  have rW : R*((968/1000:ℝ)*H N)=(968/1000:ℝ)*W := by unfold W workScale; ring
  rw [rW] at size
  have t := mul_le_mul_of_nonneg_left YV R0
  have tiny := mul_le_mul_of_nonneg_right Rp V0
  change (1000000:ℝ)*V≤R*V at tiny
  change (W+R*Y)/20≤_
  change (1915/1000:ℝ)*W+(8179/10000:ℝ)*R*V-q≤X at axis
  change h≤(1223/1000:ℝ)*W+V at height
  nlinarith only [size,t,tiny,axis,height,det,qcap,pcap,YV,Wbig,Y0]

end MainMarkedPairSpectralCm

#print axioms MainMarkedPairSpectralCm.parent_ratio
#print axioms MainMarkedPairSpectralCm.lower_axis
#print axioms MainMarkedPairSpectralCm.margin
