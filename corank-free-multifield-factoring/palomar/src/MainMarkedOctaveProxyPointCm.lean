/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedNearPhysicalCm
public import MainMarkedCroppedAxisCm
public import MainMarkedOctaveReferenceCm
public import Wave3GMainRetimedCenter
public import Wave3GMainRetimedTypical
public import Wave3GMainRetimedScalarTape
public import OriginalMainProxyConcentration
public import Wave3GMainRetimedPairAt
public import Batteries.Tactic.OpenPrivate
import all OriginalMainProxyConcentration
import all MainHybridLevelGapCm

@[expose] public section

/-! The one-axis proxy and its high moments on the actual marked
retimed resident tape, at the actual parent octave. -/
noncomputable section
namespace MainMarkedOctaveProxyPointCm

open Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthIncomingPublic (BaseFamily)
open FifthWindowCase (topBits timeBits boxBits)
open FifthHighBoxes (E)
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open Wave3GPrivateTenMainInputs (degree width top sigma fieldHeight sigma_pos)
open Wave3GMainRetimedFarPair (score)
open Wave3GMainRetimedSite (siteOf radius)
open MainRetimedMarkedReserveCm (step theta)
open MainRetimedCutRecurrenceCm (stop)
open OriginalMainProxyConcentration (order error cap)
open OriginalMainProxyMoment (rootMeanAdd rootMeanScale)
open OriginalUniformBandMix (rootMeanMono rootMeanConst)
open OriginalSignedRootTape (finiteMass finiteMean)
open PhysicalPointTest OriginalMainCalibration OriginalUniformSignedScales
open FifthChildPointCase (value)
open private time_large from MainHybridLevelGapCm
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 8500000

theorem point (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, ∀ {n q y Q r : ℕ} [Fact q.Prime] (e P₀ : ℕ) (fast : Bool),
      let e' := step N B e fast
      let Y := E e'
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → 2<q → q≤2^e → stop N < e → e≤topBits N →
      (968/1000:ℝ)*H N≤Y → Y≤workScale N → Y≤log (V:ℝ) → E e≤workScale N →
      ∀ lo : 2^e'≤P₀, ∀ hi : 2*P₀≤2^e,
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b) {v : ℕ×ℕ}
        (pv : PointData q y M V Q r s v),
      let f := family.form Q r
      let h := (siteOf pv).h
      let X := radius B N n q h v
      let o : Mode e e' 1 zero_lt_one := .octave P₀ (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      let d := ref o.ask ⌊X⌋₊ h
      let T := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let G := fun x => score N n e' h X o.ask (value q Q r f v x)
      let U := fun x => (test o.ask).read (value q Q r f v x)-G x
      0<finiteMass N.size (sigma N B) T ∧ 0<d ∧
      (∀ x, |G x|≤1 ∧ 0≤U x ∧ U x≤exp (9000*L N)*d) ∧
      ∀ k≤order N, finiteMean N.size (sigma N B) T (fun x => |U x/d-1|^k)≤2*(error N)^k := by
  let δ := Wave3GPrivateTenMainInputs.δ
  have δp : 0<δ := by norm_num [δ,Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [MainMarkedNearPhysicalCm.continuation bp,MainMarkedPairSpectralCm.lower_axis bp,
    MainRetimedMarkedAxisCm.continuation bp,MainMarkedCroppedAxisCm.cells rh,Wave3GMainRetimedCenter.centered bp,
    Wave3GMainRetimedProxy.cap rh 1 zero_lt_one,Wave3GMainRetimedTypical.typical rh grh 1 zero_lt_one,
    Wave3GMainRetimedScalarTape.marked,OriginalMainProxyConcentration.reserve,OriginalMainProxyRadial.sizePrice,
    (ActualFieldDegree.scale δp).1.eventually (Iio_mem_nhds (show δ<(819/1000:ℝ) by norm_num [δ,Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000,time_large,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,Ltop.eventually_ge_atTop 1,IntegerInputScales.schedule 2,geometry,
    MainMarkedOctaveReferenceCm.lower rh (Link1AcceptedClosure.production_character_grh grh)]
    with N spectral lower upper cropped center proxy typical exceptions reserve size dim scale time large big length scales geo reference
  intro n q y Q r prime e P₀ fast e' Y M V deg q2 qcap later topo Ylow Yhigh YV Ehi lo hi hQ hr s adm b family v pv
    f h X o d T G U
  let pt := siteOf pv
  have qp : 0<q := prime.out.pos
  have pp : 0<P₀ := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo
  have plim : P₀≤2^e := by omega
  have qTop := qcap.trans (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) topo)
  have den : 0<v.2 := (Nat.zero_le _).trans_lt pv.below
  have yEq : levelY e'=Y := by simp [levelY,Y,E,log_pow]
  have Hp : 0<H N := by linarith only [time]
  have Rp : 0<rootScale N := by linarith only [scale]
  have Yp : 0<Y := by linarith only [Ylow,time]
  have YL : (24/25:ℝ)*H N≤Y := (mul_le_mul_of_nonneg_right (by norm_num : (24/25:ℝ)≤968/1000) Hp.le).trans Ylow
  have eLog : E e≤7*Y := MainMarkedPairSpectralCm.parent_ratio B e fast later ((by decide : 1000≤10000).trans large)
  have pLog (p : ℕ) (pos : 0<p) (cap : p≤2^e) : log (p:ℝ)≤7*Y :=
    ((log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr cap)).trans_eq (by simp [E,log_pow])).trans eLog
  have V0 : 0<(V:ℝ) := Nat.cast_pos.mpr (den.trans_le pt.right)
  have Vtop : V≤Wave3GPrivateTenMainInputs.width N B (top N) := by
    unfold V top Wave3GPrivateTenMainInputs.width boxBits
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    have m := Nat.mul_le_mul_left 5001 topo
    omega
  have qV : q≤V^2 := by
    have m := FifthWindowCase.widthMargin e (Wave3GPrivateTenMainInputs.base N B)
    have exponent : e≤2*boxBits e (Wave3GPrivateTenMainInputs.base N B) := by omega
    unfold V Wave3GPrivateTenMainInputs.width
    rw [←pow_mul,Nat.mul_comm _ 2]
    exact qcap.trans (Nat.pow_le_pow_right (by decide) exponent)
  have volume : ((1:ℕ):ℝ)/1≤8*(V:ℝ)^2/q := by
    have vc : (q:ℝ)≤(V:ℝ)^2 := by exact_mod_cast qV
    have r := (one_le_div (Nat.cast_pos.mpr qp)).mpr vc
    rw [Nat.cast_one,one_div_one]
    have expanded : (V:ℝ)^2/q≤8*((V:ℝ)^2/q) :=
      le_mul_of_one_le_left (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    exact r.trans (expanded.trans_eq (by ring))
  have phys := spectral (n+2) e q h 1 P₀ fast 1 deg later topo Ylow YV qp qcap pp plim
    pt.pos (by decide) (by norm_num) le_rfl pt.low pt.high volume v den pt.left pt.right
  have spec : (workScale N+rootScale N*Y)/10≤15*log X-33*log (h:ℝ)-15*log (P₀:ℝ) := by
    have m := phys.2.2.2
    change (workScale N+rootScale N*Y)/10≤15*log X-33*log (((h*1:ℕ):ℝ)/1)-15*log (P₀:ℝ) at m
    simpa only [Nat.mul_one,div_one] using m
  obtain ⟨Xp,Xhi⟩ := upper (n+2) e q h deg later qp pt.pos pt.high v den pv.below.le pt.right fast
  change 0<X at Xp
  change log X≤((n+2:ℕ):ℝ)*theta fast*Y at Xhi
  rw [deg] at Xhi
  have Xlo := lower (n+2) q h V deg qp pt.pos pt.low v den pt.left pt.right
  change (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ)≤log X at Xlo
  have h0 := mul_le_mul_of_nonneg_left YV Rp.le
  have bigY := mul_le_mul_of_nonneg_right scale Yp.le
  have Wp : 0<workScale N := mul_pos Rp Hp
  have Xratio : rootScale N/5*Y≤log X := by linarith only [Xlo,h0,bigY,pLog q qp qcap,Wp.le,Yp.le]
  have ax := cropped e e' fast X Xp ((mul_le_mul_of_nonneg_right (by norm_num : (9/10:ℝ)≤968/1000) Hp.le).trans Ylow)
    Yhigh eLog Xratio Xhi
  have crop : 4≤X/(((2^e':ℕ):ℝ)^(256:ℝ)) := by
    have y0 : 0<((2^e':ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    apply (log_le_log_iff (by norm_num : (0:ℝ)<4) (div_pos Xp (rpow_pos_of_pos y0 _))).mp
    rw [log_div Xp.ne' (rpow_pos_of_pos y0 _).ne',log_rpow y0]
    rw [show log ((2^e':ℕ):ℝ)=Y by simp [Y,E,log_pow]]
    linarith only [Xratio,bigY,Ylow,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have spectralWidth : (L N)^16≤log X := by
    have t := scales.2.2.2.2.2.2.1
    have z := mul_le_mul_of_nonneg_right (show (1000000:ℝ)≤rootScale N by exact scale) Yp.le
    linarith only [t,z,Ylow,Xratio,Hp.le]
  have dU : ((n+2:ℕ):ℝ)≤2048*rootScale N := by
    rw [deg]
    have d := ((div_lt_iff₀ Rp).mp dim).le
    change (degree N:ℝ)≤(819/1000:ℝ)*rootScale N at d
    linarith only [d,Rp.le]
  have ask := (show PhysicalProgressionMargin.parent (test o.ask)=P₀ by rfl)
  have spec' : (workScale N+rootScale N*levelY e')/10≤
      15*log X-33*log (h:ℝ)-15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) := by
    rw [yEq,ask]
    exact spec
  have law := typical n e e' h X o pt.pos phys.1 Xp (by exact_mod_cast dU)
    (yEq.symm ▸ YL) (yEq.symm ▸ Yhigh) spectralWidth (by simpa only [yEq] using pLog) spec' ax
  have X13 : 13≤⌊X⌋₊ := by
    apply Nat.le_floor
    apply (log_le_log_iff (by norm_num : (0:ℝ)<13) Xp).mp
    linarith only [Xratio,bigY,Ylow,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
  have dL : 0<d := (exp_pos _).trans_le (reference e e' P₀ h X
    ((by norm_num : (2:ℝ)≤13).trans ((Nat.le_floor_iff Xp.le).mp X13)) pt.pos phys.1 (yEq.symm ▸ YL) Ehi ax lo hi)
  have poly : 2*(h.size:ℝ)*exp (4+32*257*L N)≤exp (9000*L N) := by
    have K := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.size_le_size phys.1)).trans size)
      (exp_pos (4+32*257*L N)).le
    rw [mul_assoc 2]
    apply (mul_le_mul_of_nonneg_left K (by norm_num : (0:ℝ)≤2)).trans
    rw [←exp_add,←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
    apply exp_le_exp.mpr
    linarith only [length,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have envelope (x : Fin (n+2)→ℤ) : |G x|≤1 ∧ 0≤U x ∧ U x≤exp (9000*L N)*d := by
    have pay := proxy n e e' h X o pt.pos Xp (yEq.symm ▸ YL) (yEq.symm ▸ Yhigh) crop ax (value q Q r f v x)
    exact ⟨pay.1,pay.2.1,pay.2.2.trans (mul_le_mul_of_nonneg_right poly dL.le)⟩
  let root := FifthChildAnyModulus.scalarRoot f q2 adm pv
  let W₀ := PhysicalScalarException.width root (FifthSourceIdealPair.scalarWidth n v (sigma N B:ℝ))
  have rh₀ : root.h.natAbs=h := Wave3GMainRetimedSite.stepAbs Q r v
  have widthEq : 8*(N.size:ℝ)^11*W₀=X := by
    unfold W₀ PhysicalScalarException.width X radius PhysicalOuterSpan.axis FifthSourceIdealPair.scalarWidth
    rw [←Int.cast_abs,←Nat.cast_natAbs,rh₀,show root.q=(q:ℤ) from rfl,Int.cast_natCast,show n+2-1=n+1 by omega]
    ring
  have scalarMargin : workScale N/150≤log X-log (h:ℝ) := by
    have h0 := log_nonneg (Nat.one_le_cast.mpr pt.pos)
    linarith only [spec,h0,mul_nonneg Rp.le Yp.le,Wp.le,log_nonneg (Nat.one_le_cast.mpr pp)]
  have lc : |(root.F:ℝ)/root.q|≤X/2 := by
    change |(FieldIncidences.evaluation f v:ℝ)/(q:ℝ)|≤X/2
    exact center deg qp hQ hr family pv
  have bad := exceptions (B:=B) deg q2 qTop s adm f v pv (pt.right.trans Vtop)
  dsimp only at bad
  rw [widthEq,rh₀] at bad
  obtain ⟨mass,badMass⟩ := bad Xp scalarMargin lc
  refine ⟨mass,dL,envelope,?_⟩
  intro k kLe
  obtain ⟨cap1,paid⟩ := reserve k kLe
  have each (x : Fin (n+2)→ℤ) : |U x/d-1|^k≤(error N)^k+(cap N)^k*
      (if OriginalMainScalarTypical.bad N h X (value q Q r f v x) then 1 else 0) := by
    by_cases bad : OriginalMainScalarTypical.bad N h X (value q Q r f v x)
    · rw [ite_eq_left bad,mul_one]
      have den := envelope x
      have u0 := div_nonneg den.2.1 dL.le
      have ub := (div_le_iff₀ dL).mpr den.2.2
      have robust : |U x/d-1|≤cap N := abs_le.mpr (by
        constructor <;> linarith only [u0,ub,cap1,(exp_pos (9000*L N)).le])
      exact (pow_le_pow_left₀ (abs_nonneg _) robust k).trans (le_add_of_nonneg_left
        (pow_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) _))
    · rw [ite_eq_right bad,mul_zero,add_zero]
      have ok := law (value q Q r f v x) bad
      change |U x-d|≤error N*d at ok
      have tight : |U x/d-1|≤error N := by
        rw [show U x/d-1=(U x-d)/d by field_simp [dL.ne'],abs_div,abs_of_pos dL]
        exact (div_le_iff₀ dL).mpr ok
      exact pow_le_pow_left₀ (abs_nonneg _) tight k
  have t := rootMeanMono (sigma_pos B big) ((by decide : 0<64).trans_le big) T mass.le each
  rw [rootMeanAdd,rootMeanConst T mass,rootMeanScale] at t
  have h := (mul_le_mul_of_nonneg_left badMass (pow_nonneg (exp_pos (9001*L N)).le k)).trans paid
  change (cap N)^k*finiteMean N.size (sigma N B) T (fun x =>
    if OriginalMainScalarTypical.bad N (siteOf pv).h X (value q Q r f v x) then 1 else 0)≤(error N)^k at h
  linarith only [t,h]

end MainMarkedOctaveProxyPointCm

#print axioms MainMarkedOctaveProxyPointCm.point
