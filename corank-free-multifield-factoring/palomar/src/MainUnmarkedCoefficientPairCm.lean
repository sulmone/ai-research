/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceDensityDriftCm
public import MainTenSourcePointBridgeCm
public import MainMarkedEarlyLevelCm
public import MainTenSourceAxisOneCm
public import Wave3GMainRetimedSite
public import Wave3GMainRetimedPairAt
public import Batteries.Tactic.OpenPrivate
import all Wave3GMainRetimedPairAt

@[expose] public section

/-! Transport the divided marked reference to the same unmarked
source box and pay the diagonal of the exact pooled coefficient moment. -/
noncomputable section
namespace MainUnmarkedCoefficientPairCm

open Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale mainRanges scaleTop timeTop)
open FifthWindowCase (topBits boxBits widthMargin)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits levelsApprox nextApprox smallTime)
open MainRetimedMarkedReserveCm (level)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma sigma_pos)
open Wave3GMainRetimedSite (radius siteOf)
open Wave3GMainRetimedIdealPair (AxisBounds)
open OriginalUniformSignedScales (levelY)
open scoped Classical Topology
open private scalarRef from Wave3GMainRetimedPairAt

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 5300000

theorem forgetRoot {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ}
    (p : PointData q y M V Q r s v) : PointData 1 y M V Q r (0:ZMod 1) v :=
  ⟨p.positive,p.below,p.primitive,p.strip,p.denominator,Subsingleton.elim _ _,
    p.heightPositive,p.heightEquation,p.heightLower,p.heightUpper,p.smooth⟩

theorem radius_mul (B : ℚ) (N n q h : ℕ) (v : ℕ×ℕ) (qp : 0< q) :
    radius B N n 1 h v=(q:ℝ)*radius B N n q h v := by
  have nz : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qp.ne'
  unfold radius PhysicalOuterSpan.axis
  push_cast
  rw [div_one]
  field_simp [nz]

/-- Flooring the two radii costs at most one binary digit in the
signed displacement. The child is priced at its actual entered prime. -/
theorem floor_log_gap {q : ℕ} {X Y : ℝ} (qp : 0< q) (x2 : 2≤ X)
    (qy : log (q:ℝ)≤ Y) (Y2 : log (2:ℝ)≤ Y) :
    |log ((⌊(q:ℝ)*X⌋₊:ℝ)/(⌊X⌋₊:ℝ))|≤ 2*Y := by
  have q0 : 0< (q:ℝ) := Nat.cast_pos.mpr qp
  have q1 : 1≤ (q:ℝ) := Nat.one_le_cast.mpr qp
  have xp : 0< X := zero_lt_two.trans_le x2
  have Xle : X≤ (q:ℝ)*X := by simpa using mul_le_mul_of_nonneg_right q1 xp.le
  have floorPos : 0<⌊X⌋₊ := Nat.floor_pos.mpr (one_le_two.trans x2)
  have f0 : 0< (⌊X⌋₊:ℝ) := Nat.cast_pos.mpr floorPos
  have f1 : 1≤ (⌊X⌋₊:ℝ) := Nat.one_le_cast.mpr floorPos
  have mono : (⌊X⌋₊:ℝ)≤⌊(q:ℝ)*X⌋₊ := Nat.cast_le.mpr (Nat.floor_mono Xle)
  have lower : 1≤ (⌊(q:ℝ)*X⌋₊:ℝ)/(⌊X⌋₊:ℝ) := (one_le_div f0).mpr mono
  have Xcap : X≤ 2*(⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,f1]
  have cap : (⌊(q:ℝ)*X⌋₊:ℝ)/(⌊X⌋₊:ℝ)≤ 2*(q:ℝ) := by
    apply (div_le_iff₀ f0).mpr
    exact (Nat.floor_le (mul_nonneg q0.le xp.le)).trans
      ((mul_le_mul_of_nonneg_left Xcap q0.le).trans_eq (by ring))
  rw [abs_of_nonneg (log_nonneg lower)]
  have paid := log_le_log (zero_lt_one.trans_le lower) cap
  rw [log_mul (by norm_num : (2:ℝ)≠0) q0.ne'] at paid
  linarith only [paid,qy,Y2]

theorem radius_log_gap {B : ℚ} {N n q h e' : ℕ} {v : ℕ×ℕ}
    (qp : 0< q) (qcap : q≤ 2^e') (bits : 1≤ e')
    (divided : 2≤ radius B N n q h v) :
    |log ((⌊radius B N n 1 h v⌋₊:ℝ)/(⌊radius B N n q h v⌋₊:ℝ))|≤ 2*levelY e' := by
  have ly : log ((2^e':ℕ):ℝ)=levelY e' := rfl
  have powPos : 0< (2^e':ℕ) := Nat.pow_pos (by decide)
  have lq := (log_le_log (Nat.cast_pos.mpr qp) (Nat.cast_le.mpr qcap)).trans_eq ly
  have l2 : log (2:ℝ)≤ levelY e' := (log_le_log (by norm_num : 0< (2:ℝ))
    (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) bits))).trans_eq ly
  rw [radius_mul B N n q h v qp]
  exact floor_log_gap qp divided lq l2

theorem diagonal_of_log {N : ℕ} {q m c V : ℝ}
    (qp : 0< q) (mp : 0< m) (cp : exp (-H N)≤ c)
    (lower : 2*log V-log q-6*H N≤ log m) (gap : 4*H N≤ log V-log q) :
    q≤ m*c^2 := by
  have c0 : 0< c := (exp_pos _).trans_le cp
  have logc := log_le_log (exp_pos _) cp
  rw [log_exp] at logc
  apply (log_le_log_iff qp (mul_pos mp (sq_pos_of_pos c0))).mp
  rw [log_mul mp.ne' (pow_ne_zero _ c0.ne'), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [lower,gap,logc]

/-- The exact early width wins a fixed fraction of the top level
over the next cutoff. This pays the diagonal even at the largest
actually entered child, without comparing V with the parent octave. -/
theorem early_gap {B : ℚ} (hi : B≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ j < 6,∀ q : ℕ,0< q → q≤ 2^(level N B (j+1)) →
      4*H N≤ log (width N B (level N B j):ℝ)-log (q:ℝ) := by
  filter_upwards [MainMarkedEarlyLevelCm.geometry hi,levelsApprox,smallTime,mainRanges,
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 0]
    with N levels approx small main root time
  intro j j6 q qp qcap
  let e := level N B j
  let e' := level N B (j+1)
  let A : ℝ := topBits N
  let v := boxBits e (MainRetimedCutRecurrenceCm.base N B)
  have A0 : 0≤ A := Nat.cast_nonneg _
  have log2 : 0< log (2:ℝ) := log_pos (by norm_num)
  have j5 : j≤ 5 := by omega
  obtain ⟨eq,eq',_,_,_,_,_,_,_,_,_⟩ := levels j j6
  change e=levelBits N j at eq
  change e'=levelBits N (j+1) at eq'
  have ratio : MainRoutedSchedule.slope^5≤ MainRoutedSchedule.slope^j :=
    pow_le_pow_of_le_one (by norm_num [MainRoutedSchedule.slope])
      (by norm_num [MainRoutedSchedule.slope]) j5
  have paid := (mul_le_mul_of_nonneg_right ratio A0).trans (approx j).1
  change MainRoutedSchedule.slope^5*A≤ (levelBits N j:ℝ) at paid
  have elo : A/100≤ (e:ℝ) := by
    rw [eq]
    norm_num [MainRoutedSchedule.slope] at paid
    linarith only [paid,A0]
  have child : (e':ℝ)≤ MainRoutedSchedule.slope*(e:ℝ)+A/1000000 := by
    rw [eq,eq']
    exact (nextApprox (e:=levelBits N j) small.1 small.2.1 small.2.2.1).2
  have widthBound : (5001:ℝ)*(e:ℝ)≤ 10000*(v:ℝ) := by
    exact_mod_cast widthMargin e (MainRetimedCutRecurrenceCm.base N B)
  have separation : (e':ℝ)+A/2000≤ (v:ℝ) := by
    norm_num [MainRoutedSchedule.slope] at child
    linarith only [child,widthBound,elo,A0]
  have work : 1000000*H N≤ workScale N := mul_le_mul_of_nonneg_right root time
  have top : (3/5:ℝ)*workScale N≤ A*log 2 := main.1
  have widthLog : log (width N B e : ℝ) = (v : ℝ)*log 2 := by
    rw [width, ← MainRetimedCutRecurrenceCm.floor_eq]
    change log ((2^v : ℕ) : ℝ) = _
    simp only [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have primeLog : log (q : ℝ) ≤ (e' : ℝ)*log 2 := by
    calc
      _ ≤ log ((2^e' : ℕ) : ℝ) := log_le_log (Nat.cast_pos.mpr qp) (Nat.cast_le.mpr qcap)
      _ = _ := by simp only [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have save := mul_le_mul_of_nonneg_right separation log2.le
  rw [add_mul,div_mul_eq_mul_div] at save
  rw [widthLog]
  linarith only [save,top,primeLog,work,time]

/-- The ordinary request's scalar reference is unchanged except for
the radius. A marked radius at q loses only a polynomial factor. -/
theorem drift (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n q h e e' : ℕ} {v : ℕ×ℕ},0< q → q≤ 2^e' → 1≤ e' →
      (24/25:ℝ)*H N≤ levelY e' → levelY e'≤ workScale N →
      2≤ radius B N n q h v → AxisBounds N e e' (radius B N n 1 h v) →
      PhysicalPointTest.ref (.ordinary : PhysicalPointTest.Request e') ⌊radius B N n q h v⌋₊ h≤
        (D N)^(600:ℝ)*PhysicalPointTest.ref (.ordinary : PhysicalPointTest.Request e')
          ⌊radius B N n 1 h v⌋₊ h := by
  filter_upwards [MainTenSourceDensityDriftCm.compare rh] with N compare
  intro B n q h e e' v qp qcap bits yL yU X2 ax
  let X := radius B N n 1 h v
  let x := radius B N n q h v
  have q1 : 1≤ (q:ℝ) := Nat.one_le_cast.mpr qp
  have xp : 0< x := zero_lt_two.trans_le X2
  have Xfloor : 0<⌊X⌋₊ := Nat.floor_pos.mpr (by
    rw [show X=(q:ℝ)*x from radius_mul B N n q h v qp]
    exact (one_le_two.trans X2).trans (by simpa using mul_le_mul_of_nonneg_right q1 xp.le))
  have xfloor : 0<⌊x⌋₊ := Nat.floor_pos.mpr (one_le_two.trans X2)
  obtain ⟨uL,uU⟩ := ax.outer 1 (by decide) (Nat.pow_pos (by decide))
  have gap := radius_log_gap (B:=B) (N:=N) (n:=n) (h:=h) (v:=v) qp qcap bits X2
  exact compare e' ⌊X⌋₊ ⌊x⌋₊ Xfloor xfloor uL uU yL yU gap

open Wave3GMainRoute10 (route10)

def ordinaryRef (B : ℚ) (N n q e' Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  let h := (FifthSourceUnit.step Q r v).natAbs
  PhysicalPointTest.ref (.ordinary : PhysicalPointTest.Request e') ⌊radius B N n q h v⌋₊ h

def anchorRadius (B : ℚ) (N n e : ℕ) : ℝ :=
  let V := width N B e
  radius B N n 1 (fieldHeight N*V) (0,V)

def anchorRef (B : ℚ) (N n e e' : ℕ) : ℝ :=
  PhysicalPointTest.ref (.ordinary : PhysicalPointTest.Request e')
    ⌊anchorRadius B N n e⌋₊ (fieldHeight N*width N B e)

theorem anchor_geometry (rh : RiemannHypothesis) {B : ℚ}
    (lo : (9508/10000:ℝ)≤ B) (hi : B≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} (j : ℕ),j< 6 →
      let e := level N B j
      let e' := level N B (j+1)
      n+2=degree N → MainRetimedCutRecurrenceCm.base N B≤ e →
      LatePrivateCutoffs.units B N< q → q≤ 2^e → 0< fieldHeight N →
      fieldHeight N*width N B e≤ N ∧ 13≤⌊anchorRadius B N n e⌋₊ ∧
        AxisBounds N e e' (anchorRadius B N n e) := by
  filter_upwards [MainTenSourceAxisOneCm.axis_bounds rh lo hi,MainMarkedEarlyLevelCm.geometry hi,
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1000]
    with N shape levels scale time
  intro n q j j6 e e' deg base above cap M0
  let M := fieldHeight N
  let V := width N B e
  let h := M*V
  let X := anchorRadius B N n e
  have V0 : 0< V := Nat.pow_pos (by decide)
  have hp : 0< h := Nat.mul_pos M0 V0
  have low : (M:ℝ)*V/8≤ (h:ℝ) := by
    dsimp only [h]
    rw [Nat.cast_mul]
    exact div_le_self (by positivity) (by norm_num)
  have left : (V:ℝ)/2≤ (V:ℝ) := div_le_self (Nat.cast_nonneg _) (by norm_num)
  have data := shape j j6 q h (0,V) base above cap hp low le_rfl V0
    (Nat.zero_le _) left le_rfl
  have axisEq : MainRetimedMarkedAxisCm.axis N B (degree N) 1 h (0,V)=X := by
    unfold X anchorRadius MainRetimedMarkedAxisCm.axis radius
    rw [deg]
  rw [axisEq] at data
  obtain ⟨hN,X2,bound,_,axis⟩ := data
  have X0 : 0< X := zero_lt_two.trans_le X2
  have YL := (levels j j6).2.2.2.2.2.2.1
  have Y0 : 0≤ E e' := by linarith only [YL,time]
  have power := mul_le_mul_of_nonneg_right scale Y0
  have floor : 13≤⌊X⌋₊ := by
    apply Nat.le_floor
    apply (log_le_log_iff (by norm_num : 0< (13:ℝ)) X0).mp
    linarith only [bound,power,YL,time,log_le_sub_one_of_pos (by norm_num : 0< (13:ℝ))]
  exact ⟨hN,floor,axis⟩

theorem anchor_floor (rh : RiemannHypothesis) {B : ℚ}
    (lo : (9508/10000:ℝ)≤ B) (hi : B≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} (j : ℕ),j< 6 →
      let e := level N B j
      let e' := level N B (j+1)
      n+2=degree N → MainRetimedCutRecurrenceCm.base N B≤ e →
      LatePrivateCutoffs.units B N< q → q≤ 2^e → 0< fieldHeight N →
      exp (-H N)≤ anchorRef B N n e e' := by
  filter_upwards [anchor_geometry rh lo hi,timeTop.eventually_ge_atTop 0]
    with N data time
  intro n q j j6 e e' deg base above cap Mp
  obtain ⟨_,floor,axis⟩ := data j j6 deg base above cap Mp
  have Xp : 0< anchorRadius B N n e := by
    by_contra! h
    rw [Nat.floor_of_nonpos h] at floor
    omega
  exact scalarRef Xp floor axis time

/-- Every reached marked point compares to one ordinary reference
site in the same retimed box, across rational primes and offsets. -/
theorem envelope (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ)≤ B) (hi : B≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) {n q y Q r : ℕ},
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → MainRetimedCutRecurrenceCm.base N B≤ e →
      LatePrivateCutoffs.units B N< q → q≤ 2^e' → 0< M →
      ∀ {s : ZMod q} {v : ℕ×ℕ}, PointData q y M V Q r s v →
      let d := anchorRef B N n e e'
      let p := ordinaryRef B N n 1 e' Q r v
      let a := ordinaryRef B N n q e' Q r v
      exp (-H N)≤ d ∧ d≤ AuxiliaryOuterBand.factor 1*p ∧
        p≤ AuxiliaryOuterBand.factor 1*d ∧
        a≤ (D N)^(600:ℝ)*(AuxiliaryOuterBand.factor 1*d) := by
  have bp : 0< (B:ℝ) := (by norm_num : (0:ℝ)< 9508/10000).trans_le lo
  have Bhi : (B:ℝ) ≤ 24/25 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hi
  have bh : (B:ℝ) < 9614997/10000000 := Bhi.trans_lt (by norm_num)
  have dp : 0< Wave3GPrivateTenMainInputs.δ := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [Wave3GMainRetimedSite.calibrate rh bp bh,Wave3GMainRetimedRefCompare.compare rh grh 1 zero_lt_one,
    drift rh,anchor_geometry rh lo hi,MainMarkedEarlyLevelCm.geometry hi,
    (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds
      (show Wave3GPrivateTenMainInputs.δ< 1 by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1000,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,IntegerInputScales.geometry]
    with N calibrated compare shifted anchor levels degreeCap scale time big geo
  intro i n q y Q r j e e' M V deg base above qcap Mp s v pv d p a
  have qp : 0< q := (Nat.zero_le _).trans_lt above
  have j6 : j< 6 := by fin_cases i <;> decide
  obtain ⟨ee,ee',down,top,_,_,yl,yu,_,_,_⟩ := levels j j6
  change level N B j=e at ee
  change level N B (j+1)=e' at ee'
  have topE : e'≤ topBits N := ee' ▸ (down.trans top)
  have qt := qcap.trans (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) topE)
  have Yeq : levelY e'=E (level N B (j+1)) := by simp [ee',levelY,E,log_pow]
  have H0 : 0≤ H N := by linarith only [time]
  have YL : (24/25:ℝ)*H N≤ levelY e' := by
    rw [Yeq]
    exact (mul_le_mul_of_nonneg_right (by norm_num) H0).trans yl
  have YU : levelY e'≤ workScale N := by rwa [Yeq]
  have e1 : 1≤ e' := by
    by_contra! h
    have ez : e'=0 := by omega
    have zero : levelY e'=0 := by simp [ez,levelY]
    linarith only [zero,YL,time]
  let left := siteOf (forgetRoot pv)
  have Vp : 0< V := Nat.pow_pos (by decide)
  let right : AuxiliaryOuterReferences.Site M V :=
    ⟨M*V,V,0,Nat.mul_pos Mp Vp,by
      rw [Nat.cast_mul]
      exact div_le_self (by positivity) (by norm_num),le_rfl,
      div_le_self (Nat.cast_nonneg _) (by norm_num),le_rfl,le_rfl,zero_le_one⟩
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := radius B N n 1 h v
  let R := anchorRadius B N n e
  let Z := radius B N n q h v
  let c := 8*(N.size:ℝ)^11*(sigma N B:ℝ)
  have q1 : 1≤ 2^topBits N := Nat.one_le_pow _ _ (by decide)
  have L := calibrated i (q:=1) deg (by decide) q1 (forgetRoot pv)
  rw [ee,ee'] at down
  have qOuter : q≤ 2^e := qcap.trans
    (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) down)
  obtain ⟨anchorN,anchor13,anchorAxisBounds⟩ := anchor j j6 deg (ee.symm ▸ base) above
    (ee.symm ▸ qOuter) Mp
  rw [ee] at anchorN anchor13 anchorAxisBounds
  rw [ee'] at anchorAxisBounds
  have C := calibrated i deg qp qt pv
  have lAxis : AxisBounds N e e' X := L.2.2.2.2.1
  have rAxis : AxisBounds N e e' R := anchorAxisBounds
  have x13 : 13≤⌊X⌋₊ := L.2.1
  have r13 : 13≤⌊R⌋₊ := anchor13
  have z13 : 13≤⌊Z⌋₊ := C.2.1
  have floorTwo (u : ℝ) (hu : 13≤⌊u⌋₊) : 2≤ u := by
    have u0 : 0≤ u := by
      by_contra! neg
      rw [Nat.floor_of_nonpos neg.le] at hu
      omega
    exact (Nat.le_floor_iff u0).mp (by omega : 2≤⌊u⌋₊)
  have X2 := floorTwo X x13
  have R2 := floorTwo R r13
  have Z2 := floorTwo Z z13
  have rPos : 0< R := zero_lt_two.trans_le R2
  have size0 : 0< (N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0< 64).trans_le big)
  have sigma0 : 0< (sigma N B:ℝ) := Nat.cast_pos.mpr (sigma_pos B big)
  have c0 : 0< c := by dsimp [c]; positivity
  have R0 : 0< rootScale N := zero_lt_one.trans_le scale
  have dim : ((n+2:ℕ):ℝ)≤ 2048*rootScale N := by
    rw [deg]
    have a := ((div_lt_iff₀ R0).mp degreeCap).le
    change (degree N:ℝ)≤ 1*rootScale N at a
    linarith only [a,R0.le]
  have pointAxis : X=PhysicalOuterSpan.axis (n+2) c left.h left.b left.t := by
    change radius B N n 1 h v=PhysicalOuterSpan.axis (n+2) c h v.2 ((v.1:ℝ)/v.2)
    simp only [radius,c,Nat.cast_one,div_one]
  have anchorAxis : R=PhysicalOuterSpan.axis (n+2) c right.h right.b right.t := by
    change radius B N n 1 (M*V) (0,V) =
      PhysicalOuterSpan.axis (n+2) c ((M*V : ℕ) : ℝ) (V : ℝ) 0
    simp only [radius,c,Nat.cast_one,div_one,Nat.cast_zero,zero_div]
  let o : OriginalMainCalibration.Mode e e' 1 zero_lt_one := .ordinary
  have lower : exp (-H N)≤ d := scalarRef rPos r13 rAxis H0
  have np : 0< n+2 := by omega
  have forward := compare (n+2) e e' c right left o Mp Vp np dim c0 anchorN YL YU
    (anchorAxis ▸ R2) (pointAxis ▸ X2) (anchorAxis ▸ rAxis) (pointAxis ▸ lAxis)
  have backward := compare (n+2) e e' c left right o Mp Vp np dim c0 L.1 YL YU
    (pointAxis ▸ X2) (anchorAxis ▸ R2) (pointAxis ▸ lAxis) (anchorAxis ▸ rAxis)
  have upper : p≤ AuxiliaryOuterBand.factor 1*d := by
    change PhysicalPointTest.ref o.ask ⌊X⌋₊ left.h≤ AuxiliaryOuterBand.factor 1*
      PhysicalPointTest.ref o.ask ⌊R⌋₊ right.h
    simpa only [←pointAxis,←anchorAxis] using forward
  have lower' : d≤ AuxiliaryOuterBand.factor 1*p := by
    change PhysicalPointTest.ref o.ask ⌊R⌋₊ right.h≤ AuxiliaryOuterBand.factor 1*
      PhysicalPointTest.ref o.ask ⌊X⌋₊ left.h
    simpa only [←pointAxis,←anchorAxis] using backward
  have mark : a≤ (D N)^(600:ℝ)*p := shifted qp qcap e1 YL YU Z2 lAxis
  exact ⟨lower,lower',upper,mark.trans (mul_le_mul_of_nonneg_left upper
    (rpow_nonneg (zero_le_one.trans geo.1) _))⟩

end MainUnmarkedCoefficientPairCm

#print axioms MainUnmarkedCoefficientPairCm.early_gap
#print axioms MainUnmarkedCoefficientPairCm.drift
#print axioms MainUnmarkedCoefficientPairCm.anchor_floor
#print axioms MainUnmarkedCoefficientPairCm.envelope
