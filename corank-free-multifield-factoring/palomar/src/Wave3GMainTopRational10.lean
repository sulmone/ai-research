/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRoute10Scales

@[expose] public section

noncomputable section
namespace Wave3GMainTopRational10

open Filter Real Finset IntegerInputScales FifthWindowCase FifthOwnRationalPopulation FifthIncoming
open RationalGridEnergy RationalSampling RationalPointInverse
open PhysicalRationalHistogram OriginalRational SmoothRatios
open Wave3GMainRoute10 (sourceUpper10 sourceUpper10_log)
open scoped Classical Topology BigOperators

set_option maxRecDepth 17000
set_option maxHeartbeats 3600000

set_option maxHeartbeats 900000 in
theorem actualRanges10 : ∀ᶠ N : ℕ in atTop, ∀p : ℕ,p.Prime → p ≤ sourceUpper10 N →
    let M := fieldHeight N
    let V := parentV N
    let y := rationalCutoff N
    let Y := log (y:ℝ)
    let X := cofactorTop N p
    let u := cofactorIndex N p
    let W := workScale N
    32 ≤ M ∧ 32 ≤ V ∧ 64 ≤ rationalBits N ∧ max (max p y) V ≤ 3*M/4 ∧
    1 ≤ X ∧ X*V ≤ M^2 ∧ (2/5:ℝ)*W ≤ log (X:ℝ) ∧ log (X:ℝ) ≤ 2*W ∧
    rootScale N ≤ 4096*u ∧ u ≤ rootScale N ∧ u ≤ Y ∧ Y ≤ u^4 ∧ (X:ℝ)=exp (u*Y) ∧
    log ((M:ℝ)*(V:ℝ)/(8*p)) - log 2 ≤ log (X:ℝ) ∧
    2*log (V:ℝ)-log (p:ℝ)≥(2/45:ℝ)*W := by
  filter_upwards [sourceUpper10_log,mainRanges,geometry,IntegerInputScales.powers 1,
    scaleTop.eventually_ge_atTop (max 4400 (2200*(4096:ℝ)^4)),workTop.eventually_ge_atTop 1024,
    timeTop.eventually_ge_atTop 1] with N source ranges g Lx aa ww H1
  intro p pp pMax M V y Y X u W
  let x := rootScale N
  have xLarge : 4400 ≤ x := (le_max_left _ _).trans aa
  have xHuge : 2200*(4096:ℝ)^4 ≤ x := (le_max_right _ _).trans aa
  have xp : 0 < x := by linarith only [xLarge]
  have Wp : 0 < W := by linarith only [ww]
  have Hp : 0 < H N := by linarith only [H1]
  have lg2 : log 2 ≤ 1 := by have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2);linarith only [z]
  have lg8 : log 8 ≤ 7 := by have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8);linarith only [z]
  obtain ⟨_,_,Vlo,Vhi,Mlo,Mhi,Ylo,Yhi⟩ := ranges
  change W ≤ log (M:ℝ) at Mlo
  change log (M:ℝ) ≤ (5/4:ℝ)*W at Mhi
  change (3/10:ℝ)*W ≤ log (V:ℝ) at Vlo
  change log (V:ℝ) ≤ (9/20:ℝ)*W at Vhi
  change 1000*H N ≤ Y at Ylo
  change Y ≤ 1100*H N at Yhi
  have Vp : 0 < (V:ℝ) := by dsimp only [V,parentV]; positivity
  have yp : 0 < (y:ℝ) := by dsimp only [y,rationalCutoff]; positivity
  have Mp : 0 < (M:ℝ) := by
    have h : M≠0 := by
      intro z
      rw [z,Nat.cast_zero,log_zero] at Mlo
      linarith only [Mlo,Wp]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have M32 : 32 ≤ M := by
    have log32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)
    exact_mod_cast ((log_le_log_iff (by norm_num : (0:ℝ) < 32) Mp).mp (by linarith only [Mlo,ww,log32]))
  have V32 : 32 ≤ V := by
    have log32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)
    exact_mod_cast ((log_le_log_iff (by norm_num : (0:ℝ) < 32) Vp).mp (by linarith only [Vlo,ww,log32]))
  have hs : Y=(rationalBits N:ℝ)*log 2 := by simp [Y,y,rationalCutoff,log_pow]
  have e64 : 64 ≤ rationalBits N := by
    have q := mul_le_mul_of_nonneg_left lg2 (Nat.cast_nonneg (rationalBits N))
    exact_mod_cast (show (64:ℝ) ≤ rationalBits N by linarith only [q,hs,Ylo,H1])
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
  have pHi : log (p:ℝ) ≤ (5/9:ℝ)*W := source p pp.pos pMax
  have room : max (max p y) V ≤ 3*M/4 := by
    have h (n : ℕ) (np : 0 < (n:ℝ)) (cap : log (n:ℝ) ≤ (3/5:ℝ)*W) : n ≤ 3*M/4 := by
      have le := (log_le_log_iff np (div_pos Mp (by norm_num : (0:ℝ) < 2))).mp (by
        rw [log_div Mp.ne' (by norm_num)]
        linarith only [cap,Mlo,ww,lg2])
      have n2 : n*2 ≤ M := by exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp le
      omega
    have yH := mul_le_mul_of_nonneg_right xLarge Hp.le
    change 4400*H N ≤ W at yH
    exact max_le (max_le (h p ppos (by linarith only [pHi,Wp])) (h y yp (by
      change Y ≤ (3/5:ℝ)*W;linarith only [yH,Yhi,Hp])))
      (h V Vp (by linarith only [Vhi,Wp]))
  have logV2 : log ((V:ℝ)^2) ≤ log (M:ℝ) := by rw [log_pow,Nat.cast_ofNat];linarith only [Vhi,Mlo,Wp]
  have V2 : V^2 ≤ M := by exact_mod_cast (log_le_log_iff (pow_pos Vp 2) Mp).mp logV2
  have TV : X*V ≤ M^2 := calc
    _ ≤ (M*V)*V := Nat.mul_le_mul_right V (Nat.div_le_self _ _)
    _ = M*V^2 := by ring
    _ ≤ M^2 := by simpa only [sq] using Nat.mul_le_mul_left M V2
  let t := log ((M:ℝ)*V/(8*p))
  have tId : t=log (M:ℝ)+log (V:ℝ)-log 8-log (p:ℝ) := by
    dsimp only [t]
    rw [log_div (mul_pos Mp Vp).ne' (mul_pos (by norm_num) ppos).ne',log_mul Mp.ne' Vp.ne',log_mul (by norm_num) ppos.ne'];ring
  have tl : (2/3:ℝ)*W ≤ t := by linarith only [tId,Mlo,Vlo,pHi,lg8,ww]
  have th : t ≤ 2*W := by
    have pLog := log_natCast_nonneg p
    have l8 := log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    linarith only [tId,Mhi,Vhi,pLog,l8,Wp]
  have tBig : log 2 ≤ t := by linarith only [tl,ww,lg2]
  have denPos : 0 < (8:ℝ)*p := mul_pos (by norm_num) ppos
  have floor : X=⌊exp t⌋₊ := by
    rw [show X=tops M V p from rfl,topsFloor M V p pp.pos,show exp t=(M:ℝ)*V/(8*p) from exp_log (div_pos (mul_pos Mp Vp) denPos)]
  obtain ⟨X0,Xlo,Xhi⟩ := floorExpLog tBig
  rw [←floor] at X0 Xlo Xhi
  have Xl : (2/5:ℝ)*W ≤ log (X:ℝ) := by linarith only [tl,ww,Xlo,lg2]
  have Xu : log (X:ℝ) ≤ 2*W := Xhi.trans th
  have Yp : 0 < Y := (mul_pos (by norm_num) Hp).trans_le Ylo
  have YH : 1000*x*H N ≤ x*Y := by nlinarith only [mul_le_mul_of_nonneg_left Ylo xp.le]
  have ul : x ≤ 4096*u := by
    change x ≤ 4096*(log (X:ℝ)/Y)
    rw [←mul_div_assoc,le_div_iff₀ Yp]
    have b := mul_le_mul_of_nonneg_left Yhi xp.le
    change x*Y ≤ x*(1100*H N) at b
    change (2/5:ℝ)*(x*H N) ≤ log (X:ℝ) at Xl
    nlinarith only [b,Xl,mul_pos xp Hp]
  have uh : u ≤ x := by
    change log (X:ℝ)/Y ≤ x
    apply (div_le_iff₀ Yp).mpr
    change log (X:ℝ) ≤ 2*(x*H N) at Xu
    nlinarith only [Xu,YH,mul_pos xp Hp]
  have uY : u ≤ Y := uh.trans (by
    have l := le_mul_of_one_le_right xp.le g.2.1
    change x ≤ H N at l
    linarith only [l,Ylo,Hp])
  have u4 : Y ≤ u^4 := by
    have yTop : Y ≤ 2200*x^2 := by
      have l : lam N ≤ 2*x := by
        rw [pow_one] at Lx
        change L N ≤ x at Lx
        linarith only [g.2.2.1,Lx]
      have tH := mul_le_mul_of_nonneg_left l xp.le
      change H N ≤ x*(2*x) at tH
      nlinarith only [Yhi,tH]
    have pow := pow_le_pow_left₀ xp.le ul 4
    have xSq : (2200:ℝ)*4096^4 ≤ x^2 := xHuge.trans (by nlinarith only [xLarge,sq_nonneg (x-1)])
    have b := mul_le_mul_of_nonneg_right xSq (sq_nonneg x)
    nlinarith only [pow,b,yTop]
  have xExact : (X:ℝ)=exp (u*Y) := by
    change _=exp ((log (X:ℝ)/Y)*Y)
    rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr X0)]
  exact ⟨M32,V32,e64,room,by omega,TV,Xl,Xu,ul,uh,uY,u4,xExact,Xlo,
    by linarith only [Vlo,pHi]⟩

theorem actualFromRH10 (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p ≤ sourceUpper10 N → ActualPopulation N p := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (populationFromRH rh)
  filter_upwards [actualRanges10,meshRanges,primeMargins,scaleTop.eventually_ge_atTop (4096*u0)] with N shapes mm pm up
  intro p pp bound
  obtain ⟨M32,V32,e64,short,X1,_,_,_,lower,upper,uy,yu,eq,_,_⟩ := shapes p pp bound
  obtain ⟨ra,rb⟩ := mm.2.2 (cofactorIndex N p) lower upper
  have large : u0 ≤ cofactorIndex N p := by linarith only [up,lower]
  obtain ⟨positive,good,badMass,whole,exceptional,cells⟩ := valid _ large
    (rationalBits N) (mesh N) (fieldHeight N) (parentV N) p e64 mm.1 M32 V32 pm.1 pp short X1
    uy yu eq ra rb pm.2.1 pm.2.2
  exact ⟨positive,good,badMass,whole,exceptional,cells⟩

set_option maxHeartbeats 800000 in
theorem rationalLogDensity10 (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p ≤ sourceUpper10 N →
    -3*H N ≤ log (SmoothRatios.Ψ (rationalCutoff N) (cofactorTop N p)/(cofactorTop N p:ℝ)) := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  filter_upwards [actualRanges10,geometry,scaleTop.eventually_ge_atTop (max 4400 (4096*u0)),
    lamTop.eventually_ge_atTop 530,timeTop.eventually_ge_atTop 1] with N shapes g scaleBig lamBig H1
  intro p pp bound
  obtain ⟨_,_,e64,_,_,_,_,_,low,hi,uy,yu,eq,_,_⟩ := shapes p pp bound
  let u := cofactorIndex N p
  let x := rootScale N
  have big : (4400:ℝ) ≤ x := (le_max_left _ _).trans scaleBig
  have low' : x ≤ 4096*u := low
  have xp : 0 < x := by linarith only [big]
  have up : 0 < u := pos_of_mul_pos_right (xp.trans_le low') (by norm_num : (0:ℝ) ≤ 4096)
  have Lpos : 0 < TiltedPrimeBand.L u := log_pos (by change (1:ℝ) < 8*u;linarith only [big,low'])
  have large : u0 ≤ u := by
    have b := (le_max_right _ _).trans scaleBig
    change 4096*u0 ≤ x at b
    linarith only [b,low']
  have nlog := rootIdentity g.1 g.2.1
  have xw : 8 ≤ workScale N := by
    have h := mul_le_mul_of_nonneg_left H1 xp.le
    change x*1 ≤ workScale N at h
    linarith only [h,big]
  have uLog : 8*u ≤ log (N:ℝ) := by
    rw [←nlog]
    have m := mul_le_mul_of_nonneg_left xw xp.le
    change x*8 ≤ _ at m
    linarith only [m,show u ≤ x from hi]
  have l : TiltedPrimeBand.L u ≤ lam N := log_le_log (by positivity : (0:ℝ) < 8*u) uLog
  have l' : log u ≤ lam N := (log_le_log up (by linarith only [up] : u ≤ 8*u)).trans l
  have LL : log (TiltedPrimeBand.L u) ≤ lam N := by
    have h := log_le_sub_one_of_pos Lpos
    linarith only [h,l]
  have hu : u*lam N ≤ H N := mul_le_mul_of_nonneg_right hi (zero_le_one.trans g.2.1)
  have first := mul_le_mul_of_nonneg_left l' up.le
  have second := mul_le_mul_of_nonneg_left LL up.le
  have third := mul_le_mul_of_nonneg_left lamBig up.le
  have h := valid u large (rationalBits N) e64 uy yu
  change |log (SmoothRatios.Ψ (rationalCutoff N) (exp (u*log (rationalCutoff N:ℝ)))/
    exp (u*log (rationalCutoff N:ℝ)))+u*log u| ≤ u*(530+log (TiltedPrimeBand.L u)) at h
  rw [←eq] at h
  linarith only [(abs_le.mp h).1,first,second,third,hu]

set_option maxHeartbeats 900000 in
theorem actualReferenceFloor10 (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p ≤ sourceUpper10 N → exp (workScale N/100) ≤ actualReference N p := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [actualRanges10,primeMargins,meshRanges,mainRanges,rationalLogDensity10 rh,geometry,
    scaleTop.eventually_ge_atTop (max 4400 (4096*u0)),timeTop.eventually_ge_atTop 1024] with
    N shapes pm meshInfo ranges densLog g xBig Hbig
  intro p pp bound
  obtain ⟨M32,V32,e64,_,X1,_,_,_,low,_,uy,yu,eq,shift,volume⟩ := shapes p pp bound
  let M := fieldHeight N
  let V := parentV N
  let y := rationalCutoff N
  let X := cofactorTop N p
  let u := cofactorIndex N p
  let A : ℝ := (nums y M V p).card
  let B : ℝ := (dens V).card
  let P := SmoothRatios.Ψ y X
  let m := actualReference N p
  have Mp : 0 < (M:ℝ) := by dsimp only [M];exact_mod_cast (show 0 < fieldHeight N by omega)
  have Vp : 0 < (V:ℝ) := by dsimp only [V];exact_mod_cast (show 0 < parentV N by omega)
  have Vl : 0 < log (V:ℝ) := log_pos (by dsimp only [V];exact_mod_cast (show 1 < parentV N by omega))
  have Xp : 0 < (X:ℝ) := by dsimp only [X];exact_mod_cast (show 0 < cofactorTop N p by omega)
  have Pp : 0 < P := SmoothRatios.positive (by exact_mod_cast X1)
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
  have large : u0 ≤ u := by
    have b := (le_max_right _ _).trans xBig
    change 4096*u0 ≤ rootScale N at b
    change rootScale N ≤ 4096*u at low
    linarith only [b,low]
  have ALo : P/8 ≤ A := (valid _ large (rationalBits N) M V p e64 uy yu eq).1
  have J1 : (1:ℝ) ≤ mesh N := by exact_mod_cast (show 1 ≤ mesh N from (by decide : 1 ≤ 2).trans meshInfo.1)
  have priceV : primePrice V ≤ (V:ℝ)/32 := pm.2.2.trans (div_le_div_of_nonneg_left Vp.le
    (by norm_num : (0:ℝ) < 32) (by linarith only [J1] : (32:ℝ) ≤ 32*mesh N))
  have BLo : (V:ℝ)/(8*log (V:ℝ)) ≤ B := denominatorCount rh V32 priceV
  have Ap := (div_pos Pp (by norm_num : (0:ℝ) < 8)).trans_le ALo
  have Bp := (div_pos Vp (mul_pos (by norm_num : (0:ℝ) < 8) Vl)).trans_le BLo
  have mp : 0 < m := div_pos (mul_pos Ap Bp) Mp
  have a := log_le_log (div_pos Pp (by norm_num : (0:ℝ) < 8)) ALo
  rw [log_div Pp.ne' (by norm_num)] at a
  have b := log_le_log (div_pos Vp (mul_pos (by norm_num : (0:ℝ) < 8) Vl)) BLo
  rw [log_div Vp.ne' (mul_pos (by norm_num : (0:ℝ) < 8) Vl).ne',log_mul (by norm_num) Vl.ne'] at b
  have den := densLog p pp bound
  change -3*H N ≤ log (P/(X:ℝ)) at den
  rw [log_div Pp.ne' Xp.ne'] at den
  change log ((M:ℝ)*(V:ℝ)/(8*p))-log 2 ≤ log (X:ℝ) at shift
  rw [log_div (mul_pos Mp Vp).ne' (mul_pos (by norm_num : (0:ℝ) < 8) ppos).ne',
    log_mul Mp.ne' Vp.ne',log_mul (by norm_num) ppos.ne'] at shift
  have logForm : log m=log A+log B-log (M:ℝ) := by
    change log (A*B/(M:ℝ))=_
    rw [log_div (mul_pos Ap Bp).ne' Mp.ne',log_mul Ap.ne' Bp.ne']
  have lv : log (log (V:ℝ)) ≤ lam N := by
    have h : log (V:ℝ) ≤ (9/20:ℝ)*workScale N := ranges.2.2.2.1
    have d1 : 1 ≤ rootScale N := Real.one_le_rpow g.1 (by norm_num)
    have Wp : 0 < workScale N := mul_pos (zero_lt_one.trans_le d1) (by linarith only [Hbig])
    have l := rootIdentity g.1 g.2.1
    have mm := mul_le_mul_of_nonneg_right d1 Wp.le
    rw [l,one_mul] at mm
    exact log_le_log Vl (by linarith only [mm,h,Wp])
  have lH : lam N ≤ H N := le_mul_of_one_le_left (zero_le_one.trans g.2.1)
    (Real.one_le_rpow g.1 (by norm_num : (0:ℝ) ≤ 1/3))
  have c8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  have c2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have room : 4400*H N ≤ workScale N := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans xBig) (by linarith only [Hbig])
  have lg : workScale N/100 ≤ log m := by
    linarith only [a,b,den,shift,logForm,lv,lH,c8,c2,volume,room,Hbig]
  simpa only [exp_log mp] using exp_le_exp.mpr lg

set_option maxHeartbeats 900000 in
theorem actualRelativeError10 (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p ≤ sourceUpper10 N →
      actualPaid N p/(actualReference N p)^2 ≤ exp (-workScale N/125) := by
  filter_upwards [actualRanges10,actualReferenceFloor10 rh,primeMargins,mainRanges,geometry,
    scaleTop.eventually_ge_atTop 4400,lamTop.eventually_ge_atTop 4230,workTop.eventually_ge_atTop 1024] with
    N shapes ref pm ranges g xBig lBig Wbig
  intro p pp bound
  obtain ⟨M32,V32,_,_,X1,TM,_,_,_,_,_,_,_,_,_⟩ := shapes p pp bound
  let M := fieldHeight N
  let V := parentV N
  let X := cofactorTop N p
  let T := X*V
  let m := actualReference N p
  let W := workScale N
  let F := 4224*log (M:ℝ)*(T.size:ℝ)
  have mpos : 0 < m := (exp_pos _).trans_le (ref p pp bound)
  have Tp : 0 < T := Nat.mul_pos (by dsimp only [X];omega) (by dsimp only [V];omega)
  have Tl : (T.size:ℝ) ≤ 6*W := by
    have sz := logSize Tp
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ) ≤ (M:ℝ)^2 by dsimp only [T,X,M,V];exact_mod_cast TM)
    have top : log (M:ℝ) ≤ (5/4:ℝ)*W := ranges.2.2.2.2.2.1
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [sz,h,top,Wbig]
  have Ml : 0 < log (M:ℝ) := by
    change 0 < log (fieldHeight N:ℝ)
    linarith only [ranges.2.2.2.2.1,Wbig]
  have Wp : 0 < W := by linarith only [Wbig]
  have Mlog : log (log (M:ℝ)) ≤ lam N := by
    have t : log (M:ℝ) ≤ (5/4:ℝ)*W := ranges.2.2.2.2.2.1
    have r := mul_le_mul_of_nonneg_right xBig Wp.le
    change 4400*W ≤ rootScale N*workScale N at r
    rw [rootIdentity g.1 g.2.1] at r
    exact log_le_log Ml (by linarith only [r,t,Wp])
  have TWlog : log (T.size:ℝ) ≤ 5+lam N := by
    have r := mul_le_mul_of_nonneg_right xBig Wp.le
    change 4400*W ≤ rootScale N*workScale N at r
    rw [rootIdentity g.1 g.2.1] at r
    have Tsp : 0 < (T.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr Tp)
    have tz := log_le_log Tsp (show (T.size:ℝ) ≤ 6*log (N:ℝ) by linarith only [r,Tl,Wp])
    have ln : 0 < log (N:ℝ) := by linarith only [r,Wp]
    rw [log_mul (by norm_num) ln.ne'] at tz
    change log (T.size:ℝ) ≤ log 6+lam N at tz
    linarith only [tz,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have Fp : 0 < F := mul_pos (mul_pos (by norm_num) Ml) (Nat.cast_pos.mpr (Nat.size_pos.mpr Tp))
  have Fl : log F ≤ W/500 := by
    dsimp only [F]
    rw [log_mul (mul_pos (by norm_num) Ml).ne' (Nat.cast_pos.mpr (Nat.size_pos.mpr Tp)).ne',
      log_mul (by norm_num) Ml.ne']
    have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4224)
    have lh : lam N ≤ H N := le_mul_of_one_le_left (zero_le_one.trans g.2.1)
      (Real.one_le_rpow g.1 (by norm_num : (0:ℝ) ≤ 1/3))
    have s := mul_le_mul_of_nonneg_right xBig (zero_le_one.trans (g.2.1.trans lh))
    change 4400*H N ≤ W at s
    linarith only [a,lBig,Mlog,TWlog,lh,s]
  have Fb : F ≤ exp (W/500) := by simpa only [exp_log Fp] using exp_le_exp.mpr Fl
  have init := relativeErrorFromRH rh M32 mpos pm.2.1 TM
  change actualPaid N p/m^2 ≤ F/m at init
  refine init.trans ((div_le_div₀ (exp_pos _).le Fb (exp_pos _) (ref p pp bound)).trans_eq ?_)
  rw [←exp_sub]
  congr 1
  ring

set_option maxHeartbeats 900000 in
theorem fifthSourceOriginalLaw10 (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,p.Prime → p ≤ sourceUpper10 N →
    let m := actualReference N p
    let W := workScale N
    let j := mesh N
    ActualPopulation N p ∧ exp (W/100) ≤ m ∧ actualBadChance N p ≤ exp (-W/200) ∧
    originalMean (fieldHeight N) (fun Q r => ((actualPoints N p Q r).card:ℝ)^2) ≤ 10*m^2 ∧
    originalMean (fieldHeight N) (fun Q r => if actualBad N p Q r then ((actualPoints N p Q r).card:ℝ)^2 else 0) ≤ 
      m^2*exp (-W/200) ∧
    originalMean (fieldHeight N)
        (fun Q r => ∑i ∈ range j,∑k ∈ range j,((actualCells N p Q r i k).card:ℝ)^2) ≤ 
      (2*(262144:ℝ)^2+2)*m^2/(j:ℝ)^2 := by
  filter_upwards [actualFromRH10 rh,actualReferenceFloor10 rh,actualRelativeError10 rh,meshRanges,
    workTop.eventually_ge_atTop 100000] with N pop ref debt mb big
  intro p pp bound m W j
  have a := pop p pp bound
  have b := ref p pp bound
  have d := debt p pp bound
  have mp := a.positive
  have W0 : 0 ≤ W := by linarith only [big]
  have j1 : (1:ℝ) ≤ j := by dsimp only [j];exact_mod_cast (show 1 ≤ mesh N from (by decide : 1 ≤ 2).trans mb.1)
  have jp := zero_lt_one.trans_le j1
  have jq : (1:ℝ) ≤ (j:ℝ)^4 := one_le_pow₀ (n := 4) j1
  have logFactor : log (42*(j:ℝ)^4) ≤ W/500 := by
    rw [log_mul (by norm_num) (pow_pos jp _).ne',log_pow,Nat.cast_ofNat]
    have q := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 42)
    linarith only [q,big,mb.2.1]
  have f : 42*(j:ℝ)^4*exp (-W/125) ≤ exp (-W/200) := by
    have le := exp_le_exp.mpr logFactor
    rw [exp_log (mul_pos (by norm_num) (pow_pos jp 4))] at le
    apply (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith only [W0]
  have d' : actualPaid N p ≤ exp (-W/125)*m^2 := (div_le_iff₀ (sq_pos_of_pos mp)).mp d
  have paid : actualPaid N p ≤ m^2 := d'.trans (mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (by linarith only [W0])))
  have paidCell : actualPaid N p ≤ m^2/(j:ℝ)^2 := by
    have tj : log ((j:ℝ)^2) ≤ W/125 := by
      rw [log_pow,Nat.cast_ofNat]
      linarith only [mb.2.1,W0]
    have upper := exp_le_exp.mpr tj
    rw [exp_log (pow_pos jp 2)] at upper
    have top : exp (-W/125) ≤ 1/(j:ℝ)^2 := by
      rw [show -W/125=-(W/125) by ring,exp_neg,←one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos jp 2) upper
    exact d'.trans ((mul_le_mul_of_nonneg_right top (sq_nonneg m)).trans_eq (by ring))
  have bad : actualBadChance N p ≤ exp (-W/200) := by
    have h := mul_le_mul_of_nonneg_left d (show 0 ≤ 4+(j:ℝ)^4 by positivity)
    have k : (4+(j:ℝ)^4)*exp (-W/125) ≤ 42*(j:ℝ)^4*exp (-W/125) :=
      mul_le_mul_of_nonneg_right (by linarith only [jq]) (exp_pos _).le
    exact a.badMass.trans ((show (4+(j:ℝ)^4)*actualPaid N p/(actualReference N p)^2=
      (4+(j:ℝ)^4)*(actualPaid N p/(actualReference N p)^2) by ring).le.trans (h.trans (k.trans f)))
  have exceptional : originalMean (fieldHeight N)
      (fun Q r => if actualBad N p Q r then ((actualPoints N p Q r).card:ℝ)^2 else 0) ≤ m^2*exp (-W/200) := by
    apply a.exceptional.trans
    have z := mul_le_mul d' (show 34+8*(j:ℝ)^4 ≤ 42*(j:ℝ)^4 by linarith only [jq])
      (by positivity : (0:ℝ) ≤ 34+8*(j:ℝ)^4) (by positivity : (0:ℝ) ≤ exp (-W/125)*m^2)
    have q := mul_le_mul_of_nonneg_left f (sq_nonneg m)
    linarith only [z,q]
  refine ⟨a,b,bad,a.whole.trans (by linarith only [paid]),exceptional,a.cells.trans ?_⟩
  change 2*(262144:ℝ)^2*m^2/(j:ℝ)^2+2*actualPaid N p ≤ (2*(262144:ℝ)^2+2)*m^2/(j:ℝ)^2
  exact (add_le_add_right (mul_le_mul_of_nonneg_left paidCell (by norm_num : (0:ℝ) ≤ 2)) _).trans_eq (by ring)


end Wave3GMainTopRational10

#print axioms Wave3GMainTopRational10.fifthSourceOriginalLaw10
