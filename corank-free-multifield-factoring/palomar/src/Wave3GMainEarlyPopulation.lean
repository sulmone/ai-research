/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTopRetimedRational

@[expose] public section

noncomputable section
namespace Wave3GMainEarlyPopulation

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open FifthWindowCase
open scoped Classical Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

theorem ranges : ∀ᶠ N : ℕ in atTop, ∀ (M V p : ℕ), 0<V → p.Prime →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300≤log (V:ℝ) → log (V:ℝ)≤(9/20:ℝ)*workScale N →
    log (p:ℝ)≤(5/9:ℝ)*workScale N →
    workScale N/5000≤2*log (V:ℝ)-log (p:ℝ) →
    let y := rationalCutoff N
    let Y := log (y:ℝ)
    let X := tops M V p
    let u := log (X:ℝ)/Y
    let W := workScale N
    32 ≤ M ∧ 32 ≤ V ∧ 64 ≤ rationalBits N ∧ max (max p y) V ≤ 3*M/4 ∧
    1 ≤ X ∧ X*V ≤ M^2 ∧ (2/5:ℝ)*W ≤ log (X:ℝ) ∧ log (X:ℝ) ≤ 2*W ∧
    rootScale N ≤ 4096*u ∧ u ≤ rootScale N ∧ u ≤ Y ∧ Y ≤ u^4 ∧ (X:ℝ)=exp (u*Y) ∧
    log ((M:ℝ)*(V:ℝ)/(8*p)) - log 2 ≤ log (X:ℝ) ∧
    2*log (V:ℝ)-log (p:ℝ)≥W/5000 := by
  filter_upwards [mainRanges,geometry,IntegerInputScales.powers 1,
    scaleTop.eventually_ge_atTop (max 4400 (2200*(4096:ℝ)^4)),workTop.eventually_ge_atTop 10000,
    timeTop.eventually_ge_atTop 1] with N main g Lx aa ww H1
  intro M V p vp pp Mlo Mhi Vlo Vhi pHi volume y Y X u W
  let x := rootScale N
  have xLarge : 4400 ≤ x := (le_max_left _ _).trans aa
  have xHuge : 2200*(4096:ℝ)^4 ≤ x := (le_max_right _ _).trans aa
  have xp : 0 < x := by linarith only [xLarge]
  have Wp : 0 < W := by linarith only [ww]
  have Hp : 0 < H N := by linarith only [H1]
  have lg2 : log 2 ≤ 1 := by have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2);linarith only [z]
  have lg8 : log 8 ≤ 7 := by have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8);linarith only [z]
  obtain ⟨_,_,_,_,_,_,Ylo,Yhi⟩ := main
  change W ≤ log (M:ℝ) at Mlo
  change log (M:ℝ) ≤ (5/4:ℝ)*W at Mhi
  change W/300 ≤ log (V:ℝ) at Vlo
  change log (V:ℝ) ≤ (9/20:ℝ)*W at Vhi
  change 1000*H N ≤ Y at Ylo
  change Y ≤ 1100*H N at Yhi
  have Vp : 0 < (V:ℝ) := Nat.cast_pos.mpr vp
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
  have tl : (43/100:ℝ)*W ≤ t := by linarith only [tId,Mlo,Vlo,pHi,lg8,ww]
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
    volume⟩

/-- Any reached routed side that grows at the fixed work-scale
rate meets the uniform denominator prime-price mesh. -/
theorem widthMargins : ∀ᶠ N : ℕ in atTop, ∀ V : ℕ,
    32≤V → workScale N/300≤log (V:ℝ) →
    mesh N≤V ∧ primePrice V≤(V:ℝ)/(32*mesh N) := by
  obtain ⟨T,large⟩ := eventually_atTop.mp primePriceSmall
  filter_upwards [meshRanges,
    workTop.eventually_ge_atTop (max 100000 (500*(log (T+1:ℕ)+1)))] with N meshInfo big
  intro V v32 vl
  let J : ℝ := mesh N
  let W := workScale N
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  have Wbig : (100000:ℝ)≤W := (le_max_left _ _).trans big
  have Tbig : 500*(log (T+1:ℕ)+1)≤W := (le_max_right _ _).trans big
  have Tle : T≤V := by
    have q : (0:ℝ)<(T+1:ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have v : log (T+1:ℕ)≤log (V:ℝ) := by linarith only [Tbig,vl,Wbig]
    exact ((Nat.le_succ _).trans (by exact_mod_cast (log_le_log_iff q vp).mp v))
  have vj : (32:ℝ)*J≤(V:ℝ)^(1/4:ℝ) := (log_le_log_iff (mul_pos (by norm_num) jp) (rpow_pos_of_pos vp _)).mp (by
    rw [log_rpow vp,log_mul (by norm_num) jp.ne']
    have jew : log J≤W/10000 := meshInfo.2.1
    linarith only [jew,vl,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)])
  have w1 : (1:ℝ)≤V := by exact_mod_cast (show 1≤V by omega)
  have size : mesh N≤V := by
    have r := vj.trans ((rpow_le_rpow_of_exponent_le w1 (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one (V:ℝ)))
    exact Nat.cast_le.mp (show J≤(V:ℝ) by linarith only [r,jp])
  refine ⟨size,(large V Tle).trans ?_⟩
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<32) jp)).mpr
  have r := mul_le_mul_of_nonneg_left vj (rpow_nonneg vp.le (3/4:ℝ))
  rw [←rpow_add vp] at r
  norm_num at r
  exact r

theorem originalPopulation (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (M V p : ℕ), 0<V → p.Prime →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300≤log (V:ℝ) → log (V:ℝ)≤(9/20:ℝ)*workScale N →
    log (p:ℝ)≤(5/9:ℝ)*workScale N →
    workScale N/5000≤2*log (V:ℝ)-log (p:ℝ) →
    let y := rationalCutoff N
    let m := reference y M V p
    let J := mesh N
    let Δ := paidError y M V p
    0 < m ∧
    (∀Q∈fieldPrimes M,∀r∈offsets M,¬bad J y M V p Q r →
        m/2≤(points y M V p Q r).card ∧ (points y M V p Q r).card≤(5/2:ℝ)*m ∧
        ∀i∈range J,∀k∈range J,((cellPoints J y M V p Q r i k).card:ℝ)≤262145*m/(J:ℝ)^2) ∧
    badChance J y M V p≤(4+(J:ℝ)^4)*Δ/m^2 ∧
    originalMean M (fun Q r => ((points y M V p Q r).card:ℝ)^2)≤8*m^2+2*Δ ∧
    originalMean M (fun Q r => if bad J y M V p Q r then ((points y M V p Q r).card:ℝ)^2 else 0)≤
      (34+8*(J:ℝ)^4)*Δ ∧
    originalMean M (fun Q r => ∑i∈range J,∑k∈range J,((cellPoints J y M V p Q r i k).card:ℝ)^2)≤
      2*(262144:ℝ)^2*m^2/(J:ℝ)^2+2*Δ := by
  obtain ⟨u₀,valid⟩ := eventually_atTop.mp (populationFromRH rh)
  filter_upwards [ranges,widthMargins,meshRanges,workTop.eventually_ge_atTop 1,
    scaleTop.eventually_ge_atTop (4096*u₀)] with N input width mesh Wbig big
  intro M V p vp pp mLo mHi vLo vHi pHi volume y m J Δ
  obtain ⟨m32,v32,e64,guards,x1,_,_,_,ul,uh,uy,yu,eq,_,_⟩ :=
    input M V p vp pp mLo mHi vLo vHi pHi volume
  obtain ⟨jv,vprice⟩ := width V v32 vLo
  have mlow : workScale N/300≤log (M:ℝ) := by linarith only [mLo,Wbig]
  have j1 : (1:ℝ) ≤ FifthOwnRationalPopulation.mesh N := Nat.one_le_cast.mpr ((by decide : 1≤2).trans mesh.1)
  have mprice := (width M m32 mlow).2.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg M)
    (by norm_num : (0:ℝ)<32) (by linarith only [j1]))
  let u := log (tops M V p:ℝ)/log (y:ℝ)
  have lu : u₀≤u := by change rootScale N≤4096*u at ul; linarith only [ul,big]
  obtain ⟨a,b⟩ := mesh.2.2 u ul uh
  exact valid u lu (rationalBits N) J M V p e64 mesh.1 m32 v32 jv pp guards x1 uy yu eq a b mprice vprice

theorem logDensity (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (M V p : ℕ), 0<V → p.Prime →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300≤log (V:ℝ) → log (V:ℝ)≤(9/20:ℝ)*workScale N →
    log (p:ℝ)≤(5/9:ℝ)*workScale N →
    workScale N/5000≤2*log (V:ℝ)-log (p:ℝ) →
    -3*H N≤log (SmoothRatios.Ψ (rationalCutoff N) (tops M V p)/(tops M V p:ℝ)) := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  filter_upwards [ranges,geometry,scaleTop.eventually_ge_atTop (max 4400 (4096*u0)),
    lamTop.eventually_ge_atTop 530,timeTop.eventually_ge_atTop 1] with N shapes g scaleBig lamBig H1
  intro M V p vp pp mLo mHi vLo vHi pHi volume
  obtain ⟨_,_,e64,_,_,_,_,_,low,hi,uy,yu,eq,_,_⟩ := shapes M V p vp pp mLo mHi vLo vHi pHi volume
  let u := log (tops M V p:ℝ)/log (rationalCutoff N:ℝ)
  let x := rootScale N
  have big : (4400:ℝ)≤x := (le_max_left _ _).trans scaleBig
  have low' : x≤4096*u := low
  have xp : 0<x := by linarith only [big]
  have up : 0<u := pos_of_mul_pos_right (xp.trans_le low') (by norm_num : (0:ℝ)≤4096)
  have Lpos : 0<TiltedPrimeBand.L u := log_pos (by change (1:ℝ)<8*u;linarith only [big,low'])
  have large : u0≤u := by
    have b := (le_max_right _ _).trans scaleBig
    change 4096*u0≤x at b
    linarith only [b,low']
  have nlog := rootIdentity g.1 g.2.1
  have xw : 8≤workScale N := by
    have h := mul_le_mul_of_nonneg_left H1 xp.le
    change x*1≤workScale N at h
    linarith only [h,big]
  have uLog : 8*u≤log (N:ℝ) := by
    rw [←nlog]
    have m := mul_le_mul_of_nonneg_left xw xp.le
    change x*8≤_ at m
    linarith only [m,show u≤x from hi]
  have l : TiltedPrimeBand.L u≤lam N := log_le_log (by positivity : (0:ℝ)<8*u) uLog
  have l' : log u≤lam N := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have LL : log (TiltedPrimeBand.L u)≤lam N := by
    have h := log_le_sub_one_of_pos Lpos
    linarith only [h,l]
  have hu : u*lam N≤H N := mul_le_mul_of_nonneg_right hi (zero_le_one.trans g.2.1)
  have first := mul_le_mul_of_nonneg_left l' up.le
  have second := mul_le_mul_of_nonneg_left LL up.le
  have third := mul_le_mul_of_nonneg_left lamBig up.le
  have h := valid u large (rationalBits N) e64 uy yu
  change |log (SmoothRatios.Ψ (rationalCutoff N) (exp (u*log (rationalCutoff N:ℝ)))/
    exp (u*log (rationalCutoff N:ℝ)))+u*log u|≤u*(530+log (TiltedPrimeBand.L u)) at h
  rw [←eq] at h
  linarith only [(abs_le.mp h).1,first,second,third,hu]

theorem referencePrice (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (M V p : ℕ), 0<V → p.Prime →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300≤log (V:ℝ) → log (V:ℝ)≤(9/20:ℝ)*workScale N →
    log (p:ℝ)≤(5/9:ℝ)*workScale N →
    workScale N/5000≤2*log (V:ℝ)-log (p:ℝ) →
    (V:ℝ)^2/p*exp (-(4*H N))≤reference (rationalCutoff N) M V p := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [ranges,widthMargins,meshRanges,logDensity rh,
    IntegerInputScales.geometry,scaleTop.eventually_ge_atTop (max 1000000 (4096*u0)),
    timeTop.eventually_ge_atTop 100000000] with N shapes widths meshInfo densLog g xBig Hbig
  intro M V p vp pp mLo mHi vLo vHi pHi volume
  obtain ⟨M32,V32,e64,_,X1,_,_,_,low,_,uy,yu,eq,shift,_⟩ :=
    shapes M V p vp pp mLo mHi vLo vHi pHi volume
  let y := rationalCutoff N
  let X := tops M V p
  let u := log (X:ℝ)/log (y:ℝ)
  let A : ℝ := (nums y M V p).card
  let B : ℝ := (dens V).card
  let P := SmoothRatios.Ψ y X
  let m := reference y M V p
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le V32)
  have Vl : 0<log (V:ℝ) := log_pos (by exact_mod_cast ((by decide : 1<32).trans_le V32))
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr X1
  have Pp : 0<P := SmoothRatios.positive (by exact_mod_cast X1)
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have large : u0≤u := by
    have b := (le_max_right _ _).trans xBig
    change 4096*u0≤rootScale N at b
    change rootScale N≤4096*u at low
    linarith only [b,low]
  have ALo : P/8≤A := (valid _ large (rationalBits N) M V p e64 uy yu eq).1
  have J1 : (1:ℝ) ≤ FifthOwnRationalPopulation.mesh N := by exact_mod_cast (show 1 ≤ FifthOwnRationalPopulation.mesh N from (by decide : 1≤2).trans meshInfo.1)
  have priceV : primePrice V≤(V:ℝ)/32 := (widths V V32 vLo).2.trans (div_le_div_of_nonneg_left Vp.le
    (by norm_num : (0:ℝ)<32) (by linarith only [J1] : (32:ℝ)≤32*mesh N))
  have BLo : (V:ℝ)/(8*log (V:ℝ))≤B := denominatorCount rh V32 priceV
  have Ap := (div_pos Pp (by norm_num : (0:ℝ)<8)).trans_le ALo
  have Bp := (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)).trans_le BLo
  have mp : 0 < m := div_pos (mul_pos Ap Bp) Mp
  have a := log_le_log (div_pos Pp (by norm_num : (0:ℝ)<8)) ALo
  rw [log_div Pp.ne' (by norm_num)] at a
  have b := log_le_log (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)) BLo
  rw [log_div Vp.ne' (mul_pos (by norm_num : (0:ℝ)<8) Vl).ne',log_mul (by norm_num) Vl.ne'] at b
  have den := densLog M V p vp pp mLo mHi vLo vHi pHi volume
  change -3*H N≤log (P/(X:ℝ)) at den
  rw [log_div Pp.ne' Xp.ne'] at den
  change log ((M:ℝ)*(V:ℝ)/(8*p))-log 2≤log (X:ℝ) at shift
  rw [log_div (mul_pos Mp Vp).ne' (mul_pos (by norm_num : (0:ℝ)<8) ppos).ne',
    log_mul Mp.ne' Vp.ne',log_mul (by norm_num) ppos.ne'] at shift
  have logForm : log m=log A+log B-log (M:ℝ) := by
    change log (A*B/(M:ℝ))=_
    rw [log_div (mul_pos Ap Bp).ne' Mp.ne',log_mul Ap.ne' Bp.ne']
  have lv : log (log (V:ℝ))≤lam N := by
    have d1 : 1≤rootScale N := Real.one_le_rpow g.1 (by norm_num)
    have Wp : 0<workScale N := mul_pos (zero_lt_one.trans_le d1) (by linarith only [Hbig])
    have h : log (V:ℝ)≤(9/20:ℝ)*workScale N := vHi
    have l := rootIdentity g.1 g.2.1
    have mm := mul_le_mul_of_nonneg_right d1 Wp.le
    rw [l,one_mul] at mm
    exact log_le_log Vl (by linarith only [mm,h,Wp])
  have lH : 1000000*lam N≤H N :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans xBig) (zero_le_one.trans g.2.1)
  have c8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have c2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have targetpos : 0<(V:ℝ)^2/p*exp (-(4*H N)) := mul_pos (div_pos (sq_pos_of_pos Vp) ppos) (exp_pos _)
  apply (log_le_log_iff targetpos mp).mp
  rw [log_mul (div_pos (sq_pos_of_pos Vp) ppos).ne' (exp_pos _).ne',log_exp,
    log_div (sq_pos_of_pos Vp).ne' ppos.ne',log_pow,Nat.cast_ofNat]
  linarith only [a,b,den,shift,logForm,lv,lH,c8,c2,Hbig]

theorem referenceFloor (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (M V p : ℕ), 0<V → p.Prime →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300≤log (V:ℝ) → log (V:ℝ)≤(9/20:ℝ)*workScale N →
    log (p:ℝ)≤(5/9:ℝ)*workScale N →
    workScale N/5000≤2*log (V:ℝ)-log (p:ℝ) →
    exp (workScale N/6000) ≤ reference (rationalCutoff N) M V p := by
  filter_upwards [referencePrice rh,scaleTop.eventually_ge_atTop (120000:ℝ),
    timeTop.eventually_ge_atTop 0] with N floor aBig H0
  intro M V p vp pp mLo mHi vLo vHi pHi volume
  have pp' : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have vp' : 0<(V:ℝ) := Nat.cast_pos.mpr vp
  apply le_trans _ (floor M V p vp pp mLo mHi vLo vHi pHi volume)
  apply (log_le_log_iff (exp_pos _) (mul_pos (div_pos (sq_pos_of_pos vp') pp') (exp_pos _))).mp
  rw [log_mul (div_pos (sq_pos_of_pos vp') pp').ne' (exp_pos _).ne',log_exp,log_div
    (sq_pos_of_pos vp').ne' pp'.ne',log_pow,Nat.cast_ofNat,log_exp]
  have t := mul_le_mul_of_nonneg_right aBig H0
  change 120000*H N≤workScale N at t
  linarith only [volume,t]

theorem relativeResidual (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (M V p : ℕ), 0<V → p.Prime →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300≤log (V:ℝ) → log (V:ℝ)≤(9/20:ℝ)*workScale N →
    log (p:ℝ)≤(5/9:ℝ)*workScale N →
    workScale N/5000≤2*log (V:ℝ)-log (p:ℝ) →
    paidError (rationalCutoff N) M V p/(reference (rationalCutoff N) M V p)^2≤exp (-workScale N/12000) := by
  have growth := (tendsto_exp_mul_div_rpow_atTop 2 (1/12000) (by norm_num : (0:ℝ)<1/12000)).comp workTop
  filter_upwards [ranges,referenceFloor rh,widthMargins,meshRanges,
    growth.eventually_ge_atTop 32000,workTop.eventually_ge_atTop 1024]
      with N shapes refs width meshInfo growth Wbig
  intro M V p vp pp mLo mHi vLo vHi pHi volume
  let y := rationalCutoff N
  let X := tops M V p
  let T := X*V
  let m := reference y M V p
  let W := workScale N
  obtain ⟨M32,V32,_,_,X1,TM,_,_,_,_,_,_,_,_,_⟩ := shapes M V p vp pp mLo mHi vLo vHi pHi volume
  have Tp : 0<T := Nat.mul_pos (by omega) ((by decide : 0<32).trans_le V32)
  have Wp : 0<W := by linarith only [Wbig]
  have mpos : 0 < m := (exp_pos _).trans_le (refs M V p vp pp mLo mHi vLo vHi pHi volume)
  have Mu : log (M:ℝ)≤(5/4:ℝ)*W := mHi
  have Tl : (T.size:ℝ)≤6*W := by
    have sz := logSize Tp
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ)≤(M:ℝ)^2 by exact_mod_cast TM)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [sz,h,Mu,Wbig]
  have poly : 4224*log (M:ℝ)*(T.size:ℝ)≤32000*W^2 := by
    have t := mul_le_mul Mu Tl (Nat.cast_nonneg _) (by positivity : 0≤(5/4:ℝ)*W)
    nlinarith only [t,sq_nonneg W]
  have eg : 32000*W^2≤exp (W/12000) := by
    change 32000≤exp ((1/12000:ℝ)*W)/W^(2:ℝ) at growth
    rw [rpow_two] at growth
    have o := (le_div_iff₀ (sq_pos_of_pos Wp)).mp growth
    simpa only [div_eq_mul_inv,one_mul,mul_comm W] using o
  have mlow : workScale N/300≤log (M:ℝ) := by linarith only [mLo,Wbig]
  have j1 : (1:ℝ) ≤ mesh N := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshInfo.1)
  have mprice := (width M M32 mlow).2.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg M)
    (by norm_num : (0:ℝ)<32) (by linarith only [j1]))
  have init := relativeErrorFromRH rh M32 mpos mprice TM
  change _≤4224*log (M:ℝ)*(T.size:ℝ)/m at init
  refine init.trans ((div_le_div₀ (by positivity) (poly.trans eg) (exp_pos _) (refs M V p vp pp mLo mHi vLo vHi pHi volume)).trans_eq ?_)
  rw [←exp_sub]
  congr 1
  ring

theorem logDensitySharp (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ (M V p : ℕ), 0<V → p.Prime →
    workScale N ≤ log (M:ℝ) → log (M:ℝ) ≤ (5/4:ℝ)*workScale N →
    workScale N/300≤log (V:ℝ) → log (V:ℝ)≤(9/20:ℝ)*workScale N →
    log (p:ℝ)≤(5/9:ℝ)*workScale N →
    workScale N/5000≤2*log (V:ℝ)-log (p:ℝ) →
    -(1/100:ℝ)*H N≤log (SmoothRatios.Ψ (rationalCutoff N) (tops M V p)/(tops M V p:ℝ)) := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  filter_upwards [ranges,geometry,mainRanges,scaleTop.eventually_ge_atTop (max 4400 (4096*u0)),
    lamTop.eventually_ge_atTop 530,timeTop.eventually_ge_atTop 1] with N shapes g main scaleBig lamBig H1
  intro M V p vp pp mLo mHi vLo vHi pHi volume
  obtain ⟨_,_,e64,_,_,_,_,Xhi,low,hi,uy,yu,eq,_,_⟩ := shapes M V p vp pp mLo mHi vLo vHi pHi volume
  let u := log (tops M V p:ℝ)/log (rationalCutoff N:ℝ)
  let x := rootScale N
  have big : (4400:ℝ)≤x := (le_max_left _ _).trans scaleBig
  have low' : x≤4096*u := low
  have xp : 0<x := by linarith only [big]
  have up : 0<u := pos_of_mul_pos_right (xp.trans_le low') (by norm_num : (0:ℝ)≤4096)
  have Lpos : 0<TiltedPrimeBand.L u := log_pos (by change (1:ℝ)<8*u;linarith only [big,low'])
  have large : u0≤u := by
    have b := (le_max_right _ _).trans scaleBig
    change 4096*u0≤x at b
    linarith only [b,low']
  have nlog := rootIdentity g.1 g.2.1
  have xw : 8≤workScale N := by
    have h := mul_le_mul_of_nonneg_left H1 xp.le
    change x*1≤workScale N at h
    linarith only [h,big]
  have uLog : 8*u≤log (N:ℝ) := by
    rw [←nlog]
    have m := mul_le_mul_of_nonneg_left xw xp.le
    change x*8≤_ at m
    linarith only [m,show u≤x from hi]
  have l : TiltedPrimeBand.L u≤lam N := log_le_log (by positivity : (0:ℝ)<8*u) uLog
  have l' : log u≤lam N := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have LL : log (TiltedPrimeBand.L u)≤lam N := by
    have h := log_le_sub_one_of_pos Lpos
    linarith only [h,l]
  have Ylo : 1000*H N≤log (rationalCutoff N:ℝ) := main.2.2.2.2.2.2.1
  have Hp : 0<H N := by linarith only [H1]
  have Yp : 0<log (rationalCutoff N:ℝ) := (mul_pos (by norm_num) Hp).trans_le Ylo
  have uSmall : u≤x/400 := by
    apply (div_le_iff₀ Yp).mpr
    have z := mul_le_mul_of_nonneg_left Ylo (show 0≤x/400 by positivity)
    change log (tops M V p:ℝ)≤x/400*log (rationalCutoff N:ℝ)
    change log (tops M V p:ℝ)≤2*(x*H N) at Xhi
    nlinarith only [Xhi,z,mul_nonneg xp.le Hp.le]
  have hu : u*lam N≤H N/400 := by
    change u*lam N≤(x*lam N)/400
    rw [←div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right uSmall (zero_le_one.trans g.2.1)
  have first := mul_le_mul_of_nonneg_left l' up.le
  have second := mul_le_mul_of_nonneg_left LL up.le
  have third := mul_le_mul_of_nonneg_left lamBig up.le
  have h := valid u large (rationalBits N) e64 uy yu
  change |log (SmoothRatios.Ψ (rationalCutoff N) (exp (u*log (rationalCutoff N:ℝ)))/
    exp (u*log (rationalCutoff N:ℝ)))+u*log u|≤u*(530+log (TiltedPrimeBand.L u)) at h
  rw [←eq] at h
  linarith only [(abs_le.mp h).1,first,second,third,hu,Hp]

end Wave3GMainEarlyPopulation

#print axioms Wave3GMainEarlyPopulation.ranges

#print axioms Wave3GMainEarlyPopulation.originalPopulation

#print axioms Wave3GMainEarlyPopulation.logDensity

#print axioms Wave3GMainEarlyPopulation.referenceFloor

#print axioms Wave3GMainEarlyPopulation.relativeResidual

#print axioms Wave3GMainEarlyPopulation.logDensitySharp
