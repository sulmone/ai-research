/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage2PhysicalScales
public import Wave3GShiftedEndpoint
public import Wave3GMainTerminalRoom

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalBox

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales OriginalMainOrdinaryWindows
open TenScreenSchedule Wave3GMainTerminalRoom
open scoped Topology

set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

/-- The actual Main radius includes its wider resident coefficient
noise. The spectral margin uses the smaller reached reserve. -/
theorem scalar_box (rh : RiemannHypothesis) {b : ℝ}
    (lo : A_10 ≤ b) (hi : b ≤ 24/25) (K ε : ℝ) (eps : 0 < ε) (small : ε ≤ 1/100)
    (σ : ℕ→ℕ) (σPos : ∀ᶠ N in atTop, 0<σ N)
    (σLimit : Tendsto (fun N => log (σ N:ℝ)/workScale N) atTop (𝓝 mainNoiseRate)) :
    ∀ᶠ N : ℕ in atTop, ∀ (q h v p : ℕ) (t : ℝ),
    let δ := delta_10
    0 < q → 0 < p → 0 < h →
    (height δ N : ℝ)*(alphabet δ b N : ℝ)/8 ≤ h →
    (h : ℝ) ≤ (height δ N : ℝ)*(alphabet δ b N : ℝ) →
    (alphabet δ b N : ℝ)/2 ≤ v → v ≤ alphabet δ b N →
    0 ≤ t → t ≤ 1 → log (q : ℝ) ≤ K * H N → log (p : ℝ) ≤ K * H N →
    let X := (outer δ N q h v t / (p : ℝ))*((σ N:ℝ)/noise N)
    let e := bits δ b N
    let Y := levelY e
    let u := log X/Y
    let f := smallWidth N.size ⌈u⌉₊
    let T : ℝ := X/(8*(N.size:ℝ)^11)
    0 < X ∧ 0 < T ∧ h ≤ N ∧ (h.size : ℝ) ≤ 8*workScale N ∧
    H N ≤ 2*Y ∧ Y ≤ 20*workScale N ∧ rootScale N/10 ≤ u ∧ u ≤ 3*rootScale N ∧
    (workScale N + rootScale N*Y)/20 ≤ 15*log X - 33*log ((h : ℝ)/f) ∧
    2 ≤ T/(h:ℝ) ∧ 4*exp (-H N) ≤ SmoothRatios.Ψ (2^e) X/X ∧
    (1/2:ℝ)*exp (-( (1/δ+δ*b+mainNoiseRate)/(3*b) + ε )*H N) ≤ SmoothRatios.Ψ (2^e) X/X := by
  let δ := delta_10
  have bp : 0<b := by linarith only [lo,show 0<A_10 by norm_num [A_10]]
  have dp : 0<δ := by norm_num [δ,delta_10]
  let a := 1/δ+δ*b+mainNoiseRate
  have invHi : 1/δ < 12225/10000 := by norm_num [δ,delta_10]
  have rateLo : (26968/10000:ℝ) < a := by
    dsimp only [a,δ]
    norm_num [delta_10,mainNoiseRate,A_10] at lo ⊢
    linarith only [lo]
  have rateHi : a < (271/100:ℝ) := by
    dsimp only [a,δ]
    norm_num [delta_10,mainNoiseRate] at ⊢
    linarith only [hi]
  have Ylo : (94/100:ℝ) < b := by norm_num [A_10] at lo; linarith only [lo]
  have Yhi : b < 1 := by linarith only [hi]
  have shifted := (centerScale δ b dp bp).add (σLimit.sub noiseCost)
  simp only [sub_zero] at shifted
  have low := shifted.sub (costScale δ K dp)
  have high := shifted.add (costScale δ K dp)
  simp only [sub_zero, add_zero] at low high
  have logh := (heightScale δ dp).add (AuxiliaryCroppedDensity.cutoffWork δ b dp bp)
  simp only [add_zero] at logh
  have dRate : a/(3*b)+ε ≤ 49/50 := by
    have z : a/(3*b) ≤ 97/100 := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) bp)).mpr (by
      norm_num [A_10] at lo
      linarith only [rateHi,lo])
    linarith only [z,small]
  filter_upwards [low.eventually (lt_mem_nhds rateLo),
    high.eventually (gt_mem_nhds rateHi),
    logh.eventually (gt_mem_nhds invHi),
    (alphabetScale δ b dp bp).eventually (lt_mem_nhds Ylo),
    (alphabetScale δ b dp bp).eventually (gt_mem_nhds Yhi),
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_gt_atTop 0,
    scaleTop.eventually_ge_atTop 10000, timeTop.eventually_ge_atTop 400,
    workTop.eventually_ge_atTop 1, IntegerInputScales.geometry,
    eventually_gt_atTop (0 : ℕ), OriginalMainOrdinaryWindows.overhead,
    Wave3GShiftedEndpoint.density rh δ b δ b K 0 ε mainNoiseRate σ σPos σLimit
      (by norm_num [mainNoiseRate]) dp bp dp bp le_rfl eps,σPos]
    with N low high logh ylo yhi mp xbig Hbig wbig geom np mesh dens σp
  intro q h v p t δ' qp pp hp hL hU vL vU t0 t1 qU pU X e Y u f T
  have H0 : 0 < H N := by linarith only [Hbig]
  have w0 : 0 < workScale N := by linarith only [wbig]
  have root0 : 0 < rootScale N := by linarith only [xbig]
  have h0 : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have V0 : 0 < (alphabet δ b N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have m0 : 0 < (height δ N:ℝ) := Nat.cast_pos.mpr mp
  obtain ⟨Xp0,env0⟩ := endpoint np mp qp pp hp hL hU vL vU t0 t1 qU pU
  let X₀ := outer δ N q h v t/(p:ℝ)
  change 0<X₀ at Xp0
  change |log X₀-center δ b N|≤cost δ K N at env0
  have σ0 : 0<(σ N:ℝ) := Nat.cast_pos.mpr σp
  have noise0 : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Xp : 0<X := mul_pos Xp0 (div_pos σ0 noise0)
  have Xeq : log X = log X₀+(log (σ N:ℝ)-log (noise N:ℝ)) := by
    change log (X₀*((σ N:ℝ)/noise N)) = _
    rw [log_mul Xp0.ne' (div_pos σ0 noise0).ne',log_div σ0.ne' noise0.ne']
  have Xlo : (26968/10000:ℝ)*workScale N ≤ log X := by
    rw [←sub_div,←add_div,←sub_div] at low
    have l := (lt_div_iff₀ w0).mp low
    linarith only [l, Xeq, (abs_le.mp env0).1]
  have Xhi : log X ≤ (271/100:ℝ)*workScale N := by
    rw [←sub_div,←add_div,←add_div] at high
    have l := (div_lt_iff₀ w0).mp high
    linarith only [l, Xeq, (abs_le.mp env0).2]
  have hhi : log (h:ℝ) ≤ (12225/10000)*workScale N := by
    rw [←add_div] at logh
    have l := (div_lt_iff₀ w0).mp logh
    have lh := log_le_log h0 hU
    rw [log_mul m0.ne' V0.ne'] at lh
    linarith only [l,lh]
  have hN : h ≤ N := by
    apply Nat.cast_le.mp ((log_le_log_iff h0 (Nat.cast_pos.mpr np)).mp _)
    rw [← rootIdentity geom.1 geom.2.1]
    exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [xbig]) w0.le)
  have hSize : (h.size:ℝ) ≤ 8*workScale N := by
    linarith only [logSize hp,hhi,wbig]
  have yL : (94/100)*H N ≤ Y := ((lt_div_iff₀ H0).mp ylo).le
  have yU : Y ≤ H N := by
    change log (alphabet δ b N:ℝ) ≤ H N
    simpa only [one_mul] using ((div_lt_iff₀ H0).mp yhi).le
  have yp : 0 < Y := by linarith only [yL,H0]
  have wH : 10000*H N ≤ workScale N := mul_le_mul_of_nonneg_right xbig H0.le
  have uL : rootScale N/10 ≤ u := by
    apply (le_div_iff₀ yp).mpr
    have q := mul_le_mul_of_nonneg_left yU root0.le
    change rootScale N*Y ≤ workScale N at q
    linarith only [q,Xlo,w0]
  have uU : u ≤ 3*rootScale N := by
    apply (div_le_iff₀ yp).mpr
    have q := mul_le_mul_of_nonneg_left yL root0.le
    change rootScale N*(94/100*H N) ≤ rootScale N*Y at q
    have q' : (94/100)*workScale N ≤ rootScale N*Y := by
      unfold workScale
      linarith only [q]
    linarith only [Xhi,q',w0]
  have ⟨j2,kp,_,fp,_,Ap,meshH,_,_⟩ := mesh u uL uU
  have j0 : 0 < (N.size : ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have j1 : (1:ℝ) ≤ N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have k0 : 0 < (⌈u⌉₊:ℝ) := Nat.cast_pos.mpr kp
  have k1 : (1:ℝ) ≤ ⌈u⌉₊ := Nat.one_le_cast.mpr kp
  let A := 512*(N.size:ℝ)^11*(⌈u⌉₊:ℝ)
  have fp' : 0 < f := fp
  have smallf : 1/f ≤ A := by
    change 1 / (1/(128*(N.size:ℝ)*(⌈u⌉₊:ℝ))) ≤ _
    rw [one_div_one_div]
    dsimp only [A]
    have j11 : (N.size:ℝ) ≤ (N.size:ℝ)^11 := le_self_pow₀ j1 (by decide)
    apply mul_le_mul_of_nonneg_right _ k0.le
    linarith only [j11,j0]
  have fprice : log (1/f) ≤ H N/2 :=
    (log_le_log (one_div_pos.mpr fp') smallf).trans meshH
  have hprice : log ((h:ℝ)/f) ≤ (12226/10000)*workScale N := by
    rw [log_div h0.ne' fp'.ne']
    rw [log_div one_ne_zero fp'.ne', log_one, zero_sub] at fprice
    linarith only [hhi,fprice,wH,w0]
  have spectral : (workScale N + rootScale N*Y)/20 ≤ 15*log X-33*log ((h:ℝ)/f) := by
    have q : rootScale N*Y ≤ workScale N := mul_le_mul_of_nonneg_left yU root0.le
    linarith only [Xlo,hprice,q,w0]
  have T0 : 0<T := div_pos Xp (by positivity)
  have wide : 2 ≤ T/(h:ℝ) := by
    have c0 : 0 < 16*(N.size:ℝ)^11 := by positivity
    have cA : 16*(N.size:ℝ)^11 ≤ A := by
      dsimp only [A]
      nlinarith only [pow_pos j0 11, mul_nonneg (sub_nonneg.mpr k1) (pow_nonneg j0.le 11)]
    have logc := (log_le_log c0 cA).trans meshH
    have mult : (16*(N.size:ℝ)^11)*(h:ℝ) ≤ X := by
      apply (log_le_log_iff (mul_pos c0 h0) Xp).mp
      rw [log_mul c0.ne' h0.ne']
      linarith only [Xlo,hhi,logc,wH,w0]
    apply (le_div_iff₀ h0).mpr
    apply (le_div_iff₀ (by positivity : 0<8*(N.size:ℝ)^11)).mpr
    exact (le_of_eq (by ring)).trans mult
  have ⟨floorDense, sharpDense⟩ : 4*exp (-H N) ≤ SmoothRatios.Ψ (2^e) X/X ∧
      (1/2:ℝ)*exp (-(a/(3*b)+ε)*H N) ≤ SmoothRatios.Ψ (2^e) X/X := by
    have quote := dens q h v p t X qp pp hp hL hU vL vU t0 t1 qU pU
    have Xtwo : X/2 ≤ X := div_le_self Xp.le (by norm_num)
    have ⟨floorPos, density⟩ := quote (by simpa only [rpow_zero,mul_one] using Xtwo) le_rfl
    have floorEq : SmoothRatios.Ψ (2^e) (⌊X⌋₊ : ℕ) = SmoothRatios.Ψ (2^e) X := by
      simp [SmoothRatios.Ψ]
    rw [show alphabet δ b N = 2^e from rfl, floorEq] at density
    have fx0 : 0 < (⌊X⌋₊:ℝ) := Nat.cast_pos.mpr floorPos
    have Xbig : 2 ≤ X := by
      have one := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      apply (log_le_log_iff (by norm_num : (0:ℝ)<2) Xp).mp
      linarith only [one,Xlo,wbig]
    have floorHalf : X/2 ≤ (⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,Xbig]
    have ratePay : exp (-(49/50)*H N) ≤ exp (-(a/(3*b)+ε)*H N) :=
      exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right dRate H0.le])
    have d' : exp (-(a/(3*b)+ε)*H N) ≤ SmoothRatios.Ψ (2^e) X/(⌊X⌋₊:ℝ) := by
      simpa only [a, neg_mul] using density
    have count := (le_div_iff₀ fx0).mp (ratePay.trans d')
    have count' := (mul_le_mul_of_nonneg_left floorHalf (exp_pos _).le).trans count
    have expGap : 8 ≤ exp (H N/50) := by
      exact (show (8:ℝ) ≤ H N/50+1 by linarith only [Hbig]).trans (add_one_le_exp (H N/50))
    have e8 : 8*exp (-H N) ≤ exp (-(49/50)*H N) := by
      have z := mul_le_mul_of_nonneg_right expGap (exp_pos (-H N)).le
      rw [←exp_add] at z
      convert z using 2; ring
    constructor
    · apply (le_div_iff₀ Xp).mpr
      exact (show 4*exp (-H N)*X ≤ exp (-(49/50)*H N)*(X/2) by
        calc
          _ = (8*exp (-H N))*(X/2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e8 (by positivity)).trans count'
    · apply (le_div_iff₀ Xp).mpr
      calc
        _ = exp (-(a/(3*b)+ε)*H N)*(X/2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left floorHalf (exp_pos _).le).trans ((le_div_iff₀ fx0).mp d')
  exact ⟨Xp,T0,hN,hSize,by linarith only [yL,H0],by linarith only [yU,wH,w0],
    uL,uU,spectral,wide,floorDense,sharpDense⟩

end Wave3GMainTerminalBox

#print axioms Wave3GMainTerminalBox.scalar_box
