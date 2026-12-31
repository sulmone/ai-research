/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage2RelaxedCarrier
public import PhysicalAuxiliaryLatticeTail
public import PhysicalAuxiliaryBaseCenter
public import FifthOwnProxyLaw
public import AuxiliaryFiniteTransfer
import all PhysicalAuxiliaryLatticeTail
import all PhysicalAuxiliaryBaseCenter
import all FifthOwnProxyLaw
import all AuxiliaryFiniteTransfer

@[expose] public section

noncomputable section
namespace Stage2PhysicalScales

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales OriginalMainOrdinaryWindows
open scoped Topology

set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

def degreeCoefficient (b : ℝ) : ℝ := 3*b/2

private theorem rateBounds {b : ℝ} (lo : 19/20 ≤ b) (hi : b ≤ 24/25) :
    let δ := degreeCoefficient b
    0 < b ∧ 0 < δ ∧ δ < 2 ∧ 1/δ < 3/4 ∧ 2 < 1/δ+δ*b ∧ 1/δ+δ*b < 9/4 := by
  intro δ
  have δlo : 57/40 ≤ δ := by dsimp [δ, degreeCoefficient]; linarith only [lo]
  have δhi : δ ≤ 36/25 := by dsimp [δ, degreeCoefficient]; linarith only [hi]
  have bp : 0 < b := by linarith only [lo]
  have dp : 0 < δ := by linarith only [δlo]
  have invLo : 2/3 < 1/δ := (lt_div_iff₀ dp).2 (by linarith only [δhi])
  have invHi : 1/δ < 3/4 := (div_lt_iff₀ dp).2 (by linarith only [δlo])
  have mulLo := mul_le_mul δlo lo (by norm_num : (0:ℝ) ≤ 19/20) dp.le
  have mulHi := mul_le_mul δhi hi bp.le (by norm_num : (0:ℝ) ≤ 36/25)
  exact ⟨bp, dp, by linarith only [δhi], invHi, by linarith only [invLo,mulLo],
    by linarith only [invHi,mulHi]⟩

/-- The radius and scalar mesh at Brown's exact width, in the degree
and cutoff range used by the Coppersmith panel. The two incoming logs
may be independently bounded on the time scale. -/
theorem scalar_box (rh : RiemannHypothesis) {b : ℝ}
    (lo : 19/20 ≤ b) (hi : b ≤ 24/25) (K ε : ℝ) (eps : 0 < ε) (small : ε ≤ 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (q h v p : ℕ) (t : ℝ),
    let δ := degreeCoefficient b
    0 < q → 0 < p → 0 < h →
    (height δ N : ℝ)*(alphabet δ b N : ℝ)/8 ≤ h →
    (h : ℝ) ≤ (height δ N : ℝ)*(alphabet δ b N : ℝ) →
    (alphabet δ b N : ℝ)/2 ≤ v → v ≤ alphabet δ b N →
    0 ≤ t → t ≤ 1 → log (q : ℝ) ≤ K * H N → log (p : ℝ) ≤ K * H N →
    let X := outer δ N q h v t / (p : ℝ)
    let e := bits δ b N
    let Y := levelY e
    let u := log X/Y
    let f := smallWidth N.size ⌈u⌉₊
    let T : ℝ := X/(8*(N.size:ℝ)^11)
    0 < X ∧ 0 < T ∧ h ≤ N ∧ (h.size : ℝ) ≤ 8*workScale N ∧
    H N ≤ 2*Y ∧ Y ≤ 20*workScale N ∧ rootScale N/10 ≤ u ∧ u ≤ 3*rootScale N ∧
    (workScale N + rootScale N*Y)/10 ≤ 15*log X - 33*log ((h : ℝ)/f) ∧
    2 ≤ T/(h:ℝ) ∧ 4*exp (-H N) ≤ SmoothRatios.Ψ (2^e) X/X ∧
    (1/2:ℝ)*exp (-( (1/δ+δ*b)/(3*b) + ε )*H N) ≤ SmoothRatios.Ψ (2^e) X/X := by
  let δ := degreeCoefficient b
  obtain ⟨bp,dp,_,invHi,rateLo,rateHi⟩ := rateBounds lo hi
  change 0 < δ at dp
  let a := 1/δ+δ*b
  change 2 < a at rateLo
  change a < 9/4 at rateHi
  have Ylo : (9/10:ℝ) < b := by linarith only [lo]
  have Yhi : b < 1 := by linarith only [hi]
  have low := (centerScale δ b dp bp).sub (costScale δ K dp)
  have high := (centerScale δ b dp bp).add (costScale δ K dp)
  simp only [sub_zero, add_zero] at low high
  have logh := (heightScale δ dp).add (AuxiliaryCroppedDensity.cutoffWork δ b dp bp)
  simp only [add_zero] at logh
  have dRate : a/(3*b)+ε ≤ 9/10 := by
    have z : a/(3*b) ≤ 17/20 := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) bp)).mpr (by linarith only [rateHi,lo])
    linarith only [z,small]
  filter_upwards [low.eventually (lt_mem_nhds rateLo),
    high.eventually (gt_mem_nhds rateHi),
    logh.eventually (gt_mem_nhds invHi),
    (alphabetScale δ b dp bp).eventually (lt_mem_nhds Ylo),
    (alphabetScale δ b dp bp).eventually (gt_mem_nhds Yhi),
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_gt_atTop 0,
    scaleTop.eventually_ge_atTop 10, timeTop.eventually_ge_atTop 80,
    workTop.eventually_ge_atTop 1, IntegerInputScales.geometry,
    eventually_gt_atTop (0 : ℕ), OriginalMainOrdinaryWindows.overhead,
    AuxiliaryCroppedDensity.endpointDensity rh δ b δ b K 0 ε dp bp dp bp le_rfl eps]
    with N low high logh ylo yhi mp xbig Hbig wbig geom np mesh dens
  intro q h v p t δ' qp pp hp hL hU vL vU t0 t1 qU pU X e Y u f T
  have H0 : 0 < H N := by linarith only [Hbig]
  have w0 : 0 < workScale N := by linarith only [wbig]
  have root0 : 0 < rootScale N := by linarith only [xbig]
  have h0 : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have V0 : 0 < (alphabet δ b N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have m0 : 0 < (height δ N:ℝ) := Nat.cast_pos.mpr mp
  have ⟨Xp, env⟩ := endpoint np mp qp pp hp hL hU vL vU t0 t1 qU pU
  change 0 < X at Xp
  change |log X - center δ b N| ≤ cost δ K N at env
  have Xlo : 2*workScale N ≤ log X := by
    rw [←sub_div] at low
    have l := (lt_div_iff₀ w0).mp low
    linarith only [l, (abs_le.mp env).1]
  have Xhi : log X ≤ (9/4)*workScale N := by
    rw [←add_div] at high
    have l := (div_lt_iff₀ w0).mp high
    linarith only [l, (abs_le.mp env).2]
  have hhi : log (h:ℝ) ≤ (3/4)*workScale N := by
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
  have yL : (9/10)*H N ≤ Y := ((lt_div_iff₀ H0).mp ylo).le
  have yU : Y ≤ H N := by
    change log (alphabet δ b N:ℝ) ≤ H N
    simpa only [one_mul] using ((div_lt_iff₀ H0).mp yhi).le
  have yp : 0 < Y := by linarith only [yL,H0]
  have wH : 10*H N ≤ workScale N := mul_le_mul_of_nonneg_right xbig H0.le
  have uL : rootScale N/10 ≤ u := by
    apply (le_div_iff₀ yp).mpr
    have q := mul_le_mul_of_nonneg_left yU root0.le
    change rootScale N*Y ≤ workScale N at q
    linarith only [q,Xlo,w0]
  have uU : u ≤ 3*rootScale N := by
    apply (div_le_iff₀ yp).mpr
    have q := mul_le_mul_of_nonneg_left yL root0.le
    change rootScale N*(9/10*H N) ≤ rootScale N*Y at q
    have q' : (9/10)*workScale N ≤ rootScale N*Y := by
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
  have hprice : log ((h:ℝ)/f) ≤ (4/5)*workScale N := by
    rw [log_div h0.ne' fp'.ne']
    rw [log_div one_ne_zero fp'.ne', log_one, zero_sub] at fprice
    linarith only [hhi,fprice,wH]
  have spectral : (workScale N + rootScale N*Y)/10 ≤ 15*log X-33*log ((h:ℝ)/f) := by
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
    have ratePay : exp (-(9/10)*H N) ≤ exp (-(a/(3*b)+ε)*H N) :=
      exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right dRate H0.le])
    have d' : exp (-(a/(3*b)+ε)*H N) ≤ SmoothRatios.Ψ (2^e) X/(⌊X⌋₊:ℝ) := by
      simpa only [a, neg_mul] using density
    have count := (le_div_iff₀ fx0).mp (ratePay.trans d')
    have count' := (mul_le_mul_of_nonneg_left floorHalf (exp_pos _).le).trans count
    have expGap : 8 ≤ exp (H N/10) := by
      exact (show (8:ℝ) ≤ H N/10+1 by linarith only [Hbig]).trans (add_one_le_exp (H N/10))
    have e8 : 8*exp (-H N) ≤ exp (-(9/10)*H N) := by
      have z := mul_le_mul_of_nonneg_right expGap (exp_pos (-H N)).le
      rw [←exp_add] at z
      convert z using 2; ring
    constructor
    · apply (le_div_iff₀ Xp).mpr
      exact (show 4*exp (-H N)*X ≤ exp (-(9/10)*H N)*(X/2) by
        calc
          _ = (8*exp (-H N))*(X/2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e8 (by positivity)).trans count'
    · apply (le_div_iff₀ Xp).mpr
      calc
        _ = exp (-(a/(3*b)+ε)*H N)*(X/2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left floorHalf (exp_pos _).le).trans ((le_div_iff₀ fx0).mp d')
  exact ⟨Xp,T0,hN,hSize,by linarith only [yL,H0],by linarith only [yU,wH,w0],
    uL,uU,spectral,wide,floorDense,sharpDense⟩


open FifthIncoming FifthChildAlgebra FifthSourceIdealPair

def pointConstant : ℝ := exp (-(16*Real.pi))/4096

theorem pointConstant_pos : 0 < pointConstant := by
  unfold pointConstant
  positivity

/-- A marked physical point on the relaxed rational carrier has the
full leading ordinary algebraic smoothness rate on its rooted coefficient
law. The caller can check coprimality of the rational height by a GCD. -/
theorem rooted_point_ideal (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {b : ℝ}
    (lo : 19/20 ≤ b) (hi : b ≤ 24/25)
    (K ε : ℝ) (K0 : 0 ≤ K) (eps : 0 < ε) (small : ε ≤ 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q p y Q r : ℕ) [Fact q.Prime],
    let δ := degreeCoefficient b
    let M := height δ N
    let V := alphabet δ b N
    n+2 = ActualFieldDegree.degree δ N → 2 < q → 0 < p → log (q:ℝ) ≤ K*H N →
    Q ∈ fieldPrimes M → r ∈ offsets M →
    ∀ (s : ZMod q), admissible q Q r s →
    ∀ (v : ℕ × ℕ), v ∈ AuxiliaryTaggedPoints.points q p y M V Q r s →
    N.Coprime (rationalHeight Q r v) →
    ∀ c e : ℕ → ℤ,
    FifthBaseCenter.homogeneous c (ActualFieldDegree.degree δ N) (r:ℤ) (Q:ℤ) = N →
    (∀ j : ℕ, 0 < j → j ≤ ActualFieldDegree.degree δ N → |(c j:ℝ)| ≤ (Q:ℝ)/2) →
    (∀ j : ℕ, 0 ≤ e j ∧ e j ≤ 1) →
    let f := FifthSourcePairCase.fixed n Q r c e
    FieldIncidences.evaluation f (r,Q) = N →
    IsCoprime (FieldIncidences.evaluation f v) (2:ℤ) →
    let test := fun a => ScalarPopulations.ordinary (alphabet δ b N)
      (FifthChildPointCase.value q Q r f v a)
    pointConstant * exp (-(((1/δ+δ*b)/(3*b)+ε)*H N)) ≤
      FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id
        (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) test := by
  let δ := degreeCoefficient b
  obtain ⟨bp,dp,du,_,_,_⟩ := rateBounds lo hi
  have Vroom (N : ℕ) (two : 2 ≤ alphabet δ b N)
      (power : (alphabet δ b N:ℝ) ≤ (height δ N:ℝ)^(1/2:ℝ)) :
      alphabet δ b N ≤ 3*height δ N/4 := by
    rw [←sqrt_eq_rpow] at power
    have V2 : (alphabet δ b N)^2 ≤ height δ N := by
      exact_mod_cast (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp power
    have t := Nat.mul_le_mul_right (alphabet δ b N) two
    rw [←pow_two] at t
    omega
  filter_upwards [scalar_box rh lo hi K ε eps small,
    Stage2RelaxedCarrier.native_progression_core_floor rh grh,
    PhysicalAuxiliaryBaseCenter.scales δ dp du, PhysicalAuxiliaryBaseCenter.center δ dp du,
    PhysicalAuxiliaryLatticeTail.room δ b dp bp,
    AuxiliaryFieldGeometry.alphabetPower δ δ b (1/2) dp dp bp (by norm_num),
    (AuxiliaryRationalReference.alphTop δ b dp bp).eventually_ge_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    timeTop.eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N box row degreeBox centerBox noiseRoom width two jBig H0 np
  intro n q p y Q r _ δ' M V dn q2 pp qU hQ hr s adm v hv cop c e anchor digits corrections f ev parity test
  have qp : 0 < q := by omega
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  let h := (FifthSourceUnit.step Q r v).natAbs
  have hp : 0 < h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have t1' : (v.1:ℝ)/v.2 ≤ 1 := t1.trans (by norm_num)
  have bU := denominatorLe vv.denominator
  have hL := AuxiliaryOriginalPair.stepLower vv
  have hU : (h:ℝ) ≤ (M:ℝ)*(V:ℝ) := by exact_mod_cast stepBound vv
  let X := AuxiliaryPointDensity.radius δ N q Q r v
  let T := X/(8*(N.size:ℝ)^11)
  let a := bits δ b N
  let d := SmoothRatios.Ψ (2^a) X / X
  have pU : log ((1:ℕ):ℝ) ≤ K*H N := by simpa using mul_nonneg K0 H0
  have data := box q h v.2 1 ((v.1:ℝ)/v.2) qp (by decide) hp hL hU bL bU t0 t1' qU pU
  simp only [Nat.cast_one, div_one] at data
  obtain ⟨Xp,Tp,hN,hSize,yL,yU,uL,uU,spectral,wide,density,sharp⟩ := data
  let root := FifthChildAnyModulus.scalarRoot f q2 adm vv
  let S := scalarWidth n v (noise N:ℝ)
  let origin := root.x₀
  let c₀ := FifthSourceIdealPair.center root
  have rhEq : root.h.natAbs = h := by
    change (multiplier Q r v).natAbs = (FifthSourceUnit.step Q r v).natAbs
    rw [FifthSourceUnit.step,Int.natAbs_neg]
  have rqEq : root.q = (q:ℤ) := rfl
  have widthEq : dividedWidth root S = T := by
    dsimp only [dividedWidth]
    rw [rhEq,rqEq,Int.cast_natCast]
    dsimp only [T,X,AuxiliaryPointDensity.radius,outer,S,scalarWidth]
    rw [←dn,show n+2-1=n+1 by omega]
    have jr : (N.size:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.size_pos.mpr np)).ne'
    field_simp [jr]; ring
  have radEq : 8*(N.size:ℝ)^11*T = X := by
    dsimp only [T]
    have den : (0:ℝ)<8*(N.size:ℝ)^11 := by positivity
    field_simp [den.ne']
  have center : |c₀| ≤ X/2 := by
    change |(FieldIncidences.evaluation f v:ℝ)/(q:ℝ)| ≤ X/2
    dsimp only [f]
    rw [FifthSourcePairCase.evaluate,dn]
    exact centerBox q (max y p) V Q r c e s v qp hQ hr vv anchor digits corrections
  have unit : IsCoprime root.F root.h :=
    FifthChildPointCase.unitOfCoprimeHeight (Vroom N two width) hQ s vv f cop ev parity
  have unit₀ : h.Coprime origin.natAbs := by
    have z := Int.isCoprime_iff_gcd_eq_one.mp (dividedUnit root unit)
    change origin.natAbs.gcd root.h.natAbs = 1 at z
    rw [rhEq,Nat.gcd_comm] at z
    exact z
  have refCases : reflect c₀ = 1 ∨ reflect c₀ = -1 := by
    unfold reflect
    split <;> simp
  have refUnit : (PhysicalCentralRows.residue (reflect c₀ * origin) h).Coprime h := by
    have z := FifthSourcePositiveRows.residueUnit (k:=1) hp (by decide) (t:=0)
      unit₀ rhEq (reflect c₀) refCases
    simpa only [mul_zero,sub_zero,Nat.mul_one] using z.symm
  let J := GaussianSlice.window T h origin c₀ 4
  have count : (1/512:ℝ)*d*(T/h) ≤ ∑ i ∈ J,
      ScalarPopulations.ordinary (2^a) (PhysicalCentralRows.physical origin h i).natAbs := by
    have rowPay := row a h origin T c₀ hp hN hSize Tp
    dsimp only at rowPay
    rw [radEq] at rowPay
    exact rowPay yL yU uL uU center refUnit density spectral
  have jp : 0 < (N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have goodDegree : n+2 ≤ N.size := by
    have dpos : 0 < ActualFieldDegree.degree δ N :=
      (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
    have mN : M ≤ N := by
      apply Nat.floor_le_of_le
      have expo : 1/(ActualFieldDegree.degree δ N:ℝ) ≤ 1 :=
        (div_le_iff₀ (Nat.cast_pos.mpr dpos)).mpr (by
          simpa using (Nat.one_le_cast.mpr dpos : (1:ℝ) ≤ ActualFieldDegree.degree δ N))
      simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr np) expo
    by_contra! bad
    have power := Nat.pow_le_pow_right (by decide : 0<2) bad.le
    exact not_le_of_gt (Nat.lt_size_self N) (power.trans ((dn ▸ degreeBox.1).trans mN))
  have vb : 0 < (v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt vv.below)
  have bRoom : (v.2:ℝ) ≤ (noise N:ℝ)/(2*N.size) := by
    have sq2 : (2:ℝ) ≤ sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have v1 : (1:ℝ) ≤ V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have bV : (v.2:ℝ) ≤ (V:ℝ)^2 :=
      (Nat.cast_le.mpr bU).trans (le_self_pow₀ v1 (by decide))
    apply (le_div_iff₀ (mul_pos (by norm_num) jp)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right bV (by positivity)
      _ = ((N.size:ℝ)*2)*(V:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq2 jp.le) (sq_nonneg _)
      _ ≤ _ := noiseRoom
  have fit := FifthOwnProxyLaw.kernelFactor (n:=n) (σ:=(noise N:ℝ))
    (show (2000:ℝ)≤N.size by exact_mod_cast jBig) goodDegree
    (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) vb bRoom
  have flat : GaussianFibres.thetaError (T/h) ≤ 1/2 :=
    (GaussianFibres.thetaErrorAntitone (by norm_num : (0:ℝ)<2) wide).trans GaussianContent.flatTwo
  have σ1 : (1:ℝ) ≤ noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  let F := ScalarPopulations.ordinary (2^a)
  have hit := Stage2RelaxedCarrier.relaxed_point_ideal_hit σ1 f q2 adm vv fit.1 fit.2 F
    (fun j => by unfold F ScalarPopulations.ordinary; split <;> norm_num) J d (1/512)
  change (0 < dividedWidth root S / (root.h.natAbs:ℝ) → _) at hit
  rw [widthEq,rhEq] at hit
  have bound := hit (div_pos Tp (Nat.cast_pos.mpr hp)) flat
    (fun i hi => (GaussianSlice.windowIff (Nat.cast_pos.mpr hp) i).mp hi) count
  have sharp' : (1/2:ℝ)*exp (-(((1/δ+δ*b)/(3*b)+ε)*H N)) ≤ d := by
    simpa only [d, X, AuxiliaryPointDensity.radius, a, δ, neg_mul] using sharp
  change pointConstant * exp (-(((1/δ+δ*b)/(3*b)+ε)*H N)) ≤
    FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (fun a => F (FifthChildPointCase.value q Q r f v a))
  calc
    _ = (exp (-(16*Real.pi))*(1/512)/4)*((1/2)*exp (-(((1/δ+δ*b)/(3*b)+ε)*H N))) := by
      unfold pointConstant
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left sharp' (by positivity)).trans bound


set_option maxHeartbeats 5000000 in
/-- The dyadic tape at the same width retains half of any rooted
ideal lower bound down to the rate one on Brown's time scale. -/
theorem rounded_root_transfer {δ K C : ℝ} (dp : 0 < δ) (du : δ < 2) (K0 : 0 ≤ K)
    (C0 : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q Q r : ℕ) [Fact q.Prime],
    n+2 = ActualFieldDegree.degree δ N → 2 < q → log (q:ℝ) ≤ K*H N →
    ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q), admissible q Q r s →
    ∀ (F : (Fin (n+2) → ℤ) → ℝ), (∀ x, |F x| ≤ 1) → ∀ a : ℝ, a ≤ 1 →
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    C * exp (-(a*H N)) ≤ FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id R F →
    1/(4*(q:ℝ)) ≤ OriginalSignedRootTape.finiteMass N.size (noise N) R ∧
    (C/2) * exp (-(a*H N)) ≤ OriginalSignedRootTape.finiteMean N.size (noise N) R F := by
  let E := K+1
  have E0 : 0 < E := by dsimp [E]; linarith only [K0]
  have KE : K < E := lt_add_one _
  filter_upwards [PhysicalAuxiliaryBaseCenter.scales δ dp du,
    PhysicalAuxiliaryLatticeTail.room δ E dp E0, (alphabetScale δ E dp E0).eventually (lt_mem_nhds KE),
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    OriginalSignedRootTape.precisionRate 1 zero_le_one, IntegerInputScales.geometry,
    timeTop.eventually_gt_atTop 0, timeTop.eventually_ge_atTop (-log (C/2)),
    eventually_gt_atTop (0:ℕ)]
    with N degBox room cap large precision geo H0 Hbig np
  intro n q Q r _ deg q2 qU f s adm F bounded a aU R ideal
  have qp : 0 < q := by omega
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  let j := (N.size:ℝ)
  have jp : 0 < j := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have jBig : 2000 ≤ j := by
    dsimp only [j]
    exact_mod_cast large
  have degPos : 0 < ActualFieldDegree.degree δ N :=
    (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have mN : height δ N ≤ N := by
    apply Nat.floor_le_of_le
    have expo : 1/(ActualFieldDegree.degree δ N:ℝ) ≤ 1 :=
      (div_le_iff₀ (Nat.cast_pos.mpr degPos)).mpr (by
        simpa using (Nat.one_le_cast.mpr degPos : (1:ℝ) ≤ ActualFieldDegree.degree δ N))
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr np) expo
  have dj : n+2 ≤ N.size := by
    by_contra! bad
    have power := Nat.pow_le_pow_right (by decide : 0<2) bad.le
    exact not_le_of_gt (Nat.lt_size_self N) (power.trans ((deg ▸ degBox.1).trans mN))
  let V := alphabet δ E N
  have vp : 0 < (V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have v1 : (1:ℝ) ≤ V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have s6 : (1:ℝ) ≤ sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have qV : (q:ℝ) ≤ V :=
    (log_le_log_iff q0 vp).mp (qU.trans ((lt_div_iff₀ H0).mp cap).le)
  have spread : j ≤ (noise N:ℝ)/q := by
    apply (le_div_iff₀ q0).mpr
    calc
      _ ≤ j * (V:ℝ)^2 := mul_le_mul_of_nonneg_left
        (qV.trans (le_self_pow₀ v1 (by decide))) jp.le
      _ ≤ (j*sqrt 6)*(V:ℝ)^2 := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right jp.le s6) (sq_nonneg _)
      _ ≤ _ := room
  have jq : q ≤ 2^N.size := by
    have qNoise : q ≤ noise N := Nat.cast_le.mp
      ((one_le_div (by exact q0)).mp ((by linarith only [jBig] : 1 ≤ j).trans spread))
    apply qNoise.trans
    unfold noise
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.ceil_le.mpr
    exact (sqrt_le_iff).mpr ⟨jp.le,le_self_pow₀ (by linarith only [jBig] : 1 ≤ j) (by decide)⟩
  have flat : 2 ≤ (noise N:ℝ)/q := (by linarith only [jBig] : 2 ≤ j).trans spread
  have wide : log (1024*((n+2:ℕ):ℝ)+1024) ≤ Real.pi*((noise N:ℝ)/q)^2 := by
    have bound := log_le_sub_one_of_pos (by positivity : 0<(1024:ℝ)*((n+2:ℕ):ℝ)+1024)
    have dj' : ((n+2:ℕ):ℝ) ≤ j := Nat.cast_le.mpr dj
    have quad := mul_le_mul_of_nonneg_right jBig jp.le
    have lj : log (1024*((n+2:ℕ):ℝ)+1024) ≤ j^2 := by nlinarith only [bound,dj',quad,jBig]
    exact lj.trans ((pow_le_pow_left₀ jp.le spread 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])))
  obtain ⟨mass,_,compare⟩ := OriginalSignedRootTape.affineRoot N.size (noise N)
    ((by decide : 64≤2000).trans large) (Nat.pow_pos (by decide)) dj jq q2 f s adm flat wide F bounded
  refine ⟨mass,?_⟩
  change |OriginalSignedRootTape.finiteMean N.size (noise N) R F -
    FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id R F| ≤ _ at compare
  have dSmall : (D N)^(-8*IntegerInputScales.B N) ≤ 1 := by
    have B0 : 0 ≤ IntegerInputScales.B N := by unfold IntegerInputScales.B; positivity
    exact rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have debt : 16*(q:ℝ)*exp (-((N.size:ℝ)^10)) ≤ (exp (-H N))^2 := by
    have threshold : exp (-1*H N) ≤ exp (-H N) := by rw [neg_one_mul]
    have price := precision q qp jq (exp (-H N)) threshold
    exact price.trans (mul_le_of_le_one_right (sq_nonneg (exp (-H N))) dSmall)
  have pay : (exp (-H N))^2 ≤ (C/2)*exp (-(a*H N)) := by
    have C2 : 0 < C/2 := half_pos C0
    rw [pow_two, ←exp_add, ←exp_log C2, ←exp_add, exp_le_exp]
    linarith only [Hbig,H0,mul_le_mul_of_nonneg_right aU H0.le]
  have loss := (abs_le.mp (compare.trans (debt.trans pay))).1
  have half : (C/2)*exp (-(a*H N)) + (C/2)*exp (-(a*H N)) =
      C*exp (-(a*H N)) := by ring
  linarith only [ideal,loss,half]


/-- The same point estimate on Brown's original bounded, rounded
coefficient tape, conditional on its admissible marked root. -/
theorem rooted_point_finite (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {b : ℝ}
    (lo : 19/20 ≤ b) (hi : b ≤ 24/25)
    (K ε : ℝ) (K0 : 0 ≤ K) (eps : 0 < ε) (small : ε ≤ 1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q p y Q r : ℕ) [Fact q.Prime],
    let δ := degreeCoefficient b
    let M := height δ N
    let V := alphabet δ b N
    n+2 = ActualFieldDegree.degree δ N → 2 < q → 0 < p → log (q:ℝ) ≤ K*H N →
    Q ∈ fieldPrimes M → r ∈ offsets M →
    ∀ (s : ZMod q), admissible q Q r s →
    ∀ (v : ℕ × ℕ), v ∈ AuxiliaryTaggedPoints.points q p y M V Q r s →
    N.Coprime (rationalHeight Q r v) →
    ∀ c e : ℕ → ℤ,
    FifthBaseCenter.homogeneous c (ActualFieldDegree.degree δ N) (r:ℤ) (Q:ℤ) = N →
    (∀ j : ℕ, 0 < j → j ≤ ActualFieldDegree.degree δ N → |(c j:ℝ)| ≤ (Q:ℝ)/2) →
    (∀ j : ℕ, 0 ≤ e j ∧ e j ≤ 1) →
    let f := FifthSourcePairCase.fixed n Q r c e
    FieldIncidences.evaluation f (r,Q) = N →
    IsCoprime (FieldIncidences.evaluation f v) (2:ℤ) →
    let test := fun a => ScalarPopulations.ordinary (alphabet δ b N)
      (FifthChildPointCase.value q Q r f v a)
    1/(4*(q:ℝ)) ≤ OriginalSignedRootTape.finiteMass N.size (noise N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) ∧
    (pointConstant/2)*exp (-(((1/δ+δ*b)/(3*b)+ε)*H N)) ≤
      AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s test := by
  let δ := degreeCoefficient b
  obtain ⟨bp,dp,du,_,_,rateHi⟩ := rateBounds lo hi
  have rate : (1/δ+δ*b)/(3*b)+ε ≤ 1 := by
    have z : (1/δ+δ*b)/(3*b) ≤ 17/20 :=
      (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<3) bp)).mpr (by linarith only [rateHi,lo])
    linarith only [z,small]
  filter_upwards [rooted_point_ideal rh grh lo hi K ε K0 eps small,
    rounded_root_transfer dp du K0 pointConstant_pos] with N ideal finite
  intro n q p y Q r _ δ' M V dn q2 pp qU hQ hr s adm v hv cop c e anch digits corr f ev parity test
  have idealFloor := ideal n q p y Q r dn q2 pp qU hQ hr s adm v hv cop c e anch digits corr ev parity
  have bounded (x : Fin (n+2) → ℤ) : |test x| ≤ 1 := by
    dsimp only [test,ScalarPopulations.ordinary]
    split <;> norm_num
  have lower := finite n q Q r dn q2 qU f s adm test bounded _ rate idealFloor
  simpa only [AuxiliaryFiniteTransfer.finite, ite_eq_right (by omega : q≠1)] using lower

end Stage2PhysicalScales
#print axioms Stage2PhysicalScales.scalar_box
#print axioms Stage2PhysicalScales.pointConstant_pos
#print axioms Stage2PhysicalScales.rooted_point_ideal
#print axioms Stage2PhysicalScales.rounded_root_transfer
#print axioms Stage2PhysicalScales.rooted_point_finite
