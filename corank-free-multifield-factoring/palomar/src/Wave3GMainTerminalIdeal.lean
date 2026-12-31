/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTerminalBox
public import Wave3GMainTerminalProgression

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalIdeal

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales OriginalMainOrdinaryWindows
open TenScreenSchedule Wave3GMainTerminalRoom
open FifthIncoming FifthChildAlgebra FifthSourceIdealPair
open Stage2PhysicalScales (pointConstant)
open scoped Topology
set_option maxHeartbeats 4400000
set_option maxRecDepth 14000

/-- A marked Main point has the ordinary terminal moment at the
reached degree and the wider noise of its Main coefficient law. -/
theorem rooted_point_ideal (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {b : ℝ}
    (lo : A_10 ≤ b) (hi : b ≤ 24/25)
    (K ε : ℝ) (K0 : 0 ≤ K) (eps : 0 < ε) (small : ε ≤ 1/100)
    (σ : ℕ→ℕ) (σPos : ∀ᶠ N in atTop, 0<σ N)
    (σLimit : Tendsto (fun N => log (σ N:ℝ)/workScale N) atTop (𝓝 mainNoiseRate))
    (σAbove : ∀ᶠ N in atTop, noise N≤σ N) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q p y Q r : ℕ) [Fact q.Prime],
    let δ := delta_10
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
    pointConstant * exp (-(((1/δ+δ*b+mainNoiseRate)/(3*b)+ε)*H N)) ≤
      FibreWeights.conditioned (CoefficientLaw.raw (σ N:ℝ)) id
        (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) test := by
  let δ := delta_10
  have bp : 0<b := by linarith only [lo,show 0<A_10 by norm_num [A_10]]
  have dp : 0<δ := by norm_num [δ,delta_10]
  have du : δ<2 := by norm_num [δ,delta_10]
  have Vroom (N : ℕ) (two : 2 ≤ alphabet δ b N)
      (power : (alphabet δ b N:ℝ) ≤ (height δ N:ℝ)^(1/2:ℝ)) :
      alphabet δ b N ≤ 3*height δ N/4 := by
    rw [←sqrt_eq_rpow] at power
    have V2 : (alphabet δ b N)^2 ≤ height δ N := by
      exact_mod_cast (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp power
    have t := Nat.mul_le_mul_right (alphabet δ b N) two
    rw [←pow_two] at t
    omega
  filter_upwards [Wave3GMainTerminalBox.scalar_box rh lo hi K ε eps small σ σPos σLimit,
    Wave3GMainTerminalProgression.native_progression_core_floor rh grh,
    PhysicalAuxiliaryBaseCenter.scales δ dp du, PhysicalAuxiliaryBaseCenter.center δ dp du,
    PhysicalAuxiliaryLatticeTail.room δ b dp bp,
    AuxiliaryFieldGeometry.alphabetPower δ δ b (1/2) dp dp bp (by norm_num),
    (AuxiliaryRationalReference.alphTop δ b dp bp).eventually_ge_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    timeTop.eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ),σPos,σAbove]
    with N box row degreeBox centerBox noiseRoom width two jBig H0 np σp σa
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
  let X₀ := AuxiliaryPointDensity.radius δ N q Q r v
  let X := X₀*((σ N:ℝ)/(noise N:ℝ))
  let T := X/(8*(N.size:ℝ)^11)
  let a := bits δ b N
  let d := SmoothRatios.Ψ (2^a) X / X
  have pU : log ((1:ℕ):ℝ) ≤ K*H N := by simpa using mul_nonneg K0 H0
  have data := box q h v.2 1 ((v.1:ℝ)/v.2) qp (by decide) hp hL hU bL bU t0 t1' qU pU
  simp only [Nat.cast_one, div_one] at data
  obtain ⟨Xp,Tp,hN,hSize,yL,yU,uL,uU,spectral,wide,density,sharp⟩ := data
  let root := FifthChildAnyModulus.scalarRoot f q2 adm vv
  let S := scalarWidth n v (σ N:ℝ)
  let origin := root.x₀
  let c₀ := FifthSourceIdealPair.center root
  have rhEq : root.h.natAbs = h := by
    change (multiplier Q r v).natAbs = (FifthSourceUnit.step Q r v).natAbs
    rw [FifthSourceUnit.step,Int.natAbs_neg]
  have rqEq : root.q = (q:ℤ) := rfl
  have widthEq : dividedWidth root S = T := by
    dsimp only [dividedWidth]
    rw [rhEq,rqEq,Int.cast_natCast]
    dsimp only [T,X,X₀,AuxiliaryPointDensity.radius,outer,S,scalarWidth]
    rw [←dn,show n+2-1=n+1 by omega]
    have jr : (N.size:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.size_pos.mpr np)).ne'
    have n0 : (noise N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    field_simp [jr,n0]
    ring
  have radEq : 8*(N.size:ℝ)^11*T = X := by
    dsimp only [T]
    have den : (0:ℝ)<8*(N.size:ℝ)^11 := by positivity
    field_simp [den.ne']
  have center : |c₀| ≤ X/2 := by
    change |(FieldIncidences.evaluation f v:ℝ)/(q:ℝ)| ≤ X/2
    dsimp only [f]
    rw [FifthSourcePairCase.evaluate,dn]
    have old := centerBox q (max y p) V Q r c e s v qp hQ hr vv anchor digits corrections
    apply old.trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have noisePos : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have one : 1≤(σ N:ℝ)/(noise N:ℝ) := (one_le_div noisePos).mpr (Nat.cast_le.mpr σa)
    have oldPos : 0≤X₀ := by
      unfold X₀ AuxiliaryPointDensity.radius outer
      positivity
    exact le_mul_of_one_le_right oldPos one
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
  have bRoom : (v.2:ℝ) ≤ (σ N:ℝ)/(2*N.size) := by
    have sq2 : (2:ℝ) ≤ sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have v1 : (1:ℝ) ≤ V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have bV : (v.2:ℝ) ≤ (V:ℝ)^2 :=
      (Nat.cast_le.mpr bU).trans (le_self_pow₀ v1 (by decide))
    apply (le_div_iff₀ (mul_pos (by norm_num) jp)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right bV (by positivity)
      _ = ((N.size:ℝ)*2)*(V:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq2 jp.le) (sq_nonneg _)
      _ ≤ _ := noiseRoom.trans (Nat.cast_le.mpr σa)
  have fit := FifthOwnProxyLaw.kernelFactor (n:=n) (σ:=(σ N:ℝ))
    (show (2000:ℝ)≤N.size by exact_mod_cast jBig) goodDegree
    (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) vb bRoom
  have flat : GaussianFibres.thetaError (T/h) ≤ 1/2 :=
    (GaussianFibres.thetaErrorAntitone (by norm_num : (0:ℝ)<2) wide).trans GaussianContent.flatTwo
  have σ1 : (1:ℝ) ≤ σ N := Nat.one_le_cast.mpr σp
  let F := ScalarPopulations.ordinary (2^a)
  have hit := Stage2RelaxedCarrier.relaxed_point_ideal_hit σ1 f q2 adm vv fit.1 fit.2 F
    (fun j => by unfold F ScalarPopulations.ordinary; split <;> norm_num) J d (1/512)
  change (0 < dividedWidth root S / (root.h.natAbs:ℝ) → _) at hit
  rw [widthEq,rhEq] at hit
  have bound := hit (div_pos Tp (Nat.cast_pos.mpr hp)) flat
    (fun i hi => (GaussianSlice.windowIff (Nat.cast_pos.mpr hp) i).mp hi) count
  have sharp' : (1/2:ℝ)*exp (-(((1/δ+δ*b+mainNoiseRate)/(3*b)+ε)*H N)) ≤ d := by
    simpa only [d, X, X₀, AuxiliaryPointDensity.radius, a, δ, neg_mul] using sharp
  change pointConstant * exp (-(((1/δ+δ*b+mainNoiseRate)/(3*b)+ε)*H N)) ≤
    FibreWeights.conditioned (CoefficientLaw.raw (σ N:ℝ)) id
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (fun a => F (FifthChildPointCase.value q Q r f v a))
  calc
    _ = (exp (-(16*Real.pi))*(1/512)/4)*((1/2)*exp (-(((1/δ+δ*b+mainNoiseRate)/(3*b)+ε)*H N))) := by
      unfold Stage2PhysicalScales.pointConstant
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left sharp' (by positivity)).trans bound

end Wave3GMainTerminalIdeal

#print axioms Wave3GMainTerminalIdeal.rooted_point_ideal
