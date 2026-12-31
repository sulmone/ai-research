/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainNoiseLimit
public import Wave3GMainTerminalFinite

@[expose] public section

noncomputable section
namespace Wave3GResidentMainPoint

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales FifthIncoming FifthSourceIdealPair
open TenScreenSchedule Wave3GMainTerminalRoom
open Wave3GPrivateTenMainInputs (sigma)
open Stage2PhysicalScales (pointConstant)
open scoped Topology

theorem noise_above {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N in atTop, noise N ≤ sigma N B := by
  have positive : 0 < mainNoiseRate := by norm_num [mainNoiseRate]
  filter_upwards [noiseCost.eventually_lt (Wave3GMainNoiseLimit.noise_scale bp) positive,
    workTop.eventually_gt_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N grow W0 large
  have nz : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sz : 0<(sigma N B:ℝ) := Nat.cast_pos.mpr (Wave3GPrivateTenMainInputs.sigma_pos B large)
  exact Nat.cast_le.mp ((log_le_log_iff nz sz).mp ((div_lt_div_iff_of_pos_right W0).mp grow).le)

/-- The actual Main noise meets the marked terminal moment
and root-mass laws at its own field degree. -/
theorem finite_point (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : A_10≤(B:ℝ)) (hi : (B:ℝ)≤24/25)
    (K ε : ℝ) (K0 : 0 ≤ K) (eps : 0<ε) (small : ε≤1/100) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q p y Q r : ℕ) [Fact q.Prime],
    let δ := delta_10
    let M := height δ N
    let V := alphabet δ (B:ℝ) N
    n+2 = ActualFieldDegree.degree δ N → 2<q → 0<p → log (q:ℝ)≤K*H N →
    Q∈fieldPrimes M → r∈offsets M →
    ∀ (s : ZMod q), admissible q Q r s →
    ∀ (v : ℕ × ℕ), v∈AuxiliaryTaggedPoints.points q p y M V Q r s →
    N.Coprime (rationalHeight Q r v) →
    ∀ c e : ℕ→ℤ,
    FifthBaseCenter.homogeneous c (ActualFieldDegree.degree δ N) (r:ℤ) (Q:ℤ)=N →
    (∀ j : ℕ, 0<j → j≤ActualFieldDegree.degree δ N → |(c j:ℝ)|≤(Q:ℝ)/2) →
    (∀ j : ℕ, 0≤e j ∧ e j≤1) →
    let f := FifthSourcePairCase.fixed n Q r c e
    FieldIncidences.evaluation f (r,Q) = N →
    IsCoprime (FieldIncidences.evaluation f v) (2:ℤ) →
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let test := fun a => ScalarPopulations.ordinary V (FifthChildPointCase.value q Q r f v a)
    1/(4*(q:ℝ))≤OriginalSignedRootTape.finiteMass N.size (sigma N B) R ∧
    (pointConstant/2)*exp (-(((1/δ+δ*B+mainNoiseRate)/(3*B)+ε)*H N))≤
      OriginalSignedRootTape.finiteMean N.size (sigma N B) R test := by
  have bp : (0:ℝ)<B := (show 0<A_10 by norm_num [A_10]).trans_le lo
  exact Wave3GMainTerminalFinite.rooted_point_finite rh grh lo hi K ε K0 eps small
    (fun N => sigma N B)
    ((InputDegreeScale.sizeTop.eventually_ge_atTop 64).mono (fun _ => Wave3GPrivateTenMainInputs.sigma_pos B))
    (Wave3GMainNoiseLimit.noise_scale bp) (noise_above bp)

end Wave3GResidentMainPoint

#print axioms Wave3GResidentMainPoint.noise_above
#print axioms Wave3GResidentMainPoint.finite_point
