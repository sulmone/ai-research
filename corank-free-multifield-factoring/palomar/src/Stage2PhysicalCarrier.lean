/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage2PhysicalScales

@[expose] public section

noncomputable section
namespace Stage2PhysicalCarrier

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open FifthIncoming AuxiliaryPrintedScales AuxiliaryRationalReference
open Stage2PhysicalScales
open scoped Topology

set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

/-- The rational volume and finite coefficient hit rate refer to the
same auxiliary box. The floor on the marked prime has its own exponent
and can be strictly below the cap on the combined tag and prime. -/
theorem marked_terminal_reference (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {B R qFloor ε margin : ℝ}
    (lo : 19/20 ≤ B) (hi : B ≤ 24/25) (r0 : 0 < R) (floor0 : 0 < qFloor)
    (eps : 0 < ε) (small : ε ≤ 1/20)
    (room : 1/degreeCoefficient B/(3*R) < qFloor)
    (terminal : RelaxedAuxiliaryTree.auxTerminalLoss B R (degreeCoefficient B)+margin ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q p Q r : ℕ) [Fact q.Prime],
    let δ := degreeCoefficient B
    let M := height δ N
    let V := alphabet δ B N
    let y := alphabet δ R N
    n+2 = ActualFieldDegree.degree δ N → 0 < p → p ≤ V → alphabet δ qFloor N ≤ q →
    log (p:ℝ)+log (q:ℝ) ≤ B*H N → Q ∈ fieldPrimes M → r ∈ offsets M →
    ∀ (s : ZMod q), admissible q Q r s →
    ∀ (v : ℕ × ℕ), v ∈ AuxiliaryTaggedPoints.points q p y M V Q r s →
    N.Coprime (FifthSourceIdealPair.rationalHeight Q r v) →
    ∀ c e : ℕ → ℤ,
    FifthBaseCenter.homogeneous c (ActualFieldDegree.degree δ N) (r:ℤ) (Q:ℤ) = N →
    (∀ j : ℕ, 0 < j → j ≤ ActualFieldDegree.degree δ N → |(c j:ℝ)| ≤ (Q:ℝ)/2) →
    (∀ j : ℕ, 0 ≤ e j ∧ e j ≤ 1) →
    let f := FifthSourcePairCase.fixed n Q r c e
    FieldIncidences.evaluation f (r,Q) = N →
    IsCoprime (FieldIncidences.evaluation f v) (2:ℤ) →
    let test := fun a => ScalarPopulations.ordinary V (FifthChildPointCase.value q Q r f v a)
    (pointConstant/2)*exp ((margin-2*ε)*H N) ≤
      AuxiliaryTaggedPopulation.reference q p y M V * AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s test := by
  let δ := degreeCoefficient B
  have bp : 0 < B := by linarith only [lo]
  have dp : 0 < δ := by dsimp only [δ,degreeCoefficient]; linarith only [lo]
  filter_upwards [Stage2RelaxedCarrier.relaxed_reference_floor rh
      (W:=B) (A:=R) (P:=B) (Q:=qFloor) (Z:=B) dp bp dp r0 dp bp dp floor0 eps room,
    Stage2PhysicalScales.rooted_point_finite rh grh lo hi B ε bp.le eps small,
    (alphTop δ qFloor dp floor0).eventually_ge_atTop 3,
    timeTop.eventually_ge_atTop 0] with N ref hit floorBig H0
  intro n q p Q r _ δ' M V y deg pp pcap qmin joint hQ hr s adm v hv cop c e anc digit parityBits f ev parity test
  have q2 : 2 < q := (by decide : 2<3).trans_le (floorBig.trans qmin)
  have logp : 0 ≤ log (p:ℝ) := log_nonneg (Nat.one_le_cast.mpr pp)
  have qcap : log (q:ℝ) ≤ B*H N := by linarith only [logp,joint]
  have rational := ref q p pp pcap (Or.inr ⟨Fact.out,qmin⟩) joint
  have algebraic := (hit n q p y Q r deg q2 pp qcap hQ hr s adm
    v hv cop c e anc digit parityBits ev parity).2
  let L := 1/δ/(3*R)
  let A := (1/δ+δ*B)/(3*B)
  have lower : (pointConstant/2)*exp ((2*B-B-L-ε)*H N + -((A+ε)*H N)) ≤
      AuxiliaryTaggedPopulation.reference q p y M V * AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s test := by
    rw [exp_add, ←mul_assoc,mul_comm (pointConstant/2),mul_assoc]
    exact mul_le_mul rational algebraic (by unfold pointConstant; positivity)
      ((exp_pos _).le.trans rational)
  have sumPrice : L+A+margin ≤ B := by
    change (1/δ/(3*R))+(1/δ+δ*B)/(3*B)+margin ≤ B
    rw [div_div,show δ*(3*R)=3*δ*R by ring]
    exact terminal
  have price : (margin-2*ε)*H N ≤ (2*B-B-L-ε)*H N + -((A+ε)*H N) := by
    linarith only [mul_le_mul_of_nonneg_right sumPrice H0]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr price) (half_pos pointConstant_pos).le).trans lower

end Stage2PhysicalCarrier

#print axioms Stage2PhysicalCarrier.marked_terminal_reference
