/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedUnmarkedPair
public import Wave3GMainRetimedNearPair
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedNearTape

open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice CoefficientCellLaw PhysicalCoefficientGrid
open Wave3GMainRetimedPairKernel (MarkedPlane marked_finite)
open Wave3GPrivateTenMainInputs (sigma degree)
open FifthChildPointCase (value)
open OriginalSignedRootTape
open scoped Classical Topology

open private degreeFits from Wave3GTerminalLaw

set_option maxRecDepth 15500
set_option maxHeartbeats 4300000

private theorem add_error {E I a b : ℝ} (error : |E-I|≤b) (ideal : |I|≤a) :
    |E|≤a+b := by
  calc
    |E| = |(E-I)+I| := by rw [sub_add_cancel]
    _ ≤ |E-I|+|I| := abs_add_le _ _
    _ ≤ a+b := by linarith only [error,ideal]

private theorem precision :
    ∀ᶠ N : ℕ in atTop,∀ q : ℕ, 0<q → q≤2^topBits N → ∀ d d' : ℝ,
      exp (-H N) ≤ d → exp (-H N) ≤ d' →
      16*(q:ℝ)*exp (-((N.size:ℝ)^10)) ≤ d*d' ∧
      16*(q:ℝ)*exp (-((N.size:ℝ)^10)) ≤ d := by
  filter_upwards [OriginalSignedRootTape.precisionRate 1 (by norm_num),geometry] with N price geo
  intro q qp qt d d' dL d'L
  have top : topBits N ≤ N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have qj := qt.trans (Nat.pow_le_pow_right (by decide) top)
  have p := price q qp qj (exp (-H N)) (by simp)
  have s0 : 0 ≤ (exp (-H N))^2 := sq_nonneg _
  have B0 : 0≤IntegerInputScales.B N := by
    unfold IntegerInputScales.B
    positivity
  have pow1 : (D N)^(-8*IntegerInputScales.B N) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have d0 := (exp_pos _).le.trans dL
  have H0 : 0 ≤ H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have e1 : exp (-H N) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr H0)
  have s : (exp (-H N))^2 ≤ d*d' := by
    rw [pow_two]
    exact mul_le_mul dL d'L (exp_pos _).le d0
  have s' : (exp (-H N))^2 ≤ d := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (exp_pos _).le e1).trans dL
  have charge := p.trans (mul_le_of_le_one_right s0 pow1)
  exact ⟨charge.trans s,charge.trans s'⟩

private theorem dimension :
    ∀ᶠ N : ℕ in atTop,degree N≤N.size ∧ 2000≤N.size := by
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [degreeFits dp du,InputDegreeScale.sizeTop.eventually_ge_atTop 2000] with N dim big
  exact ⟨dim,big⟩

/-- The positive chart bound gives the finite marked pair and its
first marginal on the exact original field word. -/
theorem marked :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n q y M V Q r : ℕ} [Fact q.Prime],
      n+2=degree N → 2<q → q≤2^topBits N →
      ∀ (s : ZMod q),admissible q Q r s →
      ∀ (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ} (_pv : PointData q y M V Q r s v)
        (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w)
        (F G : ℕ→ℝ) (_F1 : ∀m,|F m|≤1) (_G1 : ∀m,|G m|≤1) (d d' K K' : ℝ),
      let I := fun A C => FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ)
        (target (n:=n) P.geom) (allowed P.geom n P.root) (tests P.geom n P.root P.input A C)
      let E := fun A C => finiteMean N.size (sigma N B) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
        (fun x=>A (value q Q r f v x)*C (value q Q r f w x))
      exp (-H N) ≤ d → exp (-H N) ≤ d' →
      |I F G|≤K*d*d' → |I F (fun _ => 1)|≤K'*d →
      |E F G|≤(K+1)*d*d' ∧ |E F (fun _ => 1)|≤(K'+1)*d := by
  filter_upwards [precision,dimension] with N price size
  intro B n q y M V Q r pq degreeEq q2 qt s adm f v w pv P F G F1 G1 d d' K K' I E dL d'L pair marg
  obtain ⟨pairPay,margPay⟩ := price q (Fact.out : q.Prime).pos qt d d' dL d'L
  have a := marked_finite size.2 (degreeEq.trans_le size.1) q2 qt s adm f pv P F G F1 G1
  have b := marked_finite size.2 (degreeEq.trans_le size.1) q2 qt s adm f pv P F (fun _ => 1) F1 (by simp)
  have first := add_error (a.trans pairPay) pair
  have second := add_error (b.trans margPay) marg
  exact ⟨first.trans_eq (by ring),second.trans_eq (by ring)⟩

/-- The positive chart bound also gives the exact finite pair and
marginal on the unconditioned retimed word. -/
theorem own :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n V Q r : ℕ},
      n+2=degree N →
      ∀ (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
        (P : MarkedPlane N B (q:=1) (Q:=Q) (r:=r) V f v w)
        (F G : ℕ→ℝ) (_F1 : ∀m,|F m|≤1) (_G1 : ∀m,|G m|≤1) (d d' K K' : ℝ),
      let I := fun A C => FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ)
        (target (n:=n) P.geom) (allowed P.geom n P.root) (tests P.geom n P.root P.input A C)
      let E := fun A C => FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
        (fun x=>A (FifthOwnFieldCount.fieldValue n Q r f v x)*C (FifthOwnFieldCount.fieldValue n Q r f w x))
      exp (-H N) ≤ d → exp (-H N) ≤ d' →
      |I F G|≤K*d*d' → |I F (fun _ => 1)|≤K'*d →
      |E F G|≤(K+1)*d*d' ∧ |E F (fun _ => 1)|≤(K'+1)*d := by
  filter_upwards [precision,dimension] with N price size
  intro B n V Q r degreeEq f v w P F G F1 G1 d d' K K' I E dL d'L pair marg
  obtain ⟨pairPay,margPay⟩ := price 1 (by decide) (Nat.one_le_pow _ _ (by decide)) d d' dL d'L
  have charge : 2*exp (-((N.size:ℝ)^10)) ≤ 16*(1:ℕ)*exp (-((N.size:ℝ)^10)) := by
    norm_num only [Nat.cast_one,mul_one]
    exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le
  have big := (by decide : 64≤2000).trans size.2
  have a := Wave3GMainRetimedUnmarkedPair.finite big (degreeEq.trans_le size.1) f P F G F1 G1
  have b := Wave3GMainRetimedUnmarkedPair.finite big (degreeEq.trans_le size.1) f P F (fun _ => 1) F1 (by simp)
  have first := add_error (a.trans (charge.trans pairPay)) pair
  have second := add_error (b.trans (charge.trans margPay)) marg
  exact ⟨first.trans_eq (by ring),second.trans_eq (by ring)⟩

end Wave3GMainRetimedNearTape

#print axioms Wave3GMainRetimedNearTape.marked
#print axioms Wave3GMainRetimedNearTape.own
