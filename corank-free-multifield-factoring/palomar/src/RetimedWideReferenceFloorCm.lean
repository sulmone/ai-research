/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOrdinarySiteCm

@[expose] public section

/-! Exact per-site smooth-reference floors and their sum at the
actual retained rational population. -/
noncomputable section
namespace RetimedWideReferenceFloorCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint ActualFieldDegree PhysicalPointTest
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open scoped Topology Classical BigOperators

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem point (rh : RiemannHypothesis) {β W Yc dc K η : ℝ}
    (lo : 95/100≤β) (geom : Window β W Yc) (cutDegree : 0<dc) (cap : 0≤K) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ q p y Q r : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      0<q → 0<p → log (q:ℝ)≤K*H N → Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q, ∀ v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
      let X := AuxiliaryPointDensity.radius d N q Q r v
      let h := (FifthSourceUnit.step Q r v).natAbs
      exp (-((numerator β W/(3*Yc)+η)*H N))≤ref (.ordinary (e:=e)) ⌊X⌋₊ h := by
  let d := degreeRate β
  have dp : 0<d := by unfold d degreeRate; positivity
  have Bpos := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have Wpos := Bpos.trans_le geom.wide
  have Ypos := Bpos.trans_le geom.cutoff
  filter_upwards [AuxiliaryCroppedDensity.endpointDensity rh d W dc Yc K 0 η
    dp Wpos cutDegree Ypos le_rfl ηp, FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with
    N floor H0
  intro q p y Q r d' M V e qp pp qcap hQ hr s v hv X h
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have bU : v.2≤V := denominatorLe vv.denominator
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have hL := AuxiliaryOriginalPair.stepLower vv
  have hU : (h:ℝ)≤(M:ℝ)*V := by exact_mod_cast stepBound vv
  have tU : (v.1:ℝ)/v.2≤1 := t1.trans (by norm_num)
  have pcap : log ((1:ℕ):ℝ)≤K*H N := by simp only [Nat.cast_one,log_one]; exact mul_nonneg cap H0
  have X0 : 0≤X := by unfold X AuxiliaryPointDensity.radius outer; positivity
  have f := floor q h v.2 1 ((v.1:ℝ)/v.2) X qp (by decide) hp hL hU bL bU t0 tU qcap pcap
    (by simp only [Nat.cast_one,div_one,rpow_zero,mul_one]
        change X/2≤X
        exact div_le_self X0 (by norm_num : (1:ℝ)≤2)) (by simp only [Nat.cast_one,div_one]; exact le_rfl)
  simpa only [PhysicalPointTest.ref,FixedContentBand.dens,PhysicalSmoothProjection.density,
    Nat.cast_one,div_one,numerator,d,e,alphabet] using f.2

theorem sum (rh : RiemannHypothesis) {β W Yc dc K η G : ℝ}
    (lo : 95/100≤β) (geom : Window β W Yc) (cutDegree : 0<dc) (cap : 0≤K) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ q p y Q r : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      0<q → 0<p → log (q:ℝ)≤K*H N → Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q,
      let S := AuxiliaryTaggedPoints.points q p y M V Q r s
      let m := AuxiliaryTaggedPopulation.reference q p y M V
      exp ((numerator β W/(3*Yc)+G+2*η)*H N)≤ m →
      m/2≤S.card →
      exp (G*H N)≤∑ v∈S,ref (.ordinary (e:=e))
        ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs := by
  filter_upwards [point rh lo geom cutDegree cap ηp,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 2/η)] with N floor room
  intro q p y Q r d M V e qp pp qcap hQ hr s S m mL many
  let θ := numerator β W/(3*Yc)+η
  have actual := sum_le_sum (s:=S) (fun v hv => floor q p y Q r qp pp qcap hQ hr s v hv)
  rw [sum_const,nsmul_eq_mul] at actual
  have pay : 2≤exp (η*H N) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp (by
      have h := (div_le_iff₀ ηp).mp room
      linarith only [h,mul_comm η (H N)])
  have part := mul_le_mul_of_nonneg_right (((div_le_div_of_nonneg_right mL (by norm_num : (0:ℝ)≤2))).trans many)
    (exp_pos (-(θ*H N))).le
  have eq : exp ((numerator β W/(3*Yc)+G+2*η)*H N)/2*exp (-(θ*H N)) =
      exp (G*H N)*(exp (η*H N)/2) := by
    rw [div_mul_eq_mul_div,←exp_add,show (numerator β W/(3*Yc)+G+2*η)*H N + -(θ*H N) = G*H N+η*H N by unfold θ; ring,exp_add,mul_div_assoc]
  rw [eq] at part
  exact (le_mul_of_one_le_right (exp_pos _).le ((one_le_div (by norm_num : (0:ℝ)<2)).mpr pay)).trans
    (part.trans actual)

end RetimedWideReferenceFloorCm

#print axioms RetimedWideReferenceFloorCm.point
#print axioms RetimedWideReferenceFloorCm.sum
