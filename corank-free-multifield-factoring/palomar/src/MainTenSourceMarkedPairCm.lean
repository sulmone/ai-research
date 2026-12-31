/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceLoadMomentCm
public import MainTenSourcePointBridgeCm
public import MainMarkedEarlyOrdinaryPositiveCm
public import Wave3GMainRetimedMarkRoot
public import Batteries.Tactic.OpenPrivate
import all FifthIncomingDebit
public import Wave3GMainRetimedLoadDebit
import all Wave3GTerminalLaw

@[expose] public section

/-! The pooled marked source uses the literal cofactor at each reached
point. Its positive pair calculation pays the probability of the same
root before returning to the unconditioned retimed coefficient tape. -/
noncomputable section
namespace MainTenSourceMarkedPairCm

open Filter Real Finset FifthIncoming FifthIncomingPublic FifthChildAlgebra IntegerInputScales
open FifthOwnRationalPopulation (rationalCutoff)
open FifthWindowCase (topBits)
open FifthChildRootLaw (event)
open FifthChildPointCase (value)
open FiniteExpectation OriginalFiniteCoefficientLaw
open OriginalSignedRootTape (finiteMass)
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree fieldHeight width)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base)
open Wave3GMainRetimedSite (siteOf radius)
open PhysicalPointTest OriginalMainCalibration
open private decoded from FifthIncomingDebit
open Wave3GMainRetimedLoadDebit (sampler)
open private degreeFits from Wave3GTerminalLaw
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9100000

def exceptionCoefficient (N : ℕ) : ℝ :=
  let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
  8*(U^2+2)+1

theorem testAt {n q z y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (s : ZMod q) {v : ℕ×ℕ} (pv : PointData q y M V Q r s v) :
    ∀ xs : List (Option ℤ),xs.length=n+2 →
      sourcePointTest q z Q r f s v xs =
        DyadicSearchLaw.completed ((event (Q:=Q) (r:=r) f s).indicator
          (fun a=>ScalarPopulations.ordinary z (value q Q r f v a))) xs := by
  intro xs len
  by_cases complete : none∉xs
  · have word := (decoded len).mp complete
    rw [DyadicSearchLaw.completed,ite_eq_left word]
    let A := PhysicalFiniteSampler.decode (n+2) xs
    let F := sampledForm Q r f xs
    have root : A∈event (Q:=Q) (r:=r) f s ↔ FieldIncidences.isRoot F q s.val := by
      change FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed A)) q s.val ↔ _
      rw [←word]
    by_cases h : FieldIncidences.isRoot F q s.val
    · have divs := (FieldIncidences.rootAtSlope F v (FifthChildAnyModulus.denominatorUnit pv)).mpr
        ((FifthChildAnyModulus.pointSlope pv).symm ▸ h)
      have intDiv : (q:ℤ)∣FieldIncidences.evaluation F v := Int.ofNat_dvd_left.mpr divs
      have eq : value q Q r f v A = FieldIncidences.norm F v/q := by
        unfold value
        rw [←word]
        exact Int.natAbs_ediv_of_dvd intDiv
      rw [Set.indicator_of_mem (root.mpr h),eq]
      simp only [sourcePointTest,complete,not_false_eq_true,true_and,ScalarPopulations.ordinary]
      change (if FieldIncidences.isRoot F q s.val ∧ q∣FieldIncidences.norm F v ∧ SmoothIntervals.smooth z (FieldIncidences.norm F v/q) then (1:ℝ) else 0) = _
      simp only [h, divs, true_and]
    · rw [Set.indicator_of_notMem (fun yes=>h (root.mp yes))]
      have fail : ¬ (none∉xs ∧ FieldIncidences.isRoot F q s.val ∧
          q∣FieldIncidences.norm F v ∧ SmoothIntervals.smooth z (FieldIncidences.norm F v/q)) :=
        fun yes=>h yes.2.1
      dsimp only [sourcePointTest]
      exact ite_eq_right fail
  · have miss : xs≠VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) :=
      fun word=>complete ((decoded len).mpr word)
    have fail : ¬ (none∉xs ∧ FieldIncidences.isRoot (sampledForm Q r f xs) q s.val ∧
        q∣FieldIncidences.norm (sampledForm Q r f xs) v ∧
        SmoothIntervals.smooth z (FieldIncidences.norm (sampledForm Q r f xs) v/q)) :=
      fun yes=>complete yes.1
    simp only [sourcePointTest,DyadicSearchLaw.completed,ite_eq_right fail,ite_eq_right miss]

theorem exactPair {N n q z y M V Q r : ℕ} [Fact q.Prime] {B : ℚ} (big : 64≤N.size)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) {v w : ℕ×ℕ}
    (pv : PointData q y M V Q r s v) (pw : PointData q y M V Q r s w) :
    let E := event (Q:=Q) (r:=r) f s
    let test := fun v a=>ScalarPopulations.ordinary z (value q Q r f v a)
    DyadicCoefficientDraw.tape (sigma N B) N.size (n+2)
      (fun xs=>sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs) =
      finiteMass N.size (sigma N B) E *
        OriginalSignedRootTape.finiteMean N.size (sigma N B) E (fun a=>test v a*test w a) := by
  intro E test
  let u := sampler N B big
  let C := vectors (sigma N B) N.size (sigma_pos B big) ((by decide : 0<64).trans_le big) (n+2)
  have exactEq : DyadicCoefficientDraw.tape (sigma N B) N.size (n+2)
      (fun xs=>sourcePointTest q z Q r f s v xs*sourcePointTest q z Q r f s w xs) =
      DyadicCoefficientDraw.tape (sigma N B) N.size (n+2)
        (DyadicSearchLaw.completed (E.indicator (fun a=>test v a*test w a))) := by
    change SamplerTransfer.vector u.mean (n+2) _ = SamplerTransfer.vector u.mean (n+2) _
    apply FifthIncomingDebit.vectorLength
    intro xs len
    rw [testAt f s pv xs len,testAt f s pw xs len]
    unfold DyadicSearchLaw.completed
    split
    · dsimp only [E, test]
      by_cases root : PhysicalFiniteSampler.decode (n+2) xs ∈ event (Q:=Q) (r:=r) f s
      · simp only [Set.indicator_of_mem root]
      · simp only [Set.indicator_of_notMem root, mul_zero]
    · simp only [mul_zero]
  rw [exactEq]
  by_cases zero : finiteMass N.size (sigma N B) E=0
  · rw [zero,zero_mul]
    have nonneg : 0 ≤ C.mean (DyadicSearchLaw.completed (E.indicator (fun a=>test v a*test w a))) := by
      apply C.mean_nonneg
      intro xs _
      unfold DyadicSearchLaw.completed
      split
      · apply Set.indicator_nonneg
        intro x _
        unfold test ScalarPopulations.ordinary
        split <;> split <;> norm_num
      · exact le_rfl
    have le : C.mean (DyadicSearchLaw.completed (E.indicator (fun a=>test v a*test w a))) ≤
        C.mean (DyadicSearchLaw.completed (E.indicator (fun _=>1))) := by
      apply C.mono
      intro xs _
      unfold DyadicSearchLaw.completed
      split
      · by_cases hx : PhysicalFiniteSampler.decode (n+2) xs ∈ E
        · simp only [Set.indicator_of_mem hx]
          unfold test ScalarPopulations.ordinary
          split <;> split <;> norm_num
        · simp only [Set.indicator_of_notMem hx, le_rfl]
      · exact le_rfl
    dsimp only [C] at nonneg le
    rw [original,original] at le
    rw [original] at nonneg
    exact le_antisymm (le.trans_eq zero) nonneg
  · unfold OriginalSignedRootTape.finiteMean
    rw [mul_comm, div_mul_cancel₀ _ zero]

theorem measured (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (j : ℕ) {n q P Q r : ℕ} [Fact q.Prime],
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → j<6 → base N B≤e → 2<q → q≤2^e → LatePrivateCutoffs.units B N<q →
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q,admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b),
      ∀ v∈sourcePoints q y M V P Q r s,∀ w∈sourcePoints q y M V P Q r s,v≠w →
      let f := family.form Q r
      let o : Mode e e' 1 zero_lt_one := .ordinary
      let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
      let d := fun v => ref o.ask ⌊radius B N n q (h v) v⌋₊ (h v)
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      ∀ c : ℝ,0≤c → 0≤d v → 0≤d w → d v≤c → d w≤c →
      DyadicCoefficientDraw.tape (sigma N B) N.size (n+2)
        (fun xs=>sourcePointTest q (2^e') Q r f s v xs*sourcePointTest q (2^e') Q r f s w xs)≤
        3*exceptionCoefficient N*c^2/q := by
  have dp : (0:ℝ)<Wave3GPrivateTenMainInputs.δ := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ<2 := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [MainMarkedEarlyOrdinaryPositiveCm.positivePair rh grh lo hi,
    MainMarkedEarlyLevelCm.geometry hi,degreeFits dp du,InputDegreeScale.sizeTop.eventually_ge_atTop 2000]
    with N positive levels fit size
  intro j n q P Q r prime e e' M V y deg j6 live q2 qcap above hQ hr s adm b family v hv w hw diff f o h d uv uw c c0 dv0 dw0 dv dw
  let pv := MainTenSourcePointBridgeCm.marked s hQ hr hv
  let pw := MainTenSourcePointBridgeCm.marked s hQ hr hw
  let T := event (Q:=Q) (r:=r) f s
  let F := fun v x=>ScalarPopulations.ordinary (2^e') (value q Q r f v x)
  let E := OriginalSignedRootTape.finiteMean N.size (sigma N B) T (fun x=>F v x*F w x)
  let mass := finiteMass N.size (sigma N B) T
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr prime.out.pos
  have top := qcap.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (levels j j6).2.2.2.1)
  have paid := Wave3GMainRetimedMarkRoot.per_mark (B:=B) size (deg.trans_le fit) top q2 f s adm
  have massCap : mass≤3/q := (le_div_iff₀ q0).mpr (by rw [mul_comm]; exact paid)
  have big : 64≤N.size := (by decide : 64≤2000).trans size
  have mass0 : 0 ≤ mass := by
    unfold mass finiteMass
    rw [←original _ _ (sigma_pos B big) ((by decide : 0<64).trans_le big)]
    apply Law.mean_nonneg
    intro xs _
    unfold DyadicSearchLaw.completed
    split <;> try exact le_rfl
    exact Set.indicator_nonneg (fun _ _=>zero_le_one) _
  have bound : |E|≤exceptionCoefficient N*d v*d w :=
    (positive j deg q2 qcap j6 live above hQ hr s adm family pv pw uv uw diff).1
  have K0 : 0≤exceptionCoefficient N := by
    unfold exceptionCoefficient
    positivity
  have score : E≤exceptionCoefficient N*c^2 := by
    have h := mul_le_mul dv dw dw0 c0
    rw [pow_two]
    exact (le_abs_self _).trans (bound.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h K0))
  rw [exactPair big f s pv pw]
  change mass*E≤_
  exact (mul_le_mul massCap score (le_trans (by
    unfold E OriginalSignedRootTape.finiteMean
    apply div_nonneg _ mass0
    rw [←original _ _ (sigma_pos B big) ((by decide : 0<64).trans_le big)]
    apply Law.mean_nonneg
    intro xs _
    unfold DyadicSearchLaw.completed
    split <;> try exact le_rfl
    apply Set.indicator_nonneg
    intro x _
    unfold F ScalarPopulations.ordinary
    split <;> split <;> norm_num
    ) le_rfl) (by positivity : 0≤(3:ℝ)/q)).trans_eq (by ring)

end MainTenSourceMarkedPairCm

#print axioms MainTenSourceMarkedPairCm.exactPair
#print axioms MainTenSourceMarkedPairCm.measured
