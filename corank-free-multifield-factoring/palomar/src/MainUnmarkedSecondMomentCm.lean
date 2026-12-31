/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainUnmarkedSecondMomentRationalCm
public import MainTenSourceWeightCm
public import MainTenSourceMarkedPairCm
public import OriginalMainLocalCount
import all OriginalMainLocalCount

@[expose] public section

/-! Normalize the actual reciprocal weights and assemble the pooled-load
moment on the original retimed address and coefficient law. -/
noncomputable section
namespace MainUnmarkedSecondMomentCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthChildAlgebra OriginalMainCalibration PhysicalPointTest
open FifthOwnRationalPopulation (reference rationalCutoff workScale)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open Wave3GPrivateTenCentered (bands)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (law fieldHeight degree width)
open Wave3GMainRetimedSite (radius)
open Wave3GMainRetimedIncidence (load)
open scoped Classical Topology BigOperators

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7800000

/-- The reference envelope and the modular units belong to the same base family
as the load. The normalizer d is fixed for the window before choosing q. -/
theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ)≤ B) (hi : B≤ 24/25) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) (s n q : ℕ) [Fact q.Prime], s ∈ bands N i →
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let P := 2^(s-1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      let m := sourceReference q y M V P
      n+2=degree N → base N B≤ e → 2< q → LatePrivateCutoffs.units B N< q → q≤ 2^e' →
      ∀ (large : 64≤ N.size) (env : 0< envSize M)
        {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b) (d c : ℝ),
        0< d → 0≤ c → c≤ (D N)^A*d → (q:ℝ)≤ m*c^2 →
        let f := family.form
        let τ := fun p=>reference y M V p*d
        let h := fun Q r v=>(FifthSourceUnit.step Q r v).natAbs
        let o : Mode e e' 1 zero_lt_one := .ordinary
        let dRef := fun Q r v=>ref o.ask ⌊radius B N n q (h Q r v) v⌋₊ (h Q r v)
        (∀ Q∈fieldPrimes M,∀ r∈offsets M,∀ t : ZMod q,admissible q Q r t →
          ∀ v∈sourcePoints q y M V P Q r t,
          IsCoprime (FieldIncidences.evaluation (f Q r) v) (FifthSourceUnit.step Q r v) ∧
            0≤ dRef Q r v ∧ dRef Q r v≤ c) →
        PhysicalRootedLaw.count (law N B large env) (PhysicalRootedLaw.mark (q:=q) f)
          (fun z=>(load y (2^e') M V P τ f z.1.1.1 z.1.1.2 z.2 z.1.2)^2) ≤
          ((D N)^(A+300007)/(q:ℝ))^2 := by
  filter_upwards [MainUnmarkedSecondMomentRationalCm.reached rh grh lo hi,
    MainTenSourceWeightCm.localCompare rh lo hi,
    MainTenSourceMarkedPairCm.measured rh grh lo hi,
    MainMarkedEarlyLevelCm.geometry hi,MainTenSourcePoolGeometryCm.ranges (B:=B) hi,
    Wave3GMainRoute10.actualBands10,OriginalMainLocalCount.scalarPrices,Dtop.eventually_ge_atTop 200]
    with N rational compare marked early pool printed scalar dBig
  intro i s n q prime hs j e e' P M V y m deg elo q2 above qcap large env b family d c d0 c0 ratio diag
    f τ h o dRef envelope
  have j5 : j≤ 5 := by fin_cases i <;> decide
  obtain ⟨ee,ee',down,_,_,_,_,_,_,_,_⟩ := early j (by omega)
  change MainRetimedMarkedReserveCm.level N B j=e at ee
  change MainRetimedMarkedReserveCm.level N B (j+1)=e' at ee'
  rw [ee,ee'] at down
  have qE : q≤ 2^e := qcap.trans (Nat.pow_le_pow_right (by decide) down)
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr prime.out.pos
  have qP : q≤ P := qcap.trans (printed i s hs).routeLow.le
  have M0 : 0< M := by
    have count : 0< (fieldPrimes M).card := by
      by_contra! bad
      have zero : (fieldPrimes M).card = 0 := by omega
      have impossible := env
      change 0 < ((fieldPrimes M).card:ℝ)*(offsets M).card at impossible
      rw [zero,Nat.cast_zero,zero_mul] at impossible
      exact (lt_irrefl _ impossible)
    obtain ⟨Q,hQ⟩ := card_pos.mp count
    exact (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have yP : y≤ P := (pool i s hs).1
  obtain ⟨_,mFloor,_,positive,rationalSquare⟩ := rational i s q hs elo above qcap
  have m0 : 0< m := (exp_pos _).trans_le mFloor
  have stock : (sourcePrimes P).Nonempty := by
    by_contra none
    have e0 := Finset.not_nonempty_iff_eq_empty.mp none
    have z := Wave3GMainPooledCells.poolByTag (V:=V) prime.out.pos M0 yP
    rw [e0,Finset.sum_empty] at z
    exact (mul_pos q0 m0).ne' z
  have tag (p : ℕ) (hp : p∈sourcePrimes P) : LatePrivateCutoffs.units B N< p ∧ p≤ 2^e :=
    ⟨above.trans (qP.trans_lt (sourcePrimeData hp).2.1),((pool i s hs).2.1 p hp).1⟩
  let X := D N
  let L := 64*X^A
  let K := 3*MainTenSourceMarkedPairCm.exceptionCoefficient N
  let a := (sourcePrimes P).sup' stock (fun p=>(1:ℝ)/((sourcePrimes P).card*τ p))
  obtain ⟨a0,normal,cap⟩ := MainTenSourceWeightCm.normalized prime.out.pos M0 yP stock d c
    (X^A) d0 c0 ratio positive (compare i P tag)
  have K0 : 0≤ K := by
    unfold K MainTenSourceMarkedPairCm.exceptionCoefficient
    positivity
  have pair (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (t : ZMod q)
      (good : admissible q Q r t) (v : ℕ×ℕ) (hv : v∈sourcePoints q y M V P Q r t)
      (w : ℕ×ℕ) (hw : w∈sourcePoints q y M V P Q r t) (diff : v≠w) :
      DyadicCoefficientDraw.tape (Wave3GPrivateTenMainInputs.sigma N B) N.size (n+2)
        (fun xs=>sourcePointTest q (2^e') Q r (f Q r) t v xs*
          sourcePointTest q (2^e') Q r (f Q r) t w xs) ≤ K*c^2/q := by
    obtain ⟨vu,v0,vc⟩ := envelope Q hQ r hr t good v hv
    obtain ⟨wu,w0,wc⟩ := envelope Q hQ r hr t good w hw
    have bound := marked j (n:=n) (q:=q) (P:=P) (Q:=Q) (r:=r)
    dsimp only at bound
    rw [ee,ee'] at bound
    exact bound deg (by omega : j< 6) elo q2 qE above hQ hr t good family v hv w hw diff vu wu c c0 v0 w0 vc wc
  have energy := MainTenSourceLoadMomentCm.reached (B := B) (q := q) (z := 2^e') large env deg.symm f τ a c m K L a0 c0 m0 K0
    normal diag rationalSquare (fun Q _ r _ t v hv xs=>cap Q r t v hv xs) pair
  have Xp : 0< X := zero_lt_one.trans_le ((by norm_num : (1:ℝ)≤ 200).trans dBig)
  have X1 : 1≤ X := (by norm_num : (1:ℝ)≤ 200).trans dBig
  have exception : MainTenSourceMarkedPairCm.exceptionCoefficient N≤ X^(600010:ℝ) := scalar.1
  have coefficient : 14+52*K≤ (X^(300006:ℝ))^2 := by
    have f1 : 1≤ X^(600010:ℝ) := one_le_rpow X1 (by norm_num)
    have pay : 170*X^(600010:ℝ)≤ X*X^(600010:ℝ) :=
      mul_le_mul_of_nonneg_right ((by norm_num : (170:ℝ)≤ 200).trans dBig) (rpow_nonneg Xp.le _)
    have identity : X*X^(600010:ℝ)=X^(600011:ℝ) := by
      nth_rw 1 [←rpow_one X]
      rw [←rpow_add Xp]
      norm_num
    dsimp only [K]
    calc
      _ ≤ 170*X^(600010:ℝ) := by linarith only [exception,f1]
      _ ≤ X^(600011:ℝ) := pay.trans_eq identity
      _ ≤ _ := by
        rw [pow_two,←rpow_add Xp]
        exact rpow_le_rpow_of_exponent_le X1 (by norm_num)
  have Lpay : L≤ X^(A+1) := by
    calc
      _ ≤ X^A*X := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((by norm_num : (64:ℝ)≤ 200).trans dBig) (rpow_nonneg Xp.le _)
      _ = _ := by
        nth_rw 2 [←rpow_one X]
        rw [←rpow_add Xp]
  have lift : (L/(q:ℝ))^2≤ (X^(A+1)/q)^2 :=
    pow_le_pow_left₀ (div_nonneg (by dsimp only [L]; positivity) q0.le)
      (div_le_div_of_nonneg_right Lpay q0.le) 2
  exact energy.trans ((mul_le_mul coefficient lift (sq_nonneg _) (sq_nonneg _)).trans_eq (by
    rw [←mul_pow,←mul_div_assoc,←rpow_add Xp,show (300006:ℝ)+(A+1)=A+300007 by ring]))

end MainUnmarkedSecondMomentCm

#print axioms MainUnmarkedSecondMomentCm.reached
