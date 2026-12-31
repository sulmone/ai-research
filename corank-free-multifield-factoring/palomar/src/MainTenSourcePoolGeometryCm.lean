/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceRationalShapeCm
public import Wave3GMainPooledCells
public import Batteries.Tactic.OpenPrivate
import all Wave3GMainRoute10
import all Wave3GPrivateTenCutoffs

@[expose] public section

/-! The printed ten-window octave retains both numerical volume
reserves when its width is retimed at the chosen Main base. -/
noncomputable section
namespace MainTenSourcePoolGeometryCm

open Filter Real Finset IntegerInputScales
open FifthOwnRationalPopulation (workScale rootScale scaleTop timeTop rationalCutoff mainRanges)
open FifthWindowCase (topBits boxBits)
open FifthHighBoxes (E)
open FifthIncoming (sourcePrimes sourcePrimeData)
open Wave3GPrivateTenCentered (bands)
open Wave3GMainRoute10 (route10)
open MainRoutedSchedule (levelBits levelsApprox)
open Wave3GPrivateTenMainInputs (width)
open private cert windowBounds10 from Wave3GMainRoute10
open private multiplier from Wave3GPrivateTenCutoffs
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 7200000

theorem ranges {B : ℚ} (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) (s : ℕ), s∈bands N i →
      let P := 2^(s-1)
      let e := levelBits N (route10 i)
      let e' := levelBits N (route10 i+1)
      let V := width N B e
      rationalCutoff N≤P ∧
      (∀ p∈sourcePrimes P,p≤2^e ∧ log (p:ℝ)≤(5/9:ℝ)*workScale N ∧
        workScale N/5000≤2*log (V:ℝ)-log (p:ℝ)) ∧
      (∀ q : ℕ,0<q → q≤2^e' → workScale N/400≤2*log (V:ℝ)-log (q:ℝ)) := by
  filter_upwards [Wave3GMainRoute10.actualBands10,windowBounds10,levelsApprox,MainMarkedEarlyLevelCm.geometry hi,
    mainRanges,NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ)<7/10)),
    scaleTop.eventually_ge_atTop 1000000,timeTop.eventually_ge_atTop 1000]
    with N stock window levels early main topScale root time
  intro i s selected P e e' V
  obtain ⟨j5,_,_,_,_,_,_,ownGap,poolGap,_,_⟩ := cert i
  let A : ℝ := topBits N
  let l := MainRoutedSchedule.slope^(route10 i)
  let vLo := (5001/10000:ℝ)*l
  let childUpper := MainRoutedSchedule.slope^(route10 i+1)+((route10 i+1:ℕ):ℝ)/1000000
  let bits := boxBits e (Wave3GPrivateTenMainInputs.base N B)
  have hA0 : 0≤A := Nat.cast_nonneg _
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have lower : vLo*A≤(bits:ℝ) := by
    have b := levels (route10 i)
    have w := mul_le_mul_of_nonneg_left b.1 (by norm_num : (0:ℝ)≤5001/10000)
    have v := FifthWindowCase.widthMargin e (Wave3GPrivateTenMainInputs.base N B)
    have bv : (5001:ℝ)*e≤10000*(bits:ℝ) := by exact_mod_cast v
    change (5001/10000:ℝ)*(l*A)≤(5001/10000:ℝ)*e at w
    unfold vLo
    linarith only [w,bv,show (5001/10000:ℝ)*l*A=(5001/10000:ℝ)*(l*A) by ring]
  have eUpper : (s:ℝ) ≤ multiplier i*A := (window i s selected).2
  have childMax : (e':ℝ)≤childUpper*A := by
    have h := (levels (route10 i+1)).2
    convert h using 1 <;> dsimp [A,childUpper] <;> ring
  have VLog : log (V:ℝ)=(bits:ℝ)*log 2 := by simp [V,width,log_pow,bits]
  have Wp : 0<workScale N := mul_pos (by linarith only [root]) (by linarith only [time])
  have Rtime : (1000000:ℝ)*H N≤workScale N := mul_le_mul_of_nonneg_right root (by linarith only [time])
  have topLower : (3/5:ℝ)*workScale N ≤ A*log 2 := main.1
  have topUpper : A*log 2 ≤ (7/10:ℝ)*workScale N := ((div_lt_iff₀ Wp).mp topScale).le
  have pmax : 2^s≤2^e := (stock i s selected).routeUpper
  have before : 2^e'<P := (stock i s selected).routeLow
  have ycap : rationalCutoff N≤2^e' := by
    have earlyBounds := early (route10 i) (by omega : route10 i<6)
    have childLow := earlyBounds.2.2.2.2.2.1
    rw [earlyBounds.2.1] at childLow
    have read : log ((rationalCutoff N:ℕ):ℝ)≤1100*H N := main.2.2.2.2.2.2.2
    have logLe : log ((rationalCutoff N:ℕ):ℝ)≤log ((2^e':ℕ):ℝ) := by
      change _≤_ at childLow
      rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,←show E e'=(e':ℝ)*log 2 from rfl]
      linarith only [read,childLow,Rtime,time]
    exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp logLe)
  have s0 : 0<s := by
    by_contra! no
    have sEq : s=0 := by omega
    simp only [P,sEq,Nat.zero_sub,pow_zero] at before
    exact Nat.not_lt_of_ge (Nat.one_le_pow _ _ (by decide : 0 < (2:ℕ))) before
  have ownPaid : (s:ℝ)+A/2500≤2*(bits:ℝ) := by
    have h := mul_le_mul_of_nonneg_right ownGap hA0
    change (multiplier i+1/2500)*A≤2*vLo*A at h
    linarith only [eUpper,lower,h,show (multiplier i+1/2500)*A=multiplier i*A+A/2500 by ring,
      show 2*vLo*A=2*(vLo*A) by ring]
  have poolPaid : (e':ℝ)+A/200≤2*(bits:ℝ) := by
    have h := mul_le_mul_of_nonneg_right poolGap hA0
    change (childUpper+1/200)*A≤2*vLo*A at h
    linarith only [childMax,lower,h,show (childUpper+1/200)*A=childUpper*A+A/200 by ring,
      show 2*vLo*A=2*(vLo*A) by ring]
  refine ⟨ycap.trans before.le,?_,?_⟩
  · intro p hp
    have pbound : p≤2^s := by
      have h := (sourcePrimeData hp).2.2
      unfold P at h
      rwa [mul_comm (2:ℕ),←pow_succ,show s-1+1=s by omega] at h
    have lp : log (p:ℝ) ≤ E s := (log_le_log (Nat.cast_pos.mpr (sourcePrimeData hp).1.pos)
      (Nat.cast_le.mpr pbound)).trans_eq (by simp [E,log_pow])
    have cutoff : multiplier i≤(782/1000:ℝ) := by fin_cases i <;> norm_num [multiplier]
    have size := mul_le_mul_of_nonneg_right eUpper l2.le
    have rate := mul_le_mul_of_nonneg_left topUpper (by norm_num : (0:ℝ)≤782/1000)
    have top := mul_le_mul_of_nonneg_right cutoff (mul_nonneg hA0 l2.le)
    have vol := mul_le_mul_of_nonneg_right ownPaid l2.le
    refine ⟨pbound.trans pmax,?_,?_⟩
    · unfold E at lp
      linarith only [lp,size,rate,top,Wp.le,show multiplier i*A*log 2=multiplier i*(A*log 2) by ring]
    · rw [VLog]
      unfold E at lp
      linarith only [topLower,lp,vol,Wp.le,
        show ((s:ℝ)+A/2500)*log 2=(s:ℝ)*log 2+(A*log 2)/2500 by ring,
        show 2*(bits:ℝ)*log 2=2*((bits:ℝ)*log 2) by ring]
  · intro q q0 bound
    have lq : log (q:ℝ)≤(e':ℝ)*log 2 := (log_le_log (Nat.cast_pos.mpr q0)
      (Nat.cast_le.mpr bound)).trans_eq (by simp [log_pow])
    have vol := mul_le_mul_of_nonneg_right poolPaid l2.le
    rw [VLog]
    linarith only [topLower,lq,vol,Wp.le,
      show ((e':ℝ)+A/200)*log 2=(e':ℝ)*log 2+(A*log 2)/200 by ring,
      show 2*(bits:ℝ)*log 2=2*((bits:ℝ)*log 2) by ring]

end MainTenSourcePoolGeometryCm

#print axioms MainTenSourcePoolGeometryCm.ranges
