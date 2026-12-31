/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourcePoolGeometryCm
public import MainTenSourceRationalSquareCm
public import MainMarkedRationalGeometryCm
public import Batteries.Tactic.OpenPrivate
import all MainMarkedRationalGeometryCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! Price the actual pooled source carrier on the ten reached windows. -/
noncomputable section
namespace MainUnmarkedSecondMomentRationalCm

open Filter Finset Real IntegerInputScales FifthIncoming
open FifthOwnRationalPopulation
open FifthHighBoxes (E)
open FifthWindowCase (topBits)
open Wave3GPrivateTenCentered (bands)
open Wave3GMainRoute10 (route10)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open Wave3GPrivateTenMainInputs (width)
open private stock_geometry from MainRetimedPlanRateCm
open private first_upper from MainMarkedRationalGeometryCm
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem tagFloor {M V p : ℕ} {T : ℝ}
    (Mp : 0 < M) (Vp : 0 < V) (pp : 0 < p) {y : ℕ}
    (known : (V:ℝ)^2/p*exp (-T) ≤ reference y M V p) :
    (tops M V p:ℝ)*exp (-T) ≤ (nums y M V p).card := by
  have m0 : 0 < (M:ℝ) := Nat.cast_pos.mpr Mp
  have v0 : 0 < (V:ℝ) := Nat.cast_pos.mpr Vp
  have p0 : 0 < (p:ℝ) := Nat.cast_pos.mpr pp
  have dn : (dens V).card ≤ V := by
    have sub : dens V ⊆ Ioc 0 V := by
      intro t ht
      change t ∈ (Ioc (V/2) (3*V/4)).filter Nat.Prime at ht
      obtain ⟨h,_⟩ := mem_filter.mp ht
      have b := mem_Ioc.mp h
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    exact (card_le_card sub).trans (by simp [Nat.card_Ioc])
  have major : reference y M V p ≤ ((nums y M V p).card:ℝ)*V/M :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dn) (Nat.cast_nonneg _)) m0.le
  have product := (le_div_iff₀ m0).mp (known.trans major)
  have cost : ((M:ℝ)*V/p)*exp (-T) ≤ (nums y M V p).card := by
    apply (mul_le_mul_iff_left₀ v0).mp
    calc
      _ = ((V:ℝ)^2/p*exp (-T))*M := by ring
      _ ≤ _ := product.trans_eq (by ring)
  have top : (tops M V p:ℝ) ≤ (M:ℝ)*V/p := by
    rw [topsFloor M V p pp]
    exact (Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) p0 (by linarith only [p0]))
  exact (mul_le_mul_of_nonneg_right top (exp_pos _).le).trans cost

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) (s q : ℕ) [Fact q.Prime], s ∈ bands N i →
      let e := levelBits N (route10 i)
      let e' := levelBits N (route10 i+1)
      let P := 2^(s-1)
      let M := Wave3GPrivateTenMainInputs.fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      let m := sourceReference q y M V P
      base N B ≤ e → LatePrivateCutoffs.units B N < q → q ≤ 2^e' →
      0 < envSize M ∧ exp (workScale N/600) ≤ m ∧
        (2*log (V:ℝ)-log (q:ℝ)-6*H N ≤ log m) ∧
        (∀ p ∈ sourcePrimes P, 0 < reference y M V p) ∧
        sourceSquareMean q y M V P ≤ 52*m^2 := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨C,C0,square⟩ := MainTenSourceRationalSquareCm.finite cg
  filter_upwards [MainTenSourcePoolGeometryCm.ranges (B:=B) hi,
    Wave3GMainRoute10.actualBands10, MainMarkedEarlyLevelCm.geometry hi,
    MainMarkedRationalGeometryCm.reached rh lo, MainTenSourceRationalShapeCm.geometry lo hi,
    stock_geometry, first_upper,
    Wave3GMainPooledCells.grid_of_volume rh cg, Wave3GMainPooledCells.poolLog rh cg,
    Wave3GMainPooledCells.tag_half rh,
    Wave3GMainMarkedAllowance.tag_price C C0, Wave3GMainEarlyPopulation.ranges,
    Wave3GMainEarlyPopulation.referencePrice rh, meshRanges,
    NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ)< 7/10)),
    workTop.eventually_ge_atTop 10000, timeTop.eventually_ge_atTop 1]
    with N ranges band early geo shape stock first grid logFloor half price endpoints refs meshes top work time
  intro i s q prime hs e e' P M V y m elo above qcap
  let j := route10 i
  have j5 : j ≤ 5 := by fin_cases i <;> decide
  obtain ⟨ee,ee',down,etop,box,_,_,_,_,_,_⟩ := early j (by omega)
  change MainRetimedMarkedReserveCm.level N B j = e at ee
  change MainRetimedMarkedReserveCm.level N B (j+1) = e' at ee'
  rw [ee,ee'] at down
  rw [ee] at etop
  rw [ee,ee'] at box
  have qFirst : q ≤ 2^levelBits N 1 :=
    qcap.trans (Nat.pow_le_pow_right (by decide) ((stock.2.2 (j+1) (by omega)).2 (by omega)))
  have G := geo e q elo etop prime.out above qFirst
  have qp : 0 < q := prime.out.pos
  have Mp : 0 < M := (by decide : 0 < 32).trans_le G.profile.height
  have Vp : 0 < V := (by decide : 0 < 32).trans_le G.width
  have M0 : 0 < (M:ℝ) := Nat.cast_pos.mpr Mp
  have V0 : 0 < (V:ℝ) := Nat.cast_pos.mpr Vp
  have q0 : 0 < (q:ℝ) := Nat.cast_pos.mpr qp
  have Wp : 0 < workScale N := by linarith only [work]
  have mL : workScale N ≤ log (M:ℝ) := by linarith only [G.profile.logM,Wp]
  have mH : log (M:ℝ) ≤ (5/4:ℝ)*workScale N := by linarith only [G.profile.logMMax,Wp]
  have vL : workScale N/300 ≤ log (V:ℝ) :=
    (shape i q prime.out above (qcap.trans (Nat.pow_le_pow_right (by decide) down))).logVMin
  have vH : log (V:ℝ) ≤ (9/20:ℝ)*workScale N := by linarith only [G.profile.logVMax,Wp]
  have qL : (3/100:ℝ)*H N ≤ log (q:ℝ) := by linarith only [G.profile.logq,time]
  have qH : log (q:ℝ) ≤ (3/10:ℝ)*workScale N := by
    have z : log (q:ℝ) ≤ E (levelBits N 1) := by
      simpa [E,log_pow] using log_le_log q0 (Nat.cast_le.mpr qFirst)
    exact z.trans first
  have ⟨yP,tagRange,volume⟩ := ranges i s hs
  have printed := band i s hs
  have qP : q ≤ P := qcap.trans printed.routeLow.le
  have sp : 0 < s := by
    by_contra! no
    have zero : s=0 := by omega
    have h := printed.routeLow
    simp only [zero,Nat.zero_sub,pow_zero,Wave3GMainRoute10.childCeiling10] at h
    exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide : 0< (2:ℕ)))) h
  have p2 : 2*P ≤ 2^e := by
    dsimp only [P]
    rw [mul_comm (2:ℕ),←pow_succ,show s-1+1=s by omega]
    exact printed.routeUpper
  have pTop := p2.trans (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) etop)
  have logTop : E (topBits N) ≤ (7/10:ℝ)*workScale N := ((div_lt_iff₀ Wp).mp top).le
  have PM : 2*P ≤ 3*M/4 := by
    have p20 : 0< ((2*P:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    have lg : log ((2*P:ℕ):ℝ) ≤ E (topBits N) := by
      simpa [E,log_pow] using log_le_log p20 (Nat.cast_le.mpr pTop)
    have t := lg.trans logTop
    have bound := (log_le_log_iff p20 (div_pos M0 (by norm_num : (0:ℝ)< 2))).mp (by
      rw [log_div M0.ne' (by norm_num)]
      linarith only [t,G.profile.logM,work,log_le_sub_one_of_pos (by norm_num : (0:ℝ)< 2)])
    have nat : (2*P)*2 ≤ M := by exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ)< 2)).mp bound
    omega
  have tags (p : ℕ) (hp : p ∈ sourcePrimes P) :
      log (p:ℝ) ≤ (5/9:ℝ)*workScale N ∧ workScale N/5000 ≤ 2*log (V:ℝ)-log (p:ℝ) :=
    (tagRange p hp).2
  obtain ⟨floor,residual⟩ := grid prime.out G.profile.height G.width G.volume mL mH vL vH
    tags qL yP (by omega) (volume q qp qcap)
  have logLower := (logFloor M V P q prime.out G.profile.height Vp mL mH vL vH tags qL yP
    (by omega)).2
  have J1 : (1:ℝ) ≤ mesh N := Nat.one_le_cast.mpr ((by decide : 1≤ 2).trans meshes.1)
  have Jp : 0 < mesh N := (by decide : 0< 2).trans_le meshes.1
  have Jsq : (1:ℝ) ≤ (mesh N:ℝ)^2 := one_le_pow₀ J1
  have tagBills (p : ℕ) (hp : p ∈ sourcePrimes P) :
      32*(C*(mesh N:ℝ)^2)*(q:ℝ)^(33/32:ℝ)*(tops M V p:ℝ)^(17/32:ℝ) ≤
        ((tagNumerators q y M V p).card:ℝ) := by
    have pp := (sourcePrimeData hp).1
    have p0 : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
    obtain ⟨ph,vol⟩ := tags p hp
    obtain ⟨_,_,_,_,X1,_,XL,_,_,_,_,_,_,Xreal,_⟩ := endpoints M V p Vp pp mL mH vL vH ph vol
    have expPart := tagFloor Mp Vp pp.pos (refs M V p Vp pp mL mH vL vH ph vol)
    have enough := expPart.trans (by
      have h := half M V p q Vp pp prime.out mL mH vL vH ph vol qL
      linarith only [h] : ((nums y M V p).card:ℝ) ≤ 2*(tagNumerators q y M V p).card)
    have qv : log (q:ℝ) ≤ log (V:ℝ) :=
      log_le_log q0 (Nat.cast_le.mpr ((qcap.trans box).trans (Nat.div_le_self _ _)))
    have xLow := Xreal
    rw [log_div (mul_pos M0 V0).ne' (mul_pos (by norm_num) p0).ne',log_mul M0.ne' V0.ne',
      log_mul (by norm_num) p0.ne'] at xLow
    have charge : log (q:ℝ) ≤ (2/5:ℝ)*log (tops M V p:ℝ) := by
      linarith only [xLow,G.profile.logM,ph,qH,qv,work,
        log_le_sub_one_of_pos (by norm_num : (0:ℝ)< 8),log_le_sub_one_of_pos (by norm_num : (0:ℝ)< 2)]
    exact price q (tops M V p) _ qp (by omega) XL charge enough
  have allowance (Q : ℕ) (hQ : Q∈fieldPrimes M) :
      sourceAllowance C q M V P Q ≤ m :=
    (Wave3GMainMarkedAllowance.allowance C0 qp G.profile.height G.width Jp hQ yP G.denWhole
      (by linarith only [G.residuePrice,log_natCast_nonneg V]) tagBills).trans
      (div_le_self ((exp_pos _).le.trans floor) Jsq)
  have refPos (p : ℕ) (hp : p ∈ sourcePrimes P) : 0 < reference y M V p := by
    have pp := (sourcePrimeData hp).1
    obtain ⟨ph, vol⟩ := tags p hp
    exact (mul_pos (div_pos (pow_pos V0 2) (Nat.cast_pos.mpr pp.pos)) (exp_pos _)).trans_le
      (refs M V p Vp pp mL mH vL vH ph vol)
  refine ⟨G.environment,floor,logLower,refPos,square q y M V P ((by decide : 4≤ 32).trans G.profile.height) G.environment yP
    (qcap.trans box) qP G.vFits PM allowance ?_⟩
  exact residual.trans (div_le_self (sq_nonneg m) Jsq)

end MainUnmarkedSecondMomentRationalCm

#print axioms MainUnmarkedSecondMomentRationalCm.reached
