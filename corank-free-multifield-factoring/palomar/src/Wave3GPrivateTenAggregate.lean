/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenRates
import all Wave3GPrivateTenRates
import all BitScreenPrice
import all LateInternalGatePrices

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenAggregate

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open Wave3GPrivateTenCutoffs Wave3GPrivateTenRates
open FifthHighBoxes (E)
open GuardedCantorRecognition (cutoffBits)
open scoped Topology

set_option maxHeartbeats 2400000
open private cutoff_mono from BitScreenPrice
open private genusLog from LateInternalGatePrices
open private rates_eq from Wave3GPrivateTenRates

def baseCutoff (N : ℕ) (B : ℚ) (i : Fin 10) : ℕ :=
  min (LatePrivateCutoffs.units B N) (target N i)

def stages (N : ℕ) (B : ℚ) (i : Fin 10) : ℝ :=
  (LateInternalGatePrices.genus (baseCutoff N B i):ℝ)+
    (LateInternalGatePrices.elliptic (target N i):ℝ)

theorem genus_negligible {B : ℚ} (Bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 10,
      (LateInternalGatePrices.genus (baseCutoff N B i):ℝ)≤exp ((1/1000:ℝ)*H N) := by
  obtain ⟨v,vp,small⟩ := LateInternalCutoffCost.negligible (by norm_num : (0:ℝ)<1/10000)
  filter_upwards [small,BitEpochCostRates.clock_le_input B Bp,
    (LatePrivateCutoffs.units_limit Bp).eventually (gt_mem_nhds (show (B:ℝ)<(B:ℝ)+1 by linarith)),
    scaleTop.eventually_ge_atTop (((B:ℝ)+1)/v),timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (10000*log 2)] with N little fit eq root hp rounding
  let e : ℕ := ⌈B*(FifthWindowCase.timeBits N:ℚ)/(83/100)⌉₊
  have efit : e+1≤N.size := by
    have sz := Nat.size_le_size fit
    change (2^e:ℕ).size≤N.size at sz
    simpa only [Nat.size_pow] using sz
  have logBound := ((div_lt_iff₀ hp).mp eq).le
  change log ((2^e:ℕ):ℝ)≤((B:ℝ)+1)*H N at logBound
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at logBound
  have price : E e≤v*workScale N := by
    change (e:ℝ)*log 2≤v*(rootScale N*H N)
    exact logBound.trans ((mul_le_mul_of_nonneg_right ((div_le_iff₀ vp).mp root) hp.le).trans_eq
      (by ring))
  have tail := little e efit price
  intro i
  have le : baseCutoff N B i≤2^e := min_le_left _ _
  have cut : E (cutoffBits (baseCutoff N B i))≤(1/10000:ℝ)*H N :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cutoff_mono le))
      (log_nonneg (by norm_num))).trans tail
  have slow := genusLog (baseCutoff N B i)
  have bill := mul_le_mul_of_nonneg_left cut (by norm_num : (0:ℝ)≤2001/1000)
  apply (log_le_log_iff (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (exp_pos _)).mp
  rw [log_exp]
  change log (LateInternalGatePrices.genus (baseCutoff N B i):ℝ) ≤ (1/1000)*H N
  linarith only [slow,bill,rounding,hp.le]

theorem ten_screen_ceiling {B : ℚ} (Blo : (19/20:ℝ)≤B) (i : Fin 10) :
    ∀ᶠ N : ℕ in atTop,∀ used : ℕ, used≤visits N B i →
      (used:ℝ)*stages N B i≤2*exp ((2*(B:ℝ)-1/500)*H N) := by
  have casts : (i.val:ℝ)≤10 := Nat.cast_le.mpr i.isLt.le
  have Bp : (0:ℝ)<B := by linarith only [Blo]
  have vi : (0:ℝ)<(visitRate B i:ℝ) := by
    unfold visitRate
    push_cast
    linarith only [casts,Bp]
  filter_upwards [(LatePrivateCutoffs.units_limit vi).eventually
    (gt_mem_nhds (show (visitRate B i:ℝ)<(visitRate B i:ℝ)+1/10000 by linarith)),
    elliptic_gate i,genus_negligible Bp,timeTop.eventually_gt_atTop 0] with N vin gate genus Hp
  intro used fits
  have vp : (0:ℝ)<visits N B i := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have visit := (log_le_iff_le_exp vp).mp ((div_lt_iff₀ Hp).mp vin).le
  have nonneg : 0≤gateRate i := by unfold gateRate fraction; positivity
  have langs : exp ((1/1000:ℝ)*H N)≤exp ((gateRate i+1/500)*H N) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [nonneg]) Hp.le)
  have each : stages N B i≤2*exp ((gateRate i+1/500)*H N) := by
    unfold stages
    linarith only [(genus i).trans langs,gate]
  have rates := rates_eq B i
  have strict := TenScreenSchedule.screen10_all_windows_lt (i.val+1) (by omega) i.isLt
  have enough : (visitRate B i:ℝ)+1/10000+(gateRate i+1/500)≤2*(B:ℝ)-1/500 := by
    linarith only [Blo,rates,strict]
  have g0 : 0 ≤ stages N B i := by unfold stages; positivity
  calc
    _ ≤ exp (((visitRate B i:ℝ)+1/10000)*H N)*(2*exp ((gateRate i+1/500)*H N)) :=
      mul_le_mul ((Nat.cast_le.mpr fits).trans visit) each g0 (exp_pos _).le
    _ = 2*(exp (((visitRate B i:ℝ)+1/10000)*H N)*exp ((gateRate i+1/500)*H N)) := by ring
    _ = 2*exp (((visitRate B i:ℝ)+1/10000+(gateRate i+1/500))*H N) := by
      rw [←exp_add,←add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right enough Hp.le)) (by norm_num)

/-- A paid evaluator using the ten binary screen targets and staying
under the declared visit ceilings has room for fixed polynomial
overheads below twice the scheduled exponent. -/
theorem aggregate {B : ℚ} (Blo : (19/20:ℝ)≤B) (C : ℝ) (Cp : 0<C) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ used : Fin 10 → ℕ, (∀ i,used i≤visits N B i) →
      C*((N.size:ℝ)+1)^d*(∑ i : Fin 10,(used i:ℝ)*stages N B i)≤
        exp ((2*(B:ℝ)-1/1000)*H N) := by
  filter_upwards [eventually_all.mpr (ten_screen_ceiling Blo),
    LateInternalOverhead.polynomial (1/1000) (20*C) (by norm_num) (by positivity) d] with N ceiling poly
  intro used fits
  have total : (∑ i : Fin 10,(used i:ℝ)*stages N B i) ≤
      20*exp ((2*(B:ℝ)-1/500)*H N) := calc
    _ ≤ ∑ _i : Fin 10, 2*exp ((2*(B:ℝ)-1/500)*H N) :=
      Finset.sum_le_sum (fun i _ => ceiling i (used i) (fits i))
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  calc
    _ ≤ C*((N.size:ℝ)+1)^d*(20*exp ((2*(B:ℝ)-1/500)*H N)) :=
      mul_le_mul_of_nonneg_left total (by positivity)
    _ = (20*C*((N.size:ℝ)+1)^d)*exp ((2*(B:ℝ)-1/500)*H N) := by ring
    _ ≤ exp ((1/1000:ℝ)*H N)*exp ((2*(B:ℝ)-1/500)*H N) :=
      mul_le_mul_of_nonneg_right poly (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; ring

end Wave3GPrivateTenAggregate

#print axioms Wave3GPrivateTenAggregate.ten_screen_ceiling
#print axioms Wave3GPrivateTenAggregate.aggregate
