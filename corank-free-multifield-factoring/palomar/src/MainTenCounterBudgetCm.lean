module

public import MainTenQuotaNumeralsCm
public import RoutedSourceTransactionBounds
import all RoutedSourceTransactionBounds

@[expose] public section

/-! The separate Main root inverses pay the ranked, invocation and
candidate counters at the sharpened ordinary density. -/
noncomputable section
namespace MainTenCounterBudgetCm

open Filter Real Finset
open IntegerInputScales (H)
open FifthOwnRationalPopulation (timeTop)
open FifthOwnRawSearch (rankSpace)
open FieldIncidences (Point)
open LatePrivateCutoffs (units units_limit)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2900000

private theorem buys {a : ℚ} (positive : 0 < (a : ℝ)) {loss C K : ℝ} (gap : loss < a)
    (Cpos : 0 < C) (Kpos : 0 < K) :
    ∀ᶠ N : ℕ in atTop, K ≤ (units a N : ℝ)*C*exp (-(loss*H N)) := by
  let middle := (loss+(a : ℝ))/2
  have lower : loss < middle := by dsimp [middle]; linarith
  have upper : middle < a := by dsimp [middle]; linarith
  filter_upwards [(units_limit positive).eventually (Ioi_mem_nhds upper),timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop ((log K-log C)/(middle-loss))] with N h Hp long
  have scale := (lt_div_iff₀ Hp).mp h
  have debit := (div_le_iff₀ (sub_pos.mpr lower)).mp long
  have ip : 0 < (units a N : ℝ) := by unfold units; positivity
  apply (log_le_log_iff Kpos (by positivity)).mp
  rw [log_mul (mul_pos ip Cpos).ne' (exp_pos _).ne',log_mul ip.ne' Cpos.ne',log_exp]
  linarith only [scale,debit,show H N*(middle-loss)=middle*H N-loss*H N by ring]

theorem capacities {Cᵣ Cₐ : ℝ} (rat : 0<Cᵣ) (alg : 0<Cₐ) :
    ∀ᶠ N : ℕ in atTop,
      let rd := Cᵣ*exp (-((6/10000 : ℝ)*H N))
      let ad := Cₐ*exp (-((333/1000 : ℝ)*H N))
      1 ≤ (units (3335/10000) N : ℝ)*ad ∧ 8 ≤ (units (3341/10000) N : ℝ)*rd*ad := by
  filter_upwards [buys (a:=3335/10000) (loss:=333/1000) (by norm_num) (by norm_num) alg (K:=1) (by norm_num),
    buys (a:=3341/10000) (loss:=3336/10000) (by norm_num) (by norm_num) (mul_pos rat alg) (K:=8) (by norm_num)]
    with N paid rated rd ad
  constructor
  · simpa only [ad,mul_assoc] using paid
  · change (8:ℝ) ≤ (units (3341/10000) N : ℝ) * (Cᵣ*exp (-((6/10000:ℝ)*H N))) *
      (Cₐ*exp (-((333/1000:ℝ)*H N)))
    calc
      _ ≤ (units (3341/10000) N : ℝ) * (Cᵣ * Cₐ) * exp (-((3336/10000 : ℝ)*H N)) := rated
      _ = _ := by
        rw [show -((3336/10000 : ℝ)*H N) = -((6/10000 : ℝ)*H N) + -((333/1000 : ℝ)*H N) by ring,
          exp_add]
        ring

structure Prices (N : ℕ) (D P Z K : Finset Point) : Prop where
  rational : P.card ≤ 4*units (3335/10000) N*K.card
  algebraic : Z.card ≤ 16*K.card
  padded : rankSpace D.card ≤ 256*units (3341/10000) N*K.card

theorem prices (N : ℕ) {D P Z K : Finset Point} {μ vol rd ad : ℝ}
    (positive : 0 < μ) (volume : 0 ≤ vol) (algPos : 0 < ad)
    (paidA : 1 ≤ (units (3335/10000) N : ℝ)*ad) (paidRaw : 8 ≤ (units (3341/10000) N : ℝ)*rd*ad)
    (clean : μ/4 ≤ (K.card : ℝ)) (ordinary : (Z.card : ℝ) ≤ 3*μ/2)
    (carrier : vol*rd/2 ≤ (P.card : ℝ)) (mean : (P.card : ℝ)*ad ≤ μ)
    (padded : (rankSpace D.card : ℝ) ≤ 4*vol+2) : Prices N D P Z K := by
  let A := (units (3335/10000) N : ℝ)
  let I := (units (3341/10000) N : ℝ)
  change 1 ≤ A*ad at paidA
  change 8 ≤ I*rd*ad at paidRaw
  have a0 : 0 ≤ A := Nat.cast_nonneg _
  have i0 : 0 ≤ I := Nat.cast_nonneg _
  have k0 : 0<(K.card : ℝ) := (div_pos positive (by norm_num)).trans_le clean
  have enough : 1 ≤ I*K.card := one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr (Nat.pow_pos (by decide))) (Nat.one_le_cast.mpr (Nat.cast_pos.mp k0))
  have rat0 := mul_le_mul_of_nonneg_right paidA (Nat.cast_nonneg (α:=ℝ) P.card)
  have ca := mul_le_mul_of_nonneg_left mean a0
  have rk := mul_le_mul_of_nonneg_left clean a0
  have rat : (P.card : ℝ) ≤ 4*A*K.card := by nlinarith only [rat0,ca,rk]
  have algebraic : (Z.card : ℝ) ≤ 16*K.card := by linarith only [ordinary,clean,k0]
  have actual := mul_le_mul_of_nonneg_right carrier (mul_nonneg i0 algPos.le)
  have inv := mul_le_mul_of_nonneg_right paidRaw volume
  have mu := mul_le_mul_of_nonneg_left mean i0
  have kr := mul_le_mul_of_nonneg_left clean i0
  have raw : (rankSpace D.card : ℝ) ≤ 256*I*K.card := by
    nlinarith only [padded,actual,inv,mu,kr,enough]
  dsimp only [A] at rat
  dsimp only [I] at raw
  exact ⟨by exact_mod_cast rat,by exact_mod_cast algebraic,by exact_mod_cast raw⟩

end MainTenCounterBudgetCm

#print axioms MainTenCounterBudgetCm.capacities
#print axioms MainTenCounterBudgetCm.prices
