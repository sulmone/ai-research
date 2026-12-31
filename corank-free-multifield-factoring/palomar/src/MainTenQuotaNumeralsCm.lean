module

public import MainQuotaRecurrenceCm
public import MainTenRootScannerCm
public import RetimedMainFloorSharpRateCm
public import Batteries.Tactic.OpenPrivate
import all BitAuxiliaryNumberSchedule

@[expose] public section

/-! Literal root and nonterminal Main counters with separate rational
and algebraic inverse rates. -/
noncomputable section
namespace MainTenQuotaNumeralsCm

open Filter Real BitYBackend
open RetimedMainCallbackCm (Plan Cut Limits routes)
open RetimedMainFloorSharpRateCm (units_rate)
open RetimedMainFloorRateCm (Rate0 algebraic_rate)
open MainQuotaRecurrenceCm (rootFee levelFee localFee Paid)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (algebraicCap candidateCap)
open LateInternalGatePrices (genus elliptic)
open FifthOwnRationalPopulation (rationalCutoff rationalBits)
open BitYSource (reportScale)
open private ceil_cast from BitAuxiliaryNumberSchedule

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4200000

def fast (N : ℕ) : Limits :=
  ⟨rawFromInverse (LatePrivateCutoffs.units (3341/10000) N) N,
    algebraicCap N (LatePrivateCutoffs.units (3335/10000) N),candidateCap N⟩

def ordinary (N : ℕ) (B : ℚ) : Limits :=
  let inverse := LatePrivateCutoffs.units (B-1/100000) N
  ⟨rawFromInverse inverse N,algebraicCap N inverse,candidateCap N⟩

def numbered {N : ℕ} (c : Plan N) : Plan N :=
  ⟨c.floor,c.tag,c.maxLabel,(fun j =>
    let level := c.cut j
    ⟨level.bits,level.next,level.fast,if level.fast then fast N else ordinary N c.floor⟩),fun _ => fast N⟩

variable {X : ℕ → Type}

private theorem raw_rate {b : ℚ} (positive : (0 : ℝ) < b) :
    Rate (X:=X) (b : ℝ) (fun N _ => rawFromInverse (LatePrivateCutoffs.units b N) N) :=
  ((Rate.c 4096).left (BitTape.Public.cand_rate.add BitTape.Public.repeats_rate)).left (units_rate positive)

private theorem alg_rate {b : ℚ} (positive : (0 : ℝ) < b) :
    Rate (X:=X) (b : ℝ) (fun N _ => algebraicCap N (LatePrivateCutoffs.units b N)) :=
  ((Rate.c 4096).left (units_rate positive)).right BitTape.Public.repeats_rate

private theorem spread {cost : ℕ → ℕ} (r : Rate0 cost) : Rate (X:=X) 0 (fun N _ => cost N) :=
  ⟨r.sign,fun η hp => (r.bound η hp).mono fun _ h _ => h ()⟩

theorem rational_rate : Rate0 (fun N => genus (rationalCutoff N)) := by
  have equal (N : ℕ) : rationalCutoff N = LatePrivateCutoffs.units 1024 N := by
    unfold rationalCutoff rationalBits LatePrivateCutoffs.units
    rw [←ceil_cast,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
    norm_num
  simpa only [equal] using algebraic_rate (B:=1024) (by norm_num)

def scanner (N : ℕ) := elliptic (2^MainRoutedSchedule.levelBits N 1)

private theorem scanner_rate : Rate (X:=X) (6173/10000) (fun N _ => scanner N) := by
  refine ⟨by norm_num,fun η hp => ?_⟩
  filter_upwards [MainTenRootScannerCm.scanner,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N ready time
  intro _
  have cap := ready (9:Fin 10)
  change (scanner N : ℝ) ≤ _ at cap
  exact cap.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hp]) time))

private theorem elliptic_mono : Monotone elliptic := by
  intro x y ordered
  have sizes := Nat.size_le_size ordered
  have bit : GuardedCantorRecognition.cutoffBits x ≤ GuardedCantorRecognition.cutoffBits y := by
    rw [GuardedCantorRecognition.cutoffBitsExact,GuardedCantorRecognition.cutoffBitsExact]
    apply Nat.ceil_mono
    exact sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul sizes (Nat.size_le_size sizes))
  unfold elliptic SmallPart.ceilDiv
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ bit) _) _))
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ bit) _) _))

def fastFee (B : ℚ) (N : ℕ) :=
  localFee (rationalCutoff N) (genus (LatePrivateCutoffs.units B N)+scanner N) (fast N)

def ordinaryFee (B : ℚ) (reports : ℕ → ℕ) (N : ℕ) :=
  localFee (rationalCutoff N) (reports N) (ordinary N B)

theorem fast_rate {B : ℚ} (positive : (0 : ℝ) < B) :
    Rate (X:=X) (9508/10000) (fun N _ => fastFee B N) := by
  have raw : Rate (X:=X) (3341/10000) (fun N _ => (fast N).raw) := by
    simpa [fast] using raw_rate (X:=X) (b:=3341/10000) (by norm_num)
  have alg : Rate (X:=X) (3335/10000) (fun N _ => (fast N).alg) := by
    simpa [fast] using alg_rate (X:=X) (b:=3335/10000) (by norm_num)
  have report := ((spread (X:=X) (algebraic_rate positive)).widen (show 0≤(6173/10000:ℝ) by norm_num)).add
    (scanner_rate (X:=X))
  have charge := alg.mul report
  rw [show (3335/10000 : ℝ)+6173/10000=9508/10000 by norm_num] at charge
  exact ((raw.right (spread rational_rate)).widen (by norm_num)).add charge

theorem ordinary_rate {B : ℚ} (positive : (0 : ℝ) < (B-1/100000 : ℚ))
    {reports : ℕ → ℕ} (small : Rate0 reports) :
    Rate (X:=X) ((B-1/100000 : ℚ) : ℝ) (fun N _ => ordinaryFee B reports N) :=
  ((raw_rate positive).right (spread rational_rate)).add ((alg_rate positive).right (spread small))

def cutoffFee (B : ℚ) (reports : ℕ → ℕ) (N : ℕ) := fastFee B N + ordinaryFee B reports N

theorem cutoff_rate {B : ℚ} (positive : (0 : ℝ) < (B-1/100000 : ℚ))
    (floor : (9508/10000 : ℝ) ≤ B) {reports : ℕ → ℕ} (small : Rate0 reports) :
    Rate (X:=X) (B : ℝ) (fun N _ => cutoffFee B reports N) := by
  have bp : (0 : ℝ) < B := by push_cast at positive; norm_num at positive; linarith
  have low : (((B-1/100000 : ℚ) : ℝ)) ≤ B := by push_cast; norm_num
  exact ((fast_rate bp).widen floor).add ((ordinary_rate positive small).widen low)

theorem paid {N : ℕ} (c : Plan N) (reports : ℕ → ℕ)
    (rootBound : ∀ i, MainRoutedSchedule.levelBits N (routes i+1) ≤ MainRoutedSchedule.levelBits N 1)
    (internalBound : ∀ j ≤ N.size.size+5,
      if (c.cut j).fast then (c.cut j).next ≤ MainRoutedSchedule.levelBits N 1
      else genus (2^(c.cut j).next) ≤ reports N) :
    Paid (numbered c) (cutoffFee c.floor reports N) := by
  constructor
  · intro i
    refine ⟨?_,MainQuotaRecurrenceCm.candidate_bound N⟩
    have next : elliptic (2^MainRoutedSchedule.levelBits N (routes i+1)) ≤ scanner N :=
      elliptic_mono (Nat.pow_le_pow_right (by decide) (rootBound i))
    have h : rootFee (numbered c) i ≤ fastFee c.floor N := by
      unfold rootFee fastFee localFee reportScale
      rw [show ((numbered c).top i).base = LatePrivateCutoffs.units c.floor N from (numbered c).floor_eq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left next _)) _
    exact h.trans (Nat.le_add_right _ _)
  · intro j bounded
    have aim := internalBound j bounded
    unfold levelFee numbered
    dsimp only
    by_cases mode : (c.cut j).fast = true
    · rw [ite_eq_left mode] at aim ⊢
      have next : elliptic (2^(c.cut j).next) ≤ scanner N :=
        elliptic_mono (Nat.pow_le_pow_right (by decide) aim)
      refine ⟨?_,MainQuotaRecurrenceCm.candidate_bound N⟩
      have h : localFee (rationalCutoff N)
          (reportScale (c.cut j).fast (2^c.schedule.terminal) (2^(c.cut j).next)) (fast N) ≤ fastFee c.floor N := by
        unfold localFee reportScale fastFee
        rw [ite_eq_left mode,c.floor_eq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left next _)) _
      exact h.trans (Nat.le_add_right _ _)
    · rw [ite_eq_right mode] at aim ⊢
      refine ⟨?_,MainQuotaRecurrenceCm.candidate_bound N⟩
      have h : localFee (rationalCutoff N)
          (reportScale (c.cut j).fast (2^c.schedule.terminal) (2^(c.cut j).next)) (ordinary N c.floor) ≤
          ordinaryFee c.floor reports N := by
        unfold localFee reportScale ordinaryFee
        rw [ite_eq_right mode]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ aim) _
      exact h.trans (Nat.le_add_left _ _)

end MainTenQuotaNumeralsCm

#print axioms MainTenQuotaNumeralsCm.cutoff_rate
#print axioms MainTenQuotaNumeralsCm.paid
