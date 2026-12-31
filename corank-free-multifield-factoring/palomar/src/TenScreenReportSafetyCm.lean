/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenNumericSupplyCm
public import ConfigurablePrivateScreenReaderCm
public import FastEllipticTargetTree
public import RoughFieldProbeComposition
public import Batteries.Tactic.OpenPrivate
import all FastEllipticTargetTree
import all RoughFieldProbeComposition
import all BitSeedSelection
import all Wave3GPrivateTenCutoffs

@[expose] public section

/-! The numerical ten-screen plan uses the existing uniform composite
report bound on each actual represented-norm residual. -/
noncomputable section
namespace TenScreenReportSafetyCm

open Filter Real Finset
open FairStoppedSuffix (Reader)
open ReachedProductMeanDraft (avg)
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State)
open Wave3GPrivateTenMask (Mask represented usable)
open ConfigurablePrivateScreenReaderCm (reportReader)
open TenScreenNumericCm (window)
open FastEllipticTreeGate (GateTape combined)
open SmallFactorTreePrice (count)
open private mainBase_eq from BitSeedSelection
open private bit_size_top from Wave3GPrivateTenCutoffs
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

private theorem ordinary {N p : ℕ} {mask : Mask N} {z : Reduced N}
    (found : z ∈ represented mask) (prime : p.Prime) (divides : p ∣ z.a) :
    ¬NumericalPrimeBands.bad p := by
  obtain ⟨draw, exactNorm⟩ := (mem_filter.mp found).2
  rw [exactNorm] at divides
  obtain ⟨q, mem, dividesQ⟩ := (prime.prime.dvd_finsetProd_iff id).mp divides
  obtain ⟨i, _, localMem⟩ := mem_biUnion.mp mem
  have included : q ∈ usable mask i := (mem_powersetCard.mp (draw.2 i).property).1 localMem
  have qPrime := (FifthIncoming.sourcePrimeData (mem_filter.mp included).1).1
  have eq : p = q := ((Nat.dvd_prime qPrime).mp dividesQ).resolve_left prime.ne_one
  exact eq ▸ (mem_filter.mp included).2.2.2

private theorem norm_fit {N : ℕ} (large : 4 ≤ N) (z : Reduced N) : z.a ≤ N := by
  have sq : z.a ^ 2 ≤ 4 * N := z.leading_square_bound
  by_contra! h
  nlinarith only [sq, Nat.mul_le_mul large (Nat.le_refl N), Nat.mul_self_lt_mul_self h]

private theorem base_eventually_big (bound : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j : Fin 10, bound ≤ (window N j).base := by
  have per (j : Fin 10) : ∀ᶠ N : ℕ in atTop, bound ≤ TenScreenNumericCm.bitCut N j := by
    filter_upwards [(bit_size_top j).eventually_ge_atTop (bound + 1), eventually_gt_atTop (0 : ℕ)]
      with N large pos
    rw [Wave3GPrivateTenCutoffs.target, Nat.size_pow] at large
    rw [TenScreenNumericSupplyCm.bits_agree pos]
    omega
  filter_upwards [eventually_all.mpr per, FifthNumericalDebit.bitsTop.eventually_ge_atTop bound,
    eventually_gt_atTop (0 : ℕ)] with N upper base pos j
  unfold window
  have core : bound ≤ min (BitSeedSelection.IntegerSchedule.mainBase N) (TenScreenNumericCm.bitCut N j) := by
    rw [mainBase_eq pos]
    exact le_min base (upper j)
  exact (Nat.lt_two_pow_self (n := bound)).le.trans (Nat.pow_le_pow_right (by decide) core)

def debit (N : ℕ) : ℝ := (4 * N.size : ℝ) / 2 ^ (128 * N.size)

def fail {a : ℕ} (target : ℕ) (report : SmallPart.Tree a) : ℝ :=
  if SmallPart.safe target report then 0 else 1

private theorem average_fail {A : Type} [Fintype A] {a : ℕ} (target : ℕ) (f : A → SmallPart.Tree a) :
    avg (fun t => fail target (f t)) =
      (count (fun t => ¬SmallPart.safe target (f t)) : ℝ) / Fintype.card A := by
  unfold avg count
  congr 1
  have flip : (fun t => fail target (f t)) =
      (fun t => if ¬SmallPart.safe target (f t) then (1 : ℝ) else 0) := by
    funext t
    by_cases safe : SmallPart.safe target (f t) <;> simp [fail, safe]
  rw [flip, ← Finset.sum_filter]
  simp
  apply congrArg Finset.card
  ext t
  simp

/-- Every actual residual of a represented norm inherits the same
exponentially small bad-report mean at each mounted numeric screen. -/
theorem report_risk (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fibres : GuardedCantorRecognition.PublishedFibres)
    {c : ℝ} (confidence : 0 < c) (models : FastEllipticTargetOnly.TargetTriples c) :
    ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (z : Reduced N), z ∈ represented mask →
      ∀ (j : Fin 10) (s : State z.a),
        (reportReader rh grh N (window N j) s).mean (fail (window N j).target) ≤ debit N := by
  obtain ⟨bmin, ymin, law⟩ := FastEllipticTargetTree.combinedDyadic rh fibres confidence models
  filter_upwards [base_eventually_big (max bmin ymin), eventually_ge_atTop (4 : ℕ)] with N base large
  intro mask z found j s
  let j' := window N j
  have divides : s.remaining ∣ z.a :=
    ⟨SmallPart.value s.factors, by rw [Nat.mul_comm]; exact s.product.symm⟩
  have fit := (Nat.le_of_dvd z.positive divides).trans (norm_fit large z)
  have rel := TenScreenNumericCm.base_le_target N j
  have smallest : bmin ≤ j'.base := (le_max_left _ _).trans (base j)
  have targetBig : ymin ≤ j'.target := ((le_max_right _ _).trans (base j)).trans rel
  have Npos : 0 < N.size := Nat.size_pos.mpr (by omega)
  have tested (p : ℕ) : NativeLiteralPrimeTest.test p = decide p.Prime :=
    Bool.eq_iff_iff.mpr ((NativeLiteralPrimeTest.correct rh grh p).trans decide_eq_true_iff.symm)
  have clean : ∀ p : ℕ, p.Prime → j'.base < p → p ∣ s.remaining → p ≤ j'.target →
      ¬NumericalPrimeBands.bad p :=
    fun p prime _ div _ => ordinary found prime (div.trans divides)
  have charged := law N N.size j'.base j'.target N.size s.remaining s.remaining_pos fit
    smallest targetBig rel Npos clean NativeLiteralPrimeTest.test tested
  let Gate := GateTape N N.size j'.base j'.target N.size
  let returned (t : Gate) := combined NativeLiteralPrimeTest.test N N.size j'.base j'.target N.size
    s.remaining s.remaining_pos fit t
  let misses := count (fun t : Gate => ¬SmallPart.safe j'.target (returned t))
  have marks : 2 ^ (128 * N.size) * misses ≤ (4 * N.size) * Fintype.card Gate :=
    charged.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.size_le_size fit)))
  change (reportReader rh grh N j' s).mean (fail j'.target) ≤ debit N
  rw [ConfigurablePrivateScreenReaderCm.reportReader, ReachedFastGateDraft.combined_mean rh grh _ _ _ _ _ _ _ _
    fit, average_fail]
  change (misses : ℝ) / Fintype.card Gate ≤ debit N
  by_cases empty : Fintype.card Gate = 0
  · rw [empty, Nat.cast_zero, div_zero]
    unfold debit
    positivity
  · have cardPos : (0 : ℝ) < Fintype.card Gate := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
    have powPos : (0 : ℝ) < (2 : ℝ) ^ (128 * N.size) := by positivity
    unfold debit
    apply (div_le_div_iff₀ cardPos powPos).mpr
    have real : (2 : ℝ) ^ (128 * N.size) * misses ≤ 4 * (N.size : ℝ) * Fintype.card Gate := by
      exact_mod_cast marks
    nlinarith only [real]

end TenScreenReportSafetyCm

#print axioms TenScreenReportSafetyCm.report_risk
