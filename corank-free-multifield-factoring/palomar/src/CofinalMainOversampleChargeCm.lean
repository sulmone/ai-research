/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateOversampleEligibleCm
public import CofinalMainCappedPrefixDebitCm
public import RetimedMainFloorSharpRateCm
import all FullPrivateParityCm

@[expose] public section

/-! The larger Main candidate list preserves the represented lower
count. Pay the actual candidate length and count only genuine
successful Main receipts. -/
noncomputable section
namespace CofinalMainOversampleChargeCm

open BitTape BitXCode Filter Real IntegerInputScales
open BitYBackend (Rate Cost)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open MainOutcomeBitsCm (flags)
open CofinalMainCappedPrefixDebitCm (charged excluded)
open CofinalPrivateFullQuotaOversampleCm (ceiling)
open CofinalPrivateOversampleEligibleCm (representedRow tally)
open Wave3GPrivateTenMask (Mask)
open FifthOwnRationalPopulation (rationalCutoff mainRanges timeTop)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 7400000

theorem cap_below_rational {B ζ : ℚ} (positive : (0:ℝ)<((B+ζ/2:ℚ):ℝ))
    (fits : ((B+ζ/2:ℚ):ℝ)≤3) :
    ∀ᶠ N : ℕ in atTop, ceiling N B ζ ≤ rationalCutoff N := by
  have capPos (N : ℕ) : 0<ceiling N B ζ := Nat.pow_pos (by decide)
  filter_upwards [BitYCutoff.upper capPos (LatePrivateCutoffs.units_limit positive)
      (fits.trans_lt (by norm_num : (3:ℝ)<4)),mainRanges,timeTop.eventually_ge_atTop 0]
    with N small ranges H0
  have interval : 4*H N ≤ log (rationalCutoff N:ℝ) :=
    (show 4*H N≤1000*H N by linarith only [H0]).trans ranges.2.2.2.2.2.2.1
  have hcast : ((ceiling N B ζ : ℕ) : ℝ) ≤ ((rationalCutoff N : ℕ) : ℝ) := by
    refine small.trans ?_
    exact (exp_le_exp.mpr interval).trans_eq (exp_log (by unfold rationalCutoff; positivity))
  exact Nat.cast_le.mp hcast


theorem tally_augmented {N : ℕ} (mask : Mask N) (rows : List (Row N)) :
    tally mask (rows.map fun row=>FullPrivateParityCm.augmented row.retained)=
      tally mask (rows.map Row.retained) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have same : representedRow mask (FullPrivateParityCm.augmented row.retained)=
        representedRow mask row.retained := rfl
    simp only [tally,List.map_cons,List.filter_cons,same] at ih ⊢
    split <;> simp only [List.length_cons,ih]

theorem tagged :
    ∀ᶠ N : ℕ in atTop, ∀ (mask : Mask N) (row : Row N), representedRow mask row.retained →
      ∀ pe∈row.factors, ∃ i : Wave3GPrivateTenBoxes.Bin N,
        i.1=Wave3GPrivateTenDescendants.slot N pe.1 ∧ pe.1∈Wave3GPrivateTenReachedErasure.band i ∧
        ¬mask i pe.1 ∧ ¬NumericalPrimeBands.bad pe.1 := by
  filter_upwards [Wave3GPrivateTenDescendants.factor_tag] with N checked
  intro mask row eligible pe member
  obtain ⟨z,hz,product⟩ := eligible
  obtain ⟨prime,positive⟩ := row.legal pe member
  have divides : pe.1∣z.a := product.symm ▸ MainTopChildWitness.entryDivides member positive
  exact checked mask z hz pe.1 prime divides

private theorem partition {N : ℕ} (mask : Mask N) (rows : List (Row N)) :
    tally mask (rows.map Row.retained)+excluded (fun row=>representedRow mask row.retained) rows=rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    by_cases h : representedRow mask row.retained
    · simp [tally,excluded,h] at ih ⊢
      omega
    · simp [tally,excluded,h] at ih ⊢
      omega

theorem successful {N : ℕ} (mask : Mask N) (lo hi : ℕ) (rows : List (Row N)) (records : List (Record N))
    (length : records.length=rows.length)
    (paid : charged (fun row=>representedRow mask row.retained) rows (records.map (frame lo hi))=0)
    (noFactor : MainFactorPickCm.first records=none) :
    tally mask (rows.map Row.retained)≤(flags records).count true := by
  let eligible := fun row : Row N=>representedRow mask row.retained
  have debit := CofinalMainCappedPrefixDebitCm.accounting eligible rows (records.map (frame lo hi))
    (by simpa only [List.length_map] using length)
  rw [paid,zero_add] at debit
  have recordsEq := CofinalMainCappedPrefixDebitCm.failure_count lo hi records noFactor
  have tallyEq : (tally mask (rows.map Row.retained):ℝ)+(excluded eligible rows:ℝ)=rows.length := by
    exact_mod_cast partition mask rows
  rw [length] at recordsEq
  exact_mod_cast (show (tally mask (rows.map Row.retained):ℝ)≤(flags records).count true by
    linarith only [debit,recordsEq,tallyEq])

theorem work_rate {X : ℕ→Type} {B ζ : ℚ} (positive : (0:ℝ)<((B+ζ/2:ℚ):ℝ))
    {b : ℝ} {perRow actual : Cost X} (root : Rate b perRow)
    (pay : ∀ᶠ N : ℕ in atTop,∀ x,actual N x ≤ ceiling N B ζ*perRow N x) :
    Rate (((B+ζ/2:ℚ):ℝ)+b) actual := by
  have capRate : Rate (X:=X) (((B+ζ/2:ℚ):ℝ)) (fun N _=>ceiling N B ζ) :=
    RetimedMainFloorSharpRateCm.units_rate positive
  exact (capRate.mul root).mono pay

end CofinalMainOversampleChargeCm

#print axioms CofinalMainOversampleChargeCm.cap_below_rational
#print axioms CofinalMainOversampleChargeCm.successful
#print axioms CofinalMainOversampleChargeCm.work_rate
#print axioms CofinalMainOversampleChargeCm.tagged
