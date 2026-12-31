/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenNumericCm
public import ConfigurablePrivateSupplyCm
public import Wave3GPrivateTenCovered
import all BitPrivateBandTest

@[expose] public section

/-! Identify the mounted integer records with Lane 3's exact centred
prime sets and transfer its represented-norm certificates to the
physical ten-screen controller. -/
noncomputable section
namespace TenScreenNumericSupplyCm

open Filter Finset
open BitTape
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Window packet answer)
open ConfigurablePrivateSupplyCm (Filled SafeTrace)
open TenScreenNumericCm (window)
open PrivateWindowCountCm (member)
open KalaiClassLaw (Reduced)
open private floor_cast from BitPrivateBandTest

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem bits_agree {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    TenScreenNumericCm.bitCut N j = Wave3GPrivateTenCutoffs.bits N j := by
  unfold TenScreenNumericCm.bitCut Wave3GPrivateTenCutoffs.bits
  rw [TenScreenNumericCm.topBits_eq pos]

theorem quota_agree {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    (window N j).quota = Wave3GPrivateTenEntropy.count N j := by
  unfold window TenScreenNumericCm.quota Wave3GPrivateTenEntropy.count
  rw [bits_agree pos]
  rfl

theorem centre_agree {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    TenScreenNumericCm.centre N j = Wave3GPrivateTenBoxes.centre N j := by
  unfold TenScreenNumericCm.centre Wave3GPrivateTenBoxes.centre
  rw [show TenScreenNumericCm.quota N j = Wave3GPrivateTenEntropy.count N j from quota_agree pos j]
  let y : ℚ := TenScreenNumericCm.mass j * (FifthOwnRationalPopulation.normTargetBits N : ℚ) /
    (Wave3GPrivateTenEntropy.count N j : ℚ)
  have nonnegative : 0 ≤ y := by unfold y TenScreenNumericCm.mass; positivity
  rw [← floor_cast nonnegative]
  congr 1
  unfold y
  push_cast
  rfl

theorem radius_agree {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    TenScreenNumericCm.radius N j = Wave3GPrivateTenWindows.radius N j := by
  unfold TenScreenNumericCm.radius Wave3GPrivateTenWindows.radius
  rw [bits_agree pos]

theorem bottom_agree {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    TenScreenNumericCm.bottom N j = Wave3GPrivateTenBoxes.bottom N j :=
  congrArg₂ (· - ·) (centre_agree pos j) (radius_agree pos j)

theorem top_agree {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    TenScreenNumericCm.top N j = Wave3GPrivateTenBoxes.top N j :=
  congrArg₂ (· + ·) (centre_agree pos j) (radius_agree pos j)

theorem target_agree {N : ℕ} (pos : 0 < N) (j : Fin 10) :
    (window N j).target = Wave3GPrivateTenCutoffs.target N j := by
  unfold window Wave3GPrivateTenCutoffs.target
  rw [bits_agree pos]

/-- The numeric comparison in the tape controller is exactly membership
of a prime in Lane 3's union of consecutive centred dyadic octaves. -/
theorem window_agree {N p : ℕ} (pos : 0 < N) (prime : p.Prime) (j : Fin 10) :
    member (window N j).lower (window N j).upper p = true ↔
      p ∈ Wave3GPrivateTenCentered.primes N j := by
  change decide (2 ^ (TenScreenNumericCm.bottom N j - 1) < p ∧
    p ≤ 2 ^ TenScreenNumericCm.top N j) = true ↔ _
  rw [bottom_agree pos, top_agree pos, decide_eq_true_eq]
  simp only [Wave3GPrivateTenCentered.primes, Wave3GPrivateTenCentered.bands,
    MainPrivateWindowReciprocal.octave, mem_biUnion, mem_Icc, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨lower, upper⟩
    let e := Nat.clog 2 p
    have low : Wave3GPrivateTenBoxes.bottom N j ≤ e := by
      by_contra! below
      have fit : e ≤ Wave3GPrivateTenBoxes.bottom N j - 1 := by omega
      exact (not_le_of_gt lower) ((Nat.le_pow_clog (by decide : 1 < 2) p).trans
        (Nat.pow_le_pow_right (by decide) fit))
    have high : e ≤ Wave3GPrivateTenBoxes.top N j :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr upper
    exact ⟨e, ⟨low, high⟩,
      ⟨Nat.pow_pred_clog_lt_self 2 prime.one_lt, Nat.le_pow_clog (by decide) p⟩, prime⟩
  · rintro ⟨e, ⟨lower, upper⟩, ⟨left, right⟩, _⟩
    exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right lower 1)).trans_lt left,
      right.trans (Nat.pow_le_pow_right (by decide) upper)⟩

private theorem last_largest (N : ℕ) (j : Fin 10) :
    (window N j).target ≤ (window N (9 : Fin 10)).target := by
  have index : j.val + 1 ≤ (9 : Fin 10).val + 1 := j.isLt
  unfold window TenScreenNumericCm.bitCut
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left index 2))

/-- The represented-norm predicate from the analytic supply theorem
supplies the exact physical quota at each of the ten mounted windows. -/
structure NormSupply (N a : ℕ) : Prop where
  filled : ∀ j : Fin 10, Filled a (window N j)
  bounded : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ (window N (9 : Fin 10)).target
  covered : ∀ p : ℕ, p.Prime → p ∣ a → ∃ j : Fin 10,
    member (window N j).lower (window N j).upper p = true

theorem represented_supply : ∀ᶠ N : ℕ in atTop,
    ∀ (mask : Wave3GPrivateTenMask.Mask N) (z : Reduced N),
      z ∈ Wave3GPrivateTenMask.represented mask → NormSupply N z.a := by
  filter_upwards [Wave3GPrivateTenCovered.covered_norm, Wave3GPrivateTenBoxes.cutoffs,
    eventually_gt_atTop (0 : ℕ)] with N represented ⟨_, bins, _⟩ pos
  intro mask z found
  obtain ⟨quotaForms, covered⟩ := represented mask z found
  refine ⟨?_, ?_, ?_⟩
  · intro j
    let witness := Wave3GPrivateTenCenteredPrefix.window N z.a j
    have plenty := (Finset.mem_filter.mp (quotaForms Finset.univ)).2 j (mem_univ j)
    refine ⟨witness, (quota_agree pos j).le.trans plenty, ?_⟩
    intro p hp
    obtain ⟨band, divides⟩ := mem_filter.mp hp
    obtain ⟨e, he, inOctave⟩ := mem_biUnion.mp band
    have inOctave' : p ∈ (Ioc (2 ^ (e - 1)) (2 ^ e)).filter Nat.Prime := inOctave
    obtain ⟨bounds, prime⟩ := mem_filter.mp inOctave'
    have upper := (mem_Ioc.mp bounds).2
    have bits := (bins ⟨j, e, he⟩).2
    have within : p ≤ (window N j).target := by
      rw [target_agree pos j]
      exact upper.trans (Nat.pow_le_pow_right (by decide) bits)
    exact ⟨prime, divides, within, (window_agree pos prime j).mpr band⟩
  · intro p prime divides
    obtain ⟨j, _, cap⟩ := covered p prime divides
    change p ≤ Wave3GPrivateTenCutoffs.target N j at cap
    rw [← target_agree pos j] at cap
    exact cap.trans (last_largest N j)
  · intro p prime divides
    obtain ⟨j, h, _⟩ := covered p prime divides
    exact ⟨j, (window_agree pos prime j).mpr h⟩

/-- A reached represented norm passes the actual scanner on its reached
fair suffix whenever the ten observed composite reports are safe. -/
theorem supplied_exec {N a : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : MainPrivateScreenReports.State a) (fit : a ≤ N) (supply : NormSupply N a)
    {coins tail : List Bool} {out : MainPrivateScreenReports.State a}
    (safeReports : SafeTrace rh grh N (List.ofFn (window N)) s coins out tail) :
    ∃ used work, coins = used ++ tail ∧
      ConfigurablePrivateScreensCm.block.Exec
        (TreeIO.state (ConfigurablePrivateScreensCm.packet N s (List.ofFn (window N))) true)
        (TreeIO.state (ConfigurablePrivateScreensCm.answer (some out)) false) used (work + 1) ∧
      SmallPart.value out.factors = a ∧
      ∀ factor ∈ out.factors, ∃ j : Fin 10,
        member (window N j).lower (window N j).upper factor.1 = true := by
  have ready : (List.ofFn (window N)).getLast? = some (window N (9 : Fin 10)) := by
    simp [List.getLast?_eq_getElem?]
  have filled : ∀ j ∈ List.ofFn (window N), Filled a j := by
    intro j mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact supply.filled i
  have cover : ∀ p : ℕ, p.Prime → p ∣ a →
      ∃ j ∈ List.ofFn (window N), member j.lower j.upper p = true := by
    intro p prime divides
    obtain ⟨i, passes⟩ := supply.covered p prime divides
    exact ⟨window N i, List.mem_ofFn.mpr ⟨i, rfl⟩, passes⟩
  obtain ⟨used, work, split, ran, full, routed⟩ := ConfigurablePrivateSupplyCm.ten_supplied_exec
    (window N) s fit safeReports filled (window N (9 : Fin 10)) ready supply.bounded cover
  refine ⟨used, work, split, ran, full, ?_⟩
  intro factor h
  obtain ⟨w, hw, checked⟩ := routed factor h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact ⟨i, checked⟩

end TenScreenNumericSupplyCm

#print axioms TenScreenNumericSupplyCm.window_agree
#print axioms TenScreenNumericSupplyCm.represented_supply
#print axioms TenScreenNumericSupplyCm.supplied_exec
