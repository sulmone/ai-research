/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScheduledRetimedMainCofinalResumeCm
public import WideCanonicalSetupFromGeometryCm
public import WideActualFreshSetupGeometryCm
public import BitTapePairCost
public import BitYBasePrice
public import BitYFixedPacket
public import BitYSetupPacket
public import CofinalMainResidentFeedCm
public import CofinalPaidMainSchedulerCm
public import Batteries.Tactic.OpenPrivate
import all BitTapePairCost
import all BitYBasePrice
import all BitYFixedPacket
import all BitYSetupPacket
import all CofinalMainResidentFeedCm
public import BitSeedSelection
import all BitSeedSelection
public import FreshSetupBootCm
import all FreshSetupBootCm
public import EnumeratedFreshNumericCm
import all EnumeratedFreshNumericCm
public import ProbePlanNumbersCm
public import ProbePreparationPortsCm
import all ProbePreparationPortsCm
public import ProbeSourceMountCm
import all ProbeSourceMountCm
public import MainCofinalNoiseMountCm
import all MainCofinalNoiseMountCm
public import MainCofinalTailNoiseMountCm
public import FreshSetupPhaseCm
import all FreshSetupPhaseCm
public import ProbeBookEntryCm
import all ProbeBookEntryCm
public import AcceptedFieldArchiveCm
import all AcceptedFieldArchiveCm
public import CompactProbeArchiveCm
import all CompactProbeArchiveCm
public import AddressPoolCm
import all AddressPoolCm
public import PlannedCompactSetupCm
import all PlannedCompactSetupCm
import all FreshAddressTapeCm
import all ExactAuxJobCodecCm
import all RuntimeBandJobFramesCm
import all ExactAuxJobListCm
import all MainMarkedRootTagSelectorCm
import all MainMarkedLevelTapeCm
import all MainActualFloorPacketCm
public import FreshSetupEntryCm
import all FreshSetupEntryCm
public import CofinalMainSignedContextCm
import all MainCofinalTailNoiseMountCm
import all WideActualFreshSetupGeometryCm
import all EnumeratedScheduleCm
import all SetupPacketSplitCm
import all RetimedMainSigmaFrameCm
import all RetimedMainSigmaNumbersCm
import all SharedSlotTapeCm
import all RetimedMainNoiseInstallCm
import all RetimedMainPlannedSetupCm
import all CofinalMainSignedContextCm
import all CofinalMainSignedMountCm
import all CofinalMainSignedSchedulerCm
import all LiveSharedPoolCm
import all CofinalMainCorrectedKeyCm
import all CompactSourceTemplateCm
import all FreshSetupPacketCm
import all ProbeArchiveRunCm
import all Stage3NumericMountCm

public section

/-! Explicit work-bounded `.Exec` and `BitYBackend.Rate` theorems for:
1. The retimed Main planned setup (`RetimedMainPlannedSetupCm.block` on
   `ScheduledCompactSetupCm.begin q padding`), achieving `Rate (15 / 8)` while
   preserving all postconditions of `ScheduledRetimedMainCofinalResumeCm.exec`.
2. The cofinal Main resident feed (`CofinalMainResidentFeedCm.block`),
   achieving `Rate 0` while delivering `MainActualResidentDispatchCm.Bound`
   ready for `CofinalPaidMainSchedulerCm.reached` and `CofinalPaidMainSchedulerCm.rate`. -/
noncomputable section
namespace Wave3GConcreteMainSetupBoundsCm

open Filter BitTape BitXCode BitYCost BitYBackend
open BitTape.Compact (bin)
open BitTape.TreeIO (tape state width)
open BitTape.Private.Entry (Setting)
open BitYFeasible (Small)
open BitYBaseCalls (Coefficients initBody initCost fee)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR baseForm)
open BitYFamily (Resident)
open BitYProbeCount (Correct)
open MainInternalChildLoop (Outcome)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughInitializedSetupPacket (Accepted)
open RoughReachedSetupData (ProbeNumbers numbers)
open ProbePlanNumbersCm (Query)
open RetimedMainCofinalResumeCm (degree height fields probes fuel reached)
open private mainTime_eq from BitSeedSelection

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 160000

/-! ### Shared `Rate 0` and tree-width utilities -/

section Helpers

variable {X : ℕ → Type}

private theorem width_pos (t : T) : 1 ≤ width t := by
  cases t with
  | nil => decide
  | pair a b =>
    rw [TreeIO.pair_width]
    omega

private theorem width_left_le (t : T) : width t.left ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b =>
    rw [T.left, TreeIO.pair_width]
    omega

private theorem width_right_le (t : T) : width t.right ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b =>
    rw [T.right, TreeIO.pair_width]
    omega

private theorem width_pair_left (a b : T) : width a ≤ width (.pair a b) := by
  rw [TreeIO.pair_width]; omega

private theorem width_pair_right (a b : T) : width b ≤ width (.pair a b) := by
  rw [TreeIO.pair_width]; omega

private theorem width_bits_ge (bs : List Bool) : bs.length ≤ width (T.bits bs) := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    change bs.length + 1 ≤ width (.pair (.bit b) (T.bits bs))
    rw [TreeIO.pair_width]
    have hb := width_pos (.bit b)
    omega

private theorem size_le_width_num (n : ℕ) : n.size ≤ width (num n) := by
  have h := width_bits_ge (BitXHeap.encode n.size n)
  rwa [BitXHeap.encode_length] at h

private theorem value_lt_pow (bs : List Bool) : BitXHeap.value bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [BitXHeap.value, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem bill_rate (p : T) (a b : ∀ N, X N → T) (flag : ∀ N, X N → Bool) (n : Cost X)
    (ar : Rate 0 (fun N x => width (a N x)))
    (br : Rate 0 (fun N x => width (b N x)))
    (nr : Rate 0 n) :
    Rate 0 (fun N x => TreeIO.bill p (a N x) (b N x) (flag N x) (n N x)) := by
  apply ((((ar.add br).add nr).add (Rate.c 2)).pow (TreeIO.each p).choose).mono
  exact Eventually.of_forall fun N x =>
    (Nat.le_add_right _ 2).trans ((TreeIO.each p).choose_spec (a N x) (b N x) (flag N x) (n N x))

private theorem pair_cost_rate (code : T) (Nfun kfun visits afun bfun : Cost X)
    (nBits : Rate 0 (fun N x => (Nfun N x).size))
    (kBits : Rate 0 (fun N x => (kfun N x).size))
    (visitRate : Rate 0 visits)
    (aBits : Rate 0 (fun N x => (afun N x).size))
    (bBits : Rate 0 (fun N x => (bfun N x).size)) :
    Rate 0 (fun N x =>
      Pair.cost (Nfun N x) (kfun N x)
        (BitZGate.fuel code (Nfun N x) (kfun N x) (visits N x))
        (afun N x) (bfun N x)) := by
  let S := Σ N, X N
  let w : S → ℕ := fun s =>
    (Nfun s.1 s.2).size + (kfun s.1 s.2).size + visits s.1 s.2 +
      (afun s.1 s.2).size + (bfun s.1 s.2).size
  have sN : Small w (fun s => (Nfun s.1 s.2).size) :=
    Small.scale.mono fun s => by dsimp [w]; omega
  have sK : Small w (fun s => (kfun s.1 s.2).size) :=
    Small.scale.mono fun s => by dsimp [w]; omega
  have sV : Small w (fun s => visits s.1 s.2) :=
    Small.scale.mono fun s => by dsimp [w]; omega
  have sA : Small w (fun s => (afun s.1 s.2).size) :=
    Small.scale.mono fun s => by dsimp [w]; omega
  have sB : Small w (fun s => (bfun s.1 s.2).size) :=
    Small.scale.mono fun s => by dsimp [w]; omega
  have sPacked : Small w (fun s => (BitYBatch.pack (kfun s.1 s.2) 0).size) := by
    simp only [BitYBatch.size_pack, Nat.size_zero, Nat.add_zero]
    exact ((Small.const 2).mul sK).add (.const 2)
  have sSteps : Small w (fun s => BitZGate.fuel code (Nfun s.1 s.2) (kfun s.1 s.2) (visits s.1 s.2)) :=
    ((((((Small.const (BitXCursor.Heap.mountOps code).length).add
      ((Small.const 9).mul sN)).add ((Small.const 11).mul sK)).add (.const 15)).add (.const 12)).add
      (.const 8)).add (((Small.const 93).mul sV).add (.const 6))
  obtain ⟨d, hd⟩ := Pair.price_small sN sPacked sSteps sA sB
  have wRate : Rate 0 (fun N x => w ⟨N, x⟩) :=
    (((nBits.add kBits).add visitRate).add aBits).add bBits
  exact ((wRate.add (Rate.c 2)).pow d).mono (Eventually.of_forall fun N x => hd ⟨N, x⟩)

private theorem num_width_rate {n : Cost X} (hn : Rate 0 (fun N x => (n N x).size)) :
    Rate 0 (fun N x => width (num (n N x))) :=
  (((Rate.c 4).left hn).add (Rate.c 1)).mono (Eventually.of_forall fun _ _ => Genus.width_num _)

private theorem pair_width_rate {l r : ∀ N, X N → T}
    (hl : Rate 0 (fun N x => width (l N x)))
    (hr : Rate 0 (fun N x => width (r N x))) :
    Rate 0 (fun N x => width (.pair (l N x) (r N x))) := by
  simpa only [TreeIO.pair_width] using (hl.add hr).add (Rate.c 1)

private theorem token_size_rate {t : ∀ N, X N → T}
    (ht : Rate 0 (fun N x => width (t N x))) :
    Rate 0 (fun N x => (TreeIO.token (t N x)).size) := by
  simpa only [TreeIO.size] using ht

private theorem timeBits_rate : Rate (X := X) 0 (fun N _ => FifthWindowCase.timeBits N) := by
  apply (Rate.bits.pow 2).mono
  filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := 83 / 100) (by norm_num)] with N deg
  intro _
  unfold FifthWindowCase.timeBits FifthWindowCase.mainDegree
  rw [pow_two]
  have bits : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
  exact Nat.mul_le_mul (by omega) bits

private theorem packedIndex_size_rate (k : ℕ) :
    Rate (X := X) 0 (fun N _ => (ScheduledNativeClockCm.packedIndex k N).size) := by
  obtain ⟨d, hd⟩ := ScheduledNativeClockCm.generator.indexSmall
  rw [ScheduledNativeClockCm.generator_index] at hd
  apply (((Rate.bits.add (Rate.c k)).add (Rate.c 2)).pow d).mono
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N pos
  intro _
  exact hd ⟨N, k, pos⟩

private theorem floorBits_rate (a b : ℕ) (positive : 0 < b) (B : ℚ)
    (floor : B = ScheduledThresholdCm.coefficient a b) :
    Rate (X := X) 0 (fun N _ => RetimedMainNumeralsCm.floorBits N B) := by
  apply (((Rate.c (100 * a + 1)).left timeBits_rate).add (Rate.c 1)).mono
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N pos
  intro _
  unfold RetimedMainNumeralsCm.floorBits
  rw [mainTime_eq pos, floor, ← ScheduledThresholdCm.exponent_eq N a b positive]
  unfold ScheduledThresholdCm.exponent
  have hdiv : (100 * a * FifthWindowCase.timeBits N + 83 * b - 1) / (83 * b) ≤
      100 * a * FifthWindowCase.timeBits N + 1 := by
    apply Nat.div_le_of_le_mul
    have h1 : 100 * a * FifthWindowCase.timeBits N ≤
        83 * b * (100 * a * FifthWindowCase.timeBits N) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h2 : 100 * a * FifthWindowCase.timeBits N ≤ (100 * a + 1) * FifthWindowCase.timeBits N :=
    Nat.mul_le_mul_right (FifthWindowCase.timeBits N) (Nat.le_add_right _ _)
  omega

private theorem mainTop_rate :
    Rate (X := X) 0 (fun N _ => BitSeedSelection.IntegerSchedule.mainTop N) := by
  apply Rate.bits.mono
  exact Eventually.of_forall fun N _ => by
    unfold BitSeedSelection.IntegerSchedule.mainTop
    exact (Nat.sub_le _ 1).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ 5))

private theorem sigma_size_rate (a b : ℕ) (positive : 0 < b) (B : ℚ)
    (floor : B = ScheduledThresholdCm.coefficient a b) :
    Rate (X := X) 0 (fun N _ => (Wave3GPrivateTenMainInputs.sigma N B).size) := by
  have fRate := floorBits_rate (X := X) a b positive B floor
  have tRate := mainTop_rate (X := X)
  have boxRate : Rate (X := X) 0 (fun N _ =>
      FifthWindowCase.boxBits (BitSeedSelection.IntegerSchedule.mainTop N)
        (RetimedMainNumeralsCm.floorBits N B)) := by
    apply ((((Rate.c 5001).left tRate).add ((Rate.c 5099).left fRate)).add (Rate.c 9999)).mono
    exact Eventually.of_forall fun N _ => Nat.div_le_self _ _
  have powSize : Rate (X := X) 0 (fun N _ => (N.size ^ 10).size) := (Rate.bits.pow 10).size
  apply ((((Rate.c 2).left boxRate).add powSize).add (Rate.c 3)).mono
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N pos
  intro _
  rw [← RetimedMainSigmaNumbersCm.sigma_exact pos B]
  unfold RetimedMainSigmaNumbersCm.sigma RetimedMainSigmaNumbersCm.printed
  dsimp only
  rw [← pow_mul]
  have hmul := BitYArithmetic.size_mul (2 ^ (FifthWindowCase.boxBits
    (BitSeedSelection.IntegerSchedule.mainTop N) (RetimedMainNumeralsCm.floorBits N B) * 2))
    (N.size ^ 10)
  rw [Nat.size_pow] at hmul
  omega

private theorem query_knobs_sizes {q : Query} {literal : T}
    (fixed : PlannedCompactSetupCm.schedulePlan q = literal) :
    q.knobs.degreeNumerator.size ≤ width literal ∧
    q.knobs.degreeDenominator.size ≤ width literal ∧
    q.knobs.countNumerator.size ≤ width literal ∧
    q.knobs.countDenominator.size ≤ width literal ∧
    q.a.size ≤ width literal ∧
    q.b.size ≤ width literal := by
  have htail : width q.knobs.tail ≤ width literal := by
    rw [← fixed]
    unfold PlannedCompactSetupCm.schedulePlan EnumeratedFreshNumericCm.plan
    exact width_pair_left _ _
  unfold FreshSetupBootCm.Knobs.tail at htail
  simp only [TreeIO.pair_width] at htail
  have hrest : width (ProbePlanNumbersCm.rest q) ≤ width literal := by
    rw [← fixed]
    unfold PlannedCompactSetupCm.schedulePlan EnumeratedFreshNumericCm.plan
    exact width_pair_right _ _
  unfold ProbePlanNumbersCm.rest at hrest
  simp only [TreeIO.pair_width] at hrest
  have h1 := size_le_width_num q.knobs.degreeNumerator
  have h2 := size_le_width_num q.knobs.degreeDenominator
  have h3 := size_le_width_num q.knobs.countNumerator
  have h4 := size_le_width_num q.knobs.countDenominator
  have h5 := size_le_width_num q.a
  have h6 := size_le_width_num q.b
  omega

private theorem height_le_N (q : Stage3NumericMountCm.Query) :
    Stage3NumericMountCm.height q ≤ q.N := by
  have hpos : 0 < Stage3NumericMountCm.degree q := by
    unfold Stage3NumericMountCm.degree ScheduledThresholdCm.degree BitSeedSelection.IntegerSchedule.degree
    omega
  have hle : (Stage3NumericMountCm.height q) ^ Stage3NumericMountCm.degree q ≤ q.N := by
    have exact := Stage3NumericMountCm.exact_geometry q
    rw [exact.2]
    unfold AuxiliaryPrintedScales.height
    rw [← exact.1]
    have h0 : 0 ≤ (q.N : ℝ) := Nat.cast_nonneg _
    have hfloor : (⌊(q.N : ℝ) ^ (1 / (Stage3NumericMountCm.degree q : ℝ))⌋₊ : ℝ) ≤
        (q.N : ℝ) ^ (1 / (Stage3NumericMountCm.degree q : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg h0 _)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor (Stage3NumericMountCm.degree q)
    have hrhs : ((q.N : ℝ) ^ (1 / (Stage3NumericMountCm.degree q : ℝ))) ^ (Stage3NumericMountCm.degree q) = (q.N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne'), Real.rpow_one]
    rw [hrhs] at hpow
    exact_mod_cast hpow
  by_cases hz : Stage3NumericMountCm.height q = 0
  · rw [hz]; exact Nat.zero_le _
  · exact (Nat.le_self_pow hpos.ne' _).trans hle

private theorem degree_le_two (q : Stage3NumericMountCm.Query) :
    Stage3NumericMountCm.degree q ≤ ActualFieldDegree.degree 2 q.N := by
  have exact := (Stage3NumericMountCm.exact_geometry q).1
  rw [exact]
  have hratio : (q.degreeNumerator : ℝ) / q.degreeDenominator ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr q.degreeDenominatorPos)]
    exact_mod_cast q.degreeBound
  have htarget : ActualFieldDegree.target ((q.degreeNumerator : ℝ) / q.degreeDenominator) q.N ≤
      ActualFieldDegree.target 2 q.N := by
    unfold ActualFieldDegree.target
    exact mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg (by unfold InputDegreeScale.bitQuot; positivity) _)
  have hr2 := ActualFieldDegree.rounding (ActualFieldDegree.target 2 q.N)
  exact ActualFieldDegree.least hr2.1 hr2.2.1 (htarget.trans hr2.2.2.1)

private theorem degree_ge_three (q : Stage3NumericMountCm.Query) :
    3 ≤ Stage3NumericMountCm.degree q := by
  unfold Stage3NumericMountCm.degree ScheduledThresholdCm.degree BitSeedSelection.IntegerSchedule.degree
  omega

private theorem degree_rate (q : ∀ N, X N → Query) (sameN : ∀ N x, (q N x).N = N) :
    Rate 0 (fun N x => degree (q N x)) := by
  apply Rate.bits.mono
  filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := 2) (by norm_num)] with N h2
  intro x
  have hd := degree_le_two (ProbePlanNumbersCm.geometry (q N x))
  have hN : (ProbePlanNumbersCm.geometry (q N x)).N = N := sameN N x
  rw [hN] at hd
  unfold degree ProbePlanNumbersCm.degree
  omega

private theorem binary_fee_mono {a b : ℕ} (h : a ≤ b) :
    BitYBinary.fee a ≤ BitYBinary.fee b := by
  unfold BitYBinary.fee BitYBinary.scale
  have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right hpow 2) _) 2

private theorem seed_visits_rate (q : ∀ N, X N → Query) (sameN : ∀ N x, (q N x).N = N) :
    Rate 0 (fun N x => FreshSeedMountCm.visits (degree (q N x))) := by
  have dRate : Rate 0 (fun N x => degree (q N x) + 2) := (degree_rate q sameN).add (Rate.c 2)
  have feeRate : Rate 0 (fun N x => BitYBinary.fee (degree (q N x) + 2)) := by
    apply (BitYBinary.fee_rate (X := X) (δ := 2) (by norm_num)).mono
    exact Eventually.of_forall fun N x => by
      have hd := degree_le_two (ProbePlanNumbersCm.geometry (q N x))
      have hN : (ProbePlanNumbersCm.geometry (q N x)).N = N := sameN N x
      rw [hN] at hd
      have hge := degree_ge_three (ProbePlanNumbersCm.geometry (q N x))
      have heq : degree (q N x) + 2 = Stage3NumericMountCm.degree (ProbePlanNumbersCm.geometry (q N x)) := by
        unfold degree ProbePlanNumbersCm.degree
        omega
      rw [heq]
      exact binary_fee_mono hd
  exact (BitYSeedBuild.price_rate dRate feeRate).add (Rate.c 100)

private theorem powCost_const_rate (e : ℕ) :
    Rate (X := X) 0 (fun N _ => BitYArithmetic.powCost N.size e) := by
  have sPow : Rate (X := X) 0 (fun N _ => max 1 (N.size ^ e).size) := by
    apply (((Rate.c e).left Rate.bits.size).add (Rate.c 2)).mono
    exact Eventually.of_forall fun N _ => by
      have h := BitYArithmetic.size_pow N.size e
      omega
  have stepRate : Rate (X := X) 0 (fun N _ => BitYArithmetic.powStepCost (max 1 (N.size ^ e).size)) :=
    ((Rate.c 2).left (sPow.left (((Rate.c 64).left sPow).add (Rate.c 60)))).add (Rate.c 77)
  exact ((Rate.c e.size).left stepRate).add (Rate.c 18)

private theorem cutoff_size_rate {a b : Cost X}
    (posB : ∀ N x, 0 < b N x) (bnd : ∀ N x, a N x ≤ 3 * b N x) :
    Rate 0 (fun N x => (ScheduledThresholdCm.cutoff N (a N x) (b N x)).size) := by
  apply (((Rate.c 4).left timeBits_rate).add (Rate.c 1)).mono
  exact Eventually.of_forall fun N x => by
    unfold ScheduledThresholdCm.cutoff
    rw [Nat.size_pow]
    have h := ScheduledThresholdCm.exponent_le N (a N x) (b N x) (posB N x) (bnd N x)
    omega

end Helpers

/-! ### Part 1, Stage 1: `EnumeratedFreshNumericCm.block` (`Rate 0`) -/

section Stage1Numeric

open private numericLink from FreshSetupBootCm
open private compact projectCode project numeric copied project_exec from EnumeratedFreshNumericCm

/-- Explicit work of `EnumeratedScheduleCm.block`. -/
@[expose] def enumeratedSchedulePrice (N : ℕ) (plan : T) (padding j : ℕ) : ℕ :=
  3 * (bin j).length + 4 + 1 +
    Pair.cost N j (BitZGate.fuel EnumeratedScheduleCm.code N j (EnumeratedScheduleCm.visits N plan padding))
      (TreeIO.token (EnumeratedScheduleCm.packet N plan)) 1

private theorem enumerated_schedule_mounted (N j cutoff work : ℕ) (data : T)
    (certificate : Within EnumeratedScheduleCm.code (BitXCursor.Heap.inputCode N j [])
      (.pair (num (TreeIO.token data)) (num 1)) work) :
    EnumeratedScheduleCm.block.Exec (Compact.source N j cutoff)
      (FreshSetupBootCm.configured N j cutoff data)
      (3 * (bin j).length + 4 + 1 +
        Pair.cost N j (BitZGate.fuel EnumeratedScheduleCm.code N j work) (TreeIO.token data) 1) := by
  let m := Block.fill Unit (Compact.source N j cutoff)
  let s : Store OpenBoot.Wide Cell := Sum.elim (Compact.source N j cutoff) (fun _ => bin j)
  let z := Block.fill Unit (FreshSetupBootCm.configured N j cutoff data)
  have copied' : OpenBoot.copy.Exec m s (3 * (bin j).length + 4) :=
    Block.copy_exec _ _ Sum.inl_ne_inr rfl rfl rfl (by
      rintro (_ | right) h
      · rfl
      · cases right; exact (h rfl).elim)
  have decoded := OpenBoot.wire.subrun (Pair.exec certificate)
    (m := s) (s := z)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> first | rfl | exact TreeIO.bin_token _)
    (by
      rintro (i | right) h
      · cases i <;> first | rfl | cases h
      · cases right; cases h)
  exact Mod.Mount.hide_exec (P := EnumeratedScheduleCm.inner) (copied'.seq decoded)

private theorem enumerated_schedule_exec (N : ℕ) (plan : T) (padding limit cutoff : ℕ) :
    let j := BitYBatch.pack (EnumeratedScheduleCm.index plan padding) limit
    EnumeratedScheduleCm.block.Exec (Compact.source N j cutoff)
      (FreshSetupBootCm.configured N j cutoff (EnumeratedScheduleCm.packet N plan))
      (enumeratedSchedulePrice N plan padding j) :=
  enumerated_schedule_mounted N _ cutoff _ _ (EnumeratedScheduleCm.counted N plan padding limit)

/-- Explicit work of `EnumeratedFreshNumericCm.block`. -/
def enumeratedFreshNumericPrice (N : ℕ) (pos : 0 < N) (K : FreshSetupBootCm.Knobs)
    (rest : T) (padding j : ℕ) : ℕ :=
  let p := EnumeratedFreshNumericCm.plan K rest
  let pkt := EnumeratedScheduleCm.packet N p
  let q := K.query N pos
  enumeratedSchedulePrice N p padding j + 1 +
    (3 * (tape pkt).length + 4) + 1 +
    TreeIO.bill projectCode pkt (K.input N) true 15 + 1 +
    TreeIO.bill Stage3NumericMountCm.code (Stage3NumericMountCm.input q)
      (Stage3NumericMountCm.plan q) true
      ((Stage3NumericMountCm.width q + 2) ^ Stage3NumericMountCm.power)

set_option maxHeartbeats 2000000 in
private theorem enumerated_fresh_numeric_mounted (N : ℕ) (pos : 0 < N) (K : FreshSetupBootCm.Knobs)
    (rest : T) (j cutoff started : ℕ)
    (decoded : EnumeratedScheduleCm.block.Exec (Compact.source N j cutoff)
      (FreshSetupBootCm.configured N j cutoff
        (EnumeratedScheduleCm.packet N (EnumeratedFreshNumericCm.plan K rest))) started) :
    let p := EnumeratedFreshNumericCm.plan K rest
    let pkt := EnumeratedScheduleCm.packet N p
    let q := K.query N pos
    let saved := tape pkt
    EnumeratedFreshNumericCm.block.Exec (EnumeratedFreshNumericCm.bank (Compact.source N j cutoff) [])
      (EnumeratedFreshNumericCm.bank
        (FreshSetupBootCm.configured N j cutoff (Stage3NumericMountCm.plan q)) saved)
      (started + 1 + (3 * saved.length + 4) + 1 +
        TreeIO.bill projectCode pkt (K.input N) true 15 + 1 +
        TreeIO.bill Stage3NumericMountCm.code (Stage3NumericMountCm.input q)
          (Stage3NumericMountCm.plan q) true
          ((Stage3NumericMountCm.width q + 2) ^ Stage3NumericMountCm.power)) := by
  intro p pkt q saved
  let reported := FreshSetupBootCm.configured N j cutoff pkt
  let selected := FreshSetupBootCm.configured N j cutoff (K.input N)
  let made := FreshSetupBootCm.configured N j cutoff (Stage3NumericMountCm.plan q)
  have start := compact.subrun decoded (m := EnumeratedFreshNumericCm.bank (Compact.source N j cutoff) [])
    (s := EnumeratedFreshNumericCm.bank reported [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have keep : copied.Exec (EnumeratedFreshNumericCm.bank reported [])
      (EnumeratedFreshNumericCm.bank reported saved) (3 * saved.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by rintro (_ | u) h; rfl; cases u; exact (h rfl).elim)
  have dispatch := compact.subrun (project_exec N j cutoff K rest)
    (m := EnumeratedFreshNumericCm.bank reported saved)
    (s := EnumeratedFreshNumericCm.bank selected saved)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have calibrated := numericLink.subrun (Stage3NumericMountCm.exec q)
    (m := selected) (s := made)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have installed := compact.subrun calibrated (m := EnumeratedFreshNumericCm.bank selected saved)
    (s := EnumeratedFreshNumericCm.bank made saved)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ((start.seq keep).seq dispatch).seq installed

theorem enumerated_fresh_numeric_exec (N : ℕ) (pos : 0 < N) (K : FreshSetupBootCm.Knobs)
    (rest : T) (padding limit cutoff : ℕ) :
    let p := EnumeratedFreshNumericCm.plan K rest
    let j := BitYBatch.pack (EnumeratedScheduleCm.index p padding) limit
    let saved := tape (EnumeratedScheduleCm.packet N p)
    EnumeratedFreshNumericCm.block.Exec (EnumeratedFreshNumericCm.bank (Compact.source N j cutoff) [])
      (EnumeratedFreshNumericCm.bank
        (FreshSetupBootCm.configured N j cutoff (Stage3NumericMountCm.plan (K.query N pos))) saved)
      (enumeratedFreshNumericPrice N pos K rest padding j) :=
  enumerated_fresh_numeric_mounted N pos K rest _ cutoff _
    (enumerated_schedule_exec N (EnumeratedFreshNumericCm.plan K rest) padding limit cutoff)

theorem enumerated_fresh_numeric_rate {X : ℕ → Type} (q : ∀ N, X N → Query)
    (padding : ℕ) (literal : T)
    (sameN : ∀ N x, (q N x).N = N)
    (fixedPlan : ∀ N x, PlannedCompactSetupCm.schedulePlan (q N x) = literal)
    (oneField : ∀ N x, fields (q N x) = 1) :
    Rate 0 (fun N x =>
      enumeratedFreshNumericPrice (q N x).N (q N x).positive (q N x).knobs
        (ProbePlanNumbersCm.rest (q N x)) padding
        (ScheduledNativeClockCm.packedIndex (PlannedCompactSetupCm.index (q N x) padding) (q N x).N)) := by
  let k := EnumeratedScheduleCm.index literal padding
  have kEq : ∀ N x, PlannedCompactSetupCm.index (q N x) padding = k := fun N x => by
    unfold PlannedCompactSetupCm.index; rw [fixedPlan N x]
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [sameN] using (Rate.bits (X := X))
  have jBits : Rate 0 (fun N (x : X N) =>
      (ScheduledNativeClockCm.packedIndex (PlannedCompactSetupCm.index (q N x) padding) (q N x).N).size) := by
    simpa only [kEq, sameN] using (packedIndex_size_rate (X := X) k)
  have pktWidth : Rate 0 (fun N (x : X N) =>
      width (EnumeratedScheduleCm.packet (q N x).N (PlannedCompactSetupCm.schedulePlan (q N x)))) := by
    apply pair_width_rate (num_width_rate nBits)
    exact (Rate.c (width literal)).mono (Eventually.of_forall fun N x => by rw [fixedPlan N x])
  have visitsRate : Rate 0 (fun N (x : X N) =>
      EnumeratedScheduleCm.visits (q N x).N (PlannedCompactSetupCm.schedulePlan (q N x)) padding) := by
    unfold EnumeratedScheduleCm.visits
    have idxSize : Rate 0 (fun N (x : X N) =>
        (EnumeratedScheduleCm.index (PlannedCompactSetupCm.schedulePlan (q N x)) padding).size) :=
      (Rate.c k.size).mono (Eventually.of_forall fun N x => by rw [fixedPlan N x])
    have planW : Rate 0 (fun N (x : X N) => width (PlannedCompactSetupCm.schedulePlan (q N x))) :=
      (Rate.c (width literal)).mono (Eventually.of_forall fun N x => by rw [fixedPlan N x])
    exact (((((Rate.c 16).left (idxSize.add (Rate.c 1))).add
      ((Rate.c 16).left (planW.add (Rate.c 1)))).add
      ((Rate.c 40).left planW)).add
      ((Rate.c 40).left pktWidth)).add (Rate.c 90)
  have schedRate : Rate 0 (fun N (x : X N) =>
      enumeratedSchedulePrice (q N x).N (PlannedCompactSetupCm.schedulePlan (q N x)) padding
        (ScheduledNativeClockCm.packedIndex (PlannedCompactSetupCm.index (q N x) padding) (q N x).N)) := by
    unfold enumeratedSchedulePrice
    have binLen : Rate 0 (fun N (x : X N) =>
        (bin (ScheduledNativeClockCm.packedIndex (PlannedCompactSetupCm.index (q N x) padding) (q N x).N)).length) := by
      simpa only [Compact.bin_len] using jBits
    have callRate := pair_cost_rate EnumeratedScheduleCm.code
      (fun N x => (q N x).N)
      (fun N x => ScheduledNativeClockCm.packedIndex (PlannedCompactSetupCm.index (q N x) padding) (q N x).N)
      (fun N x => EnumeratedScheduleCm.visits (q N x).N (PlannedCompactSetupCm.schedulePlan (q N x)) padding)
      (fun N x => TreeIO.token (EnumeratedScheduleCm.packet (q N x).N (PlannedCompactSetupCm.schedulePlan (q N x))))
      (fun _ _ => 1)
      nBits jBits visitsRate (token_size_rate pktWidth) (Rate.c (1 : ℕ).size)
    exact ((((Rate.c 3).left binLen).add (Rate.c 4)).add (Rate.c 1)).add callRate
  have copyRate : Rate 0 (fun N (x : X N) =>
      3 * (tape (EnumeratedScheduleCm.packet (q N x).N (PlannedCompactSetupCm.schedulePlan (q N x)))).length + 4) := by
    simpa only [TreeIO.tape_len] using ((Rate.c 3).left pktWidth).add (Rate.c 4)
  have kInputW : Rate 0 (fun N (x : X N) => width ((q N x).knobs.input (q N x).N)) := by
    apply pair_width_rate (num_width_rate nBits)
    exact (Rate.c (width literal)).mono (Eventually.of_forall fun N x => by
      have h := fixedPlan N x
      unfold PlannedCompactSetupCm.schedulePlan EnumeratedFreshNumericCm.plan at h
      rw [← h]; exact width_pair_left _ _)
  have projRate := bill_rate projectCode
    (fun N x => EnumeratedScheduleCm.packet (q N x).N (PlannedCompactSetupCm.schedulePlan (q N x)))
    (fun N x => (q N x).knobs.input (q N x).N) (fun _ _ => true) (fun _ _ => 15)
    pktWidth kInputW (Rate.c 15)
  have s3Width : Rate 0 (fun N (x : X N) => Stage3NumericMountCm.width (ProbePlanNumbersCm.geometry (q N x))) := by
    apply (nBits.add (Rate.c (4 * width literal))).mono
    exact Eventually.of_forall fun N x => by
      obtain ⟨h1, h2, h3, h4, _, _⟩ := query_knobs_sizes (fixedPlan N x)
      unfold Stage3NumericMountCm.width ProbePlanNumbersCm.geometry FreshSetupBootCm.Knobs.query
      dsimp only
      omega
  have s3InW : Rate 0 (fun N (x : X N) => width (Stage3NumericMountCm.input (ProbePlanNumbersCm.geometry (q N x)))) := by
    apply (((Rate.c 4).left s3Width).add (Rate.c 10)).mono
    exact Eventually.of_forall fun N x => by
      have hN := Genus.width_num (ProbePlanNumbersCm.geometry (q N x)).N
      have h1 := Genus.width_num (ProbePlanNumbersCm.geometry (q N x)).degreeNumerator
      have h2 := Genus.width_num (ProbePlanNumbersCm.geometry (q N x)).degreeDenominator
      have h3 := Genus.width_num (ProbePlanNumbersCm.geometry (q N x)).countNumerator
      have h4 := Genus.width_num (ProbePlanNumbersCm.geometry (q N x)).countDenominator
      simp only [Stage3NumericMountCm.input, Stage3NumericMountCm.width, TreeIO.pair_width]
      omega
  have s3PlanW : Rate 0 (fun N (x : X N) => width (Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry (q N x)))) := by
    have degBits : Rate 0 (fun N (x : X N) => (degree (q N x)).size) := (degree_rate q sameN).size
    have hBits : Rate 0 (fun N (x : X N) => (height (q N x)).size) :=
      nBits.mono (Eventually.of_forall fun N x => Nat.size_le_size (height_le_N (ProbePlanNumbersCm.geometry (q N x))))
    have fBits : Rate 0 (fun N (x : X N) => (fields (q N x)).size) :=
      (Rate.c (1 : ℕ).size).mono (Eventually.of_forall fun N x => by rw [oneField N x])
    exact pair_width_rate (num_width_rate nBits)
      (pair_width_rate (num_width_rate degBits)
        (pair_width_rate (num_width_rate hBits) (num_width_rate fBits)))
  have s3Bill := bill_rate Stage3NumericMountCm.code
    (fun N x => Stage3NumericMountCm.input (ProbePlanNumbersCm.geometry (q N x)))
    (fun N x => Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry (q N x)))
    (fun _ _ => true)
    (fun N x => (Stage3NumericMountCm.width (ProbePlanNumbersCm.geometry (q N x)) + 2) ^ Stage3NumericMountCm.power)
    s3InW s3PlanW ((s3Width.add (Rate.c 2)).pow Stage3NumericMountCm.power)
  exact ((((((schedRate.add (Rate.c 1)).add copyRate).add (Rate.c 1)).add projRate).add (Rate.c 1)).add s3Bill)

end Stage1Numeric

/-! ### Part 1, Stage 2: `ProbeSourceMountCm.block` (`Rate (5 / 8)`) -/

section Stage2Probes

open ProbePlanNumbersCm (fast)
open private converter expand from ProbePreparationPortsCm
open private cat numeric ports frame copyGeo copyPlan bundle from ProbeSourceMountCm

/-- Explicit work of `ProbePreparationPortsCm.block`. -/
@[expose] def probePreparationPrice (N n A fuel : ℕ) : ℕ :=
  let tok := TreeIO.token (ProbePreparationPortsCm.packet N n A fuel)
  Pair.cost tok 0
    (BitZGate.fuel ProbePreparationPortsCm.code tok 0 (ProbePreparationPortsCm.room N n A fuel))
    (BitXHeap.value (ProbePreparationPortsCm.prefixWord N n A)) fuel + 1 +
    Expand.price fuel.size fuel

private theorem probe_preparation_exec (N n A fuel : ℕ) :
    let x := tape (ProbePreparationPortsCm.packet N n A fuel)
    ProbePreparationPortsCm.block.Exec (ProbePreparationPortsCm.bank (Pair.setup x [] [] []) [])
      (ProbePreparationPortsCm.bank
        (Pair.setup x [] (ProbeBookEntryCm.inputPrefix N n A) (bin fuel)) (Arena.tally fuel))
      (probePreparationPrice N n A fuel) := by
  intro x
  let mid := Pair.setup x [] (ProbeBookEntryCm.inputPrefix N n A) (bin fuel)
  have converted := Pair.exec (ProbePreparationPortsCm.counted N n A fuel)
  rw [Pair.input, Pair.output, TreeIO.bin_token, ProbePreparationPortsCm.prefix_bin] at converted
  have made := converter.subrun converted
    (m := ProbePreparationPortsCm.bank (Pair.setup x [] [] []) [])
    (s := ProbePreparationPortsCm.bank mid [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have armed := expand.subrun (Expand.exec (Nat.lt_size_self fuel))
    (m := ProbePreparationPortsCm.bank mid [])
    (s := ProbePreparationPortsCm.bank mid (Arena.tally fuel))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | u) h; rfl; cases u; cases h)
  exact made.seq armed

/-- Explicit work of `ProbeSourceMountCm.block`. -/
def probeSourceMountPrice (q : Query) : ℕ :=
  let x := ProbeSourceMountCm.geo q
  let y := ProbeSourceMountCm.saved q
  ((((3 * x.length + 4) + 1 + (3 * y.length + 4)) + 1 + (2 * x.length + 2)) + 1 + 1) + 1 +
    TreeIO.bill ProbePlanNumbersCm.code (ProbePlanNumbersCm.input q) (ProbePlanNumbersCm.output q) true
      ((ProbePlanNumbersCm.room q + 2) ^ BitYSeed.exp fast + 2) + 1 + 3 + 1 +
    probePreparationPrice q.N (degree q) (probes q) (fuel q)

theorem probe_source_mount_exec (q : Query) :
    ProbeSourceMountCm.block.Exec (ProbeSourceMountCm.start q) (ProbeSourceMountCm.finish q)
      (probeSourceMountPrice q) := by
  let x := ProbeSourceMountCm.geo q
  let y := ProbeSourceMountCm.saved q
  let a := ProbeSourceMountCm.bank x y [] [] [] [] [] []
  let b := ProbeSourceMountCm.bank x y x [] [] [] [] []
  let c := ProbeSourceMountCm.bank x y x y [] [] [] []
  let d := ProbeSourceMountCm.bank x y [] (x ++ y) [] [] [] []
  let view := ProbeSourceMountCm.bank x y [] (tape (ProbePlanNumbersCm.input q)) [.bit true] [] [] []
  let converted := ProbeSourceMountCm.bank x y [] (tape (ProbePlanNumbersCm.output q)) [.bit true] [] [] []
  let data := ProbeSourceMountCm.bank x y [] (tape (ProbePlanNumbersCm.output q)) [] [] [] []
  have left : copyGeo.Exec a b (3 * x.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by intro i z; cases i <;> first | rfl | exact (z rfl).elim)
  have right : copyPlan.Exec b c (3 * y.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by intro i z; cases i <;> first | rfl | exact (z rfl).elim)
  have joined := cat.subrun (Packing.Wire.Cat.exec x y) (m := c) (s := d)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i z; cases i <;> first | rfl | cases z)
  have framed : tape (ProbePlanNumbersCm.input q) = .bit false :: x ++ y := by
    simp [ProbePlanNumbersCm.input, ProbeSourceMountCm.geo, ProbeSourceMountCm.saved, x, y,
      TreeIO.tape, TreeIO.word, bits]
  have ready := Order.Control.exec frame d view (by intro i; cases i <;> first | rfl | exact framed.symm)
  have paired := ((left.seq right).seq joined).seq ready
  have n := numeric.subrun (ProbePlanNumbersCm.exec q) (m := view) (s := converted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have clear : (Block.clear .flag).Exec converted data 3 :=
    Block.clear_exec (a := [.bit true]) _ rfl rfl (by
      intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have prep := probe_preparation_exec q.N (degree q) (probes q) (fuel q)
  have mounted := ports.subrun prep (m := data) (s := ProbeSourceMountCm.finish q)
    (by rintro (i | u); cases i <;> rfl; cases u; rfl)
    (by rintro (i | u); cases i <;> rfl; cases u; rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact ((paired.seq n).seq clear).seq mounted

theorem probe_source_mount_rate {X : ℕ → Type} (q : ∀ N, X N → Query) (literal : T)
    (sameN : ∀ N x, (q N x).N = N)
    (fixedPlan : ∀ N x, PlannedCompactSetupCm.schedulePlan (q N x) = literal)
    (oneField : ∀ N x, fields (q N x) = 1) :
    Rate (5 / 8) (fun N x => probeSourceMountPrice (q N x)) := by
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [sameN] using (Rate.bits (X := X))
  have degBits : Rate 0 (fun N (x : X N) => (degree (q N x)).size) := (degree_rate q sameN).size
  have hBits : Rate 0 (fun N (x : X N) => (height (q N x)).size) :=
    nBits.mono (Eventually.of_forall fun N x => Nat.size_le_size (height_le_N (ProbePlanNumbersCm.geometry (q N x))))
  have fBits : Rate 0 (fun N (x : X N) => (fields (q N x)).size) :=
    (Rate.c (1 : ℕ).size).mono (Eventually.of_forall fun N x => by rw [oneField N x])
  have geoW : Rate 0 (fun N (x : X N) => width (Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry (q N x)))) :=
    pair_width_rate (num_width_rate nBits)
      (pair_width_rate (num_width_rate degBits)
        (pair_width_rate (num_width_rate hBits) (num_width_rate fBits)))
  have savedW : Rate 0 (fun N (x : X N) => width (ProbePlanNumbersCm.saved (q N x))) :=
    pair_width_rate (num_width_rate nBits)
      ((Rate.c (width literal)).mono (Eventually.of_forall fun N x => by
        change width (PlannedCompactSetupCm.schedulePlan (q N x)) ≤ width literal
        rw [fixedPlan N x]))
  have inW : Rate 0 (fun N (x : X N) => width (ProbePlanNumbersCm.input (q N x))) :=
    pair_width_rate geoW savedW
  have aBits : Rate 0 (fun N (x : X N) => (probes (q N x)).size) := Rate.c (1 : ℕ).size
  have fuelBits : Rate 0 (fun N (x : X N) => (fuel (q N x)).size) := by
    have := cutoff_size_rate (X := X) (a := fun _ _ => 5) (b := fun _ _ => 8)
      (fun _ _ => by decide) (fun _ _ => by decide)
    simpa only [fuel, FixedCompactProbeBudgetCm.fuel, sameN] using this
  have outW : Rate 0 (fun N (x : X N) => width (ProbePlanNumbersCm.output (q N x))) :=
    pair_width_rate (num_width_rate nBits)
      (pair_width_rate (num_width_rate degBits)
        (pair_width_rate (num_width_rate aBits) (num_width_rate fuelBits)))
  have roomRate : Rate 0 (fun N (x : X N) => ProbePlanNumbersCm.room (q N x)) := by
    apply ((nBits.add degBits).add (Rate.c (2 * width literal))).mono
    exact Eventually.of_forall fun N x => by
      obtain ⟨_, _, _, _, ha, hb⟩ := query_knobs_sizes (fixedPlan N x)
      unfold ProbePlanNumbersCm.room
      change (q N x).N.size + (degree (q N x)).size + (q N x).a.size + (q N x).b.size ≤ _
      omega
  have numBill := bill_rate ProbePlanNumbersCm.code
    (fun N x => ProbePlanNumbersCm.input (q N x))
    (fun N x => ProbePlanNumbersCm.output (q N x))
    (fun _ _ => true)
    (fun N x => (ProbePlanNumbersCm.room (q N x) + 2) ^ BitYSeed.exp fast + 2)
    inW outW (((roomRate.add (Rate.c 2)).pow (BitYSeed.exp fast)).add (Rate.c 2))
  have prepRoomRate : Rate 0 (fun N (x : X N) =>
      ProbePreparationPortsCm.room (q N x).N (degree (q N x)) (probes (q N x)) (fuel (q N x))) := by
    unfold ProbePreparationPortsCm.room
    exact ((Rate.c 40).left (((outW.add (num_width_rate nBits)).add (num_width_rate degBits)).add
      (num_width_rate aBits))).add (Rate.c 100)
  have prefSize : Rate 0 (fun N (x : X N) =>
      (BitXHeap.value (ProbePreparationPortsCm.prefixWord (q N x).N (degree (q N x)) (probes (q N x)))).size) := by
    apply ((((num_width_rate nBits).add (num_width_rate degBits)).add (num_width_rate aBits)).add (Rate.c 4)).mono
    exact Eventually.of_forall fun N x => by
      have hlen : (BitXHeap.value (ProbePreparationPortsCm.prefixWord (q N x).N (degree (q N x)) (probes (q N x)))).size ≤
          (ProbePreparationPortsCm.prefixWord (q N x).N (degree (q N x)) (probes (q N x))).length :=
        Nat.size_le.mpr (value_lt_pow _)
      have hpw : (ProbePreparationPortsCm.prefixWord (q N x).N (degree (q N x)) (probes (q N x))).length =
          width (num (q N x).N) + width (num (degree (q N x))) + width (num (probes (q N x))) + 3 := by
        unfold ProbePreparationPortsCm.prefixWord
        simp only [List.length_cons, List.length_append]
        have w1 : (TreeIO.word (num (q N x).N)).length = width (num (q N x).N) := rfl
        have w2 : (TreeIO.word (num (degree (q N x)))).length = width (num (degree (q N x))) := rfl
        have w3 : (TreeIO.word (num (probes (q N x)))).length = width (num (probes (q N x))) := rfl
        omega
      omega
  have prepPairRate := pair_cost_rate ProbePreparationPortsCm.code
    (fun N x => TreeIO.token (ProbePreparationPortsCm.packet (q N x).N (degree (q N x)) (probes (q N x)) (fuel (q N x))))
    (fun _ _ => 0)
    (fun N x => ProbePreparationPortsCm.room (q N x).N (degree (q N x)) (probes (q N x)) (fuel (q N x)))
    (fun N x => BitXHeap.value (ProbePreparationPortsCm.prefixWord (q N x).N (degree (q N x)) (probes (q N x))))
    (fun N x => fuel (q N x))
    (token_size_rate outW) (Rate.c (0 : ℕ).size) prepRoomRate prefSize fuelBits
  have expandRate : Rate (5 / 8) (fun N (x : X N) => Expand.price (fuel (q N x)).size (fuel (q N x))) := by
    unfold Expand.price
    have fuelR : Rate (5 / 8) (fun N (x : X N) => fuel (q N x)) := by
      simpa only [fuel, sameN] using (FixedCompactProbeBudgetCm.fuel_rate (X := X))
    exact (Rate.c 5).left (((fuelBits.widen (by norm_num)).add fuelR).add ((Rate.c 1).widen (by norm_num)))
  have bundleRate : Rate 0 (fun N (x : X N) =>
      ((((3 * (ProbeSourceMountCm.geo (q N x)).length + 4) + 1 +
        (3 * (ProbeSourceMountCm.saved (q N x)).length + 4)) + 1 +
        (2 * (ProbeSourceMountCm.geo (q N x)).length + 2)) + 1 + 1)) := by
    simp only [ProbeSourceMountCm.geo, ProbeSourceMountCm.saved, TreeIO.tape_len]
    exact (((((((Rate.c 3).left geoW).add (Rate.c 4)).add (Rate.c 1)).add
      (((Rate.c 3).left savedW).add (Rate.c 4))).add (Rate.c 1)).add
      (((Rate.c 2).left geoW).add (Rate.c 2))).add (Rate.c 2)
  have zeroPart : Rate 0 (fun N (x : X N) =>
      ((((3 * (ProbeSourceMountCm.geo (q N x)).length + 4) + 1 +
        (3 * (ProbeSourceMountCm.saved (q N x)).length + 4)) + 1 +
        (2 * (ProbeSourceMountCm.geo (q N x)).length + 2)) + 1 + 1) + 1 +
      TreeIO.bill ProbePlanNumbersCm.code (ProbePlanNumbersCm.input (q N x)) (ProbePlanNumbersCm.output (q N x)) true
        ((ProbePlanNumbersCm.room (q N x) + 2) ^ BitYSeed.exp fast + 2) + 1 + 3 + 1 +
      Pair.cost (TreeIO.token (ProbePreparationPortsCm.packet (q N x).N (degree (q N x)) (probes (q N x)) (fuel (q N x)))) 0
        (BitZGate.fuel ProbePreparationPortsCm.code
          (TreeIO.token (ProbePreparationPortsCm.packet (q N x).N (degree (q N x)) (probes (q N x)) (fuel (q N x)))) 0
          (ProbePreparationPortsCm.room (q N x).N (degree (q N x)) (probes (q N x)) (fuel (q N x))))
        (BitXHeap.value (ProbePreparationPortsCm.prefixWord (q N x).N (degree (q N x)) (probes (q N x))))
        (fuel (q N x)) + 1) :=
    (((((bundleRate.add (Rate.c 1)).add numBill).add (Rate.c 5)).add prepPairRate).add (Rate.c 1))
  apply ((zeroPart.widen (by norm_num)).add expandRate).mono
  exact Eventually.of_forall fun N x => by
    dsimp only [probeSourceMountPrice, probePreparationPrice]
    omega

end Stage2Probes

/-! ### Part 1, Stage 3: `SetupFromGeometryCm.block` on `fields = 1` (`Rate 0`) -/

section Stage3Geometry

theorem setup_from_geometry_rate {X : ℕ → Type} (q : ∀ N, X N → Query)
    (sameN : ∀ N x, (q N x).N = N) :
    Rate 0 (fun N x =>
      WideCanonicalSetupFromGeometryCm.price (q N x).N (degree (q N x)) (height (q N x)) 1) := by
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [sameN] using (Rate.bits (X := X))
  have degRate := degree_rate q sameN
  have hBits : Rate 0 (fun N (x : X N) => (height (q N x)).size) :=
    nBits.mono (Eventually.of_forall fun N x => Nat.size_le_size (height_le_N (ProbePlanNumbersCm.geometry (q N x))))
  have inW : Rate 0 (fun N (x : X N) =>
      width (FreshSetupPacketCm.input (q N x).N (degree (q N x)) (height (q N x)) 1)) :=
    pair_width_rate (num_width_rate nBits)
      (pair_width_rate (num_width_rate degRate.size)
        (pair_width_rate (num_width_rate hBits) (Rate.c (width (num 1)))))
  have payW : Rate 0 (fun N (x : X N) =>
      width (FreshSetupPacketCm.payload (q N x).N (degree (q N x)) (height (q N x)) 1
        (WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x))))) := by
    simpa only [sameN] using
      (WideActualFreshSetupGeometryCm.rate (X := X) (n := fun N x => degree (q N x))
        (M := fun N x => height (q N x)) degRate hBits)
  have visRate : Rate 0 (fun N (x : X N) => FreshSetupPacketCm.visits (q N x).N (degree (q N x))) := by
    unfold FreshSetupPacketCm.visits
    have auxRate : Rate 0 (fun N (x : X N) =>
        ((q N x).N.size + 2) ^ BitYSeed.exp BitYSeed.fast_auxScale) :=
      (nBits.add (Rate.c 2)).pow _
    have p24 : Rate 0 (fun N (x : X N) => BitYArithmetic.powCost (q N x).N.size 24) := by
      simpa only [sameN] using (powCost_const_rate (X := X) 24)
    have p3 : Rate 0 (fun N (x : X N) => BitYArithmetic.powCost (q N x).N.size 3) := by
      simpa only [sameN] using (powCost_const_rate (X := X) 3)
    have p2 : Rate 0 (fun N (x : X N) => BitYArithmetic.powCost (q N x).N.size 2) := by
      simpa only [sameN] using (powCost_const_rate (X := X) 2)
    exact (((((((seed_visits_rate q sameN).add auxRate).add p24).add p3).add p2).add
      ((Rate.c 160).left nBits)).add ((Rate.c 15).left (degRate.add (Rate.c 2)).size)).add (Rate.c 500)
  have pktBill := bill_rate FreshSetupPacketCm.program
    (fun N x => FreshSetupPacketCm.input (q N x).N (degree (q N x)) (height (q N x)) 1)
    (fun N x => FreshSetupPacketCm.payload (q N x).N (degree (q N x)) (height (q N x)) 1
      (WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x))))
    (fun _ _ => false)
    (fun N x => FreshSetupPacketCm.visits (q N x).N (degree (q N x)))
    inW payW visRate
  let hdr (N : ℕ) (x : X N) := ScanReader.buffer (FreshAddressTapeCm.header (q N x).N (height (q N x))) []
  let sd (N : ℕ) (x : X N) := AddressPoolCm.seed (q N x).N (degree (q N x))
    (WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x)))
  have hdrW : Rate 0 (fun N x => width (hdr N x)) :=
    payW.mono (Eventually.of_forall fun N x => width_pair_left _ _)
  have sdW : Rate 0 (fun N x => width (sd N x)) :=
    payW.mono (Eventually.of_forall fun N x => (width_pair_left _ _).trans (width_pair_right _ _))
  have midW : Rate 0 (fun N x => width (.pair (hdr N x) (sd N x))) := pair_width_rate hdrW sdW
  have v1 : Rate 0 (fun N x => SetupPacketSplitCm.firstVisits (hdr N x) (sd N x) 1) := by
    unfold SetupPacketSplitCm.firstVisits
    exact (((Rate.c 40).left payW).add ((Rate.c 40).left midW)).add (Rate.c 60)
  have v2 : Rate 0 (fun N x => SetupPacketSplitCm.secondVisits (hdr N x) (sd N x)) := by
    unfold SetupPacketSplitCm.secondVisits
    exact ((((Rate.c 40).left midW).add ((Rate.c 40).left hdrW)).add ((Rate.c 40).left sdW)).add (Rate.c 60)
  have p1 := pair_cost_rate SetupPacketSplitCm.firstCode
    (fun N x => TreeIO.token (.pair (hdr N x) (.pair (sd N x) (num 1))))
    (fun _ _ => 0)
    (fun N x => SetupPacketSplitCm.firstVisits (hdr N x) (sd N x) 1)
    (fun N x => TreeIO.token (.pair (hdr N x) (sd N x)))
    (fun _ _ => 1)
    (token_size_rate payW) (Rate.c (0 : ℕ).size) v1 (token_size_rate midW) (Rate.c (1 : ℕ).size)
  have p2 := pair_cost_rate SetupPacketSplitCm.secondCode
    (fun N x => TreeIO.token (.pair (hdr N x) (sd N x)))
    (fun _ _ => 0)
    (fun N x => SetupPacketSplitCm.secondVisits (hdr N x) (sd N x))
    (fun N x => TreeIO.token (hdr N x))
    (fun N x => TreeIO.token (sd N x))
    (token_size_rate midW) (Rate.c (0 : ℕ).size) v2 (token_size_rate hdrW) (token_size_rate sdW)
  have splitRate : Rate 0 (fun N x => SetupPacketSplitCm.price (hdr N x) (sd N x) 1) := by
    unfold SetupPacketSplitCm.price
    exact (((p1.add (Rate.c 1)).add p2).add (Rate.c 1)).add (Rate.c (Expand.price (1 : ℕ).size 1))
  exact ((((pktBill.add (Rate.c 1)).add splitRate).add (Rate.c 1)).add (Rate.c 1))

end Stage3Geometry

/-! ### Part 1, Stage 4: `MainCofinalTailNoiseMountCm.block` (`Rate 0`) -/

section Stage4Noise

open MainCofinalNoiseMountCm (Tape planPort phasePort numberPort scratch flag replace seedReplace)
open RetimedMainNoiseInstallCm (seedPort)
open RetimedMainSigmaNumbersCm (printed)
open private unpackLink installerLink copied arm install clear from MainCofinalNoiseMountCm
open MainCofinalTailNoiseMountCm (selected)
local instance (priority := high) : DecidableEq Tape := MainCofinalNoiseMountCm.tapeEq

/-- Explicit work of `MainCofinalTailNoiseMountCm.block`. -/
def mainCofinalTailNoiseMountPrice (q : Query) (B : ℚ) (n : ℕ) (u : T)
    (a b : ℕ) (positive : 0 < b) : ℕ :=
  let plan := tape (ProbePlanNumbersCm.saved q)
  let frame := printed q.N B
  let σ := Wave3GPrivateTenMainInputs.sigma q.N B
  ((((3 * plan.length + 4) + 1 + 1) + 1 +
    TreeIO.bill selected (ProbePlanNumbersCm.saved q) (RetimedMainSigmaNumbersCm.input frame) true
      (RetimedMainSigmaFrameCm.cost ⟨q.N, a, b, q.positive, positive⟩ + 40)) + 1 +
    RetimedMainNoiseComputedCm.price frame n u) + 1 +
    ((tape (num σ)).length + 2)

theorem main_cofinal_tail_noise_mount_exec (q : Query) (B : ℚ) (n : ℕ) (u : T) (m : Store Tape Cell)
    (a b : ℕ) (positive : 0 < b) (floor : B = ScheduledThresholdCm.coefficient a b) (rest : T)
    (rates : q.tail.right.left = .pair (num a) (.pair (num b) rest))
    (saved : m planPort = tape (ProbePlanNumbersCm.saved q))
    (seed : m (phasePort seedPort) = tape (AddressPoolCm.seed q.N n u))
    (numberEmpty : m numberPort = []) (scratchEmpty : m scratch = []) (flagEmpty : m flag = []) :
    MainCofinalTailNoiseMountCm.block.Exec m
      (seedReplace m (Wave3GPrivateTenMainInputs.sigma q.N B) q.N n u)
      (mainCofinalTailNoiseMountPrice q B n u a b positive) := by
  let plan := tape (ProbePlanNumbersCm.saved q)
  let frame := printed q.N B
  let σ := Wave3GPrivateTenMainInputs.sigma q.N B
  let first := replace m numberPort plan
  let armed := replace first flag [.bit true]
  let numeric := replace (replace m numberPort (tape (RetimedMainSigmaNumbersCm.input frame))) flag [.bit true]
  let seeded := seedReplace m σ q.N n u
  let complete := replace seeded numberPort (tape (num σ))
  have copy : copied.Exec m first (3 * plan.length + 4) := by
    unfold copied
    exact Block.copy_exec planPort numberPort (by nofun) (m := m) (s := first) saved numberEmpty
      (by simp [first, replace, plan]) (by intro j h; simp [first, replace, h])
  have go : arm.Exec first armed 1 := by
    apply Order.Control.exec
    intro i
    by_cases eq : i = flag
    · subst i
      simp [armed, first, replace, flag, numberPort, Cmd.act]; exact flagEmpty
    · simp [armed, replace, eq, Cmd.act]
  have sel := MainCofinalTailNoiseMountCm.selected_call q B a b positive floor rest rates
  have got := unpackLink.subrun (TreeIO.one sel) (m := armed) (s := numeric)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl)
    (by
      rintro (_ | (_ | r)) h
      · rfl
      · rfl
      · cases r <;> first | rfl | cases h)
  let phase := fun i => m (phasePort i)
  have computed := RetimedMainNoiseComputedCm.exact phase q.positive B n u seed
  have linked := installerLink.subrun computed (m := numeric) (s := complete)
    (by
      rintro (i | (_ | b))
      · rfl
      · simp [Link.get, installerLink, numeric, replace, numberPort, flag, RetimedMainNoiseInstallCm.bank, frame]
      · cases b
        · simpa [Link.get, installerLink, numeric, replace, numberPort, flag, scratch,
            RetimedMainNoiseInstallCm.bank] using scratchEmpty.symm
        · simp [Link.get, installerLink, numeric, replace, numberPort, flag, RetimedMainNoiseInstallCm.bank])
    (by
      rintro (i | (_ | b))
      · by_cases eq : i = seedPort
        · subst i
          simp [Link.get, installerLink, complete, seeded, seedReplace, replace, RetimedMainNoiseInstallCm.bank,
            RetimedMainNoiseInstallCm.replace, phasePort, σ, numberPort]
        · simp [Link.get, installerLink, complete, seeded, seedReplace, replace, RetimedMainNoiseInstallCm.bank,
            RetimedMainNoiseInstallCm.replace, phase, phasePort, numberPort, eq]
      · simp [Link.get, installerLink, complete, replace, numberPort, RetimedMainNoiseInstallCm.bank, σ]
      · cases b
        · simpa [Link.get, installerLink, complete, seeded, seedReplace, replace, numberPort, scratch, phasePort,
            RetimedMainNoiseInstallCm.bank] using scratchEmpty.symm
        · simpa [Link.get, installerLink, complete, seeded, seedReplace, replace, numberPort, flag, phasePort,
            RetimedMainNoiseInstallCm.bank] using flagEmpty.symm)
    (by
      rintro (((i | b) | j) | (_ | r)) h
      · rfl
      · cases h
      · cases j <;> rfl
      · rfl
      · cases r <;> first | rfl | cases h)
  have wiped : clear.Exec complete seeded ((tape (num σ)).length + 2) := by
    unfold clear
    exact Block.clear_exec numberPort (m := complete) (s := seeded) (a := tape (num σ))
      (by simp [complete, replace])
      (by simpa [seeded, seedReplace, replace, numberPort, phasePort] using numberEmpty)
      (by intro i h; simp [complete, replace, h])
  exact (((copy.seq go).seq got).seq linked).seq wiped

theorem main_cofinal_tail_noise_mount_rate {X : ℕ → Type} (q : ∀ N, X N → Query)
    (B : ℚ) (a b : ℕ) (positive : 0 < b) (floor : B = ScheduledThresholdCm.coefficient a b)
    (literal : T)
    (sameN : ∀ N x, (q N x).N = N)
    (fixedPlan : ∀ N x, PlannedCompactSetupCm.schedulePlan (q N x) = literal) :
    Rate 0 (fun N x =>
      mainCofinalTailNoiseMountPrice (q N x) B (degree (q N x))
        (WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x)))
        a b positive) := by
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [sameN] using (Rate.bits (X := X))
  have savedW : Rate 0 (fun N (x : X N) => width (ProbePlanNumbersCm.saved (q N x))) :=
    pair_width_rate (num_width_rate nBits)
      ((Rate.c (width literal)).mono (Eventually.of_forall fun N x => by
        change width (PlannedCompactSetupCm.schedulePlan (q N x)) ≤ width literal
        rw [fixedPlan N x]))
  have topRate : Rate 0 (fun N (_ : X N) => BitSeedSelection.IntegerSchedule.mainTop N) :=
    mainTop_rate
  have flRate : Rate 0 (fun N (_ : X N) => RetimedMainNumeralsCm.floorBits N B) :=
    floorBits_rate a b positive B floor
  have frameInW : Rate 0 (fun N (x : X N) =>
      width (RetimedMainSigmaNumbersCm.input (printed (q N x).N B))) := by
    unfold RetimedMainSigmaNumbersCm.input printed
    simpa only [sameN] using
      pair_width_rate (num_width_rate (Rate.bits (X := X)))
        (pair_width_rate (num_width_rate topRate.size) (num_width_rate flRate.size))
  have selCost : Rate 0 (fun N (x : X N) =>
      RetimedMainSigmaFrameCm.cost ⟨(q N x).N, a, b, (q N x).positive, positive⟩ + 40) := by
    unfold RetimedMainSigmaFrameCm.cost RetimedMainSigmaFrameCm.room
    exact (((((nBits.add (Rate.c a.size)).add (Rate.c b.size)).add (Rate.c 2)).pow _).add (Rate.c 2)).add (Rate.c 40)
  have unpackBill := bill_rate selected
    (fun N x => ProbePlanNumbersCm.saved (q N x))
    (fun N x => RetimedMainSigmaNumbersCm.input (printed (q N x).N B))
    (fun _ _ => true)
    (fun N x => RetimedMainSigmaFrameCm.cost ⟨(q N x).N, a, b, (q N x).positive, positive⟩ + 40)
    savedW frameInW selCost
  have sigBits : Rate 0 (fun N (x : X N) => (Wave3GPrivateTenMainInputs.sigma (q N x).N B).size) := by
    simpa only [sameN] using (sigma_size_rate (X := X) a b positive B floor)
  have sigExactBits : Rate 0 (fun N (x : X N) => (RetimedMainSigmaNumbersCm.sigma (printed (q N x).N B)).size) :=
    sigBits.mono (Eventually.of_forall fun N x => by rw [RetimedMainSigmaNumbersCm.sigma_exact (q N x).positive B])
  have roomRate : Rate 0 (fun N (x : X N) => RetimedMainSigmaNumbersCm.room (printed (q N x).N B)) := by
    simpa only [RetimedMainSigmaNumbersCm.room, printed, sameN] using
      (Rate.bits.add topRate).add flRate
  have sigVis : Rate 0 (fun N (x : X N) => RetimedMainSigmaNumbersCm.visits (printed (q N x).N B)) := by
    unfold RetimedMainSigmaNumbersCm.visits
    exact ((roomRate.add (Rate.c 2)).pow _).add (Rate.c 2)
  have sigBill := bill_rate RetimedMainSigmaNumbersCm.program
    (fun N x => RetimedMainSigmaNumbersCm.input (printed (q N x).N B))
    (fun N x => num (RetimedMainSigmaNumbersCm.sigma (printed (q N x).N B)))
    (fun _ _ => true)
    (fun N x => RetimedMainSigmaNumbersCm.visits (printed (q N x).N B))
    frameInW (num_width_rate sigExactBits) sigVis
  have degRate := degree_rate q sameN
  have hBits : Rate 0 (fun N (x : X N) => (height (q N x)).size) :=
    nBits.mono (Eventually.of_forall fun N x => Nat.size_le_size (height_le_N (ProbePlanNumbersCm.geometry (q N x))))
  have payW : Rate 0 (fun N (x : X N) =>
      width (FreshSetupPacketCm.payload (q N x).N (degree (q N x)) (height (q N x)) 1
        (WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x))))) := by
    simpa only [sameN] using
      (WideActualFreshSetupGeometryCm.rate (X := X) (n := fun N x => degree (q N x))
        (M := fun N x => height (q N x)) degRate hBits)
  let uFn (N : ℕ) (x : X N) :=
    WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x))
  have oldSeedW : Rate 0 (fun N x => width (AddressPoolCm.seed (q N x).N (degree (q N x)) (uFn N x))) :=
    payW.mono (Eventually.of_forall fun N x => (width_pair_left _ _).trans (width_pair_right _ _))
  have newSeedW : Rate 0 (fun N x =>
      width (RetimedMainNoiseAddressCm.seed (RetimedMainSigmaNumbersCm.sigma (printed (q N x).N B))
        (q N x).N (degree (q N x)) (uFn N x))) := by
    have tailW : Rate 0 (fun N x => width (AddressPoolCm.seed (q N x).N (degree (q N x)) (uFn N x)).right) :=
      oldSeedW.mono (Eventually.of_forall fun N x => width_right_le _)
    have settingsW : Rate 0 (fun N x =>
        width (BitYGaussian.settings (RetimedMainSigmaNumbersCm.sigma (printed (q N x).N B)) (q N x).N.size)) :=
      pair_width_rate (pair_width_rate (num_width_rate sigExactBits) (num_width_rate nBits.size))
        (num_width_rate (nBits.pow 24).size)
    exact pair_width_rate settingsW tailW
  have installBill := bill_rate RetimedMainNoiseInstallCm.adjust
    (fun N x => .pair (AddressPoolCm.seed (q N x).N (degree (q N x)) (uFn N x))
      (num (RetimedMainSigmaNumbersCm.sigma (printed (q N x).N B))))
    (fun N x => RetimedMainNoiseAddressCm.seed (RetimedMainSigmaNumbersCm.sigma (printed (q N x).N B))
      (q N x).N (degree (q N x)) (uFn N x))
    (fun _ _ => true) (fun _ _ => 35)
    (pair_width_rate oldSeedW (num_width_rate sigExactBits)) newSeedW (Rate.c 35)
  have installPrice : Rate 0 (fun N x =>
      RetimedMainNoiseInstallCm.price (RetimedMainSigmaNumbersCm.sigma (printed (q N x).N B))
        (q N x).N (degree (q N x)) (uFn N x)) := by
    unfold RetimedMainNoiseInstallCm.price BitTape.Private.Query.fee
    exact (((((oldSeedW.add (Rate.c 2)).add
      ((((Rate.c 3).left (num_width_rate sigExactBits)).add oldSeedW).add (Rate.c 10))).add
      installBill).add (Rate.c 4))).mono (Eventually.of_forall fun N x => by omega)
  have computedPrice : Rate 0 (fun N x =>
      RetimedMainNoiseComputedCm.price (printed (q N x).N B) (degree (q N x)) (uFn N x)) := by
    unfold RetimedMainNoiseComputedCm.price
    exact ((sigBill.add (Rate.c 5)).add installPrice).mono (Eventually.of_forall fun N x => by
      dsimp only [printed]
      omega)
  have clearRate : Rate 0 (fun N (x : X N) =>
      (tape (num (Wave3GPrivateTenMainInputs.sigma (q N x).N B))).length + 2) := by
    simpa only [TreeIO.tape_len] using (num_width_rate sigBits).add (Rate.c 2)
  have copyRate : Rate 0 (fun N (x : X N) =>
      3 * (tape (ProbePlanNumbersCm.saved (q N x))).length + 4) := by
    simpa only [TreeIO.tape_len] using ((Rate.c 3).left savedW).add (Rate.c 4)
  apply ((((((copyRate.add (Rate.c 3)).add unpackBill).add (Rate.c 1)).add computedPrice).add (Rate.c 1)).add clearRate).mono
  exact Eventually.of_forall fun N x => by
    dsimp only [mainCofinalTailNoiseMountPrice, uFn]
    omega

end Stage4Noise

/-! ### Part 1, Stage 5: 1-slot `FreshSetupPhaseCm.block` (`Rate (15 / 8)`) -/

section Stage5Book

open private addressLink probeLink live skip keepArchive from FreshSetupPhaseCm
open private pairLink project install pass wrapCode from ProbeBookEntryCm
open private add body finish mountBody from AcceptedFieldArchiveCm
open private headerProgram extend extend_exec from CompactProbeArchiveCm
open private flag live stop from AddressPoolCm

private theorem bill_le_pow (p x y : T) (flag : Bool) (v a b : ℕ)
    (hx : width x ≤ a) (hy : width y ≤ b) :
    TreeIO.bill p x y flag v ≤ (a + b + v + 2) ^ (TreeIO.each p).choose :=
  ((Nat.le_add_right _ 2).trans ((TreeIO.each p).choose_spec x y flag v)).trans
    (Nat.pow_le_pow_left (by omega) _)

private theorem replyFits_mono {σ N n Q r A₁ A₂ D K W : ℕ} {u : T}
    (le : A₁ ≤ A₂) (fit : RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A₂ D K u W) :
    RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A₁ D K u W := by
  intro w hw y call
  have hv : RetimedMainNoiseSlotCm.visit σ N n Q r A₁ D K ≤
      RetimedMainNoiseSlotCm.visit σ N n Q r A₂ D K := by
    unfold RetimedMainNoiseSlotCm.visit BitYSetup.Field.charge BitYSetup.Field.finalFee
    omega
  exact fit w hw y (call.mono hv)

private theorem single_accepted_payload {N n : ℕ} (A : ℕ) {acc : Accepted n} {y : T}
    (valid : OutcomeR N (Strong n) (.row acc) y) :
    let payload := T.pair y.right.left .nil
    AcceptedFieldArchiveCm.mount.Exec
      (state (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y])) true)
      (state (SharedProbeTablesCm.input N n 0 A payload) true)
      (TreeIO.bill AcceptedFieldArchiveCm.mountProgram
        (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y]))
        (SharedProbeTablesCm.input N n 0 A payload) true (AcceptedFieldArchiveCm.price 1 1)) ∧
    RL (PricedRow n (BitYProbeCount.access (n + 3) + 20)) [acc] payload := by
  intro payload
  have hproj : Call AcceptedFieldArchiveCm.code (AcceptedFieldArchiveCm.cells [y])
      (.pair (num 1) payload) (1 * AcceptedFieldArchiveCm.lapFee 1 + 5) := by
    have hnil : Call AcceptedFieldArchiveCm.code (AcceptedFieldArchiveCm.cells []) (.pair (num 0) .nil) 5 :=
      Call.body ((Within.arg.no Within.literal).mono (by decide))
    obtain ⟨p, closure, equal, run⟩ := hnil
    cases equal
    let ρ := TreeIO.frame body (AcceptedFieldArchiveCm.cells [y]) .nil
    have arg : Within .arg ρ (AcceptedFieldArchiveCm.cells [y]) 2 := Within.arg
    have tag : Within T.arg.fst.fst.fst ρ y.left 5 := arg.left.left.fst
    have self : Within .self ρ AcceptedFieldArchiveCm.code 2 := Within.self
    have recursed := Within.app self arg.right run
    have label : y.left = .tag 1 := valid.1
    rw [label] at tag
    let ctx := TreeIO.frame add (.pair (num 0) .nil) ρ
    have old : Within .outer ctx ρ 3 := Within.outer
    have row : Within T.outer.fst.fst.fst.snd.fst ctx y.right.left 8 :=
      old.left.left.left.snd.fst
    have count : Within T.arg.fst ctx (num 0) 3 := Within.arg.left
    have output := (BitYPre.succ_apply count).mk (row.mk Within.arg.right)
    have whole : Within body ρ (.pair (num 1) payload) _ :=
      arg.yes (tag.yes (tag.right.no (Within.app Within.lam recursed output)))
    exact Call.body (whole.mono (by unfold AcceptedFieldArchiveCm.lapFee; decide))
  have hmount : Call AcceptedFieldArchiveCm.mountProgram
      (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y]))
      (.pair (SharedProbeTablesCm.input N n 0 A payload) (.bit true))
      (AcceptedFieldArchiveCm.price 1 1) := by
    apply Call.body
    let ρ := TreeIO.frame mountBody
      (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y])) .nil
    have old : Within .arg ρ (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y])) 2 := Within.arg
    have read := hproj.run Within.literal old.right.right.right
    let ctx := TreeIO.frame finish (.pair (num 1) payload) ρ
    have a : Within .arg ctx (.pair (num 1) payload) 2 := Within.arg
    have old' : Within T.outer.fst ctx (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y])) 4 :=
      Within.outer.left
    have dec : Within (predCode.app T.arg.fst) ctx (num 0) _ := BitYPre.pred_visit a.left
    have packet := old'.left.mk (old'.right.left.mk (dec.mk (old'.right.right.left.mk a.right)))
    have finishRun : Within finish ctx
        (.pair (SharedProbeTablesCm.input N n 0 A payload) (.bit true)) _ :=
      Within.positive a.left (Nat.succ_pos _) (packet.mk Within.literal)
    exact (Within.app Within.lam read finishRun).mono (by unfold AcceptedFieldArchiveCm.price AcceptedFieldArchiveCm.lapFee; decide)
  exact ⟨TreeIO.one hmount, y.right.left, .nil, rfl, valid.2.1.2, rfl⟩

/-- Uniform upper bound on the probe-book header and preparation bills for a
single-slot archive whose serialized row fits in `W`. -/
@[expose] def σTableConst : ℕ :=
  width BitYSetup.degree + width BitYSetup.absent + width BitYSetup.form + width BitYSetup.metadata + 40

@[expose] def probeHdrCap (N n m A W : ℕ) : ℕ :=
  4 * N.size + 4 * m.size + 4 * A.size +
    4 * (4 * N.size + 8 * n.size + (W + 2) + 20) + σTableConst + 40

@[expose] def bookHeadCap (N n m A W : ℕ) : ℕ :=
  2 * probeHdrCap N n m A W + 4 * m.size + 20

@[expose] def mountInCap (N n A W : ℕ) : ℕ :=
  4 * N.size + 4 * n.size + 4 * A.size + W + 20

@[expose] def sptInCap (N n m A W : ℕ) : ℕ :=
  4 * N.size + 4 * n.size + 4 * m.size + 4 * A.size + (W + 2) + 20

def bookPrepCap (σ N n M m A D K W Q r : ℕ) (u : T) : ℕ :=
  let hSlot := RetimedMainNoiseSlotCm.header σ N n Q r u
  let phc := probeHdrCap N n m A W
  let bhc := bookHeadCap N n m A W
  let mic := mountInCap N n A W
  let sic := sptInCap N n m A W
  (FreshAddressTapeCm.price N M + 1 +
    ((FreshAddressTapeCm.cap N M + 2) + 1 +
      (2 * width (FreshAddressTapeCm.answer (.row (Q, r) : Outcome N (ℕ × ℕ))) + 2) + 1 + 1 + 1 +
      TreeIO.bill AddressPoolCm.layout
        (.pair (FreshAddressTapeCm.answer (.row (Q, r) : Outcome N (ℕ × ℕ)))
          (RetimedMainNoiseAddressCm.seed σ N n u))
        (ScanReader.buffer hSlot []) true 90) + 1 +
    (3 + 1 + RetimedMainNoisePoolCm.price σ N n Q r 1 D K W 1 u + 2)) + 1 +
  (((3 * W + 4) + 1 +
    (((2 * (W + 2) + 1 + 1 + 1 +
      (2 * (ProbeBookEntryCm.inputPrefix N n A).length + 2) + 1 + 1) + 1 +
      (mic + sic + AcceptedFieldArchiveCm.price 1 1 + 2) ^
        (TreeIO.each AcceptedFieldArchiveCm.mountProgram).choose + 1 +
      (((sic + phc + 100 + 2) ^ (TreeIO.each SharedProbeTablesCm.program).choose + 1 +
        (phc + (phc + 5) + 7 + 2) ^ (TreeIO.each wrapCode).choose) + 2)) + 1 +
      (((phc + 5) + (bhc + 5) + 40 + 2) ^ (TreeIO.each headerProgram).choose + 1 + 2))) + 2)

/-- Explicit 1-slot execution of `FreshSetupPhaseCm.block` with separated
`A_call = 1` (for the coefficient slot) and `A` (for the probe book). -/
private theorem retimed_main_cofinal_book_one_slot
    {σ N n M m A D K W Q r L V probeBudget H : ℕ} [NeZero N] {u middle base : T}
    (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
    (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
    (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N)) (ok : Correct)
    (w : Stream) (init : BitYSetup.Field.InitR n (baseForm N n) u)
    (left : Call u (num Q) middle 1) (right : Call middle (num r) base D)
    (calls : ∀ i, Call base (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : RetimedMainNoiseSlotCm.ReplyFits σ N n Q r 1 D K u W)
    (big : 64 ≤ N.size) (degreeBound : 2 * (n + 2) ≤ N.size)
    (coeff : ∀ i j, ((P i).form j).natAbs ≤ N)
    {bits rest tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (coins : Draw.Covers w 0 bits)
    (chosen : (FreshAddressTapeCm.reader N M).read bits = some (.row (Q, r), rest))
    (pool : RetimedMainNoisePoolCm.poolRun σ (baseForm N n) Q r 1 rest = some (outs, tail))
    (nonempty : (AcceptedFieldArchiveCm.accepted outs.reverse).length = m + 1)
    (tables : ∀ payload, RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
          (AcceptedFieldArchiveCm.accepted outs.reverse) payload →
      Resident P F same a cert ok A (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload) L V)
    (fees : ∀ i, BitYProbeCount.fieldPrice N n A (F i) (a i) 220 V ≤ probeBudget)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H)
    (fuelVal : ℕ) (enough : Wave3GCompactProbeMount.cap N m L probeBudget H ≤ fuelVal) :
    m = 0 ∧
    ∃ (used probeBits : List Bool) (book : Option (LateUniformProbeFamily.Tuple P))
      (probeTail : List Bool) (y : T) (bookHead : T) (work : ℕ),
      probeBits = BitZFair.readPrefix fuelVal (Fair.drop used.length w) ∧
      (FreshProbeTapeCm.reader P ok).read probeBits = some (book, probeTail) ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs [y] ∧
      Draw.Covers w 0 (used ++ probeBits) ∧
      width bookHead ≤ bookHeadCap N n m A W ∧
      FreshSetupPhaseCm.block.Exec
        (FreshSetupPhaseCm.bank
          (AddressPoolCm.bank
            (ScanReader.waiting (FreshAddressTapeCm.header N M) [])
            (RetimedMainNoiseAddressCm.seed σ N n u) 1 [])
          (ProbeBookEntryCm.inputPrefix N n A) fuelVal)
        (FreshSetupPhaseCm.output (RetimedMainNoiseSlotCm.header σ N n Q r u)
          (ScanReader.state probeBits (Wave3GCompactProbeMount.encoded P book) false)
          (LiveSharedPoolCm.archiveRows [y] []))
        (used ++ probeBits) work ∧
      work ≤ bookPrepCap σ N n M m A D K W Q r u +
        Wave3GFixedPrefix.work Wave3GCompactProbeMount.program bookHead
          (Wave3GCompactProbeMount.visit N m L probeBudget H) fuelVal
          (Wave3GCompactProbeMount.limitWidth N m) := by
  have hpool : ∃ o, outs = [o] ∧ RetimedMainNoiseSlotCm.slotRun σ (baseForm N n) Q r rest = some (o, tail) := by
    unfold RetimedMainNoisePoolCm.poolRun at pool
    cases hs : RetimedMainNoiseSlotCm.slotRun (N := N) σ (baseForm N n) Q r rest with
    | none => simp [hs] at pool
    | some p =>
      obtain ⟨o, r'⟩ := p
      simp only [hs, Option.bind_some, RetimedMainNoisePoolCm.poolRun, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at pool
      obtain ⟨rfl, rfl⟩ := pool
      exact ⟨o, rfl, rfl⟩
  obtain ⟨o, rfl, hslot⟩ := hpool
  have hm_acc : ∃ acc, o = .row acc ∧ m = 0 := by
    cases o with
    | failed => simp [AcceptedFieldArchiveCm.accepted] at nonempty
    | factor _ _ => simp [AcceptedFieldArchiveCm.accepted] at nonempty
    | row acc =>
      simp only [List.reverse_singleton, AcceptedFieldArchiveCm.accepted, List.filterMap_cons,
        List.filterMap_nil, List.length_singleton] at nonempty
      exact ⟨acc, rfl, by omega⟩
  obtain ⟨acc, rfl, hm0⟩ := hm_acc
  refine ⟨hm0, ?_⟩
  obtain ⟨address, splitAddr, addrLen, addrRun⟩ :=
    RetimedMainNoiseAddressCm.mounted_address σ n 1 u chosen
  obtain ⟨drawn, y, splitSlot, drawnLen, record, yFits, slotRunExec⟩ :=
    RetimedMainNoiseSlotCm.slot_exec init left right calls fit hslot
  let h := RetimedMainNoiseSlotCm.header σ N n Q r u
  let initialArchive := LiveSharedPoolCm.archiveRows [y] []
  have firstLap := LiveSharedPoolCm.lap_exec h y 0 drawn [] slotRunExec
  have ready : LiveSharedPoolCm.idle h 1 [] (.inr none) ≠ [] := by
    simp [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored, Arena.tally]
  have poolTravel := (firstLap.travel (i := .inr none) ready).trans (Draw.Runs.refl _ _)
  have paidLap : LiveSharedPoolCm.stageFee h y drawn (RetimedMainNoiseSlotCm.price σ N n Q r 1 D K W u) + 2 ≤
      LiveSharedPoolCm.lapLimit h W (RetimedMainNoiseSlotCm.slotBits σ N n)
        (RetimedMainNoiseSlotCm.price σ N n Q r 1 D K W u) := by
    have encoded : (LiveSharedPoolCm.entry y).length ≤ W := by
      simpa only [LiveSharedPoolCm.entry, TreeIO.tape_len] using yFits
    have exactBits : (BitTape.bits drawn.reverse).length = drawn.length := by simp [BitTape.bits]
    unfold LiveSharedPoolCm.stageFee LiveSharedPoolCm.lapLimit
    omega
  have poolExec : LiveSharedPoolCm.block.Exec (LiveSharedPoolCm.idle h 1 [])
      (LiveSharedPoolCm.idle h 0 initialArchive) drawn
      (RetimedMainNoisePoolCm.price σ N n Q r 1 D K W 1 u) := by
    have htr : LiveSharedPoolCm.lap.Travel (.inr none) (LiveSharedPoolCm.idle h 1 [])
        (LiveSharedPoolCm.idle h 0 initialArchive) drawn
        (1 * LiveSharedPoolCm.lapLimit h W (RetimedMainNoiseSlotCm.slotBits σ N n)
          (RetimedMainNoiseSlotCm.price σ N n Q r 1 D K W u)) := by
      have heq : LiveSharedPoolCm.entry y ++ [] = initialArchive := by
        simp [initialArchive, LiveSharedPoolCm.archiveRows]
      rw [heq, List.append_nil] at poolTravel
      exact poolTravel.mono (by omega)
    exact htr.exit rfl
  let mid := AddressPoolCm.bank (Pair.setup [] [] [] (bin 1)) (ScanReader.buffer h []) 1 []
  let blank := LiveSharedPoolCm.idle h 1 []
  have wipe := Block.clear_exec (.inl .second : LiveSharedPoolCm.Tape) (m := mid) (s := blank)
    (a := bin 1) rfl rfl (by
      rintro (port | (_ | b)) other
      · cases port <;> first | rfl | exact (other rfl).elim
      · rfl
      · cases b <;> rfl)
  have ahead := wipe.draw.seq poolExec
  rw [List.nil_append] at ahead
  have nextAddr := Draw.Block.choose_yes (D := stop) (cond := flag) rfl ahead
  have mountedAddr := addrRun.seq nextAddr
  let inputPrefix := ProbeBookEntryCm.inputPrefix N n A
  let start := AddressPoolCm.bank (ScanReader.waiting (FreshAddressTapeCm.header N M) [])
    (RetimedMainNoiseAddressCm.seed σ N n u) 1 []
  let readyPool := LiveSharedPoolCm.idle h 0 initialArchive
  have first := addressLink.drawRun mountedAddr
    (m := FreshSetupPhaseCm.bank start inputPrefix fuelVal)
    (s := FreshSetupPhaseCm.bank readyPool inputPrefix fuelVal)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | b)) inactive
      · cases inactive
      · rfl
      · cases b <;> rfl)
  let payload := T.pair y.right.left .nil
  obtain ⟨mountExec0, payloadRel⟩ := single_accepted_payload A record
  have mountExec : AcceptedFieldArchiveCm.mount.Exec
      (state (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y])) true)
      (state (SharedProbeTablesCm.input N n m A payload) true)
      (TreeIO.bill AcceptedFieldArchiveCm.mountProgram
        (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y]))
        (SharedProbeTablesCm.input N n m A payload) true (AcceptedFieldArchiveCm.price 1 1)) := by
    rw [hm0]; exact mountExec0
  let probeHdr := FreshProbeTapeCm.header N m A
    (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload)
    (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  let bookHead := Wave3GCompactProbeMount.header N m A
    (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload)
    (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  let midBook := ProbeBookEntryCm.bank (state (SharedProbeTablesCm.input N n m A payload) true) [] []
  have projectRun := pairLink.subrun mountExec
    (m := ProbeBookEntryCm.bank (state (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y])) true) [] [])
    (s := midBook) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | b) unmatched
      · cases unmatched
      · cases b <;> rfl)
  have installRun := pairLink.subrun (SharedProbeTablesCm.install_exec N n m A payload)
    (m := midBook) (s := ProbeBookEntryCm.bank (state probeHdr true) [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | b) unmatched
      · cases unmatched
      · cases b <;> rfl)
  have wrapCall : Call wrapCode probeHdr (.pair (ScanReader.buffer probeHdr []) (.bit true)) 7 :=
    Call.body (((Within.literal.mk Within.arg).mk Within.literal).mono (by decide))
  have wrapped := pairLink.subrun (TreeIO.one wrapCall)
    (m := ProbeBookEntryCm.bank (state probeHdr true) [] [])
    (s := ProbeBookEntryCm.bank (ScanReader.waiting probeHdr []) [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | b) unmatched
      · cases unmatched
      · cases b <;> rfl)
  have branchRun := Rational.Branch.choose_yes
    (D := Order.Control.one (fun (_ : View ProbeBookEntryCm.Tape Cell) _ => .stay))
    (cond := pass) rfl (installRun.seq wrapped)
  have bookInstalled := ((ProbeBookEntryCm.begin_exec N n A ([y].map fun z => .pair z .nil)).seq projectRun).seq branchRun
  have res := tables payload (by simpa [AcceptedFieldArchiveCm.accepted] using payloadRel)
  let used := address ++ drawn
  let suffix := Fair.drop used.length w
  let probeBits := BitZFair.readPrefix fuelVal suffix
  obtain ⟨book, probeTail, seen, played, more⟩ :=
    MainFixedProbePaidCm.mounted P F same a cert ok A res fees source big (fun _ => degreeBound) coeff
      suffix fuelVal enough
  have wrap := extend_exec N m A fuelVal
    (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload)
    (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  have prefetched := wrap.draw.seq played
  rw [List.nil_append] at prefetched
  have probeRun := ProbeArchiveRunCm.with_probe bookInstalled prefetched
  have archiveEq : FieldArchiveDecodeCm.archive ([y].map fun z => .pair z .nil) = initialArchive := by
    simp [initialArchive, FieldArchiveDecodeCm.archive, LiveSharedPoolCm.archiveRows, LiveSharedPoolCm.entry]
  rw [archiveEq] at probeRun
  let reply := Wave3GCompactProbeMount.encoded P book
  let retained := FreshSetupPhaseCm.bank readyPool inputPrefix fuelVal initialArchive
  have save := Block.copy_exec (m := FreshSetupPhaseCm.bank readyPool inputPrefix fuelVal) (s := retained)
    (a := initialArchive) (.inl (.inr (some true)) : FreshSetupPhaseCm.Tape) (.inr none) (by decide)
    rfl rfl rfl (by
      rintro (_ | (_ | b)) other
      · rfl
      · exact (other rfl).elim
      · cases b <;> rfl)
  have later := probeLink.drawRun probeRun (m := retained)
    (s := FreshSetupPhaseCm.output h (ScanReader.state probeBits reply false) initialArchive)
    (by rintro ((i | b) | x); rfl; cases b <;> rfl; cases x; rfl)
    (by rintro ((i | b) | x); rfl; cases b <;> rfl; cases x; rfl)
    (by
      rintro ((i | (_ | b)) | (_ | extension)) inactive
      · cases inactive
      · rfl
      · cases b <;> first | rfl | cases inactive
      · rfl
      · cases extension <;> cases inactive)
  have probesRun := save.draw.seq later
  rw [List.nil_append] at probesRun
  have go := Draw.Block.choose_yes (D := skip) (cond := live) rfl probesRun
  have whole := first.seq go
  -- Width bounds
  have hyW : width y ≤ W := by
    have := yFits
    rw [TreeIO.pair_width, TreeIO.nil_width] at this
    omega
  have hpayW : width payload ≤ W + 2 := by
    change width (.pair y.right.left .nil) ≤ W + 2
    rw [TreeIO.pair_width, TreeIO.nil_width]
    have h1 : width y.right.left ≤ width y := (width_left_le _).trans (width_right_le _)
    omega
  have hSigmaW : width (BitYSetup.σ N n n payload) ≤ 4 * N.size + 8 * n.size + (W + 2) + 20 := by
    unfold BitYSetup.σ
    have wN := Genus.width_num N
    have wn := Genus.width_num n
    simp only [TreeIO.pair_width]
    omega
  have hProbeHdrW : width probeHdr ≤ probeHdrCap N n m A W := by
    simp only [probeHdr, FreshProbeTapeCm.header, SharedProbeTablesCm.degrees,
      SharedProbeTablesCm.proposals, SharedProbeTablesCm.coeffs, SharedProbeTablesCm.sizes,
      TreeIO.pair_width]
    have wN := Genus.width_num N
    have wm := Genus.width_num m
    have wA := Genus.width_num A
    unfold probeHdrCap σTableConst
    omega
  have hBhW : width bookHead ≤ bookHeadCap N n m A W := by
    have wm := Genus.width_num m
    have hsub : width (SharedProbeTablesCm.sizes N n payload) ≤ width probeHdr := by
      simp only [probeHdr, FreshProbeTapeCm.header, TreeIO.pair_width]
      omega
    change width (.pair probeHdr (.pair (SharedProbeTablesCm.sizes N n payload) (num m))) ≤ bookHeadCap N n m A W
    simp only [TreeIO.pair_width]
    unfold bookHeadCap
    omega
  have hMountInW : width (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells [y])) ≤
      mountInCap N n A W := by
    simp only [AcceptedFieldArchiveCm.mountInput, AcceptedFieldArchiveCm.cells,
      FieldArchiveDecodeCm.listTree, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      TreeIO.pair_width, TreeIO.nil_width]
    have wN := Genus.width_num N
    have wn := Genus.width_num n
    have wA := Genus.width_num A
    unfold mountInCap
    omega
  have hSptInW : width (SharedProbeTablesCm.input N n m A payload) ≤ sptInCap N n m A W := by
    simp only [SharedProbeTablesCm.input, TreeIO.pair_width]
    have wN := Genus.width_num N
    have wn := Genus.width_num n
    have wm := Genus.width_num m
    have wA := Genus.width_num A
    unfold sptInCap
    omega
  have hBill1 := bill_le_pow AcceptedFieldArchiveCm.mountProgram _ _ true
    (AcceptedFieldArchiveCm.price 1 1) _ _ hMountInW hSptInW
  have hBill2 := bill_le_pow SharedProbeTablesCm.program _ _ true 100 _ _ hSptInW hProbeHdrW
  have hBufHdrW : width (ScanReader.buffer probeHdr []) ≤ probeHdrCap N n m A W + 5 := by
    simp only [ScanReader.buffer, List.reverse_nil, TreeIO.pair_width]
    have hb : width (T.bits []) = 1 := rfl
    omega
  have hBufBhW : width (ScanReader.buffer bookHead []) ≤ bookHeadCap N n m A W + 5 := by
    simp only [ScanReader.buffer, List.reverse_nil, TreeIO.pair_width]
    have hb : width (T.bits []) = 1 := rfl
    omega
  have hBill3 := bill_le_pow wrapCode _ _ true 7 _ _ hProbeHdrW hBufHdrW
  have hBill4 := bill_le_pow headerProgram _ _ true 40 _ _ hBufHdrW hBufBhW
  have hBookPrice : ProbeBookEntryCm.price N n A ([y].map fun z => .pair z .nil) ≤
      2 * (W + 2) + 1 + 1 + 1 + (2 * inputPrefix.length + 2) + 1 + 1 := by
    unfold ProbeBookEntryCm.price FieldArchiveDecodeCm.listTree
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.length_singleton,
      TreeIO.pair_width, TreeIO.nil_width]
    dsimp only [inputPrefix]
    have hy2 : width y + 2 ≤ W := by
      simpa only [TreeIO.pair_width, TreeIO.nil_width] using yFits
    omega
  have hArchLen : initialArchive.length ≤ W := by
    simpa only [initialArchive, LiveSharedPoolCm.archiveRows, List.reverse_singleton,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, LiveSharedPoolCm.entry, TreeIO.tape_len] using yFits
  have hAddrBits : (BitTape.bits address.reverse).length ≤ FreshAddressTapeCm.cap N M := by
    simpa only [BitTape.bits, List.length_map, List.length_reverse] using addrLen
  have splitAll : bits = used ++ tail := by
    rw [splitAddr, splitSlot, List.append_assoc]
  have prefixLaw : Draw.Covers w 0 used := by
    rw [splitAll] at coins
    exact (Draw.covers_append.mp coins).1
  have suffixLaw : Draw.Covers w (0 + used.length) probeBits := by
    simpa only [Nat.add_zero, Nat.zero_add] using (Fair.covers_drop _ _ _ _).mp more
  refine ⟨used, probeBits, book, probeTail, y, bookHead, _,
    rfl, seen, .cons record .nil, Draw.covers_append.mpr ⟨prefixLaw, suffixLaw⟩, hBhW, whole, ?_⟩
  have hb1 : (bin 1).length = 1 := rfl
  unfold bookPrepCap AddressPoolCm.preparePrice
  simp only [TreeIO.tape_len, RetimedMainNoiseAddressCm.prepared]
  dsimp only [probeHdr, bookHead, inputPrefix, h] at hBill1 hBill2 hBill3 hBill4 hBookPrice ⊢
  omega

end Stage5Book

/-! ### Part 1, Assembly: `main_planned_setup_rate_bounded` (`Rate (15 / 8)`) -/

section MainPlannedSetupRate

open FreshSetupEntryCm (bank blank)
open FreshSetupBootCm (configured)
open PlannedCompactSetupCm (index store)
open ScheduledCompactSetupCm (begin)
open private wrapCode from ProbeBookEntryCm
open private headerProgram from CompactProbeArchiveCm

private theorem fresh_address_price_rate {X : ℕ → Type} (q : ∀ N, X N → Query)
    (sameN : ∀ N x, (q N x).N = N) :
    Rate 0 (fun N x => FreshAddressTapeCm.price (q N x).N (height (q N x))) := by
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [sameN] using (Rate.bits (X := X))
  have hBits : Rate 0 (fun N (x : X N) => (height (q N x)).size) :=
    nBits.mono (Eventually.of_forall fun N x => Nat.size_le_size (height_le_N (ProbePlanNumbersCm.geometry (q N x))))
  have hdrW : Rate 0 (fun N (x : X N) => width (FreshAddressTapeCm.header (q N x).N (height (q N x)))) :=
    pair_width_rate (num_width_rate nBits)
      (pair_width_rate (num_width_rate hBits)
        (pair_width_rate (num_width_rate (nBits.pow 3).size) (num_width_rate (nBits.pow 2).size)))
  have visRate : Rate 0 (fun N (x : X N) => FreshAddressTapeCm.visit (q N x).N (height (q N x))) := by
    unfold FreshAddressTapeCm.visit BitYAffine.cost BitYAffine.price
    have qRate := (Rate.c BitYAffine.C).left ((hBits.add (Rate.c 1)).pow 8)
    exact ((((((nBits.add hBits).add (nBits.pow 3)).add (nBits.pow 2)).add qRate).add
      (Rate.c 2)).pow BitYAffine.exponent).add (Rate.c 130)
  have capRate : Rate 0 (fun N (x : X N) => FreshAddressTapeCm.cap (q N x).N (height (q N x))) := by
    apply ((nBits.pow 4).add (nBits.pow 3)).mono
    exact Eventually.of_forall fun N x =>
      PhysicalRationalBits.bitCap_bound (height_le_N (ProbePlanNumbersCm.geometry (q N x)))
  have repRate : Rate 0 (fun N (x : X N) => FreshAddressTapeCm.replyWidth (q N x).N (height (q N x))) := by
    unfold FreshAddressTapeCm.replyWidth
    exact ((((Rate.c 4).left capRate).add ((Rate.c 8).left hBits)).add ((Rate.c 4).left nBits)).add (Rate.c 50)
  exact BitTape.Private.Observe.rate FreshAddressTapeCm.program hdrW visRate capRate repRate

private theorem retimed_slot_price_rate {X : ℕ → Type} (q : ∀ N, X N → Query)
    (B : ℚ) (a b : ℕ) (positive : 0 < b) (floor : B = ScheduledThresholdCm.coefficient a b)
    (Q r W : Cost X)
    (sameN : ∀ N x, (q N x).N = N)
    (wRate : Rate 0 W)
    (qBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, Q N x ≤ height (q N x))
    (rBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, r N x ≤ height (q N x)) :
    Rate 0 (fun N x =>
      RetimedMainNoisePoolCm.price (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x)) (Q N x) (r N x) 1
        (initCost (q N x).N (degree (q N x)) (Q N x) (r N x))
        (fee (q N x).N (degree (q N x)) (Q N x) (r N x) + 60) (W N x) 1
        (WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x)))) := by
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [sameN] using (Rate.bits (X := X))
  have degRate := degree_rate q sameN
  have hBits : Rate 0 (fun N (x : X N) => (height (q N x)).size) :=
    nBits.mono (Eventually.of_forall fun N x => Nat.size_le_size (height_le_N (ProbePlanNumbersCm.geometry (q N x))))
  have qBits : Rate 0 (fun N (x : X N) => (Q N x).size) :=
    hBits.mono (qBound.mono fun N h x => Nat.size_le_size (h x))
  have rBits : Rate 0 (fun N (x : X N) => (r N x).size) :=
    hBits.mono (rBound.mono fun N h x => Nat.size_le_size (h x))
  have sigBits : Rate 0 (fun N (x : X N) => (RetimedMainExactSetupCm.sigma (q N x).N B).size) := by
    simpa only [RetimedMainExactSetupCm.sigma, sameN] using (sigma_size_rate (X := X) a b positive B floor)
  let uFn (N : ℕ) (x : X N) :=
    WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x))
  have payW : Rate 0 (fun N (x : X N) =>
      width (FreshSetupPacketCm.payload (q N x).N (degree (q N x)) (height (q N x)) 1 (uFn N x))) := by
    simpa only [uFn, sameN] using
      (WideActualFreshSetupGeometryCm.rate (X := X) (n := fun N x => degree (q N x))
        (M := fun N x => height (q N x)) degRate hBits)
  have uW : Rate 0 (fun N x => width (uFn N x)) :=
    payW.mono (Eventually.of_forall fun N x => by
      unfold FreshSetupPacketCm.payload AddressPoolCm.seed
      exact (width_pair_right _ _).trans ((width_pair_right _ _).trans ((width_pair_right _ _).trans
        ((width_pair_right _ _).trans ((width_pair_left _ _).trans (width_pair_right _ _))))))
  have headValW : Rate 0 (fun N x => width (BitYSetup.Field.headValue (Q N x) (r N x))) := by
    unfold BitYSetup.Field.headValue BitYSetup.Field.Guard.pass
    exact pair_width_rate (Rate.c (width (.tag 1)))
      (pair_width_rate (pair_width_rate (num_width_rate qBits) (num_width_rate rBits)) (Rate.c (width .nil)))
  have hdrW : Rate 0 (fun N x =>
      width (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x)) (Q N x) (r N x) (uFn N x))) := by
    unfold RetimedMainNoiseSlotCm.header
    have settingsW := pair_width_rate (pair_width_rate (num_width_rate sigBits) (num_width_rate nBits.size))
      (num_width_rate (nBits.pow 24).size)
    exact pair_width_rate settingsW
      (pair_width_rate (num_width_rate (degRate.add (Rate.c 2)).size)
        (pair_width_rate (num_width_rate nBits)
          (pair_width_rate (num_width_rate degRate.size) (pair_width_rate uW headValW))))
  have vecFee : Rate 0 (fun N x =>
      BitYGaussian.vectorFee (RetimedMainExactSetupCm.sigma (q N x).N B) (q N x).N.size (degree (q N x) + 2)) := by
    unfold BitYGaussian.vectorFee BitYGaussian.each BitYGaussian.scalarFee BitYGaussian.per BitYGaussian.trialFee
    have tFee := ((sigBits.add nBits).add (Rate.c 2)).pow (BitYSeed.exp BitYGaussian.uniform)
    have kRate := nBits.pow 24
    have sFee := (kRate.left ((tFee.add ((Rate.c 15).left kRate.size)).add (Rate.c 90))).add (Rate.c 15)
    exact ((degRate.add (Rate.c 2)).left ((sFee.add ((Rate.c 15).left (degRate.add (Rate.c 2)).size)).add (Rate.c 105))).add (Rate.c 15)
  have chargeRate : Rate 0 (fun N x =>
      BitYSetup.Field.charge (q N x).N (degree (q N x)) (Q N x) (r N x) 1
        (initCost (q N x).N (degree (q N x)) (Q N x) (r N x))
        (fee (q N x).N (degree (q N x)) (Q N x) (r N x) + 60)
        (BitYSetup.Field.allBits (q N x).N (degree (q N x)) (Q N x) (r N x)
          (RetimedMainExactSetupCm.sigma (q N x).N B))) := by
    obtain ⟨p1, hp1⟩ := BitYSetup.Field.uniform
    obtain ⟨p2, hp2⟩ := BitYBaseCalls.total p1
    have baseW : Rate 0 (fun N x => (q N x).N.size + degree (q N x) + (height (q N x)).size +
        (RetimedMainExactSetupCm.sigma (q N x).N B).size) :=
      ((nBits.add degRate).add hBits).add sigBits
    apply ((baseW.add (Rate.c 2)).pow p2).mono
    filter_upwards [qBound, rBound] with N hQ hR
    intro x
    let rec1 : BitYSetup.Field.Record :=
      ⟨(q N x).N, degree (q N x), height (q N x), RetimedMainExactSetupCm.sigma (q N x).N B,
        Q N x, r N x, 1, initCost (q N x).N (degree (q N x)) (Q N x) (r N x),
        fee (q N x).N (degree (q N x)) (Q N x) (r N x) + 60, hQ x, hR x⟩
    have c1 : BitYSetup.Field.fee rec1 ≤ (BitYSetup.Field.size rec1 + 2) ^ p1 :=
      (Nat.le_add_right _ _).trans (hp1 rec1)
    have c2 := hp2 rec1
    exact c1.trans c2
  have visRate : Rate 0 (fun N x =>
      RetimedMainNoiseSlotCm.visit (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x)) (Q N x) (r N x) 1
        (initCost (q N x).N (degree (q N x)) (Q N x) (r N x))
        (fee (q N x).N (degree (q N x)) (Q N x) (r N x) + 60)) :=
    (vecFee.add chargeRate).add (Rate.c 100)
  have slotBitsRate : Rate 0 (fun N x =>
      RetimedMainNoiseSlotCm.slotBits (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x))) := by
    unfold RetimedMainNoiseSlotCm.slotBits BitYGaussian.cap RoughDyadicCoefficientCursor.rankWidth
      DyadicCoefficientDraw.bits FiniteGaussianCost.radius
    have rBits' : Rate 0 (fun N x => (2 * (RetimedMainExactSetupCm.sigma (q N x).N B * (q N x).N.size ^ 10)).size) := by
      apply ((sigBits.add (nBits.pow 10).size).add (Rate.c 2)).mono
      exact Eventually.of_forall fun N x => by
        have h1 := BitYArithmetic.size_mul 2 (RetimedMainExactSetupCm.sigma (q N x).N B * (q N x).N.size ^ 10)
        have h2 := BitYArithmetic.size_mul (RetimedMainExactSetupCm.sigma (q N x).N B) ((q N x).N.size ^ 10)
        have h3 : (2 : ℕ).size = 2 := by decide
        omega
    exact (degRate.add (Rate.c 2)).left ((nBits.pow 24).left (rBits'.add ((Rate.c 16).left (nBits.pow 12))))
  have slotPrice := BitTape.Private.Observe.rate RetimedMainNoiseSlotCm.program hdrW visRate slotBitsRate wRate
  have bufW : Rate 0 (fun N x =>
      (tape (ScanReader.buffer (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x)) (Q N x) (r N x) (uFn N x)) [])).length) := by
    simp only [TreeIO.tape_len, ScanReader.buffer, List.reverse_nil, TreeIO.pair_width]
    exact ((Rate.c (width (.bits []))).add hdrW).add (Rate.c 1)
  unfold RetimedMainNoisePoolCm.price LiveSharedPoolCm.lapLimit RetimedMainNoiseSlotCm.price
  simpa only [one_mul, uFn] using
    (((((((Rate.c 3).left bufW).add ((Rate.c 2).left wRate)).add slotBitsRate).add slotPrice).add (Rate.c 30)).add (Rate.c 1))

private theorem book_prep_cap_rate {X : ℕ → Type} (q : ∀ N, X N → Query)
    (B : ℚ) (a b : ℕ) (positive : 0 < b) (floor : B = ScheduledThresholdCm.coefficient a b)
    (Q r W m : Cost X)
    (sameN : ∀ N x, (q N x).N = N)
    (wRate : Rate 0 W)
    (mRate0 : Rate 0 m)
    (qBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, Q N x ≤ height (q N x))
    (rBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, r N x ≤ height (q N x)) :
    Rate 0 (fun N x =>
      bookHeadCap (q N x).N (degree (q N x)) (m N x) (probes (q N x)) (W N x)) ∧
    Rate 0 (fun N x =>
      bookPrepCap (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x)) (height (q N x)) (m N x) (probes (q N x))
        (initCost (q N x).N (degree (q N x)) (Q N x) (r N x))
        (fee (q N x).N (degree (q N x)) (Q N x) (r N x) + 60)
        (W N x) (Q N x) (r N x)
        (WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x)))) := by
  let uFn (N : ℕ) (x : X N) :=
    WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x))
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [sameN] using (Rate.bits (X := X))
  have degRate := degree_rate q sameN
  have hBits : Rate 0 (fun N (x : X N) => (height (q N x)).size) :=
    nBits.mono (Eventually.of_forall fun N x => Nat.size_le_size (height_le_N (ProbePlanNumbersCm.geometry (q N x))))
  have qBits : Rate 0 (fun N (x : X N) => (Q N x).size) :=
    hBits.mono (qBound.mono fun N h x => Nat.size_le_size (h x))
  have rBits : Rate 0 (fun N (x : X N) => (r N x).size) :=
    hBits.mono (rBound.mono fun N h x => Nat.size_le_size (h x))
  have aBits : Rate 0 (fun N (x : X N) => (probes (q N x)).size) := Rate.c (1 : ℕ).size
  have probeHdrCapRate : Rate 0 (fun N x =>
      probeHdrCap (q N x).N (degree (q N x)) (m N x) (probes (q N x)) (W N x)) := by
    unfold probeHdrCap
    exact ((((((Rate.c 4).left nBits).add ((Rate.c 4).left mRate0.size)).add ((Rate.c 4).left aBits)).add
      ((Rate.c 4).left (((((Rate.c 4).left nBits).add ((Rate.c 8).left degRate.size)).add
        (wRate.add (Rate.c 2))).add (Rate.c 20)))).add (Rate.c σTableConst)).add (Rate.c 40)
  have bookHeadCapRate : Rate 0 (fun N x =>
      bookHeadCap (q N x).N (degree (q N x)) (m N x) (probes (q N x)) (W N x)) := by
    unfold bookHeadCap
    exact (((Rate.c 2).left probeHdrCapRate).add ((Rate.c 4).left mRate0.size)).add (Rate.c 20)
  have mountInCapRate : Rate 0 (fun N x =>
      mountInCap (q N x).N (degree (q N x)) (probes (q N x)) (W N x)) := by
    unfold mountInCap
    exact (((((Rate.c 4).left nBits).add ((Rate.c 4).left degRate.size)).add
      ((Rate.c 4).left aBits)).add wRate).add (Rate.c 20)
  have sptInCapRate : Rate 0 (fun N x =>
      sptInCap (q N x).N (degree (q N x)) (m N x) (probes (q N x)) (W N x)) := by
    unfold sptInCap
    exact ((((((Rate.c 4).left nBits).add ((Rate.c 4).left degRate.size)).add
      ((Rate.c 4).left mRate0.size)).add ((Rate.c 4).left aBits)).add (wRate.add (Rate.c 2))).add (Rate.c 20)
  have addrCapRate : Rate 0 (fun N (x : X N) => FreshAddressTapeCm.cap (q N x).N (height (q N x))) := by
    apply ((nBits.pow 4).add (nBits.pow 3)).mono
    exact Eventually.of_forall fun N x =>
      PhysicalRationalBits.bitCap_bound (height_le_N (ProbePlanNumbersCm.geometry (q N x)))
  have ansW : Rate 0 (fun N (x : X N) =>
      width (FreshAddressTapeCm.answer (.row (Q N x, r N x) : Outcome (q N x).N (ℕ × ℕ)))) := by
    unfold FreshAddressTapeCm.answer BitYAffine.encode BitYAffine.done BitYSetup.Field.Guard.pass
    exact pair_width_rate
      (pair_width_rate
        (pair_width_rate (Rate.c (width (.tag 1)))
          (pair_width_rate (pair_width_rate (num_width_rate qBits) (num_width_rate rBits)) (Rate.c (width .nil))))
        (Rate.c (width (T.bits []))))
      (Rate.c (width .nil))
  have sigBits : Rate 0 (fun N (x : X N) => (RetimedMainExactSetupCm.sigma (q N x).N B).size) := by
    simpa only [RetimedMainExactSetupCm.sigma, sameN] using (sigma_size_rate (X := X) a b positive B floor)
  have payW : Rate 0 (fun N (x : X N) =>
      width (FreshSetupPacketCm.payload (q N x).N (degree (q N x)) (height (q N x)) 1 (uFn N x))) := by
    simpa only [uFn, sameN] using
      (WideActualFreshSetupGeometryCm.rate (X := X) (n := fun N x => degree (q N x))
        (M := fun N x => height (q N x)) degRate hBits)
  have uW : Rate 0 (fun N x => width (uFn N x)) :=
    payW.mono (Eventually.of_forall fun N x => by
      unfold FreshSetupPacketCm.payload AddressPoolCm.seed
      exact (width_pair_right _ _).trans ((width_pair_right _ _).trans ((width_pair_right _ _).trans
        ((width_pair_right _ _).trans ((width_pair_left _ _).trans (width_pair_right _ _))))))
  have settingsW : Rate 0 (fun N x =>
      width (BitYGaussian.settings (RetimedMainExactSetupCm.sigma (q N x).N B) (q N x).N.size)) :=
    pair_width_rate (pair_width_rate (num_width_rate sigBits) (num_width_rate nBits.size))
      (num_width_rate (nBits.pow 24).size)
  have seedW : Rate 0 (fun N x =>
      width (RetimedMainNoiseAddressCm.seed (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x)) (uFn N x))) :=
    pair_width_rate settingsW
      (pair_width_rate (num_width_rate (degRate.add (Rate.c 2)).size)
        (pair_width_rate (num_width_rate nBits) (pair_width_rate (num_width_rate degRate.size) uW)))
  have headValW : Rate 0 (fun N x => width (BitYSetup.Field.headValue (Q N x) (r N x))) := by
    unfold BitYSetup.Field.headValue BitYSetup.Field.Guard.pass
    exact pair_width_rate (Rate.c (width (.tag 1)))
      (pair_width_rate (pair_width_rate (num_width_rate qBits) (num_width_rate rBits)) (Rate.c (width .nil)))
  have hSlotW : Rate 0 (fun N x =>
      width (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x)) (Q N x) (r N x) (uFn N x))) :=
    pair_width_rate settingsW
      (pair_width_rate (num_width_rate (degRate.add (Rate.c 2)).size)
        (pair_width_rate (num_width_rate nBits)
          (pair_width_rate (num_width_rate degRate.size) (pair_width_rate uW headValW))))
  have layoutBill := bill_rate AddressPoolCm.layout
    (fun N x => .pair (FreshAddressTapeCm.answer (.row (Q N x, r N x) : Outcome (q N x).N (ℕ × ℕ)))
      (RetimedMainNoiseAddressCm.seed (RetimedMainExactSetupCm.sigma (q N x).N B)
        (q N x).N (degree (q N x)) (uFn N x)))
    (fun N x => ScanReader.buffer (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma (q N x).N B)
      (q N x).N (degree (q N x)) (Q N x) (r N x) (uFn N x)) []) (fun _ _ => true) (fun _ _ => 90)
    (pair_width_rate ansW seedW) (pair_width_rate (Rate.c (width (.bits []))) hSlotW) (Rate.c 90)
  have prepLenRate : Rate 0 (fun N (x : X N) =>
      (ProbeBookEntryCm.inputPrefix (q N x).N (degree (q N x)) (probes (q N x))).length) := by
    simp only [ProbeBookEntryCm.inputPrefix, List.length_append, List.length_singleton, TreeIO.tape_len]
    exact (((((Rate.c 1).add (num_width_rate nBits)).add (Rate.c 1)).add (num_width_rate degRate.size)).add
      (Rate.c 1)).add (num_width_rate aBits)
  refine ⟨bookHeadCapRate, ?_⟩
  have p1 := fresh_address_price_rate q sameN
  have p2 := (((((addrCapRate.add (Rate.c 2)).add (Rate.c 1)).add
    (((Rate.c 2).left ansW).add (Rate.c 2))).add (Rate.c 3)).add layoutBill)
  have p3 := ((Rate.c 4).add (retimed_slot_price_rate q B a b positive floor Q r W sameN wRate qBound rBound)).add (Rate.c 2)
  have p4 := ((Rate.c 3).left wRate).add (Rate.c 4)
  have p5 := (((((Rate.c 2).left (wRate.add (Rate.c 2))).add (Rate.c 3)).add
    (((Rate.c 2).left prepLenRate).add (Rate.c 2))).add (Rate.c 2))
  have p6 := ((((mountInCapRate.add sptInCapRate).add (Rate.c (AcceptedFieldArchiveCm.price 1 1))).add (Rate.c 2)).pow
    (TreeIO.each AcceptedFieldArchiveCm.mountProgram).choose)
  have p7 := ((((sptInCapRate.add probeHdrCapRate).add (Rate.c 100)).add (Rate.c 2)).pow
    (TreeIO.each SharedProbeTablesCm.program).choose)
  have p8 := ((((probeHdrCapRate.add (probeHdrCapRate.add (Rate.c 5))).add (Rate.c 7)).add (Rate.c 2)).pow
    (TreeIO.each wrapCode).choose)
  have p9 := (((((probeHdrCapRate.add (Rate.c 5)).add (bookHeadCapRate.add (Rate.c 5))).add (Rate.c 40)).add (Rate.c 2)).pow
    (TreeIO.each headerProgram).choose)
  apply (((((((((p1.add p2).add p3).add p4).add p5).add p6).add p7).add p8).add p9).add (Rate.c 30)).mono
  exact Eventually.of_forall fun N x => by
    dsimp only [bookPrepCap, uFn]
    omega

end MainPlannedSetupRate

section MainPlannedSetupFinal

open FreshSetupEntryCm (bank blank)
open FreshSetupBootCm (configured)
open PlannedCompactSetupCm (index store)
open ScheduledCompactSetupCm (begin)
open private entry probes setup from PlannedCompactSetupCm
open private setupLink from FreshSetupEntryCm

private theorem setup_subrun_eq {N j cut n h A fl : ℕ} {planTree : T}
    {pub2 : Store Compact.Stack Cell} {ph2 : Store FreshSetupPhaseCm.Tape Cell}
    {mid used saved : List Cell} {fin : Store ProbeSourceMountCm.Port Cell} {work : ℕ}
    (hplan : planTree = SetupFromGeometryCm.packet N n h 1)
    (exec : SetupFromGeometryCm.block.Exec
      (bank (configured N j cut (SetupFromGeometryCm.packet N n h 1))
        (blank (ProbeBookEntryCm.inputPrefix N n A) fl) [] [])
      (bank pub2 ph2 mid used) work) :
    (setup.subcall SetupFromGeometryCm.block).Exec
      (store (bank (configured N j cut planTree)
        (blank (ProbeBookEntryCm.inputPrefix N n A) fl) [] []) saved fin)
      (store (bank pub2 ph2 mid used) saved fin) work := by
  subst hplan
  exact setup.subrun exec (fun _ => rfl) (fun _ => rfl) (by
    rintro (_ | (u' | p)) fail
    · cases fail
    · cases u'; rfl
    · cases p <;> rfl)

private theorem seedReplace_readyBank (pub : Store Compact.Stack Cell) (N n h fields A fl : ℕ)
    (B : ℚ) (built : T) (mid used saved : List Cell) (fin : Store ProbeSourceMountCm.Port Cell) :
    let u := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
    MainCofinalNoiseMountCm.seedReplace
      (store (bank pub (SetupFromGeometryCm.readyBank N n h fields A fl built) mid used) saved fin)
      (Wave3GPrivateTenMainInputs.sigma N B) N n u =
    store (bank pub (RetimedMainExactSetupCm.readyBank N n h fields A fl B built) mid used) saved fin := by
  intro u
  funext i
  unfold MainCofinalNoiseMountCm.seedReplace MainCofinalNoiseMountCm.replace
  by_cases hi : i = MainCofinalNoiseMountCm.phasePort RetimedMainNoiseInstallCm.seedPort
  · rw [ite_eq_left hi, hi]
    dsimp only [store, bank, RetimedMainExactSetupCm.readyBank, FreshSetupPhaseCm.bank,
      AddressPoolCm.bank, MainCofinalNoiseMountCm.phasePort, RetimedMainNoiseInstallCm.seedPort]
    rfl
  · rw [ite_eq_right hi]
    rcases i with (((i | ((p | (_ | (_ | _))) | (_ | (_ | _)))) | (_ | _)) | (_ | z))
    case inr.inr =>
      cases z <;> simp only [store]
    all_goals
      first
      | exact (hi rfl).elim
      | simp only [store, bank, SetupFromGeometryCm.readyBank, RetimedMainExactSetupCm.readyBank,
          FreshSetupPhaseCm.bank, AddressPoolCm.bank]

set_option linter.constructorNameAsVariable false in
/-- Pointwise assembly of `RetimedMainPlannedSetupCm.block` on
`ScheduledCompactSetupCm.begin q padding` with `fields q = 1`. -/
private theorem main_planned_setup_pointwise (q : Query) [NeZero q.N]
    (padding a b : ℕ) (positive : 0 < b) (B : ℚ) (floor : B = ScheduledThresholdCm.coefficient a b)
    (restPlan : T) (rates : q.tail.right.left = .pair (num a) (.pair (num b) restPlan))
    (oneField : fields q = 1)
    {Q r W L V probeBudget H m : ℕ} (w : Stream)
    (P : FieldSlot m → Proposal q.N (degree q))
    (F : FieldSlot m → FieldIncidences.Form (degree q + 2))
    (same : ∀ i, F i = (P i).form)
    (nums : FieldSlot m → ProbeNumbers)
    (cert : ∀ i, nums i = numbers (P i) (LateUniformProbeFamily.width q.N))
    (ok : Correct)
    (big : 64 ≤ q.N.size) (dimension : 2 * (degree q + 2) ≤ q.N.size)
    (coeff : ∀ i j, ((P i).form j).natAbs ≤ q.N)
    (fit : ∀ built, Coefficients q.N (degree q) built →
      RetimedMainNoiseSlotCm.ReplyFits (RetimedMainExactSetupCm.sigma q.N B) q.N (degree q) Q r
        (RetimedMainCofinalResumeCm.probes q) (initCost q.N (degree q) Q r) (fee q.N (degree q) Q r + 60)
        (.pair (.lam initBody) (FreshSeedMountCm.config (degree q) built)) W)
    {bits rest tail : List Bool} {outs : List (Outcome q.N (Accepted (degree q)))}
    (cover : Draw.Covers w 0 bits)
    (address : (FreshAddressTapeCm.reader q.N (height q)).read bits = some (.row (Q, r), rest))
    (pool : RetimedMainNoisePoolCm.poolRun (RetimedMainExactSetupCm.sigma q.N B)
        (baseForm q.N (degree q)) Q r (fields q) rest = some (outs, tail))
    (nonempty : (AcceptedFieldArchiveCm.accepted outs.reverse).length = m + 1)
    (tables : ∀ payload, RL (PricedRow (degree q) (BitYProbeCount.access (degree q + 3) + 20))
        (AcceptedFieldArchiveCm.accepted outs.reverse) payload →
      Resident P F same nums cert ok (RetimedMainCofinalResumeCm.probes q)
        (SharedProbeTablesCm.degrees q.N (degree q) payload)
        (SharedProbeTablesCm.proposals q.N (degree q) payload)
        (SharedProbeTablesCm.coeffs q.N (degree q) payload)
        (SharedProbeTablesCm.sizes q.N (degree q) payload) L V)
    (fees : ∀ i, BitYProbeCount.fieldPrice q.N (degree q) (RetimedMainCofinalResumeCm.probes q) (F i) (nums i) 220 V ≤ probeBudget)
    (source : ∀ i, BitProbePaidCursor.fieldCap (RetimedMainCofinalResumeCm.probes q) q.N (F i) (nums i) ≤ H)
    (enough : Wave3GCompactProbeMount.cap q.N m L probeBudget H ≤ fuel q) :
    let u := WideActualFreshSetupGeometryCm.closure q.N (degree q) (height q)
    let j := ScheduledNativeClockCm.packedIndex (index q padding) q.N
    m = 0 ∧
    ∃ (bh : T) (state : Store PlannedCompactSetupCm.Core Cell)
      (phase : Store FreshSetupPhaseCm.Tape Cell) (coins : List Bool) (work : ℕ),
      width bh ≤ bookHeadCap q.N (degree q) m (RetimedMainCofinalResumeCm.probes q) W ∧
      work ≤
        ((((enumeratedFreshNumericPrice q.N q.positive q.knobs (ProbePlanNumbersCm.rest q) padding j + 1 +
            probeSourceMountPrice q) + 1 +
            WideCanonicalSetupFromGeometryCm.price q.N (degree q) (height q) 1) + 1 +
            mainCofinalTailNoiseMountPrice q B (degree q) u a b positive) + 1) +
        bookPrepCap (RetimedMainExactSetupCm.sigma q.N B) q.N (degree q) (height q) m
          (RetimedMainCofinalResumeCm.probes q)
          (initCost q.N (degree q) Q r) (fee q.N (degree q) Q r + 60) W Q r u +
        Wave3GFixedPrefix.work Wave3GCompactProbeMount.program bh
          (Wave3GCompactProbeMount.visit q.N m L probeBudget H) (fuel q)
          (Wave3GCompactProbeMount.limitWidth q.N m) ∧
      RetimedMainPlannedSetupCm.block.Exec (begin q padding)
        (store state (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q)) coins work ∧
      (∀ i, state (.inl (.inr i)) = phase i) ∧
      Draw.Covers w 0 coins ∧
      reached q B Q r P ok outs w phase coins := by
  intro u j
  let k := index q padding
  let cut := ScheduledNativeClockCm.cutoff k q.N
  let A := RetimedMainCofinalResumeCm.probes q
  let fl := fuel q
  let n := degree q
  let h := height q
  let prep := ProbeBookEntryCm.inputPrefix q.N n A
  let publicState := configured q.N j cut (Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry q))
  let saved := ProbeSourceMountCm.saved q
  let emptyTape : Store ProbeSourceMountCm.Port Cell := fun _ => []
  let decoded := store (bank publicState (blank [] 0) [] []) saved emptyTape
  let mounted := store (bank publicState (blank prep fl) [] []) saved (ProbeSourceMountCm.finish q)
  have first := enumerated_fresh_numeric_exec q.N q.positive q.knobs (ProbePlanNumbersCm.rest q) padding cut cut
  have installed := entry.subrun first (m := begin q padding) (s := decoded)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by
      rintro (((_ | (_ | b')) | extra) | (_ | dst)) fail
      · cases fail
      · rfl
      · cases b' with
        | none => rfl
        | some b' => cases b' <;> rfl
      · cases extra <;> rfl
      · cases fail
      · cases dst <;> rfl)
  have numbers := probe_source_mount_exec q
  have ready := probes.subrun numbers (m := decoded) (s := mounted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((p | (a' | (_ | b'))) | extra) | (u' | dst)) i
      · cases p <;> rfl
      · rfl
      · rfl
      · cases b' <;> cases i
      · cases extra <;> rfl
      · cases u'; cases i
      · cases dst <;> first | rfl | cases i)
  obtain ⟨basis, initialized⟩ := WideCanonicalSetupFromGeometryCm.exec q.N j cut n h 1 A fl
  let built := WideLiteralFreshSeedCm.actual q.N n h
  let hdr := ScanReader.buffer (FreshAddressTapeCm.header q.N h) []
  let sd := AddressPoolCm.seed q.N n u
  let publicDone := configured q.N j cut (FreshSetupPacketCm.payload q.N n h 1 u) false
  let mid := tape (.pair hdr sd)
  let used1 := bin 1
  let previous := store (bank publicDone (SetupFromGeometryCm.readyBank q.N n h 1 A fl built) mid used1)
    saved (ProbeSourceMountCm.finish q)
  let wide := RetimedMainExactSetupCm.readyBank q.N n h 1 A fl B built
  let widened := store (bank publicDone wide mid used1) saved (ProbeSourceMountCm.finish q)
  have planEq : Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry q) = SetupFromGeometryCm.packet q.N n h 1 := by
    unfold Stage3NumericMountCm.plan SetupFromGeometryCm.packet
    have hf : Stage3NumericMountCm.fields (ProbePlanNumbersCm.geometry q) = 1 := oneField
    rw [hf]
    rfl
  have boot := setup_subrun_eq (saved := saved) (fin := ProbeSourceMountCm.finish q) planEq initialized
  have hba : SetupFromGeometryCm.block = AfterNumericSetupCm.block := rfl
  rw [hba] at boot
  have changed := main_cofinal_tail_noise_mount_exec q B n u previous a b positive floor restPlan
    rates rfl rfl rfl rfl rfl
  have outEq : MainCofinalNoiseMountCm.seedReplace previous (Wave3GPrivateTenMainInputs.sigma q.N B) q.N n u =
      widened :=
    seedReplace_readyBank publicDone q.N n h 1 A fl B built mid used1 saved (ProbeSourceMountCm.finish q)
  rw [outEq] at changed
  obtain ⟨initCb, middleCb, baseCb, leftCb, rightCb, chargedCb⟩ := FreshSeedMountCm.callbacks basis Q r
  have posA : 1 ≤ A := le_rfl
  have fit1 := replyFits_mono posA (fit built basis)
  have pool1 : RetimedMainNoisePoolCm.poolRun (RetimedMainExactSetupCm.sigma q.N B)
      (baseForm q.N n) Q r 1 rest = some (outs, tail) := by
    simpa only [oneField] using pool
  obtain ⟨hm0, usedBits, probeBits, book, probeTail, y, bh, bookWork,
    hpb, hread, hrows, hcovAll, hbhW, phaseRun, hbookWork⟩ :=
    retimed_main_cofinal_book_one_slot P F same nums cert ok w initCb leftCb rightCb chargedCb fit1
      big dimension coeff cover address pool1 nonempty tables fees source fl enough
  have opened := setupLink.drawRun phaseRun
    (m := bank publicDone wide mid used1)
    (s := bank publicDone _ mid used1)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b') fail
      · rfl
      · cases fail
      · cases b' <;> rfl)
  have sequel := setup.drawRun opened (m := widened)
    (s := store (bank publicDone _ mid used1) saved (ProbeSourceMountCm.finish q))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (u' | p)) fail
      · cases fail
      · cases u'; rfl
      · cases p <;> rfl)
  have fullExec := (((installed.seq ready).seq boot).seq changed).draw.seq sequel
  rw [List.nil_append] at fullExec
  refine ⟨hm0, bh, bank publicDone _ mid used1, _, usedBits ++ probeBits, _, hbhW, ?_,
    fullExec, fun _ => rfl, hcovAll,
    built, usedBits, probeBits, book, probeTail, [y], basis, rfl, hpb, hread, hrows, rfl⟩
  have hj : BitYBatch.pack (EnumeratedScheduleCm.index
      (EnumeratedFreshNumericCm.plan q.knobs (ProbePlanNumbersCm.rest q)) padding) cut = j := rfl
  have hu : T.pair (.lam initBody) (FreshSeedMountCm.config (degree q)
      (WideLiteralFreshSeedCm.actual q.N (degree q) (height q))) = u := rfl
  dsimp only [n, h, fl] at hbookWork ⊢
  rw [hj]
  rw [hu] at hbookWork
  omega

open scoped Classical in
set_option linter.constructorNameAsVariable false in
/-- Rate-bounded execution of `RetimedMainPlannedSetupCm.block` on
`ScheduledCompactSetupCm.begin (q N x) padding`: delivers an explicit fee
`feeCost : Cost X` with `Rate (15 / 8) feeCost` together with all postconditions
of `ScheduledRetimedMainCofinalResumeCm.exec`. -/
theorem main_planned_setup_rate_bounded {X : ℕ → Type}
    (q : ∀ N, X N → Query) [∀ N x, NeZero (q N x).N]
    (padding a b : ℕ) (positive : 0 < b) (B : ℚ) (floor : B = ScheduledThresholdCm.coefficient a b)
    (restPlan literal : T)
    (sameN : ∀ N x, (q N x).N = N)
    (rates : ∀ N x, (q N x).tail.right.left = .pair (num a) (.pair (num b) restPlan))
    (fixedPlan : ∀ N x, PlannedCompactSetupCm.schedulePlan (q N x) = literal)
    (oneField : ∀ N x, fields (q N x) = 1)
    {Q r W L V probeBudget H m : Cost X}
    (w : ∀ N, X N → Stream)
    (P : ∀ N (x : X N), FieldSlot (m N x) → Proposal (q N x).N (degree (q N x)))
    (F : ∀ N (x : X N), FieldSlot (m N x) → FieldIncidences.Form (degree (q N x) + 2))
    (same : ∀ N x i, F N x i = (P N x i).form)
    (nums : ∀ N (x : X N), FieldSlot (m N x) → ProbeNumbers)
    (cert : ∀ N x i, nums N x i = numbers (P N x i) (LateUniformProbeFamily.width (q N x).N))
    (ok : Correct)
    (bits rest tail : ∀ N, X N → List Bool)
    (outs : ∀ N (x : X N), List (Outcome (q N x).N (Accepted (degree (q N x)))))
    (wRate : Rate 0 W)
    (lRate : Rate (13 / 100) L)
    (bRate : Rate (49 / 100) probeBudget)
    (hRate : Rate (49 / 100) H)
    (big : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 64 ≤ (q N x).N.size)
    (dimension : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 2 * (degree (q N x) + 2) ≤ (q N x).N.size)
    (coeff : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i j, ((P N x i).form j).natAbs ≤ (q N x).N)
    (fit : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ built, Coefficients (q N x).N (degree (q N x)) built →
      RetimedMainNoiseSlotCm.ReplyFits (RetimedMainExactSetupCm.sigma (q N x).N B) (q N x).N (degree (q N x))
        (Q N x) (r N x) (RetimedMainCofinalResumeCm.probes (q N x))
        (initCost (q N x).N (degree (q N x)) (Q N x) (r N x))
        (fee (q N x).N (degree (q N x)) (Q N x) (r N x) + 60)
        (.pair (.lam initBody) (FreshSeedMountCm.config (degree (q N x)) built)) (W N x))
    (cover : ∀ᶠ N : ℕ in atTop, ∀ x : X N, Draw.Covers (w N x) 0 (bits N x))
    (address : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (FreshAddressTapeCm.reader (q N x).N (height (q N x))).read (bits N x) =
        some (.row (Q N x, r N x), rest N x))
    (pool : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      RetimedMainNoisePoolCm.poolRun (RetimedMainExactSetupCm.sigma (q N x).N B)
        (baseForm (q N x).N (degree (q N x))) (Q N x) (r N x) (fields (q N x)) (rest N x) =
        some (outs N x, tail N x))
    (nonempty : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (AcceptedFieldArchiveCm.accepted (outs N x).reverse).length = m N x + 1)
    (tables : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ∀ payload, RL (PricedRow (degree (q N x)) (BitYProbeCount.access (degree (q N x) + 3) + 20))
          (AcceptedFieldArchiveCm.accepted (outs N x).reverse) payload →
        Resident (P N x) (F N x) (same N x) (nums N x) (cert N x) ok (RetimedMainCofinalResumeCm.probes (q N x))
          (SharedProbeTablesCm.degrees (q N x).N (degree (q N x)) payload)
          (SharedProbeTablesCm.proposals (q N x).N (degree (q N x)) payload)
          (SharedProbeTablesCm.coeffs (q N x).N (degree (q N x)) payload)
          (SharedProbeTablesCm.sizes (q N x).N (degree (q N x)) payload) (L N x) (V N x))
    (fees : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ∀ i, BitYProbeCount.fieldPrice (q N x).N (degree (q N x)) (RetimedMainCofinalResumeCm.probes (q N x))
        (F N x i) (nums N x i) 220 (V N x) ≤ probeBudget N x)
    (source : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ∀ i, BitProbePaidCursor.fieldCap (RetimedMainCofinalResumeCm.probes (q N x)) (q N x).N (F N x i) (nums N x i) ≤ H N x)
    (enough : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Wave3GCompactProbeMount.cap (q N x).N (m N x) (L N x) (probeBudget N x) (H N x) ≤ fuel (q N x)) :
    ∃ feeCost : Cost X, Rate (15 / 8) feeCost ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : X N,
        ∃ (state : Store PlannedCompactSetupCm.Core Cell)
          (phase : Store FreshSetupPhaseCm.Tape Cell)
          (coins : List Bool),
          RetimedMainPlannedSetupCm.block.Exec (begin (q N x) padding)
            (store state (ProbeSourceMountCm.saved (q N x)) (ProbeSourceMountCm.finish (q N x)))
            coins (feeCost N x) ∧
          (∀ i, state (.inl (.inr i)) = phase i) ∧
          Draw.Covers (w N x) 0 coins ∧
          reached (q N x) B (Q N x) (r N x) (P N x) ok (outs N x) (w N x) phase coins := by
  let uFn (N : ℕ) (x : X N) :=
    WideActualFreshSetupGeometryCm.closure (q N x).N (degree (q N x)) (height (q N x))
  let prefixCap (N : ℕ) (x : X N) : ℕ :=
    let j := ScheduledNativeClockCm.packedIndex (index (q N x) padding) (q N x).N
    (((enumeratedFreshNumericPrice (q N x).N (q N x).positive (q N x).knobs
        (ProbePlanNumbersCm.rest (q N x)) padding j + 1 +
      probeSourceMountPrice (q N x)) + 1 +
      WideCanonicalSetupFromGeometryCm.price (q N x).N (degree (q N x)) (height (q N x)) 1) + 1 +
      mainCofinalTailNoiseMountPrice (q N x) B (degree (q N x)) (uFn N x) a b positive) + 1
  let prepCap (N : ℕ) (x : X N) : ℕ :=
    bookPrepCap (RetimedMainExactSetupCm.sigma (q N x).N B)
      (q N x).N (degree (q N x)) (height (q N x)) (m N x) (RetimedMainCofinalResumeCm.probes (q N x))
      (initCost (q N x).N (degree (q N x)) (Q N x) (r N x))
      (fee (q N x).N (degree (q N x)) (Q N x) (r N x) + 60)
      (W N x) (Q N x) (r N x) (uFn N x)
  let Good (N : ℕ) (x : X N) (bh : T) : Prop :=
    width bh ≤ bookHeadCap (q N x).N (degree (q N x)) (m N x) (RetimedMainCofinalResumeCm.probes (q N x)) (W N x) ∧
    ∃ (state : Store PlannedCompactSetupCm.Core Cell)
      (phase : Store FreshSetupPhaseCm.Tape Cell)
      (coins : List Bool) (work : ℕ),
      work ≤ prefixCap N x + prepCap N x +
        Wave3GFixedPrefix.work Wave3GCompactProbeMount.program bh
          (Wave3GCompactProbeMount.visit (q N x).N (m N x) (L N x) (probeBudget N x) (H N x))
          (fuel (q N x)) (Wave3GCompactProbeMount.limitWidth (q N x).N (m N x)) ∧
      RetimedMainPlannedSetupCm.block.Exec (begin (q N x) padding)
        (store state (ProbeSourceMountCm.saved (q N x)) (ProbeSourceMountCm.finish (q N x)))
        coins work ∧
      (∀ i, state (.inl (.inr i)) = phase i) ∧
      Draw.Covers (w N x) 0 coins ∧
      reached (q N x) B (Q N x) (r N x) (P N x) ok (outs N x) (w N x) phase coins
  have evGood : ∀ᶠ N : ℕ in atTop, ∀ x : X N, m N x = 0 ∧ ∃ bh, Good N x bh := by
    filter_upwards [big, dimension, coeff, fit, cover, address, pool, nonempty, tables, fees, source, enough]
      with N hbig hdim hcoeff hfit hcov haddr hpool hne htab hfees hsrc heno
    intro x
    obtain ⟨hm0, bh, st, ph, coins, work, hbhW, hle, hexec, hphase, hcovAll, hreach⟩ :=
      main_planned_setup_pointwise (q N x) padding a b positive B floor restPlan (rates N x)
        (oneField N x) (w N x) (P N x) (F N x) (same N x) (nums N x) (cert N x) ok
        (hbig x) (hdim x) (hcoeff x) (hfit x) (hcov x) (haddr x) (hpool x) (hne x)
        (htab x) (hfees x) (hsrc x) (heno x)
    exact ⟨hm0, bh, hbhW, st, ph, coins, work, hle, hexec, hphase, hcovAll, hreach⟩
  let chosenHead (N : ℕ) (x : X N) : T :=
    if h : ∃ bh, Good N x bh then Classical.choose h else .nil
  let feeCost (N : ℕ) (x : X N) : ℕ :=
    prefixCap N x + prepCap N x +
      Wave3GFixedPrefix.work Wave3GCompactProbeMount.program (chosenHead N x)
        (Wave3GCompactProbeMount.visit N (m N x) (L N x) (probeBudget N x) (H N x))
        (FixedCompactProbeBudgetCm.fuel N) (Wave3GCompactProbeMount.limitWidth N (m N x))
  have qBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, Q N x ≤ height (q N x) := by
    filter_upwards [address] with N hA
    intro x
    have ha := hA x
    rw [FreshAddressTapeCm.read_eq] at ha
    exact (BitYSetup.Field.ranks ha).1
  have rBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N, r N x ≤ height (q N x) := by
    filter_upwards [address] with N hA
    intro x
    have ha := hA x
    rw [FreshAddressTapeCm.read_eq] at ha
    exact (BitYSetup.Field.ranks ha).2
  have mRate0 : Rate 0 m := (Rate.c 0).mono (evGood.mono fun N h x => by rw [(h x).1])
  have mRate : Rate (13 / 100) m := mRate0.widen (by norm_num)
  have prefixRate : Rate (5 / 8) prefixCap := by
    have r1 := (enumerated_fresh_numeric_rate q padding literal sameN fixedPlan oneField).widen (by norm_num : (0 : ℝ) ≤ 5 / 8)
    have r2 := probe_source_mount_rate q literal sameN fixedPlan oneField
    have r3 := (setup_from_geometry_rate q sameN).widen (by norm_num : (0 : ℝ) ≤ 5 / 8)
    have r4 := (main_cofinal_tail_noise_mount_rate q B a b positive floor literal sameN fixedPlan).widen
      (by norm_num : (0 : ℝ) ≤ 5 / 8)
    exact (((((((r1.add ((Rate.c 1).widen (by norm_num))).add r2).add
      ((Rate.c 1).widen (by norm_num))).add r3).add
      ((Rate.c 1).widen (by norm_num))).add r4).add ((Rate.c 1).widen (by norm_num)))
  obtain ⟨bookHeadCapRate, bookPrepRate⟩ :=
    book_prep_cap_rate q B a b positive floor Q r W m sameN wRate mRate0 qBound rBound
  have chosenHeadW : Rate (62 / 100) (fun N x => width (chosenHead N x)) := by
    apply ((bookHeadCapRate.add (Rate.c 1)).widen (by norm_num)).mono
    exact Eventually.of_forall fun N x => by
      dsimp only [chosenHead]
      split
      · rename_i h
        exact (Classical.choose_spec h).1.trans (Nat.le_add_right _ 1)
      · rw [TreeIO.nil_width]; omega
  have probeWorkRate : Rate (15 / 8) (fun N x =>
      Wave3GFixedPrefix.work Wave3GCompactProbeMount.program (chosenHead N x)
        (Wave3GCompactProbeMount.visit N (m N x) (L N x) (probeBudget N x) (H N x))
        (FixedCompactProbeBudgetCm.fuel N) (Wave3GCompactProbeMount.limitWidth N (m N x))) :=
    FixedCompactProbeBudgetCm.charged mRate lRate bRate hRate chosenHeadW
  have totalRate : Rate (15 / 8) feeCost :=
    ((prefixRate.widen (by norm_num)).add (bookPrepRate.widen (by norm_num))).add probeWorkRate
  refine ⟨feeCost, totalRate, ?_⟩
  filter_upwards [evGood] with N hGood
  intro x
  have hex : ∃ bh, Good N x bh := (hGood x).2
  have hspec : Good N x (chosenHead N x) := by
    dsimp only [chosenHead]
    split
    · exact Classical.choose_spec _
    · contradiction
  obtain ⟨_, st, ph, coins, work, hle, hexec, hphase, hcov, hreach⟩ := hspec
  refine ⟨st, ph, coins, ?_, hphase, hcov, hreach⟩
  have hle' : work ≤ feeCost N x := by
    dsimp only [feeCost]
    simpa only [fuel, sameN N x] using hle
  exact hexec.mono hle'

end MainPlannedSetupFinal

/-! ### Part 2: Work-bounded Cofinal Main Resident Feed (`Rate 0`) -/

section MainResidentFeed

open scoped Classical
open CofinalMainResidentFeedCm (Main Tape bands readyWith loadJobs prepare inside)
open private jobs scalePort scale copy arm clearJobs from CofinalMainResidentFeedCm
open CofinalMainSignedContextCm (flagPort)

/-- Explicit work of `CofinalMainResidentFeedCm.loadJobs`. -/
def loadJobsPrice (p : CofinalAuxInputCm.Plan) : ℕ :=
  let raw := tape (CofinalAuxInputCm.output p).left
  ((3 * raw.length + 4) + 1 + 1) + 1 +
    TreeIO.bill ExactAuxJobListCm.program
      (ExactAuxJobListCm.input p.numeric p.bands)
      (ExactAuxJobListCm.output p.numeric p.bands) false
      (ExactAuxJobListCm.visits p.numeric p.bands)

theorem load_jobs_exec (m : Store Main Cell) (p : CofinalAuxInputCm.Plan)
    (source : m bands = tape (CofinalAuxInputCm.output p).left)
    (argFree : m (.inr (.inr .arg)) = [])
    (resultFree : m (.inr (.inr .first)) = [])
    (flagFree : m (.inr (.inr .second)) = []) :
    loadJobs.Exec (Block.fill Unit m)
      (readyWith m (tape (ExactAuxJobListCm.output p.numeric p.bands)))
      (loadJobsPrice p) := by
  let raw := tape (CofinalAuxInputCm.output p).left
  let compiled := tape (ExactAuxJobListCm.output p.numeric p.bands)
  let copied := readyWith m raw
  let marked : Store Tape Cell := fun pt => if pt = scalePort .second then [.bit true] else readyWith m raw pt
  have a : copy.Exec (Block.fill Unit m) copied (3 * raw.length + 4) :=
    Block.copy_exec (m := Block.fill Unit m) (s := copied) (a := raw) _ _ _ source rfl rfl (by
      rintro (_ | i) off
      · rfl
      · cases i
        exact (off rfl).elim)
  have b : arm.Exec copied marked 1 := by
    apply Order.Control.exec
    intro i
    by_cases same : i = scalePort .second
    · subst i
      simp [marked, copied, readyWith, scalePort, flagFree, Cmd.act]
    · simp [marked, same, copied, Cmd.act]
  have flagOne : bin 1 = [Cell.bit true] := by decide
  have flagZero : bin 0 = [] := by
    have size := Compact.bin_len 0
    rw [Nat.size_zero] at size
    exact List.length_eq_zero_iff.mp size
  have c := scale.subrun (ExactAuxJobListCm.reached p) (m := marked) (s := readyWith m compiled)
    (by
      intro i
      cases i with
      | x =>
        change raw = marked jobs
        simp only [marked, ite_eq_right (by nofun : jobs ≠ scalePort .second)]
        rfl
      | arg => change [] = marked (scalePort .arg); simp [marked, scalePort, readyWith, argFree]
      | first => change [] = marked (scalePort .first); simp [marked, scalePort, readyWith, resultFree]
      | second => change bin 1 = marked (scalePort .second); simp [marked, flagOne])
    (by
      intro i
      cases i with
      | x => rfl
      | arg => change [] = m (.inr (.inr .arg)); exact argFree.symm
      | first => change [] = m (.inr (.inr .first)); exact resultFree.symm
      | second => change bin 0 = m (.inr (.inr .second)); exact flagZero.trans flagFree.symm)
    (by
      rintro (i | u) off
      · have away : (.inl i : Tape) ≠ scalePort .second := by
          intro same
          cases (off.symm.trans (scale.forward .second _ (congrArg some same.symm)))
        simp [marked, readyWith, away]
      · cases u
        cases (off.symm.trans (scale.forward .x jobs rfl)))
  exact (a.seq b).seq c

/-- Explicit work of `CofinalMainResidentFeedCm.block`. -/
def residentFeedPrice (p : CofinalAuxInputCm.Plan) (N k limit stageWork dLen : ℕ) : ℕ :=
  (((loadJobsPrice p + 1 + CofinalMainOptionsCm.fare N k limit) + 1 + stageWork) + 1 +
    ((tape (ExactAuxJobListCm.output p.numeric p.bands)).length + 2)) + 1 + (dLen + 2)

theorem resident_feed_exec (m out : Store Main Cell) (p : CofinalAuxInputCm.Plan) (N k limit : ℕ)
    (source : m bands = tape (CofinalAuxInputCm.output p).left)
    (argFree : m (.inr (.inr .arg)) = [])
    (resultFree : m (.inr (.inr .first)) = [])
    (flagFree : m (.inr (.inr .second)) = [])
    (original : readyWith m [] (CofinalMainOptionsCm.word .x) = bin N)
    (scheduled : readyWith m [] (CofinalMainOptionsCm.word .j) = bin (BitYBatch.pack k limit))
    {stageWork : ℕ}
    (resident : let encoded := tape (ExactAuxJobListCm.output p.numeric p.bands)
      CofinalMainResidentStageCm.block.Exec (CofinalMainOptionsCm.output (readyWith m encoded) k)
        (readyWith out encoded) stageWork) :
    CofinalMainResidentFeedCm.block.Exec m (CofinalMainResidentFeedCm.clearMainD out)
      (residentFeedPrice p N k limit stageWork
        (out (.inl (.inl CofinalMainResidentFeedCm.sourceDPort))).length) := by
  let encoded := tape (ExactAuxJobListCm.output p.numeric p.bands)
  let loaded := readyWith m encoded
  have a := load_jobs_exec m p source argFree resultFree flagFree
  have options := (CofinalMainOptionsCm.installed loaded N k limit
    original scheduled argFree resultFree flagFree).1
  have emptied : clearJobs.Exec (readyWith out encoded) (Block.fill Unit out) (encoded.length + 2) :=
    Block.clear_exec (m := readyWith out encoded) (s := Block.fill Unit out) (a := encoded) _ rfl rfl (by
      rintro (_ | i) off
      · rfl
      · cases i
        exact (off rfl).elim)
  have clearedD := CofinalMainResidentFeedCm.clearD_exec out
  exact BitTape.Mod.Mount.hide_exec (P := inside) ((((a.seq options).seq resident).seq emptied).seq clearedD)

private theorem exact_aux_degree_bound (N : ℕ) :
    Wave3GExactAuxDegree.degree N ≤ 2 * (N.size + 1) + 3 := by
  unfold Wave3GExactAuxDegree.degree BitSeedSelection.IntegerSchedule.firstTrue
  split
  · omega
  · rw [← BitYSeek.realize _ (0, N.size)]
    have h := (BitYSeek.small (fun j => if Wave3GExactAuxDegree.enough N j then 1 else 0) N.size N.size.size).1
    omega

private theorem exact_aux_height_le_N (q : Stage3NumericMountCm.Query) :
    ExactAuxDegreeMountCm.height q ≤ q.N := by
  have hpos : 0 < Wave3GExactAuxDegree.degree q.N := by
    unfold Wave3GExactAuxDegree.degree; omega
  have hle : (ExactAuxDegreeMountCm.height q) ^ Wave3GExactAuxDegree.degree q.N ≤ q.N := by
    have exact := ExactAuxDegreeMountCm.exact q
    rw [exact.2]
    unfold AuxiliaryPrintedScales.height
    rw [← exact.1]
    have h0 : 0 ≤ (q.N : ℝ) := Nat.cast_nonneg _
    have hfloor : (⌊(q.N : ℝ) ^ (1 / (Wave3GExactAuxDegree.degree q.N : ℝ))⌋₊ : ℝ) ≤
        (q.N : ℝ) ^ (1 / (Wave3GExactAuxDegree.degree q.N : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg h0 _)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor (Wave3GExactAuxDegree.degree q.N)
    have hrhs : ((q.N : ℝ) ^ (1 / (Wave3GExactAuxDegree.degree q.N : ℝ))) ^ (Wave3GExactAuxDegree.degree q.N) = (q.N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne'), Real.rpow_one]
    rw [hrhs] at hpow
    exact_mod_cast hpow
  by_cases hz : ExactAuxDegreeMountCm.height q = 0
  · rw [hz]; exact Nat.zero_le _
  · exact (Nat.le_self_pow hpos.ne' _).trans hle

private theorem alphabet_size_bound (q : Stage3NumericMountCm.Query) (c : ScaleBandJobCm.Coefficient) :
    (ExactAuxJobCodecCm.alphabet q c).size ≤ 3 * ((2 * (q.N.size + 1) + 3) * q.N.size) + 2 := by
  unfold ExactAuxJobCodecCm.alphabet Wave3GExactAuxAlphabet.alphabetWord
  rw [Nat.size_pow]
  have hw : Wave3GExactAuxAlphabet.width q.N c.numerator c.denominator ≤
      3 * Wave3GExactAuxAlphabet.times q.N + 1 := by
    unfold Wave3GExactAuxAlphabet.width BitSeedSelection.IntegerSchedule.firstTrue
    split
    · omega
    · rw [← BitYSeek.realize _ (0, 3 * Wave3GExactAuxAlphabet.times q.N)]
      have h := (BitYSeek.small
        (fun j => if Wave3GExactAuxAlphabet.enough (c.numerator * Wave3GExactAuxAlphabet.times q.N) (c.denominator * j)
          then 1 else 0)
        (3 * Wave3GExactAuxAlphabet.times q.N) (3 * Wave3GExactAuxAlphabet.times q.N).size).1
      dsimp only at h ⊢
      omega
  have ht : Wave3GExactAuxAlphabet.times q.N ≤ (2 * (q.N.size + 1) + 3) * q.N.size := by
    unfold Wave3GExactAuxAlphabet.times
    exact Nat.mul_le_mul (exact_aux_degree_bound q.N) (Nat.size_le.mpr Nat.lt_two_pow_self)
  omega

private theorem job_output_width_bound (q : Stage3NumericMountCm.Query) (s : ScaleBandJobCm.Spec) :
    width (ExactAuxJobCodecCm.output (q, s)) ≤
      28 * (3 * ((2 * (q.N.size + 1) + 3) * q.N.size) + 2) +
        4 * q.N.size + 16 * FifthWindowCase.timeBits q.N + 60 := by
  let A := 3 * ((2 * (q.N.size + 1) + 3) * q.N.size) + 2
  have ha (c : ScaleBandJobCm.Coefficient) : width (num (ExactAuxJobCodecCm.alphabet q c)) ≤ 4 * A + 1 :=
    (Genus.width_num _).trans (by have := alphabet_size_bound q c; omega)
  have hh : width (num (ExactAuxDegreeMountCm.height q)) ≤ 4 * q.N.size + 1 :=
    (Genus.width_num _).trans (by have := Nat.size_le_size (exact_aux_height_le_N q); omega)
  have hb : width (num (s.base.cutoff q.N)) ≤ 16 * FifthWindowCase.timeBits q.N + 5 := by
    have h1 := Genus.width_num (s.base.cutoff q.N)
    have h2 : (s.base.cutoff q.N).size ≤ 4 * FifthWindowCase.timeBits q.N + 1 := by
      unfold ScaleBandJobCm.Coefficient.cutoff ScheduledThresholdCm.cutoff
      rw [Nat.size_pow]
      have := ScheduledThresholdCm.exponent_le q.N s.base.numerator s.base.denominator s.base.positive s.base.bounded
      omega
    omega
  have hf : width (T.bit s.fast) ≤ 3 := by cases s.fast <;> decide
  have h1 := ha s.targetLower
  have h2 := ha s.targetUpper
  have h3 := ha s.sourceSpan
  have h4 := ha s.bulkSpan
  have h5 := ha s.rational
  have h6 := ha s.algebraicLower
  have h7 := ha s.algebraicUpper
  change width (RuntimeBandJobFramesCm.Job.tree (ExactAuxJobCodecCm.job q s)) ≤ _
  unfold RuntimeBandJobFramesCm.Job.tree BandLowerDependenciesCm.bounds ExactAuxJobCodecCm.job
    CompactSourceTemplateCm.Window.tree
  simp only [T.right, TreeIO.pair_width]
  dsimp only [A] at *
  omega

private theorem specs_length_le_width (xs : List ScaleBandJobCm.Spec) :
    xs.length ≤ width (ScaleBandPlanCm.specs xs) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    change xs.length + 1 ≤ width (.pair a.tree (ScaleBandPlanCm.specs xs))
    rw [TreeIO.pair_width]
    have hp := width_pos a.tree
    omega

private theorem encoded_width_bound (q : Stage3NumericMountCm.Query) (xs : List ScaleBandJobCm.Spec) :
    let itemBound := 28 * (3 * ((2 * (q.N.size + 1) + 3) * q.N.size) + 2) +
      4 * q.N.size + 16 * FifthWindowCase.timeBits q.N + 60
    width (ExactAuxJobListCm.encoded q xs) ≤ xs.length * (itemBound + 1) + 1 := by
  intro itemBound
  induction xs with
  | nil =>
    simp [ExactAuxJobListCm.encoded, ExactAuxJobListCm.jobs, RunBandPlanCm.jobs,
      RuntimeBandJobFramesCm.jobs, TreeIO.nil_width]
  | cons a xs ih =>
    change width (.pair (ExactAuxJobCodecCm.output (q, a)) (ExactAuxJobListCm.encoded q xs)) ≤ _
    rw [TreeIO.pair_width, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := job_output_width_bound q a
    omega

private theorem corrected_key_width_rate {X : ℕ → Type} {k : ℕ}
    (q : ∀ N, X N → Query) (a b : ℕ) (positive : 0 < b) (lo : a ≤ b)
    (probes : ∀ N, X N → T) (field : ∀ N (x : X N), Setting k (q N x).N)
    (sameN : ∀ N x, (q N x).N = N)
    (fieldKeyRate : Rate 0 (fun N x => width (field N x).key))
    (bond : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (field N x).key = MainSettledSettingCm.carry (field N x).data .nil (probes N x)) :
    Rate 0 (fun N x =>
      width (CofinalMainCorrectedKeyCm.installed (q N x) a b positive lo (field N x) (probes N x)).key) := by
  have nBits : Rate 0 (fun N (x : X N) => (q N x).N.size) := by
    simpa only [sameN] using (Rate.bits (X := X))
  have dataW : Rate 0 (fun N x => width (field N x).data) := by
    apply fieldKeyRate.mono
    filter_upwards [bond] with N hB
    intro x
    rw [hB x]
    exact (width_pair_left _ _).trans (width_pair_right _ _)
  have probesW : Rate 0 (fun N x => width (probes N x)) := by
    apply fieldKeyRate.mono
    filter_upwards [bond] with N hB
    intro x
    rw [hB x]
    exact (width_pair_right _ _).trans ((width_pair_right _ _).trans (width_pair_right _ _))
  have cfgW : Rate 0 (fun N (x : X N) =>
      width (MainLevelTapeNumbersCm.config (MainCofinalLevelMountCm.query (q N x) a b positive lo))) := by
    unfold MainLevelTapeNumbersCm.config MainCofinalLevelMountCm.query
    exact pair_width_rate (num_width_rate nBits)
      (pair_width_rate (Rate.c (width (num a))) (Rate.c (width (num b))))
  have tagSelW : Rate 0 (fun N (x : X N) =>
      width (CofinalMainCorrectedKeyCm.selectors (q N x) a b positive lo).1) := by
    unfold CofinalMainCorrectedKeyCm.selectors MainMarkedRootTagSelectorCm.selector
    exact pair_width_rate (Rate.c _) cfgW
  have lvlSelW : Rate 0 (fun N (x : X N) =>
      width (CofinalMainCorrectedKeyCm.selectors (q N x) a b positive lo).2) := by
    unfold CofinalMainCorrectedKeyCm.selectors MainMarkedLevelTapeCm.selector
    exact pair_width_rate (Rate.c _) cfgW
  have capR : Rate 0 (fun N (_ : X N) => MainLevelTapeNumbersCm.cap N) :=
    Rate.bits.add ((Rate.c 100).left (timeBits_rate.add (Rate.c 1)))
  have termBits : Rate 0 (fun N (x : X N) =>
      (MainRetimedMarkedReserveCm.plan (q N x).N
        (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))).schedule.terminal.size) := by
    apply capR.size.mono
    exact Eventually.of_forall fun N x => by
      have htermEq : (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))).schedule.terminal =
          MainRetimedCutRecurrenceCm.base (q N x).N
            (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo)) :=
        (MainRetimedCutRecurrenceCm.floor_eq (q N x).N _).symm
      rw [htermEq]
      have h1 : MainRetimedCutRecurrenceCm.base (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo)) ≤
          2 * FifthWindowCase.timeBits (q N x).N + 1 := by
        unfold MainRetimedCutRecurrenceCm.base
        apply Nat.ceil_le.mpr
        have hB := MainLevelTapeNumbersCm.B_le (MainCofinalLevelMountCm.query (q N x) a b positive lo)
        have hmul := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℚ) (FifthWindowCase.timeBits (q N x).N))
        push_cast
        linarith only [hmul, Nat.cast_nonneg (α := ℚ) (FifthWindowCase.timeBits (q N x).N)]
      have hcap : 2 * FifthWindowCase.timeBits (q N x).N + 1 ≤ MainLevelTapeNumbersCm.cap N := by
        unfold MainLevelTapeNumbersCm.cap
        rw [sameN N x]
        omega
      exact Nat.size_le_size (h1.trans hcap)
  have maxLabelBits : Rate 0 (fun N (x : X N) =>
      (MainRetimedMarkedReserveCm.plan (q N x).N
        (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))).schedule.maxLabel.size) := by
    apply capR.size.mono
    exact Eventually.of_forall fun N x => by
      have h1 := MainLevelTapeNumbersCm.level_bound (MainCofinalLevelMountCm.query (q N x) a b positive lo) 1
      have h2 : (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))).schedule.maxLabel =
          MainRetimedCutRecurrenceCm.level (q N x).N
            (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo)) 1 := rfl
      rw [h2]
      have h3 : MainRetimedCutRecurrenceCm.level (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo)) 1 ≤
          MainLevelTapeNumbersCm.cap N := by
        simpa only [MainCofinalLevelMountCm.query, sameN N x] using h1
      exact Nat.size_le_size h3
  have deg409 : Rate 0 (fun N (_ : X N) => BitSeedSelection.IntegerSchedule.degree 409 500 N) := by
    apply Rate.bits.mono
    filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := 2) (by norm_num),
      eventually_gt_atTop (0 : ℕ)] with N h2 pos
    intro _
    let hq : Stage3NumericMountCm.Query := ⟨N, 409, 500, 0, 1, pos, by decide, by decide, by decide, by decide⟩
    have hd : BitSeedSelection.IntegerSchedule.degree 409 500 N ≤ ActualFieldDegree.degree 2 N :=
      degree_le_two hq
    omega
  have searchBits : Rate 0 (fun N (x : X N) =>
      (RetimedMainFloorOverrideCm.search (q N x).N
        (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))).floor).size) := by
    apply (((Rate.c 2).left (deg409.left Rate.bits.size)).add (Rate.c 2)).mono
    exact Eventually.of_forall fun N x => by
      have hfl : (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))).floor =
          MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo) := rfl
      rw [hfl, sameN N x]
      unfold RetimedMainFloorOverrideCm.search RetimedMainFloorOverrideCm.numericBits
      rw [Nat.size_pow]
      have hB := MainLevelTapeNumbersCm.B_le (MainCofinalLevelMountCm.query (q N x) a b positive lo)
      have hceil : ⌈((MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo) + 1 / 100 : ℚ) *
          ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) / (409 / 500))⌉₊ ≤
          2 * (BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size) + 1 := by
        apply Nat.ceil_le.mpr
        push_cast
        have hnn : (0 : ℚ) ≤ BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size := by positivity
        have hmul := mul_le_mul_of_nonneg_right (show MainLevelTapeNumbersCm.B
          (MainCofinalLevelMountCm.query (q N x) a b positive lo) + 1 / 100 ≤ (101 / 100 : ℚ) by linarith) hnn
        linarith only [hmul, hnn]
      omega
  have ratBits : Rate 0 (fun N (x : X N) => (RetimedMainFloorOverrideCm.rational (q N x).N).size) := by
    apply (((Rate.c 1300).left (deg409.left Rate.bits.size)).add (Rate.c 2)).mono
    exact Eventually.of_forall fun N x => by
      rw [sameN N x]
      unfold RetimedMainFloorOverrideCm.rational RetimedMainFloorOverrideCm.numericBits
      rw [Nat.size_pow]
      have hceil : ⌈((1000 : ℚ) * ((BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size : ℕ) : ℚ) /
          (409 / 500))⌉₊ ≤ 1300 * (BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size) + 1 := by
        apply Nat.ceil_le.mpr
        push_cast
        have hnn : (0 : ℚ) ≤ BitSeedSelection.IntegerSchedule.degree 409 500 N * N.size.size := by positivity
        linarith only [hnn]
      omega
  have quotaBits : Rate 0 (fun N (x : X N) =>
      (RetimedMainFloorOrdinaryCm.quota
        (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))).floor
        (q N x).N).size) := by
    apply (((Rate.c 2).left timeBits_rate).add (Rate.c 2)).mono
    exact Eventually.of_forall fun N x => by
      have hfl : (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))).floor =
          MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo) := rfl
      rw [hfl, sameN N x]
      unfold RetimedMainFloorOrdinaryCm.quota LatePrivateCutoffs.units
      rw [Nat.size_pow]
      have hB := MainLevelTapeNumbersCm.B_le (MainCofinalLevelMountCm.query (q N x) a b positive lo)
      have hceil : ⌈((MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo) - 1 / 100000 : ℚ) *
          (FifthWindowCase.timeBits N : ℚ) / (83 / 100))⌉₊ ≤ 2 * FifthWindowCase.timeBits N + 1 := by
        apply Nat.ceil_le.mpr
        push_cast
        have hnn : (0 : ℚ) ≤ FifthWindowCase.timeBits N := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_right (show MainLevelTapeNumbersCm.B
          (MainCofinalLevelMountCm.query (q N x) a b positive lo) - 1 / 100000 ≤ (1 : ℚ) by linarith) hnn
        linarith only [hmul, hnn]
      omega
  have numW : Rate 0 (fun N (x : X N) =>
      width (MainActualResidentDispatchCm.numerals
        (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo)))
        (CofinalMainCorrectedKeyCm.selectors (q N x) a b positive lo).1
        (CofinalMainCorrectedKeyCm.selectors (q N x) a b positive lo).2)) :=
    pair_width_rate tagSelW
      (pair_width_rate lvlSelW (pair_width_rate (num_width_rate termBits) (num_width_rate maxLabelBits)))
  have floorW : Rate 0 (fun N (x : X N) =>
      width (MainResidentFloorDispatchCm.floorPacket
        (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo))))) :=
    pair_width_rate (pair_width_rate (num_width_rate searchBits) (num_width_rate ratBits))
      (num_width_rate quotaBits)
  have storedW : Rate 0 (fun N (x : X N) =>
      width (MainResidentFloorDispatchCm.stored
        (MainRetimedMarkedReserveCm.plan (q N x).N
          (MainLevelTapeNumbersCm.B (MainCofinalLevelMountCm.query (q N x) a b positive lo)))
        (probes N x))) :=
    pair_width_rate probesW floorW
  unfold CofinalMainCorrectedKeyCm.installed MainCofinalResidentMountCm.resident MainSettledSettingCm.carry
  exact pair_width_rate (Rate.c (width (.pair .nil (.pair .nil .nil))))
    (pair_width_rate dataW (pair_width_rate numW storedW))

/-- Rate-0 execution of `CofinalMainResidentFeedCm.block` combined with
`CofinalMainResidentStageCm.reached`, delivering both `CofinalMainResidentFeedCm.block.Exec`
and `MainActualResidentDispatchCm.Bound` directly ready for
`CofinalPaidMainSchedulerCm.reached` and `CofinalPaidMainSchedulerCm.rate`. -/
theorem resident_feed_rate_bounded {X : ℕ → Type} {k : ℕ}
    (m : ∀ N, X N → Store Main Cell)
    (source : ∀ N, X N → Store CofinalMainSignedMountCm.Cofinal Cell)
    (ledger : ∀ N, X N → List Cell)
    (p : ∀ N, X N → CofinalAuxInputCm.Plan)
    (head : ∀ N, X N → ScaleBandJobCm.Spec)
    (rest : ∀ N, X N → List ScaleBandJobCm.Spec)
    (limit : Cost X)
    (q : ∀ N, X N → Query)
    (a b : ℕ) (positive : 0 < b) (lo : a ≤ b)
    (tail probes : ∀ N, X N → T)
    (field : ∀ N (x : X N), Setting k (q N x).N)
    (readPrice : Cost X)
    (pN : ∀ N x, (p N x).N = N)
    (qN : ∀ N x, (q N x).N = N)
    (bandsEq : ∀ N x, (p N x).bands = head N x :: rest N x)
    (limitRate : Rate 0 (fun N x => (limit N x).size))
    (specsRate : Rate 0 (fun N x => width (ScaleBandPlanCm.specs (p N x).bands)))
    (savedRate : Rate 0 (fun N x => width (ProbePlanNumbersCm.saved (q N x))))
    (readRate : Rate 0 readPrice)
    (fieldKeyRate : Rate 0 (fun N x => width (field N x).key))
    (hDLen : Rate 0 (fun N x => (source N x CofinalMainResidentFeedCm.sourceDPort).length))
    (mEq : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      m N x = CofinalMainResidentStageCm.residentBank (source N x) (ledger N x) [] [] [] [])
    (sourceBands : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      m N x bands = tape (CofinalAuxInputCm.output (p N x)).left)
    (original : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      readyWith (m N x) [] (CofinalMainOptionsCm.word .x) = bin N)
    (scheduled : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      readyWith (m N x) [] (CofinalMainOptionsCm.word .j) = bin (BitYBatch.pack k (limit N x)))
    (bond : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (field N x).key = MainSettledSettingCm.carry (field N x).data .nil (probes N x))
    (rates : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (q N x).tail.right.left = .pair (num a) (.pair (num b) (tail N x)))
    (savedPlan : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      source N x CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved (q N x)))
    (opened : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      let options := MainSettledSettingCm.options k .nil
      let st := CofinalMainResidentReadCm.core
        (CofinalMainResidentStageCm.residentBank (source N x) (ledger N x) [] [] (tape options) [])
      MainSettledAccessorCm.block.Exec (CompactSourcePlanCm.bank st [] [] (tape options) [])
        (CompactSourcePlanCm.bank st (tape (field N x).key) [] [] [.bit true]) (readPrice N x)) :
    ∃ feedFee : Cost X, Rate 0 feedFee ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : X N,
        let first := ExactAuxJobCodecCm.job (p N x).numeric (head N x)
        let s := MainCofinalLevelMountCm.query (q N x) a b positive lo
        let key := CofinalMainCorrectedKeyCm.installed (q N x) a b positive lo (field N x) (probes N x)
        let drivers := CofinalMainCorrectedKeyCm.selectors (q N x) a b positive lo
        CofinalMainResidentFeedCm.block.Exec (m N x)
          (CofinalMainSignedContextCm.start (CofinalMainResidentFeedCm.clearSourceD (source N x))
            key.key first.lower first.upper (ledger N x))
          (feedFee N x) ∧
        MainActualResidentDispatchCm.Bound
          (MainRetimedMarkedReserveCm.plan (q N x).N (MainLevelTapeNumbersCm.B s))
          key drivers.1 drivers.2
          (MainResidentFloorDispatchCm.stored
            (MainRetimedMarkedReserveCm.plan (q N x).N (MainLevelTapeNumbersCm.B s)) (probes N x)) := by
  let keyFn (N : ℕ) (x : X N) :=
    CofinalMainCorrectedKeyCm.installed (q N x) a b positive lo (field N x) (probes N x)
  let jobsFn (N : ℕ) (x : X N) :=
    ExactAuxJobListCm.output (p N x).numeric (p N x).bands
  let stageWork (N : ℕ) (x : X N) : ℕ :=
    readPrice N x + 1 +
      CofinalMainCorrectedKeyCm.work
        (CofinalMainResidentStageCm.residentBank (source N x) (ledger N x)
          (tape (field N x).key) [] [] [.bit true])
        (q N x) a b positive lo (field N x).key (keyFn N x).key + 1 +
      ResidentTreeProjectionCm.fee CofinalMainBoundsMountCm.path (jobsFn N x)
  let feedFee (N : ℕ) (x : X N) : ℕ :=
    residentFeedPrice (p N x) N k (limit N x) (stageWork N x)
      (source N x CofinalMainResidentFeedCm.sourceDPort).length
  have pNnum : ∀ N x, (p N x).numeric.N = N := fun N x => pN N x
  have pktW : Rate 0 (fun N x => width (ExactAuxDegreeMountCm.packet (p N x).numeric)) := by
    have degBits : Rate 0 (fun N (x : X N) => (Wave3GExactAuxDegree.degree (p N x).numeric.N - 2).size) := by
      apply (((Rate.c 2).left (Rate.bits.add (Rate.c 1))).add (Rate.c 3)).size.mono
      exact Eventually.of_forall fun N x => by
        rw [pNnum N x]
        exact Nat.size_le_size ((Nat.sub_le _ 2).trans (exact_aux_degree_bound N))
    have hBits : Rate 0 (fun N (x : X N) => (ExactAuxDegreeMountCm.height (p N x).numeric).size) :=
      Rate.bits.mono (Eventually.of_forall fun N x => by
        have h := Nat.size_le_size (exact_aux_height_le_N (p N x).numeric)
        rwa [pNnum N x] at h)
    have fBits : Rate 0 (fun N (x : X N) => (Stage3NumericMountCm.fields (p N x).numeric).size) := by
      have := cutoff_size_rate (X := X)
        (a := fun N x => (p N x).numeric.countNumerator)
        (b := fun N x => (p N x).numeric.countDenominator)
        (fun N x => (p N x).numeric.countDenominatorPos)
        (fun N x => (p N x).numeric.countBound)
      simpa only [Stage3NumericMountCm.fields, pNnum] using this
    have nBits : Rate 0 (fun N (x : X N) => (p N x).numeric.N.size) := by
      simpa only [pNnum] using (Rate.bits (X := X))
    exact pair_width_rate (num_width_rate nBits)
      (pair_width_rate (num_width_rate degBits)
        (pair_width_rate (num_width_rate hBits) (num_width_rate fBits)))
  have jobInW : Rate 0 (fun N x => width (ExactAuxJobListCm.input (p N x).numeric (p N x).bands)) :=
    pair_width_rate pktW specsRate
  have lenRate : Rate 0 (fun N x => (p N x).bands.length) :=
    specsRate.mono (Eventually.of_forall fun N x => specs_length_le_width _)
  have itemBoundRate : Rate 0 (fun N (_ : X N) =>
      28 * (3 * ((2 * (N.size + 1) + 3) * N.size) + 2) + 4 * N.size + 16 * FifthWindowCase.timeBits N + 60) :=
    ((((Rate.c 28).left (((Rate.c 3).left ((((Rate.c 2).left (Rate.bits.add (Rate.c 1))).add (Rate.c 3)).left Rate.bits)).add
      (Rate.c 2))).add ((Rate.c 4).left Rate.bits)).add ((Rate.c 16).left timeBits_rate)).add (Rate.c 60)
  have encW : Rate 0 (fun N x => width (ExactAuxJobListCm.encoded (p N x).numeric (p N x).bands)) := by
    apply ((lenRate.left (itemBoundRate.add (Rate.c 1))).add (Rate.c 1)).mono
    exact Eventually.of_forall fun N x => by
      have h := encoded_width_bound (p N x).numeric (p N x).bands
      rwa [pNnum N x] at h
  have jobsW : Rate 0 (fun N x => width (jobsFn N x)) := by
    have nBits : Rate 0 (fun N (x : X N) => (p N x).numeric.N.size) := by
      simpa only [pNnum] using (Rate.bits (X := X))
    exact pair_width_rate (num_width_rate nBits) encW
  have jobVis : Rate 0 (fun N x => ExactAuxJobListCm.visits (p N x).numeric (p N x).bands) := by
    unfold ExactAuxJobListCm.visits ExactAuxJobListCm.item ExactAuxJobCodecCm.charge
    exact (lenRate.left (((jobInW.add (Rate.c 2)).pow _).add (Rate.c 32))).add (Rate.c 20)
  have loadRate : Rate 0 (fun N x => loadJobsPrice (p N x)) := by
    unfold loadJobsPrice
    have rawW : Rate 0 (fun N x => (tape (CofinalAuxInputCm.output (p N x)).left).length) := by
      change Rate 0 (fun N x => (tape (ExactAuxJobListCm.input (p N x).numeric (p N x).bands)).length)
      simpa only [TreeIO.tape_len] using jobInW
    have jBill := bill_rate ExactAuxJobListCm.program
      (fun N x => ExactAuxJobListCm.input (p N x).numeric (p N x).bands)
      (fun N x => jobsFn N x) (fun _ _ => false)
      (fun N x => ExactAuxJobListCm.visits (p N x).numeric (p N x).bands)
      jobInW jobsW jobVis
    exact (((((Rate.c 3).left rawW).add (Rate.c 4)).add (Rate.c 2)).add (Rate.c 1)).add jBill
  have optRate : Rate 0 (fun N x => CofinalMainOptionsCm.fare N k (limit N x)) := by
    unfold CofinalMainOptionsCm.fare
    have packBits : Rate 0 (fun N x => (BitYBatch.pack k (limit N x)).size) := by
      simp only [BitYBatch.size_pack]
      exact ((Rate.c (2 * k.size)).add limitRate).add (Rate.c 2)
    have binLen : Rate 0 (fun N x => (bin (BitYBatch.pack k (limit N x))).length) := by
      simpa only [Compact.bin_len] using packBits
    have pCall := pair_cost_rate CofinalMainOptionsCm.code
      (fun N _ => N) (fun N x => BitYBatch.pack k (limit N x))
      (fun _ _ => CofinalMainOptionsCm.visits k)
      (fun _ _ => TreeIO.token (MainSettledSettingCm.options k .nil)) (fun _ _ => 0)
      Rate.bits packBits (Rate.c _) (Rate.c _) (Rate.c _)
    exact ((((Rate.c 3).left binLen).add (Rate.c 4)).add (Rate.c 1)).add pCall
  have keyW := corrected_key_width_rate q a b positive lo probes field qN fieldKeyRate bond
  have keyFareRate : Rate 0 (fun N x => CofinalMainCorrectedKeyCm.fare (q N x) a b positive lo) := by
    unfold CofinalMainCorrectedKeyCm.fare MainMarkedCofinalMountCm.fare MainMarkedCofinalLevelCm.tableFare
      MainMarkedLevelTapeCm.fee MainActualFloorPacketCm.fare MainLevelTapeNumbersCm.room MainCofinalLevelMountCm.query
    have rRate : Rate 0 (fun N (x : X N) => (q N x).N.size + a.size + b.size + (1 : ℕ).size) := by
      simpa only [qN] using (((Rate.bits.add (Rate.c a.size)).add (Rate.c b.size)).add (Rate.c (1 : ℕ).size))
    exact (((((rRate.add (Rate.c 2)).pow _).add (Rate.c 100)).add ((rRate.add (Rate.c 2)).pow _)).add
      (Rate.c 100)).add (Rate.c 50)
  have corrBill := bill_rate CofinalMainCorrectedKeyCm.program
    (fun N x => CofinalMainCorrectedKeyCm.input (q N x) (field N x).key)
    (fun N x => (keyFn N x).key) (fun _ _ => true)
    (fun N x => CofinalMainCorrectedKeyCm.fare (q N x) a b positive lo)
    (pair_width_rate fieldKeyRate savedRate) keyW keyFareRate
  have corrWorkRate : Rate 0 (fun N x =>
      CofinalMainCorrectedKeyCm.work
        (CofinalMainResidentStageCm.residentBank (source N x) (ledger N x)
          (tape (field N x).key) [] [] [.bit true])
        (q N x) a b positive lo (field N x).key (keyFn N x).key) := by
    unfold CofinalMainCorrectedKeyCm.work
    apply ((((((Rate.c 3).left savedRate).add ((Rate.c 6).left fieldKeyRate)).add corrBill).add
      ((Rate.c 4).left keyW)).add (Rate.c 40)).mono
    exact Eventually.of_forall fun N x => by
      simp only [TreeIO.tape_len]
      have hf : (CofinalMainResidentStageCm.residentBank (source N x) (ledger N x)
          (tape (field N x).key) [] [] [.bit true] flagPort).length = 1 := rfl
      dsimp only [keyFn]
      omega
  have projFollowW : Rate 0 (fun N x => width (RunBandPlanCm.follow CofinalMainBoundsMountCm.path (jobsFn N x))) :=
    jobsW.mono (Eventually.of_forall fun N x => by
      simp only [RunBandPlanCm.follow, CofinalMainBoundsMountCm.path, ite_true, Bool.false_eq_true, ite_false]
      exact (width_left_le _).trans ((width_left_le _).trans (width_right_le _)))
  have projFeeRate : Rate 0 (fun N x =>
      ResidentTreeProjectionCm.fee CofinalMainBoundsMountCm.path (jobsFn N x)) := by
    unfold ResidentTreeProjectionCm.fee
    have selBill := bill_rate (RunBandPlanCm.select CofinalMainBoundsMountCm.path)
      jobsFn (fun N x => RunBandPlanCm.follow CofinalMainBoundsMountCm.path (jobsFn N x))
      (fun _ _ => false) (fun _ _ => RunBandPlanCm.selectFee CofinalMainBoundsMountCm.path)
      jobsW projFollowW (Rate.c _)
    exact (((((((Rate.c 3).left jobsW).add (Rate.c 4)).add (Rate.c 3)).add selBill).add (Rate.c 1)).add
      (((Rate.c 4).left projFollowW).add (Rate.c 7)))
  have stageRate : Rate 0 stageWork :=
    (((readRate.add (Rate.c 1)).add corrWorkRate).add (Rate.c 1)).add projFeeRate
  have clearRate : Rate 0 (fun N x => (tape (jobsFn N x)).length + 2) := by
    simpa only [TreeIO.tape_len] using jobsW.add (Rate.c 2)
  have clearDRate : Rate 0 (fun N x => (source N x CofinalMainResidentFeedCm.sourceDPort).length + 2) :=
    hDLen.add (Rate.c 2)
  have feedRate : Rate 0 feedFee :=
    (((((((loadRate.add (Rate.c 1)).add optRate).add (Rate.c 1)).add stageRate).add (Rate.c 1)).add
      clearRate).add (Rate.c 1)).add clearDRate
  refine ⟨feedFee, feedRate, ?_⟩
  filter_upwards [mEq, sourceBands, original, scheduled, bond, rates, savedPlan, opened]
    with N hmEq hSrc hOrig hSched hBond hRates hPlan hOpen
  intro x
  have hStage := CofinalMainResidentStageCm.reached (source N x) (ledger N x)
    (q N x) a b positive lo (tail N x) .nil (probes N x) (field N x)
    (hBond x) (hRates x) (hPlan x) (p N x).numeric (head N x) (rest N x) (readPrice N x) (hOpen x)
  have hInitEq : CofinalMainOptionsCm.output (readyWith (m N x) (tape (jobsFn N x))) k =
      CofinalMainResidentStageCm.bank
        (CofinalMainResidentStageCm.residentBank (source N x) (ledger N x) [] []
          (tape (MainSettledSettingCm.options k .nil)) [])
        (ExactAuxJobListCm.output (p N x).numeric (head N x :: rest N x)) := by
    funext pt
    rw [hmEq x]
    rcases pt with (pt | u)
    · by_cases hres : (.inl pt : Tape) = CofinalMainOptionsCm.result
      · rw [CofinalMainOptionsCm.output, hres, Function.update_self]
        have hpt : pt = .inr (.inr .first) := Sum.inl.inj hres
        subst pt
        rfl
      · rw [CofinalMainOptionsCm.output, Function.update_of_ne hres]
        rcases pt with (p1 | (p2 | p3))
        · rfl
        · cases p2 <;> rfl
        · cases p3 with
          | first => exact (hres rfl).elim
          | _ => rfl
    · cases u
      rw [CofinalMainOptionsCm.output, Function.update_of_ne (by nofun)]
      change tape (ExactAuxJobListCm.output (p N x).numeric (p N x).bands) =
        tape (ExactAuxJobListCm.output (p N x).numeric (head N x :: rest N x))
      rw [bandsEq N x]
  have hFinalEq :
      CofinalMainResidentStageCm.bank
        (CofinalMainSignedContextCm.start (source N x) (keyFn N x).key
          (ExactAuxJobCodecCm.job (p N x).numeric (head N x)).lower
          (ExactAuxJobCodecCm.job (p N x).numeric (head N x)).upper (ledger N x))
        (ExactAuxJobListCm.output (p N x).numeric (head N x :: rest N x)) =
      readyWith
        (CofinalMainSignedContextCm.start (source N x) (keyFn N x).key
          (ExactAuxJobCodecCm.job (p N x).numeric (head N x)).lower
          (ExactAuxJobCodecCm.job (p N x).numeric (head N x)).upper (ledger N x))
        (tape (jobsFn N x)) := by
    funext pt
    rcases pt with (_ | u)
    · rfl
    · cases u
      change tape (ExactAuxJobListCm.output (p N x).numeric (head N x :: rest N x)) =
        tape (ExactAuxJobListCm.output (p N x).numeric (p N x).bands)
      rw [bandsEq N x]
  have hStageExec : CofinalMainResidentStageCm.block.Exec
      (CofinalMainOptionsCm.output (readyWith (m N x) (tape (jobsFn N x))) k)
      (readyWith
        (CofinalMainSignedContextCm.start (source N x) (keyFn N x).key
          (ExactAuxJobCodecCm.job (p N x).numeric (head N x)).lower
          (ExactAuxJobCodecCm.job (p N x).numeric (head N x)).upper (ledger N x))
        (tape (jobsFn N x)))
      (stageWork N x) := by
    rw [hInitEq, ← hFinalEq]
    have hExec := hStage.1
    dsimp only [stageWork, jobsFn, keyFn]
    rw [bandsEq N x]
    exact hExec
  have hArgFree : m N x (.inr (.inr .arg)) = [] := by rw [hmEq x]; rfl
  have hResFree : m N x (.inr (.inr .first)) = [] := by rw [hmEq x]; rfl
  have hFlagFree : m N x (.inr (.inr .second)) = [] := by rw [hmEq x]; rfl
  have hFeed := resident_feed_exec (m N x)
    (CofinalMainSignedContextCm.start (source N x) (keyFn N x).key
      (ExactAuxJobCodecCm.job (p N x).numeric (head N x)).lower
      (ExactAuxJobCodecCm.job (p N x).numeric (head N x)).upper (ledger N x))
    (p N x) N k (limit N x)
    (hSrc x) hArgFree hResFree hFlagFree (hOrig x) (hSched x) hStageExec
  rw [CofinalMainResidentFeedCm.clearMainD_start] at hFeed
  exact ⟨hFeed, hStage.2⟩

end MainResidentFeed

end Wave3GConcreteMainSetupBoundsCm

#print axioms Wave3GConcreteMainSetupBoundsCm.enumerated_fresh_numeric_exec
#print axioms Wave3GConcreteMainSetupBoundsCm.enumerated_fresh_numeric_rate
#print axioms Wave3GConcreteMainSetupBoundsCm.probe_source_mount_exec
#print axioms Wave3GConcreteMainSetupBoundsCm.probe_source_mount_rate
#print axioms Wave3GConcreteMainSetupBoundsCm.setup_from_geometry_rate
#print axioms Wave3GConcreteMainSetupBoundsCm.main_cofinal_tail_noise_mount_exec
#print axioms Wave3GConcreteMainSetupBoundsCm.main_cofinal_tail_noise_mount_rate
#print axioms Wave3GConcreteMainSetupBoundsCm.main_planned_setup_rate_bounded
#print axioms Wave3GConcreteMainSetupBoundsCm.load_jobs_exec
#print axioms Wave3GConcreteMainSetupBoundsCm.resident_feed_exec
#print axioms Wave3GConcreteMainSetupBoundsCm.resident_feed_rate_bounded
