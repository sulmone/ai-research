/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GClosedAnalyticWitnessesCm
public import BitOrderedBaseSeed
public import LateOpenedFieldColumns
public import ProbeAbsoluteField
public import NativeProbeLiteralField
public import NativeProbeTupleBudget
public import NativeProbeFailureArithmetic
public import NativeProbeRejectionTable
public import NativeProbeActualMetadata
public import RetimedMainFloorSharpRateCm
public import Wave3GExactAuxDegree
public import InputDegreeScale
public import ActualFieldDegree
import all BitOrderedBaseSeed
import all LateOpenedFieldColumns
import all ProbeAbsoluteField
import all NativeProbeLiteralField
import all NativeProbeTupleBudget
import all NativeProbeFailureArithmetic
import all NativeProbeRejectionTable
import all NativeProbeActualMetadata
import all InputDegreeScale
import all ActualFieldDegree

@[expose] public section

noncomputable section
namespace Wave3GConcreteProbeManySlotsCm

open Filter Real
open scoped Topology BigOperators Classical
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open NativeProbeRejectionTable (Bad assemble)
open NativeProbeFiniteCoupling (sameProb)
open NativeProbePrintedBudget (printedCount)
open NativeProbeParameters (H keep)
open NativeProbeKeptClasses (keptClasses mem_keptClasses kept_card)
open NativeProbeIdealField (Population Block Tuple Good draw count cap prec window
  window_pos precision_pos blocks_live)
open BitYProbeCount (Correct)
open PrivateVirtualUniform (indicator prob prob_transfer_le)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

/-! ## Part 1: `proposalOfDraw` -/

def proposalOfDraw {N n height : ℕ} (odd : Odd N) (hM4 : 4 ≤ height)
    {Q r : ℕ} (hQ : Q ∈ FifthIncoming.fieldPrimes height)
    (hr : r ∈ FifthIncoming.offsets height) (xs : List (Option ℤ)) :
    NativeInitializedField.Proposal N n :=
  LateOpenedFieldColumns.ofDraw (BitOrderedBaseSeed.seed N n height odd hM4) ⟨(Q, r), xs⟩ hQ hr

theorem proposalOfDraw_base {N n height : ℕ} (odd : Odd N) (hM4 : 4 ≤ height)
    {Q r : ℕ} (hQ : Q ∈ FifthIncoming.fieldPrimes height)
    (hr : r ∈ FifthIncoming.offsets height) (xs : List (Option ℤ)) :
    (proposalOfDraw odd hM4 hQ hr xs).base = BitYSetup.Field.baseForm N n Q r := by rfl

theorem proposalOfDraw_form {N n height : ℕ} (odd : Odd N) (hM4 : 4 ≤ height)
    {Q r : ℕ} (hQ : Q ∈ FifthIncoming.fieldPrimes height)
    (hr : r ∈ FifthIncoming.offsets height) (xs : List (Option ℤ)) :
    (proposalOfDraw odd hM4 hQ hr xs).form =
      MainParentChildIncidences.tapeForm Q r (BitYSetup.Field.baseForm N n Q r) xs := by rfl

/-! ## Part 2: Many-slot printed count room & ideal/literal field bounds -/

private theorem printed_count_room_many (nb d Hval S : ℕ) (hd : 1 ≤ d)
    (hS : S ≤ (nb + 1) ^ (10 * d)) :
    let k := printedCount nb d Hval
    128 * S * Hval * 2 ^ k ≤ 3 ^ k := by
  intro k
  let a := ProbeClassAllowance.bits (2 * Hval)
  let b := Nat.clog 2 (64 * (nb + 1))
  let m := a + b + 1
  have ch : Hval ≤ 2 ^ a := by
    have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * Hval)
    change 2 * Hval < 2 ^ a at t
    omega
  have cb : 64 * (nb + 1) ≤ 2 ^ b := Nat.le_pow_clog (by decide) _
  have room1 : 128 * (nb + 1) * Hval ≤ 2 ^ m := by
    calc 128 * (nb + 1) * Hval
        = (Hval * (64 * (nb + 1))) * 2 := by ring
      _ ≤ (2 ^ a * 2 ^ b) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul ch cb)
      _ = 2 ^ m := by rw [show m = a + b + 1 by rfl, pow_succ, pow_add]
  have hnb_m : nb + 1 ≤ 2 ^ m := by
    have h1 : nb + 1 ≤ 64 * (nb + 1) := by omega
    have h2 : 2 ^ b ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
    exact (h1.trans cb).trans h2
  have hpow_extra : (nb + 1) ^ (10 * d - 1) ≤ 2 ^ ((10 * d - 1) * m) := by
    calc (nb + 1) ^ (10 * d - 1)
        ≤ (2 ^ m) ^ (10 * d - 1) := Nat.pow_le_pow_left hnb_m _
      _ = 2 ^ ((10 * d - 1) * m) := by rw [← pow_mul, Nat.mul_comm m]
  have hsplit_d : 10 * d = 1 + (10 * d - 1) := by omega
  have hS_split : S ≤ (nb + 1) * (nb + 1) ^ (10 * d - 1) := by
    calc S ≤ (nb + 1) ^ (10 * d) := hS
      _ = (nb + 1) ^ (1 + (10 * d - 1)) := by rw [← hsplit_d]
      _ = (nb + 1) * (nb + 1) ^ (10 * d - 1) := by rw [pow_add, pow_one]
  have roomS : 128 * S * Hval ≤ 2 ^ (10 * d * m) := by
    calc 128 * S * Hval
        ≤ 128 * ((nb + 1) * (nb + 1) ^ (10 * d - 1)) * Hval :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS_split)
      _ = (128 * (nb + 1) * Hval) * (nb + 1) ^ (10 * d - 1) := by ring
      _ ≤ 2 ^ m * 2 ^ ((10 * d - 1) * m) := Nat.mul_le_mul room1 hpow_extra
      _ = 2 ^ (m + (10 * d - 1) * m) := by rw [← pow_add]
      _ = 2 ^ (10 * d * m) := by
          congr 1
          have : 1 + (10 * d - 1) = 10 * d := by omega
          calc m + (10 * d - 1) * m = (1 + (10 * d - 1)) * m := by ring
            _ = 10 * d * m := by rw [this]
  have hk_eq : k = 2 * (10 * d * m) := by
    change 20 * d * m = 2 * (10 * d * m)
    ring
  calc 128 * S * Hval * 2 ^ k
      ≤ 2 ^ (10 * d * m) * 2 ^ k := Nat.mul_le_mul_right _ roomS
    _ = 2 ^ (10 * d * m) * 2 ^ (2 * (10 * d * m)) := by rw [hk_eq]
    _ = 8 ^ (10 * d * m) := by
        rw [show 2 * (10 * d * m) = (10 * d * m) + (10 * d * m) by ring,
          pow_add, ← mul_assoc, ← mul_pow, ← mul_pow]
        rfl
    _ ≤ 9 ^ (10 * d * m) := Nat.pow_le_pow_left (by decide) _
    _ = (3 ^ 2) ^ (10 * d * m) := rfl
    _ = 3 ^ (2 * (10 * d * m)) := by rw [← pow_mul]
    _ = 3 ^ k := by rw [← hk_eq]

private theorem field_miss_many (nb d Hval S countVal all : ℕ) (hd : 1 ≤ d)
    (hS : S ≤ (nb + 1) ^ (10 * d))
    (union : 3 ^ (printedCount nb d Hval) * countVal ≤ Hval * 2 ^ (printedCount nb d Hval) * all) :
    128 * S * countVal ≤ all := by
  let k := printedCount nb d Hval
  have h := Nat.mul_le_mul_left (128 * S) union
  have room := printed_count_room_many nb d Hval S hd hS
  change 128 * S * Hval * 2 ^ k ≤ 3 ^ k at room
  have hp : 0 < 3 ^ k := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hp
  calc 3 ^ k * (128 * S * countVal)
      = (128 * S) * (3 ^ k * countVal) := by ring
    _ ≤ (128 * S) * (Hval * 2 ^ k * all) := h
    _ = (128 * S * Hval * 2 ^ k) * all := by ring
    _ ≤ 3 ^ k * all := Nat.mul_le_mul_right _ room

private theorem price_by_bounds_local {A S : Type*} [Fintype A] [Nonempty A]
    [Fintype S] [Nonempty S] {k : ℕ} (drawFn : A → Option S) (GoodPred : (Fin k → S) → Prop)
    {bad fail : ℝ}
    (equal : ∀ q q', prob (fun t => drawFn t = some q) = prob (fun t => drawFn t = some q'))
    (bad_le : prob (fun q => ¬ GoodPred q) ≤ bad)
    (fail_le : prob (fun t => drawFn t = none) ≤ fail) :
    prob (fun t : Fin k → A => Bad GoodPred (assemble (fun i => drawFn (t i)))) ≤
      bad + (k : ℝ) * fail := by
  have rate := NativeProbeRejectionTable.bad_price (I := Fin k)
    (A := fun _ => A) (S := fun _ => S) (fun _ => drawFn) (fun _ => equal) GoodPred
  have cap' : (∑ _ : Fin k, prob (fun t => drawFn t = none)) ≤ (k : ℝ) * fail := by
    simp only [Finset.sum_const, Fintype.card_fin, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left fail_le (Nat.cast_nonneg _)
  exact prob_transfer_le (rate.trans (add_le_add (prob_transfer_le bad_le) cap'))

private theorem bad_price_many {N n : ℕ} (P : Proposal N n) (w S : ℕ)
    (hSpos : 0 < S) (hS : S ≤ (N.size + 1) ^ (10 * (n + 2)))
    {c : ℝ} (hc : 0 < c) {β} (s : ProbeAbsoluteField.Source P w c β) :
    prob (fun t : NativeProbeIdealField.Tape P w => Bad (Good P w) (NativeProbeIdealField.run P w t)) ≤
      1 / (128 * (S : ℝ)) + (count P : ℝ) * Real.exp (-(15 / 32) * (N.size : ℝ) ^ 2) := by
  obtain ⟨price, density⟩ := ProbeAbsoluteField.rates P w hc s
  obtain ⟨_, bound, unique, labels⟩ := NativeProbeParameters.roots P w
  have ht := precision_pos P w
  have ep : (0 : ℝ) < 15 / (32 * ((n + 2 : ℕ) : ℝ) * ((n + 2).factorial : ℝ) * (prec P w : ℝ) ^ 8) := by
    positivity
  haveI hbl : Nonempty (Block P w) := blocks_live P w
  haveI hpl : Nonempty (Population P w) := NativeProbeCappedDraw.accepted_live
    (NativeProbeIdealField.roots P) (window P w) (n + 2) (window_pos P w) (by omega)
    bound unique labels (ep.trans_le price)
  have hne : (NativeProbeInitializedTuple.pop P w).Nonempty :=
    hpl.elim (fun q => ⟨q.val, q.property⟩)
  let k := count P
  let Sset := NativeProbeInitializedTuple.pop P w
  let test := (fun qs : Fin k → SignedCertificates.Probe P.f =>
    ¬ SignedCertificates.Usable P.beta P.f P.A (keep P) qs)
  have simultaneous := ProbeTuples.simultaneous P.beta P.A (keep P) Sset (keptClasses P) k
    (fun z mem non => (mem_keptClasses P).mpr ⟨mem, non⟩) density
  have many := simultaneous.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (kept_card P).le))
  have printed := field_miss_many N.size (n + 2) (H P) S _ _ (by omega) hS many
  have ratio := NativeProbeFiniteSubsets.tuple_price Sset k test hne (128 * S) (by omega)
  have small : prob (fun q : Tuple P w => ¬ Good P w q) ≤ 1 / (128 * (S : ℝ)) := by
    have same : 128 * S * (@Finset.filter _ test (fun a => Classical.propDecidable (test a))
        (ProbeTuples.tuples Sset k)).card ≤ (ProbeTuples.tuples Sset k).card := by
      convert printed using 2
      all_goals first | rfl | (apply congrArg Finset.card; ext t; simp only [test, Finset.mem_filter])
    have denom : ((128 * S : ℕ) : ℝ) = 128 * (S : ℝ) := by push_cast; rfl
    exact (ratio same).trans_eq (congrArg (fun x : ℝ => 1 / x) denom)
  have fail := NativeProbeCappedDraw.printed_cap (NativeProbeIdealField.roots P) (window P w) (n + 2)
    (window_pos P w) (by omega) N.size (prec P w) (count P) ht price
  have eq (q q' : Population P w) :
      prob (fun t : Block P w => draw P w t = some q) =
        prob (fun t : Block P w => draw P w t = some q') :=
    NativeProbeCappedDraw.draw_point (NativeProbeIdealField.roots P) (window P w) (n + 2) (cap P w)
      (window_pos P w) (by omega) bound unique labels q q'
  have result := price_by_bounds_local (A := Block P w) (S := Population P w) (k := count P)
    (draw P w) (Good P w) eq small fail
  exact (sameProb _ _ _ _ (fun _ => Iff.rfl)).trans_le result

/-! ## Part 3: Tail arithmetic at `k + 1 ≤ 2 ^ N.size` -/

private theorem size_room32 (b : ℕ) (big : 2048 ≤ b) : 32 * b.size ≤ b := by
  have le : 11 ≤ b.size := Nat.lt_size.mpr ((by decide : 2 ^ 10 ≤ 2048).trans big)
  have upper (m : ℕ) : 32 * (m + 11) ≤ 2 ^ (m + 10) := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show m + 1 + 10 = m + 10 + 1 by omega, pow_succ]
      omega
  have h := upper (b.size - 11)
  rw [show b.size - 11 + 11 = b.size by omega,
      show b.size - 11 + 10 = b.size - 1 by omega] at h
  exact h.trans (Nat.lt_size.mp (by omega))

private theorem one_over_128_many {b : ℕ} (big : 2048 ≤ b) :
    (2 : ℝ) ^ b * ((b : ℝ) ^ (b + 128) * NativeProbeFailureArithmetic.x b) ≤ 1 / 128 := by
  let a := b ^ 2 / 8
  let k := b ^ 2 / 4
  have hsize := size_room32 b big
  have m : b + (b + 128) * b.size ≤ a := by
    change b + (b + 128) * b.size ≤ b ^ 2 / 8
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    rw [Nat.mul_comm _ 8]
    have hb1 : 1 ≤ b.size := by
      have := Nat.lt_size.mpr ((by decide : 2 ^ 0 ≤ 2048).trans big)
      omega
    have h1 : b + (b + 128) * b.size ≤ (2 * b + 128) * b.size := by
      have hmul : b * 1 ≤ b * b.size := Nat.mul_le_mul_left b hb1
      have hadd : b + (b + 128) * b.size ≤ b * b.size + (b + 128) * b.size := by omega
      calc b + (b + 128) * b.size
          ≤ b * b.size + (b + 128) * b.size := hadd
        _ = (2 * b + 128) * b.size := by ring
    have h2 : 8 * ((2 * b + 128) * b.size) ≤ (24 * b) * b.size := by
      have : 8 * (2 * b + 128) ≤ 24 * b := by omega
      calc 8 * ((2 * b + 128) * b.size) = (8 * (2 * b + 128)) * b.size := by ring
        _ ≤ (24 * b) * b.size := Nat.mul_le_mul_right _ this
    have h3 : (24 * b) * b.size ≤ b * (32 * b.size) := by
      rw [show (24 * b) * b.size = b * (24 * b.size) by ring]
      exact Nat.mul_le_mul_left b (by omega)
    have h4 : b * (32 * b.size) ≤ b ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left b hsize
    exact (Nat.mul_le_mul_left 8 h1).trans (h2.trans (h3.trans h4))
  have natPrefactor : 2 ^ b * b ^ (b + 128) ≤ 2 ^ a := by
    have hb : b ^ (b + 128) ≤ (2 ^ b.size) ^ (b + 128) :=
      Nat.pow_le_pow_left (Nat.lt_size_self b).le _
    have hb2 : (2 ^ b.size) ^ (b + 128) = 2 ^ ((b + 128) * b.size) := by
      rw [← pow_mul, Nat.mul_comm b.size]
    calc 2 ^ b * b ^ (b + 128)
        ≤ 2 ^ b * 2 ^ ((b + 128) * b.size) := Nat.mul_le_mul_left _ (hb.trans_eq hb2)
      _ = 2 ^ (b + (b + 128) * b.size) := by rw [← pow_add]
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) m
  have prefactor : (2 : ℝ) ^ b * (b : ℝ) ^ (b + 128) ≤ (2 : ℝ) ^ a := by
    exact_mod_cast natPrefactor
  have rawSmall : NativeProbeFailureArithmetic.x b ≤ (1 / 2 : ℝ) ^ k := by
    calc NativeProbeFailureArithmetic.x b
        ≤ (7 / 9 : ℝ) ^ (4 * k) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [k]; omega)
      _ = ((7 / 9 : ℝ) ^ 4) ^ k := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have cube : 64 ≤ b ^ 2 := (by decide : 64 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) _)
  have powSmall : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (a + 7) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [a, k]; omega)
  calc (2 : ℝ) ^ b * ((b : ℝ) ^ (b + 128) * NativeProbeFailureArithmetic.x b)
      = ((2 : ℝ) ^ b * (b : ℝ) ^ (b + 128)) * NativeProbeFailureArithmetic.x b := by ring
    _ ≤ (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ k :=
        mul_le_mul prefactor rawSmall (by unfold NativeProbeFailureArithmetic.x; positivity)
          (by positivity)
    _ ≤ (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + 7) :=
        mul_le_mul_of_nonneg_left powSmall (by positivity)
    _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

private theorem per_slot_tail_le {N n : ℕ} (P : Proposal N n)
    (big : 2048 ≤ N.size) (deg2 : 2 * (n + 2) ≤ N.size)
    (coeff : ∀ t, (P.form t).natAbs ≤ N) :
    (count P : ℝ) * Real.exp (-(15 / 32) * (N.size : ℝ) ^ 2) +
      (count P : ℝ) * (cap P (LateUniformProbeFamily.width N) : ℝ) *
        NativeProbeLiteralField.failure N (n + 2) ≤
      (N.size : ℝ) ^ (N.size + 128) * NativeProbeFailureArithmetic.x N.size := by
  let B : ℝ := N.size
  have bb : 2048 ≤ B := by dsimp only [B]; exact_mod_cast big
  have B0 : 0 ≤ B := by dsimp only [B]; positivity
  have B1 : 1 ≤ B := by linarith only [bb]
  have B2 : 2 ≤ B := by linarith only [bb]
  have bx : 0 ≤ NativeProbeFailureArithmetic.x N.size := by
    unfold NativeProbeFailureArithmetic.x; positivity
  have hcount : count P ≤ N.size ^ 8 :=
    PhysicalProbeSourceLaw.singleCap P (by omega) deg2 coeff
  have hdeg : n + 2 ≤ N.size := by omega
  have hprec : NativeProbeParameters.precision P (LateUniformProbeFamily.width N) ≤ N.size ^ 10 :=
    (PhysicalProbePrecisionBound.precisionBound P (LateUniformProbeFamily.width N) (by omega)
      deg2 coeff le_rfl).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hcap : cap P (LateUniformProbeFamily.width N) ≤ N.size ^ (N.size + 93) :=
    NativeProbeFailureArithmetic.cap_le big hdeg hprec hcount
  have kl : (count P : ℝ) ≤ B ^ 8 := by dsimp only [B]; exact_mod_cast hcount
  have pl : (cap P (LateUniformProbeFamily.width N) : ℝ) ≤ B ^ (N.size + 93) := by
    dsimp only [B]; exact_mod_cast hcap
  have dl : ((n + 2 : ℕ) : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast hdeg
  have e1 := mul_le_mul kl (NativeProbeFailureArithmetic.ideal_tail N.size) (Real.exp_nonneg _) (by positivity)
  have growth : B + (B ^ 2 * B ^ 2 + 1) ≤ B ^ 5 := by
    have sqB : B + 1 ≤ B ^ 2 := by nlinarith only [bb, mul_nonneg (show 0 ≤ B - 2 by linarith only [bb]) B0]
    have l : B + 1 ≤ B ^ 4 := sqB.trans (pow_le_pow_right₀ B1 (by decide))
    have r : 2 * B ^ 4 ≤ B ^ 5 := by
      rw [pow_succ, mul_comm 2]; exact mul_le_mul_of_nonneg_left B2 (by positivity)
    nlinarith only [l, r]
  have mix : NativeProbeLiteralField.failure N (n + 2) ≤ B ^ 5 * NativeProbeFailureArithmetic.x N.size := by
    unfold NativeProbeLiteralField.failure NativeProbeLiteralField.cycles NativeProbeLiteralProposalLaw.debit
    push_cast
    have dSq : ((n + 2 : ℕ) : ℝ) ^ 2 * B ^ 2 ≤ B ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) dl 2) (sq_nonneg B)
    have hsc := NativeProbeFailureArithmetic.scalars N.size
    have hterm1 : (((n : ℝ) + 2) * (7 / 9 : ℝ) ^ (N.size ^ 2)) ≤ B * NativeProbeFailureArithmetic.x N.size := by
      have hd' : (n : ℝ) + 2 ≤ B := by dsimp only [B]; exact_mod_cast hdeg
      exact mul_le_mul_of_nonneg_right hd' bx
    have hterm2 : (((n : ℝ) + 2) ^ 2 * (N.size : ℝ) ^ 2 + 1) * (1 / 2 : ℝ) ^ (N.size ^ 2) ≤
        (B ^ 2 * B ^ 2 + 1) * NativeProbeFailureArithmetic.x N.size := by
      have hd' : (n : ℝ) + 2 ≤ B := by dsimp only [B]; exact_mod_cast hdeg
      have hsq' : ((n : ℝ) + 2) ^ 2 * B ^ 2 + 1 ≤ B ^ 2 * B ^ 2 + 1 := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd' 2) (sq_nonneg B)
        linarith
      dsimp only [B] at hsq' ⊢
      exact mul_le_mul hsq' hsc (by positivity) (by positivity)
    calc ((n : ℝ) + 2) * (7 / 9 : ℝ) ^ (N.size ^ 2) +
          (((n : ℝ) + 2) ^ 2 * (N.size : ℝ) ^ 2 + 1) * (1 / 2 : ℝ) ^ (N.size ^ 2)
        ≤ B * NativeProbeFailureArithmetic.x N.size +
          (B ^ 2 * B ^ 2 + 1) * NativeProbeFailureArithmetic.x N.size := add_le_add hterm1 hterm2
      _ = (B + (B ^ 2 * B ^ 2 + 1)) * NativeProbeFailureArithmetic.x N.size := by ring
      _ ≤ B ^ 5 * NativeProbeFailureArithmetic.x N.size := mul_le_mul_of_nonneg_right growth bx
  have ex : B ^ 8 * B ^ (N.size + 93) * B ^ 5 = B ^ (N.size + 106) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (count P : ℝ) * Real.exp (-(15 / 32) * (N.size : ℝ) ^ 2) +
        (count P : ℝ) * (cap P (LateUniformProbeFamily.width N) : ℝ) *
          NativeProbeLiteralField.failure N (n + 2)
      ≤ B ^ 8 * NativeProbeFailureArithmetic.x N.size +
        (B ^ 8 * B ^ (N.size + 93)) * (B ^ 5 * NativeProbeFailureArithmetic.x N.size) :=
        add_le_add e1 (mul_le_mul (mul_le_mul kl pl (Nat.cast_nonneg _) (by positivity)) mix
          (by unfold NativeProbeLiteralField.failure NativeProbeLiteralField.cycles
                NativeProbeLiteralProposalLaw.debit; positivity) (by positivity))
    _ = (B ^ 8 + B ^ (N.size + 106)) * NativeProbeFailureArithmetic.x N.size := by rw [← ex]; ring
    _ ≤ (2 * B ^ (N.size + 106)) * NativeProbeFailureArithmetic.x N.size := by
        apply mul_le_mul_of_nonneg_right _ bx
        linarith only [pow_le_pow_right₀ B1 (show 8 ≤ N.size + 106 by omega)]
    _ ≤ B ^ (N.size + 128) * NativeProbeFailureArithmetic.x N.size := by
        apply mul_le_mul_of_nonneg_right _ bx
        have m : 2 * B ^ (N.size + 106) ≤ B ^ (N.size + 107) := by
          rw [show N.size + 107 = (N.size + 106) + 1 by omega, pow_succ, mul_comm 2]
          exact mul_le_mul_of_nonneg_left B2 (by positivity)
        exact m.trans (pow_le_pow_right₀ B1 (by omega))

theorem probe_64_many_slots_eventual (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ {k : ℕ} {n : NativeMixedLedger.FieldSlot k → ℕ}
        (P : (i : NativeMixedLedger.FieldSlot k) → NativeInitializedField.Proposal N (n i)),
        (∀ i, k + 1 ≤ (N.size + 1) ^ (10 * (n i + 2))) →
        k + 1 ≤ 2 ^ N.size →
        (∀ i, 2 * (n i + 2) ≤ N.size) →
        (∀ i, Odd (n i + 2)) →
        (∀ i t, ((P i).form t).natAbs ≤ N) →
        (FreshProbeTapeCm.reader P
            (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).mean
          (fun out => PrivateVirtualUniform.indicator
            (NativeProbeRejectionTable.Bad
              (LateUniformProbeFamily.Good P) out)) ≤ (1 / 64 : ℝ) := by
  obtain ⟨c, cp, src⟩ := BitProbeWeighted.sources BitArithmeticVerifiedSources.region
  filter_upwards [src, ProbeTowerAbsolutePool.eventuallyWide c,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2048] with N endpoint wide large
  intro k n P slots powSlots degrees odd coefficients
  change (RoughProbeFamilyReader.run P NativeLiteralPrimeTest.test
    (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).mean _ ≤ _
  rw [RoughProbeFamilyReader.run_mean]
  change prob (fun t : LateUniformProbeFamily.Tape P =>
    Bad (LateUniformProbeFamily.Good P) (LateUniformProbeFamily.run P t)) ≤ _
  let w := LateUniformProbeFamily.width N
  let A := LateUniformProbeFamily.FieldTape P
  let S := fun i => NativeProbeIdealField.Tuple (P i) w
  let drawFn := fun i => NativeProbeLiteralField.run (P i) w
  let yes := fun i => NativeProbeIdealField.Good (P i) w
  letI (i : FieldSlot k) : Fintype (A i) := LateUniformProbeFamily.fieldFinite P i
  haveI (i : FieldSlot k) : Nonempty (A i) := NativeProbeLiteralField.tape_live (P i) w
  let rate : ℝ := 1 / (128 * ((k + 1 : ℕ) : ℝ)) +
    (N.size : ℝ) ^ (N.size + 128) * NativeProbeFailureArithmetic.x N.size
  have per_slot (i : FieldSlot k) : prob (fun a : A i => Bad (yes i) (drawFn i a)) ≤ rate := by
    obtain ⟨β, aSrc⟩ := endpoint (P i) w (odd i) (wide (P i) w)
    have h1 := NativeProbeLiteralField.close_to_ideal (P i) w
    have h2 := bad_price_many (P i) w (k + 1) (Nat.succ_pos k) (slots i) cp aSrc
    have h3 := per_slot_tail_le (P i) large (degrees i) (coefficients i)
    dsimp only [rate, drawFn, yes]
    linarith only [h1, h2, h3]
  have eq : prob (fun t : LateUniformProbeFamily.Tape P =>
      Bad (LateUniformProbeFamily.Good P) (LateUniformProbeFamily.run P t)) =
      @prob (∀ i, A i) (@Pi.instFintype (FieldSlot k) A
        (fun i j => Classical.propDecidable (i = j)) _ (fun _ => inferInstance))
      (fun t => Bad (fun out : ∀ i, S i => ∀ j, yes j (out j))
        (assemble (fun j => drawFn j (t j)))) :=
    sameProb _ _ _ _ (fun _ => Iff.rfl)
  rw [eq]
  have hsum : @prob (∀ i, A i) (@Pi.instFintype (FieldSlot k) A
        (fun i j => Classical.propDecidable (i = j)) _ (fun _ => inferInstance))
      (fun t => Bad (fun out : ∀ i, S i => ∀ j, yes j (out j))
        (assemble (fun j => drawFn j (t j)))) ≤
      ∑ _i : FieldSlot k, rate :=
    (NativeProbeRejectionTable.field_union drawFn yes).trans
      (Finset.sum_le_sum (fun i _ => per_slot i))
  apply prob_transfer_le
  apply hsum.trans
  have hcard : Fintype.card (FieldSlot k) = k + 1 := by
    simp only [FieldSlot, Fintype.card_option, Fintype.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, rate, mul_add]
  have hleft : ((k + 1 : ℕ) : ℝ) * (1 / (128 * ((k + 1 : ℕ) : ℝ))) = 1 / 128 := by
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    field_simp
  have hpowCast : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N.size := by exact_mod_cast powSlots
  have hright : ((k + 1 : ℕ) : ℝ) *
      ((N.size : ℝ) ^ (N.size + 128) * NativeProbeFailureArithmetic.x N.size) ≤ 1 / 128 := by
    calc ((k + 1 : ℕ) : ℝ) *
          ((N.size : ℝ) ^ (N.size + 128) * NativeProbeFailureArithmetic.x N.size)
        ≤ (2 : ℝ) ^ N.size *
          ((N.size : ℝ) ^ (N.size + 128) * NativeProbeFailureArithmetic.x N.size) :=
          mul_le_mul_of_nonneg_right hpowCast
            (by unfold NativeProbeFailureArithmetic.x; positivity)
      _ ≤ 1 / 128 := one_over_128_many large
  linarith only [hleft, hright]

/-! ## Part 4: GroupedAux specialization `probe_64_grouped_eventual` -/

theorem probe_64_grouped_eventual (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ {k : ℕ}
        (P : (i : NativeMixedLedger.FieldSlot k) →
          NativeInitializedField.Proposal N (Wave3GExactAuxDegree.degree N - 2)),
        k ≤ 8 * N.size * LatePrivateCutoffs.units 1 N →
        (∀ i t, ((P i).form t).natAbs ≤ N) →
        (FreshProbeTapeCm.reader P
            (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).mean
          (fun out => PrivateVirtualUniform.indicator
            (NativeProbeRejectionTable.Bad
              (LateUniformProbeFamily.Good P) out)) ≤ (1 / 64 : ℝ) := by
  have huRate : BitYBackend.Rate (X := fun _ => Unit) 1
      (fun N _ => 8 * N.size * LatePrivateCutoffs.units 1 N + 1) := by
    have h1 := RetimedMainFloorSharpRateCm.units_rate (X := fun _ => Unit) (b := 1) (by norm_num)
    have h8b : BitYBackend.Rate (X := fun _ => Unit) 0 (fun N _ => 8 * N.size) :=
      (BitYBackend.Rate.c 8).left BitYBackend.Rate.bits
    simpa only [Rat.cast_one] using ((h8b.left h1).add ((BitYBackend.Rate.c 1).widen (by norm_num)))
  have hscale2 := (ActualFieldDegree.scale Coppersmith.kappa_u_pos).2
  have hgt1 : (1 : ℝ) < Coppersmith.kappa_u := by
    linarith [Coppersmith.kappa_u_bounds.1]
  have hlt2 : Coppersmith.kappa_u < 2 := by
    linarith [Coppersmith.kappa_u_bounds.2]
  filter_upwards [
    probe_64_many_slots_eventual rh grh,
    huRate.bound 1 zero_lt_one,
    hscale2.eventually (gt_mem_nhds hlt2),
    hscale2.eventually (lt_mem_nhds hgt1),
    NativeProbeActualMetadata.degree_half_eventually Coppersmith.kappa_u_pos.le,
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2048,
    eventually_gt_atTop 0]
    with N hMany hSlotsExp hScaleHi hScaleLo hDegHalf hHpos hBig hNpos
  intro k P hk hcoeff
  let d := ActualFieldDegree.degree Coppersmith.kappa_u N
  have hd_eq : Wave3GExactAuxDegree.degree N = d :=
    Wave3GExactAuxDegree.exact N hNpos
  obtain ⟨hOddD, hd3, _, _⟩ :=
    ActualFieldDegree.specification Coppersmith.kappa_u_pos.le hNpos
  have hn2 : Wave3GExactAuxDegree.degree N - 2 + 2 = d := by
    rw [hd_eq]; omega
  have hk_exp : ((k + 1 : ℕ) : ℝ) ≤ Real.exp (2 * IntegerInputScales.H N) := by
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((8 * N.size * LatePrivateCutoffs.units 1 N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hk 1
    have hrb := hSlotsExp ()
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hrb
    exact hle.trans hrb
  have hH_le_d : IntegerInputScales.H N ≤ (d : ℝ) * N.size.size * Real.log 2 := by
    have := (lt_div_iff₀ hHpos).mp hScaleLo
    linarith
  have hsz_ge11 : 11 ≤ N.size.size :=
    Nat.lt_size.mpr ((by decide : 2 ^ 10 ≤ 2048).trans hBig)
  -- Step A: `k + 1 ≤ (N.size + 1) ^ (10 * d)`
  have hpow10 : k + 1 ≤ (N.size + 1) ^ (10 * (Wave3GExactAuxDegree.degree N - 2 + 2)) := by
    rw [hn2]
    have h2_b : 2 ^ (N.size.size - 1) ≤ N.size :=
      Nat.lt_size.mp (by omega : N.size.size - 1 < N.size.size)
    have h2_sq : 2 ^ N.size.size ≤ (N.size + 1) ^ 2 := by
      have hle_exp : N.size.size ≤ 2 * (N.size.size - 1) := by omega
      calc 2 ^ N.size.size
          ≤ 2 ^ (2 * (N.size.size - 1)) := Nat.pow_le_pow_right (by decide) hle_exp
        _ = (2 ^ (N.size.size - 1)) ^ 2 := by rw [Nat.mul_comm 2, pow_mul]
        _ ≤ N.size ^ 2 := Nat.pow_le_pow_left h2_b 2
        _ ≤ (N.size + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2_5d : 2 ^ (5 * d * N.size.size) ≤ (N.size + 1) ^ (10 * d) := by
      calc 2 ^ (5 * d * N.size.size)
          = (2 ^ N.size.size) ^ (5 * d) := by rw [Nat.mul_comm (5 * d), pow_mul]
        _ ≤ ((N.size + 1) ^ 2) ^ (5 * d) := Nat.pow_le_pow_left h2_sq (5 * d)
        _ = (N.size + 1) ^ (10 * d) := by rw [← pow_mul]; congr 1; ring
    have hexp_le : Real.exp (2 * IntegerInputScales.H N) ≤
        ((2 ^ (5 * d * N.size.size) : ℕ) : ℝ) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2_5 : 2 * IntegerInputScales.H N ≤ (5 * d * N.size.size : ℕ) * Real.log 2 := by
        have hcast : ((5 * d * N.size.size : ℕ) : ℝ) = 5 * (d : ℝ) * (N.size.size : ℝ) := by
          push_cast; ring
        rw [hcast]
        have hH0 : 0 ≤ IntegerInputScales.H N := hHpos.le
        linarith
      calc Real.exp (2 * IntegerInputScales.H N)
          ≤ Real.exp ((5 * d * N.size.size : ℕ) * Real.log 2) := Real.exp_le_exp.mpr h2_5
        _ = (Real.exp (Real.log 2)) ^ (5 * d * N.size.size) := Real.exp_nat_mul (Real.log 2) _
        _ = ((2 ^ (5 * d * N.size.size) : ℕ) : ℝ) := by
            rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            push_cast; rfl
    have hreal : ((k + 1 : ℕ) : ℝ) ≤ (((N.size + 1) ^ (10 * d) : ℕ) : ℝ) :=
      hk_exp.trans (hexp_le.trans (by exact_mod_cast h2_5d))
    exact_mod_cast hreal
  -- Step B: `k + 1 ≤ 2 ^ N.size`
  have hpowB : k + 1 ≤ 2 ^ N.size := by
    let t := ActualFieldDegree.target Coppersmith.kappa_u N
    have hsz32 : 32 * N.size.size ≤ N.size := size_room32 N.size hBig
    have hb_pos : 0 < (N.size.size : ℝ) := by
      have : 1 ≤ N.size.size := by omega
      exact_mod_cast this
    have ht_cube : (t * (N.size.size : ℝ)) ^ 3 ≤ ((N.size : ℝ) / 5) ^ 3 := by
      have hcub : t ^ 3 * (N.size.size : ℝ) = Coppersmith.kappa_u ^ 3 * (N.size : ℝ) := by
        have hbz : 0 ≤ InputDegreeScale.bitQuot N := by
          unfold InputDegreeScale.bitQuot; positivity
        have hrc : ((InputDegreeScale.bitQuot N) ^ (1 / 3 : ℝ)) ^ 3 =
            InputDegreeScale.bitQuot N := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbz]; norm_num
        dsimp [t]
        rw [ActualFieldDegree.target, mul_pow, hrc, InputDegreeScale.bitQuot,
          mul_assoc, div_mul_cancel₀ _ hb_pos.ne']
      have hk3 : Coppersmith.kappa_u ^ 3 ≤ 8 := by
        have hk0 : 0 ≤ Coppersmith.kappa_u := Coppersmith.kappa_u_pos.le
        have : Coppersmith.kappa_u ≤ 2 := hlt2.le
        calc Coppersmith.kappa_u ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hk0 this 3
          _ = 8 := by norm_num
      have hszR : (32 : ℝ) * (N.size.size : ℝ) ≤ (N.size : ℝ) := by exact_mod_cast hsz32
      have hprod : (t * (N.size.size : ℝ)) ^ 3 =
          (t ^ 3 * (N.size.size : ℝ)) * (N.size.size : ℝ) * (N.size.size : ℝ) := by ring
      rw [hprod, hcub]
      have hstep1 : Coppersmith.kappa_u ^ 3 * (N.size : ℝ) ≤ 8 * (N.size : ℝ) :=
        mul_le_mul_of_nonneg_right hk3 (by positivity)
      have hstep2 : (N.size.size : ℝ) ≤ (N.size : ℝ) / 32 := by linarith
      have hstep3 : (8 * (N.size : ℝ)) * (N.size.size : ℝ) ≤
          (8 * (N.size : ℝ)) * ((N.size : ℝ) / 32) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
      have hstep4 : ((8 * (N.size : ℝ)) * ((N.size : ℝ) / 32)) * (N.size.size : ℝ) ≤
          ((8 * (N.size : ℝ)) * ((N.size : ℝ) / 32)) * ((N.size : ℝ) / 32) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
      have hstep5 : (Coppersmith.kappa_u ^ 3 * (N.size : ℝ)) * (N.size.size : ℝ) *
            (N.size.size : ℝ) ≤
          ((8 * (N.size : ℝ)) * ((N.size : ℝ) / 32)) * ((N.size : ℝ) / 32) := by
        have ha : (Coppersmith.kappa_u ^ 3 * (N.size : ℝ)) * (N.size.size : ℝ) ≤
            (8 * (N.size : ℝ)) * (N.size.size : ℝ) :=
          mul_le_mul_of_nonneg_right hstep1 hb_pos.le
        have hb' : (Coppersmith.kappa_u ^ 3 * (N.size : ℝ)) * (N.size.size : ℝ) *
              (N.size.size : ℝ) ≤
            ((8 * (N.size : ℝ)) * (N.size.size : ℝ)) * (N.size.size : ℝ) :=
          mul_le_mul_of_nonneg_right ha hb_pos.le
        exact hb'.trans ((mul_le_mul_of_nonneg_right hstep3 hb_pos.le).trans hstep4)
      have hstep6 : ((8 * (N.size : ℝ)) * ((N.size : ℝ) / 32)) * ((N.size : ℝ) / 32) ≤
          ((N.size : ℝ) / 5) ^ 3 := by
        have hdiff : ((N.size : ℝ) / 5) ^ 3 -
            ((8 * (N.size : ℝ)) * ((N.size : ℝ) / 32)) * ((N.size : ℝ) / 32) =
            (3 / 16000 : ℝ) * (N.size : ℝ) ^ 3 := by ring
        have hnn : 0 ≤ (3 / 16000 : ℝ) * (N.size : ℝ) ^ 3 := by positivity
        linarith only [hdiff, hnn]
      exact hstep5.trans hstep6
    have ht_le : t * (N.size.size : ℝ) ≤ (N.size : ℝ) / 5 := by
      by_contra hcon
      push_neg at hcon
      have hb5 : 0 ≤ (N.size : ℝ) / 5 := by positivity
      have hstrict : ((N.size : ℝ) / 5) ^ 3 < (t * (N.size.size : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hcon hb5 (by decide : (3 : ℕ) ≠ 0)
      linarith
    have hd_t : (d : ℝ) ≤ t + 5 := by
      have ht0 : 0 ≤ t := by unfold t ActualFieldDegree.target InputDegreeScale.bitQuot; positivity
      have hround := (ActualFieldDegree.rounding t).2.2.2
      change (d : ℝ) ≤ max 3 t + 2 at hround
      rcases le_total 3 t with h3 | h3
      · rw [max_eq_right h3] at hround; linarith
      · rw [max_eq_left h3] at hround; linarith
    have hd_sz : 2 * ((d : ℝ) * (N.size.size : ℝ)) ≤ (N.size : ℝ) := by
      have hszR : (32 : ℝ) * (N.size.size : ℝ) ≤ (N.size : ℝ) := by exact_mod_cast hsz32
      have h1 : (d : ℝ) * (N.size.size : ℝ) ≤ (t + 5) * (N.size.size : ℝ) :=
        mul_le_mul_of_nonneg_right hd_t hb_pos.le
      linarith
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have h2H_le : 2 * IntegerInputScales.H N ≤ (N.size : ℝ) * Real.log 2 := by
      calc 2 * IntegerInputScales.H N
          ≤ 2 * ((d : ℝ) * (N.size.size : ℝ) * Real.log 2) := by linarith
        _ = (2 * ((d : ℝ) * (N.size.size : ℝ))) * Real.log 2 := by ring
        _ ≤ (N.size : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hd_sz hlog2
    have hexp_b : Real.exp (2 * IntegerInputScales.H N) ≤ ((2 ^ N.size : ℕ) : ℝ) := by
      calc Real.exp (2 * IntegerInputScales.H N)
          ≤ Real.exp ((N.size : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h2H_le
        _ = (Real.exp (Real.log 2)) ^ N.size := Real.exp_nat_mul (Real.log 2) N.size
        _ = ((2 ^ N.size : ℕ) : ℝ) := by
            rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            push_cast; rfl
    exact_mod_cast (hk_exp.trans hexp_b)
  exact hMany P (fun _ => hpow10) hpowB (fun _ => by rw [hn2]; exact hDegHalf)
    (fun _ => by rw [hn2]; exact hOddD) hcoeff

end Wave3GConcreteProbeManySlotsCm

#print axioms Wave3GConcreteProbeManySlotsCm.proposalOfDraw
#print axioms Wave3GConcreteProbeManySlotsCm.probe_64_many_slots_eventual
#print axioms Wave3GConcreteProbeManySlotsCm.probe_64_grouped_eventual
