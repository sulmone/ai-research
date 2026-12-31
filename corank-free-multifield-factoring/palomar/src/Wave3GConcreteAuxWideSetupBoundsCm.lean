/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideSetupCm
public import WideEnumeratedSetupReceiptCm
public import CofinalGroupedAuxCm
public import WideCanonicalSetupFromGeometryCm
public import WideCanonicalFreshOpenCm
public import WideProbeSavedRowCm
public import Wave3GFixedProbeMountCm
public import FixedCompactProbeBudgetCm
public import BitTapePairCost
public import BitTapeTreeCubic
public import BitYBinaryRate
public import BitYParameters
public import Batteries.Tactic.OpenPrivate
import all CofinalGroupedAuxCm
import all BitTapePairCost
import all BitTapeTreeCubic
import all BitYBinaryRate
import all BitYParameters
public import CofinalFreshAuxCm
import all CofinalFreshAuxCm
public import GroupedAuxSetupFromGeometryCm
import all GroupedAuxSetupFromGeometryCm
public import GroupedAuxProbeMountCm
import all GroupedAuxProbeMountCm
public import FreshAuxProbeMountCm
import all FreshAuxProbeMountCm
public import AcceptedFieldArchiveCm
import all AcceptedFieldArchiveCm
public import ProbeBookEntryCm
import all ProbeBookEntryCm
public import CompactProbeArchiveCm
import all CompactProbeArchiveCm
public import AuxiliaryFromPlanCm
import all AuxiliaryFromPlanCm
public import ProbePreparationPortsCm
import all ProbePreparationPortsCm
public import ExactAuxProbeInputCm
import all ExactAuxProbeInputCm
public import CofinalWideNumericCm
import all CofinalWideNumericCm
public import CofinalAuxInputCm
public import GroupedAuxNumeralsCm
import all GroupedAuxNumeralsCm
public import GroupedAuxGeometryPortsCm
import all GroupedAuxGeometryPortsCm
import all CofinalWideSetupCm
import all WideFromSavedPlanCm
import all WideActualFreshSetupGeometryCm
import all SetupPacketSplitCm
import all FreshAuxPoolCm
import all FreshAuxSetupFromGeometryCm

public section

/-! Explicit work-bounded `.Exec` theorems and `BitYBackend.Rate (15 / 8)` bounds
for:
1. `CofinalWideSetupCm.block` on `CofinalWideSetupCm.initial (q N x) (j N x) (f N x)`
   (returning all postconditions of `WideEnumeratedSetupReceiptCm.wide_reached`
   plus the installed compact probe book at `FixedCompactProbeBudgetCm.fuel N`), and
2. `CofinalGroupedAuxCm.block` on `CofinalGroupedAuxCm.start (p N x) (j N x) (f N x)`
   (returning all postconditions of `CofinalGroupedAuxCm.reached`
   plus the installed compact probe book at `FixedCompactProbeBudgetCm.fuel N`). -/
noncomputable section
namespace Wave3GConcreteAuxWideSetupBoundsCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 2500000

open Filter BitTape BitXCode BitYCost BitYBackend
open BitYFeasible (Small)
open BitYBaseCalls (Coefficients initBody)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open BitYSetup (PricedRow)
open ExpandedRadixRecoveryCm (drawSub overlay overlay_at overlay_off injection_off)

open private setup numbers decode arm from CofinalFreshAuxCm
open private pre count run from CofinalGroupedAuxCm
open private boot aux from GroupedAuxSetupFromGeometryCm
open private groups from GroupedAuxProbeMountCm
open private poolPort_inj from FreshAuxProbeMountCm
open private add body finish mountBody from AcceptedFieldArchiveCm
open private pairLink install pass wrapCode skip from ProbeBookEntryCm
open private headerProgram extend_exec from CompactProbeArchiveCm

/-! ### 1. Generic width and `Rate` combinators -/

private theorem width_left_le (t : T) : TreeIO.width t.left ≤ TreeIO.width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b =>
    change TreeIO.width a ≤ TreeIO.width (.pair a b)
    rw [TreeIO.pair_width]
    omega

private theorem width_right_le (t : T) : TreeIO.width t.right ≤ TreeIO.width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b =>
    change TreeIO.width b ≤ TreeIO.width (.pair a b)
    rw [TreeIO.pair_width]
    omega

private theorem width_follow_le (path : List Bool) (t : T) :
    TreeIO.width (RunBandPlanCm.follow path t) ≤ TreeIO.width t := by
  induction path generalizing t with
  | nil => exact le_rfl
  | cons b path ih =>
    cases b
    · exact (ih t.left).trans (width_left_le t)
    · exact (ih t.right).trans (width_right_le t)

private theorem width_pair_rate {X : ℕ → Type} {a : ℝ} {f g : ∀ N, X N → T}
    (hf : Rate a (fun N x => TreeIO.width (f N x)))
    (hg : Rate a (fun N x => TreeIO.width (g N x))) :
    Rate a (fun N x => TreeIO.width (.pair (f N x) (g N x))) := by
  simpa only [TreeIO.pair_width] using (hf.add hg).add ((Rate.c 1).widen hf.sign)

private theorem width_num_rate {X : ℕ → Type} {k : Cost X}
    (hk : Rate 0 (fun N x => (k N x).size)) :
    Rate 0 (fun N x => TreeIO.width (num (k N x))) :=
  (((Rate.c 4).left hk).add (Rate.c 1)).mono (Eventually.of_forall fun N x => Genus.width_num (k N x))

private theorem treeIO_bill_rate {X : ℕ → Type} {a : ℝ}
    (p : T) (x y : ∀ N, X N → T) (b : ∀ N, X N → Bool) (n : Cost X)
    (hx : Rate a (fun N i => TreeIO.width (x N i)))
    (hy : Rate a (fun N i => TreeIO.width (y N i)))
    (hn : Rate a n) :
    Rate (a + (a + a)) (fun N i => TreeIO.bill p (x N i) (y N i) (b N i) (n N i)) := by
  let w : Cost X := fun N i => TreeIO.visits (x N i) (y N i) (n N i)
  have hw : Rate a w :=
    ((((Rate.c 40).left hx).add ((Rate.c 40).left hy)).add hn).add ((Rate.c 40).widen hx.sign)
  exact (TreeIO.cubic_rate p hw).mono
    (Eventually.of_forall fun N i => TreeIO.cubic_bound p (x N i) (y N i) (b N i) (n N i) (w N i) le_rfl)

private theorem treeIO_bill_rate0 {X : ℕ → Type}
    (p : T) (x y : ∀ N, X N → T) (b : ∀ N, X N → Bool) (n : Cost X)
    (hx : Rate 0 (fun N i => TreeIO.width (x N i)))
    (hy : Rate 0 (fun N i => TreeIO.width (y N i)))
    (hn : Rate 0 n) :
    Rate 0 (fun N i => TreeIO.bill p (x N i) (y N i) (b N i) (n N i)) := by
  simpa only [add_zero] using treeIO_bill_rate p x y b n hx hy hn

private theorem wrapSeedValue_width (s : T) :
    TreeIO.width (FreshAuxProbeMountCm.wrapSeedValue s) ≤
      6 * TreeIO.width s + TreeIO.width (BitYSetup.Field.headValue 0 0) + 12 := by
  unfold FreshAuxProbeMountCm.wrapSeedValue
  simp only [TreeIO.pair_width, TreeIO.nil_width]
  have h1 := width_left_le s
  have h2 := (width_left_le s.right).trans (width_right_le s)
  have h3 := (width_left_le s.right.right).trans ((width_right_le s.right).trans (width_right_le s))
  have h4 := (width_left_le s.right.right.right).trans
    ((width_right_le s.right.right).trans ((width_right_le s.right).trans (width_right_le s)))
  have h5 := (width_right_le s.right.right.right).trans
    ((width_right_le s.right.right).trans ((width_right_le s.right).trans (width_right_le s)))
  omega

theorem wrapFee_rate0 {X : ℕ → Type} {n h : Cost X}
    (hn : Rate 0 n) (hh : Rate 0 (fun N x => (h N x).size)) :
    Rate 0 (fun N x => FreshAuxProbeMountCm.wrapFee
      (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))) := by
  let sFn : ∀ N, X N → T := fun N x =>
    AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x))
  have hsW : Rate 0 (fun N x => TreeIO.width (sFn N x)) := by
    apply (WideActualFreshSetupGeometryCm.rate hn hh).mono
    exact Eventually.of_forall fun N x =>
      (width_left_le _).trans (width_right_le (FreshSetupPacketCm.payload N (n N x) (h N x) 1
        (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x))))
  have hOutW : Rate 0 (fun N x => TreeIO.width (FreshAuxProbeMountCm.wrapSeedValue (sFn N x))) :=
    (((Rate.c 6).left hsW).add (Rate.c (TreeIO.width (BitYSetup.Field.headValue 0 0) + 12))).mono
      (Eventually.of_forall fun N x => by have := wrapSeedValue_width (sFn N x); omega)
  have hBill := treeIO_bill_rate0 FreshAuxProbeMountCm.wrapProgram sFn
    (fun N x => FreshAuxProbeMountCm.wrapSeedValue (sFn N x)) (fun _ _ => false)
    (fun _ _ => 50) hsW hOutW (Rate.c 50)
  exact ((Rate.c 1).add (Rate.c 1)).add hBill

private structure PairData where
  n : ℕ
  k : ℕ
  v : ℕ
  a : ℕ
  b : ℕ

private def PairData.base (d : PairData) : ℕ :=
  d.n.size + d.k.size + d.v + d.a.size + d.b.size

private theorem pairData_small (code : T) :
    Small PairData.base (fun d => Pair.cost d.n d.k (BitZGate.fuel code d.n d.k d.v) d.a d.b) := by
  have nBits : Small PairData.base (fun d => d.n.size) :=
    Small.scale.mono fun d => by unfold PairData.base; omega
  have kBits : Small PairData.base (fun d => d.k.size) :=
    Small.scale.mono fun d => by unfold PairData.base; omega
  have visit : Small PairData.base (fun d => d.v) :=
    Small.scale.mono fun d => by unfold PairData.base; omega
  have aBits : Small PairData.base (fun d => d.a.size) :=
    Small.scale.mono fun d => by unfold PairData.base; omega
  have bBits : Small PairData.base (fun d => d.b.size) :=
    Small.scale.mono fun d => by unfold PairData.base; omega
  have packed : Small PairData.base (fun d => (BitYBatch.pack d.k 0).size) := by
    simp only [BitYBatch.size_pack, Nat.size_zero, Nat.add_zero]
    exact ((Small.const 2).mul kBits).add (.const 2)
  have steps := ((((((Small.const (BitXCursor.Heap.mountOps code).length).add
    ((Small.const 9).mul nBits)).add ((Small.const 11).mul kBits)).add (.const 15)).add (.const 12)).add
    (.const 8)).add (((Small.const 93).mul visit).add (.const 6))
  exact Pair.price_small nBits packed steps aBits bBits

private theorem pair_cost_rate0 {X : ℕ → Type} (code : T)
    (n k v a b : Cost X)
    (hn : Rate 0 (fun N x => (n N x).size))
    (hk : Rate 0 (fun N x => (k N x).size))
    (hv : Rate 0 v)
    (ha : Rate 0 (fun N x => (a N x).size))
    (hb : Rate 0 (fun N x => (b N x).size)) :
    Rate 0 (fun N x => Pair.cost (n N x) (k N x)
      (BitZGate.fuel code (n N x) (k N x) (v N x)) (a N x) (b N x)) := by
  obtain ⟨deg, hdeg⟩ := pairData_small code
  let base : Cost X := fun N x =>
    (n N x).size + (k N x).size + v N x + (a N x).size + (b N x).size
  have hbase : Rate 0 base := (((hn.add hk).add hv).add ha).add hb
  exact ((hbase.add (Rate.c 2)).pow deg).mono
    (Eventually.of_forall fun N x => hdeg ⟨n N x, k N x, v N x, a N x, b N x⟩)

private theorem expand_price_rate {X : ℕ → Type} {a : ℝ} {n : Cost X}
    (hn : Rate a n) :
    Rate a (fun N x => Expand.price (n N x).size (n N x)) := by
  have hs : Rate a (fun N x => (n N x).size) := hn.size.widen hn.sign
  exact (Rate.c 5).left ((hs.add hn).add ((Rate.c 1).widen hn.sign))

private theorem resident_proj_rate0 {X : ℕ → Type} (path : List Bool) {t : ∀ N, X N → T}
    (ht : Rate 0 (fun N x => TreeIO.width (t N x))) :
    Rate 0 (fun N x => ResidentTreeProjectionCm.fee path (t N x)) := by
  have hy : Rate 0 (fun N x => TreeIO.width (RunBandPlanCm.follow path (t N x))) :=
    ht.mono (Eventually.of_forall fun N x => width_follow_le path (t N x))
  have bill := treeIO_bill_rate0 (RunBandPlanCm.select path) t
    (fun N x => RunBandPlanCm.follow path (t N x)) (fun _ _ => false)
    (fun _ _ => RunBandPlanCm.selectFee path) ht hy (Rate.c _)
  unfold ResidentTreeProjectionCm.fee
  exact (((((((Rate.c 3).left ht).add (Rate.c 4)).add (Rate.c 1)).add (Rate.c 1)).add (Rate.c 1)).add bill).add
    ((Rate.c 1).add (((Rate.c 4).left hy).add (Rate.c 7))) |>.mono (Eventually.of_forall fun _ _ => by
      dsimp only; omega)

private theorem powCost_rate0 {X : ℕ → Type} (k : ℕ) :
    Rate (X := X) 0 (fun N _ => BitYArithmetic.powCost N.size k) := by
  have w : Rate (X := X) 0 (fun N _ => max 1 (N.size ^ k).size) := by
    apply (Rate.c 1 |>.add (((Rate.c k).left (Rate.bits (X := X)).size).add (Rate.c 1))).mono
    exact Eventually.of_forall fun N _ => by
      have h := BitYArithmetic.size_pow N.size k
      omega
  have step : Rate (X := X) 0 (fun N _ => BitYArithmetic.powStepCost (max 1 (N.size ^ k).size)) :=
    ((Rate.c 2).left (w.left (((Rate.c 64).left w).add (Rate.c 60)))).add (Rate.c 77)
  exact ((Rate.c k.size).left step).add (Rate.c 18)

private theorem timeBits_rate0 {X : ℕ → Type} :
    Rate (X := X) 0 (fun N _ => FifthWindowCase.timeBits N) := by
  have main_le : ∀ᶠ N : ℕ in atTop, FifthWindowCase.mainDegree N ≤ 2 * N.size + 3 := by
    filter_upwards [eventually_gt_atTop 0] with N pos
    rw [← BitYParameters.match_degree N pos]
    have h := BitYParameters.search_le N N.size
    omega
  apply ((((Rate.c 2).left (Rate.bits (X := X))).add (Rate.c 3)).left (Rate.bits (X := X)).size).mono
  filter_upwards [main_le] with N hN _
  exact Nat.mul_le_mul_right _ hN

private theorem scheduled_cutoff_size_rate0 {X : ℕ → Type} {a b : Cost X}
    (hb : ∀ N x, 0 < b N x) (hab : ∀ N x, a N x ≤ 3 * b N x) :
    Rate 0 (fun N x => (ScheduledThresholdCm.cutoff N (a N x) (b N x)).size) := by
  apply (((Rate.c 4).left (timeBits_rate0 (X := X))).add (Rate.c 1)).mono
  exact Eventually.of_forall fun N x => by
    rw [ScheduledThresholdCm.cutoff, Nat.size_pow]
    have h := ScheduledThresholdCm.exponent_le N (a N x) (b N x) (hb N x) (hab N x)
    omega

private theorem height_size_rate0 {X : ℕ → Type} {d : Cost X}
    (hd : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 0 < d N x) :
    Rate 0 (fun N x => (BitSeedSelection.IntegerSchedule.height N (d N x)).size) := by
  apply (Rate.bits (X := X)).mono
  filter_upwards [eventually_gt_atTop 0, hd] with N pos hdN x
  rw [BitSeedSelection.IntegerSchedule.height_exact N (d N x) pos (hdN x)]
  apply Nat.size_le_size
  have expLe : (1 : ℝ) / (d N x : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (hdN x))).mpr (Nat.one_le_cast.mpr (hdN x))
  have est : (N : ℝ) ^ (1 / (d N x : ℝ)) ≤ (N : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr pos) expLe
    rwa [Real.rpow_one] at h
  exact Nat.floor_le_of_le est

private theorem firstTrue_eq_local (bound target : ℕ) (test : ℕ → Bool) (hi : target ≤ bound)
    (exactly : ∀ i, test i = true ↔ target ≤ i) :
    BitSeedSelection.IntegerSchedule.firstTrue bound test = target := by
  by_cases zero : target = 0
  · have yes := (exactly 0).mpr zero.le
    simp [BitSeedSelection.IntegerSchedule.firstTrue, yes, zero]
  · have no : test 0 = false :=
      Bool.eq_false_iff.mpr (fun h => zero (Nat.le_zero.mp ((exactly 0).mp h)))
    have yes := (exactly bound).mpr hi
    let count := fun i => if test i then (1 : ℕ) else 0
    have span : bound - 0 ≤ 2 ^ bound.size := by
      simpa only [Nat.sub_zero] using (Nat.lt_size_self bound).le
    have found := PhysicalPrefixRank.find count 0 bound.size 0 bound span
      (by simp [count, no]) (by simp [count, yes]) (Nat.zero_le _)
    let a := PhysicalPrefixRank.seek count 0 bound.size 0 bound
    have notYet : ¬ test a = true := by
      intro e
      have upperCount : count a ≤ 0 := found.2.2.1
      simp [count, e] at upperCount
    have next : test (a + 1) = true := by
      cases e : test (a + 1)
      · have positiveCount : 0 < count (a + 1) := found.2.2.2
        simp [count, e] at positiveCount
      · rfl
    have above : a < target := lt_of_not_ge (fun h => notYet ((exactly a).mpr h))
    have below := (exactly (a + 1)).mp next
    have eq : a + 1 = target := by omega
    simpa only [BitSeedSelection.IntegerSchedule.firstTrue, no, Bool.false_eq_true, ite_false, a, count] using eq

private theorem actual_degree_le_half_size {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ5 : δ ≤ 5) :
    ∀ᶠ N : ℕ in atTop, 2 * ActualFieldDegree.degree δ N ≤ N.size := by
  filter_upwards [eventually_ge_atTop (2 ^ 100)] with N hN
  have npos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hbits : 100 ≤ N.size := by
    by_contra hlt
    have hlt' : N.size < 100 := Nat.lt_of_not_le hlt
    have h1 : N < 2 ^ N.size := Nat.lt_size_self N
    have h2 : 2 ^ N.size ≤ 2 ^ 100 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let v := 2 * (N.size / 4) - 1
  have hv_odd : Odd v := ⟨N.size / 4 - 1, by dsimp only [v]; omega⟩
  have hv_ge3 : 3 ≤ v := by dsimp only [v]; omega
  have hv_half : 2 * v ≤ N.size := by dsimp only [v]; omega
  have hv_lb : 49 ≤ v := by dsimp only [v]; omega
  have hv_q : N.size / 4 ≤ v := by dsimp only [v]; omega
  have hv_sq : 2401 ≤ v * v := Nat.mul_le_mul hv_lb hv_lb
  have hv_cube : 2401 * (N.size / 4) ≤ v ^ 3 := by
    have h1 : v * v * v = v ^ 3 := by ring
    rw [← h1]
    exact Nat.mul_le_mul hv_sq hv_q
  have h125 : 125 * N.size ≤ v ^ 3 := by omega
  have hss : 1 ≤ N.size.size := Nat.size_pos.mpr (by omega)
  have hnat : 125 * N.size ≤ v ^ 3 * N.size.size :=
    h125.trans (Nat.le_mul_of_pos_right _ hss)
  have hreal : δ ^ 3 * (N.size : ℝ) ≤ (v : ℝ) ^ 3 * (N.size.size : ℝ) := by
    have h5 : δ ^ 3 ≤ (5 : ℝ) ^ 3 := pow_le_pow_left₀ hδ0 hδ5 3
    have h5n : (5 : ℝ) ^ 3 * (N.size : ℝ) ≤ (v : ℝ) ^ 3 * (N.size.size : ℝ) := by
      have : (125 : ℝ) * (N.size : ℝ) ≤ (v : ℝ) ^ 3 * (N.size.size : ℝ) := by exact_mod_cast hnat
      linarith
    exact (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)).trans h5n
  obtain ⟨_, _, _, least⟩ := ActualFieldDegree.specification hδ0 npos
  have hd : ActualFieldDegree.degree δ N ≤ v := least v hv_odd hv_ge3 hreal
  omega

private theorem wide_degree_le_actual5 :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ProbePlanNumbersCm.Query), q.N = N →
      CofinalWideNumericCm.degree q ≤ ActualFieldDegree.degree 5 N := by
  filter_upwards [actual_degree_le_half_size (by norm_num : (0 : ℝ) ≤ 5) le_rfl,
    eventually_ge_atTop (2 ^ 10)] with N hhalf hN q hq
  have npos : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨odd, d3, lower, _⟩ := ActualFieldDegree.specification (by norm_num : (0 : ℝ) ≤ 5) npos
  obtain ⟨f, hf⟩ := odd
  let target := f - 1
  have hdt : ActualFieldDegree.degree 5 N = 2 * target + 3 := by
    change ActualFieldDegree.degree 5 N = 2 * f + 1 at hf
    dsimp only [target]
    omega
  have ht_le : target ≤ N.size := by omega
  have hlowNat : 5 ^ 3 * N.size ≤ (2 * target + 3) ^ 3 * N.size.size := by
    rw [← hdt]
    exact_mod_cast lower
  have htest_target : BitSeedSelection.IntegerSchedule.enoughDegree (3 * q.a) (2 * q.b) N target = true := by
    rw [BitSeedSelection.IntegerSchedule.enoughDegree, decide_eq_true_eq]
    have h3a : 3 * q.a ≤ 5 * (2 * q.b) := by have := q.bounded; omega
    have hpow : (3 * q.a) ^ 3 ≤ (5 * (2 * q.b)) ^ 3 := Nat.pow_le_pow_left h3a 3
    have h1 : (3 * q.a) ^ 3 * N.size ≤ (2 * q.b) ^ 3 * (5 ^ 3 * N.size) := by
      calc (3 * q.a) ^ 3 * N.size
          ≤ (5 * (2 * q.b)) ^ 3 * N.size := Nat.mul_le_mul_right _ hpow
        _ = (2 * q.b) ^ 3 * (5 ^ 3 * N.size) := by ring
    calc (3 * q.a) ^ 3 * N.size
        ≤ (2 * q.b) ^ 3 * (5 ^ 3 * N.size) := h1
      _ ≤ (2 * q.b) ^ 3 * ((2 * target + 3) ^ 3 * N.size.size) := Nat.mul_le_mul_left _ hlowNat
      _ = (2 * q.b) ^ 3 * (2 * target + 3) ^ 3 * N.size.size := by ring
  classical
  have hex : ∃ i, BitSeedSelection.IntegerSchedule.enoughDegree (3 * q.a) (2 * q.b) N i = true :=
    ⟨target, htest_target⟩
  let t0 := Nat.find hex
  have ht0_le_target : t0 ≤ target := Nat.find_min' hex htest_target
  have ht0_le_N : t0 ≤ N.size := ht0_le_target.trans ht_le
  have hexact : ∀ i, BitSeedSelection.IntegerSchedule.enoughDegree (3 * q.a) (2 * q.b) N i = true ↔ t0 ≤ i := by
    intro i
    constructor
    · exact fun hi => Nat.find_min' hex hi
    · intro hle
      have ht0 := Nat.find_spec hex
      rw [BitSeedSelection.IntegerSchedule.enoughDegree, decide_eq_true_eq] at ht0 ⊢
      have hmono : (2 * t0 + 3) ^ 3 ≤ (2 * i + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc (3 * q.a) ^ 3 * N.size
          ≤ (2 * q.b) ^ 3 * (2 * t0 + 3) ^ 3 * N.size.size := ht0
        _ ≤ (2 * q.b) ^ 3 * (2 * i + 3) ^ 3 * N.size.size :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono)
  have hft := firstTrue_eq_local N.size t0 _ ht0_le_N hexact
  rw [CofinalWideNumericCm.degree, ScheduledThresholdCm.degree, hq,
    BitSeedSelection.IntegerSchedule.degree, hft, hdt]
  omega

private theorem binary_fee_mono {d1 d2 : ℕ} (h : d1 ≤ d2) :
    BitYBinary.fee d1 ≤ BitYBinary.fee d2 := by
  unfold BitYBinary.fee BitYBinary.scale
  have hp : 2 ^ d1 ≤ 2 ^ d2 := Nat.pow_le_pow_right (by decide) h
  gcongr

private theorem wide_level_and_fee_rate0 {X : ℕ → Type}
    (q : ∀ N, X N → ProbePlanNumbersCm.Query) (sameN : ∀ N x, (q N x).N = N) :
    Rate 0 (fun N x => CofinalWideNumericCm.level (q N x)) ∧
    Rate 0 (fun N x => BitYBinary.fee (CofinalWideNumericCm.level (q N x) + 2)) := by
  have hdeg : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      CofinalWideNumericCm.degree (q N x) ≤ ActualFieldDegree.degree 5 N := by
    filter_upwards [wide_degree_le_actual5] with N hN x
    exact hN (q N x) (sameN N x)
  have hhalf := actual_degree_le_half_size (by norm_num : (0 : ℝ) ≤ 5) le_rfl
  constructor
  · apply (Rate.bits (X := X)).mono
    filter_upwards [hdeg, hhalf] with N hd hh x
    have h1 := hd x
    unfold CofinalWideNumericCm.level
    omega
  · apply (BitYBinary.fee_rate (X := X) (by norm_num : (0 : ℝ) < 5)).mono
    filter_upwards [hdeg] with N hd x
    have h3 : 3 ≤ CofinalWideNumericCm.degree (q N x) := by
      unfold CofinalWideNumericCm.degree ScheduledThresholdCm.degree BitSeedSelection.IntegerSchedule.degree
      omega
    have heq : CofinalWideNumericCm.level (q N x) + 2 = CofinalWideNumericCm.degree (q N x) := by
      unfold CofinalWideNumericCm.level
      omega
    rw [heq]
    exact binary_fee_mono (hd x)

private theorem grouped_level_and_fee_rate0 {X : ℕ → Type}
    (p : ∀ N, X N → CofinalGroupedAuxCm.Plan) (sameN : ∀ N x, (p N x).N = N) :
    Rate 0 (fun N x => CofinalGroupedAuxCm.n (p N x)) ∧
    Rate 0 (fun N x => BitYBinary.fee (CofinalGroupedAuxCm.n (p N x) + 2)) := by
  have hk_pos : (0 : ℝ) < Coppersmith.kappa_u := by linarith only [Coppersmith.kappa_u_bounds.1]
  have hk_le5 : Coppersmith.kappa_u ≤ 5 := by linarith only [Coppersmith.kappa_u_bounds.2]
  have hhalf := actual_degree_le_half_size hk_pos.le hk_le5
  constructor
  · apply (Rate.bits (X := X)).mono
    filter_upwards [eventually_gt_atTop 0, hhalf] with N pos hh x
    have hexact := Wave3GExactAuxDegree.exact N pos
    change Wave3GExactAuxDegree.degree (p N x).N - 2 ≤ N.size
    rw [sameN N x, hexact]
    omega
  · apply (BitYBinary.fee_rate (X := X) hk_pos).mono
    filter_upwards [eventually_gt_atTop 0] with N pos x
    have h3 : 3 ≤ Wave3GExactAuxDegree.degree N := by
      unfold Wave3GExactAuxDegree.degree
      omega
    have heq : CofinalGroupedAuxCm.n (p N x) + 2 = Wave3GExactAuxDegree.degree N := by
      change Wave3GExactAuxDegree.degree (p N x).N - 2 + 2 = Wave3GExactAuxDegree.degree N
      rw [sameN N x]
      omega
    rw [heq, Wave3GExactAuxDegree.exact N pos]

theorem planWidth_of_fixed_schedulePlan {X : ℕ → Type}
    (p : ∀ N, X N → CofinalGroupedAuxCm.Plan) (sameN : ∀ N x, (p N x).N = N)
    (literal : T) (fixed : ∀ N x, PlannedCompactSetupCm.schedulePlan (p N x).main = literal) :
    Rate 0 (fun N x => TreeIO.width (CofinalAuxInputCm.input (p N x))) := by
  refine ((((Rate.c 4).left (Rate.bits (X := X))).add (Rate.c (TreeIO.width literal))).add (Rate.c 2)).mono ?_
  exact Eventually.of_forall fun N x => by
    change TreeIO.width (.pair (num (p N x).N) (PlannedCompactSetupCm.schedulePlan (p N x).main)) ≤ _
    rw [TreeIO.pair_width, fixed, sameN]
    have h := Genus.width_num N
    omega

/-! ### 2. Explicit-work executions and rate bounds for deterministic setup blocks -/

@[expose] def decodeWithPrice (input : T) (work : ℕ) : ℕ :=
  (((3 * TreeIO.width input + 4) + 1 + 1) + 1 + work) + 1 + 3

open AuxiliaryFromPlanCm (empty) in
open private copy clean stamp evalLink from AuxiliaryFromPlanCm in
theorem decodeWith_exec (program input output : T) {work : ℕ}
    (run : (TreeIO.body program).Exec (TreeIO.state input true) (TreeIO.state output true) work) :
    (AuxiliaryFromPlanCm.decodeWith program).Exec
      (AuxiliaryFromPlanCm.bank (TreeIO.tape input) [] [] [] [] RunBandPlanCm.emptyPair)
      (AuxiliaryFromPlanCm.bank (TreeIO.tape input) (TreeIO.tape output) [] [] [] RunBandPlanCm.emptyPair)
      (decodeWithPrice input work) := by
  let x := TreeIO.tape input
  let y := TreeIO.tape output
  let copied := AuxiliaryFromPlanCm.bank x x [] [] [] empty
  let marked := AuxiliaryFromPlanCm.bank x x [] [] [] (Pair.setup [] [] [] [.bit true])
  let computed := AuxiliaryFromPlanCm.bank x y [] [] [] (Pair.setup [] [] [] [.bit true])
  have installed : copy.Exec (AuxiliaryFromPlanCm.bank x [] [] [] [] empty) copied (3 * x.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (port | names) no
      · cases port <;> first | rfl | exact (no rfl).elim
      · rfl)
  have armed : stamp.Exec copied marked 1 := by
    apply Order.Control.exec
    rintro (port | names)
    · cases port <;> rfl
    · cases names <;> rfl
  have calculation := evalLink.subrun run (m := marked) (s := computed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (port | i) unused
      · cases port <;> first | rfl | cases unused
      · cases i <;> rfl)
  have wiped : clean.Exec computed (AuxiliaryFromPlanCm.bank x y [] [] [] empty) 3 :=
    Block.clear_exec _ rfl rfl (by
      rintro (port | i) no
      · cases port <;> rfl
      · cases i <;> first | rfl | exact (no rfl).elim)
  have h := ((installed.seq armed).seq calculation).seq wiped
  simpa only [x, y, empty, TreeIO.tape_len, decodeWithPrice, AuxiliaryFromPlanCm.decodeWith] using h

def probePrepPrice (N n A fuel : ℕ) : ℕ :=
  let tok := TreeIO.token (ProbePreparationPortsCm.packet N n A fuel)
  Pair.cost tok 0
    (BitZGate.fuel ProbePreparationPortsCm.code tok 0 (ProbePreparationPortsCm.room N n A fuel))
    (BitXHeap.value (ProbePreparationPortsCm.prefixWord N n A)) fuel +
  1 + Expand.price fuel.size fuel

open private converter expand from ProbePreparationPortsCm in
theorem probePrep_exec (N n A fuel : ℕ) :
    let x := TreeIO.tape (ProbePreparationPortsCm.packet N n A fuel)
    ProbePreparationPortsCm.block.Exec
      (ProbePreparationPortsCm.bank (Pair.setup x [] [] []) [])
      (ProbePreparationPortsCm.bank
        (Pair.setup x [] (ProbeBookEntryCm.inputPrefix N n A) (Compact.bin fuel))
        (Arena.tally fuel))
      (probePrepPrice N n A fuel) := by
  intro x
  let mid := Pair.setup x [] (ProbeBookEntryCm.inputPrefix N n A) (Compact.bin fuel)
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

open private wire from ExactAuxProbeInputCm in
theorem exactAuxProbeInput_exec (N d A clock : ℕ) (m : Store ExactAuxProbeInputCm.Source Cell)
    (actual : m (.inl .probe) = TreeIO.tape (ProbePreparationPortsCm.packet N d A clock)) :
    ExactAuxProbeInputCm.block.Exec (ExactAuxProbeInputCm.start m)
      (ExactAuxProbeInputCm.afterNumbers N d A clock m) (probePrepPrice N d A clock) := by
  have packetEq : TreeIO.tape (ProbePreparationPortsCm.packet N d A clock) = m (.inl .probe) := actual.symm
  refine wire.subrun (probePrep_exec N d A clock)
    (m := ExactAuxProbeInputCm.start m) (s := ExactAuxProbeInputCm.afterNumbers N d A clock m) ?_ ?_ ?_
  · rintro (i | u)
    · cases i <;> first | rfl | exact packetEq
    · cases u; rfl
  · rintro (i | u)
    · cases i <;> first | rfl | exact packetEq
    · cases u; rfl
  · rintro (_ | (i | u)) no
    · rfl
    · cases i with
      | x | arg => rfl
      | first =>
        have impossible := no.symm.trans (wire.forward (.inl .first) ExactAuxProbeInputCm.prepPort rfl)
        cases impossible
      | second =>
        have impossible := no.symm.trans (wire.forward (.inl .second) (.inr (.inl .second)) rfl)
        cases impossible
    · cases u
      have impossible := no.symm.trans (wire.forward (.inr ()) ExactAuxProbeInputCm.clockPort rfl)
      cases impossible

open private prefix_size from ProbePreparationPortsCm in
theorem probePrep_rate {X : ℕ → Type} {a : ℝ} {n A clock : Cost X}
    (hn : Rate 0 (fun N x => (n N x).size))
    (hA : Rate 0 (fun N x => (A N x).size))
    (hclock : Rate a clock) :
    Rate a (fun N x => probePrepPrice N (n N x) (A N x) (clock N x)) := by
  have wN := width_num_rate (Rate.bits (X := X))
  have wn := width_num_rate hn
  have wA := width_num_rate hA
  have wC := width_num_rate hclock.size
  have wPkt : Rate 0 (fun N x => TreeIO.width (ProbePreparationPortsCm.packet N (n N x) (A N x) (clock N x))) :=
    width_pair_rate wN (width_pair_rate wn (width_pair_rate wA wC))
  have tokBits : Rate 0 (fun N x =>
      (TreeIO.token (ProbePreparationPortsCm.packet N (n N x) (A N x) (clock N x))).size) := by
    simpa only [TreeIO.size] using wPkt
  have roomRate : Rate 0 (fun N x => ProbePreparationPortsCm.room N (n N x) (A N x) (clock N x)) :=
    ((Rate.c 40).left (((wPkt.add wN).add wn).add wA)).add (Rate.c 100)
  have prefBits : Rate 0 (fun N x =>
      (BitXHeap.value (ProbePreparationPortsCm.prefixWord N (n N x) (A N x))).size) := by
    apply (((wN.add wn).add wA).add (Rate.c 3)).mono
    exact Eventually.of_forall fun N x => by
      rw [prefix_size]
      have hw : (ProbePreparationPortsCm.prefixWord N (n N x) (A N x)).length =
          TreeIO.width (num N) + TreeIO.width (num (n N x)) + TreeIO.width (num (A N x)) + 3 := by
        simp [ProbePreparationPortsCm.prefixWord, TreeIO.width]
        omega
      omega
  have pRate := pair_cost_rate0 ProbePreparationPortsCm.code
    (fun N x => TreeIO.token (ProbePreparationPortsCm.packet N (n N x) (A N x) (clock N x)))
    (fun _ _ => 0)
    (fun N x => ProbePreparationPortsCm.room N (n N x) (A N x) (clock N x))
    (fun N x => BitXHeap.value (ProbePreparationPortsCm.prefixWord N (n N x) (A N x)))
    clock tokBits (Rate.c _) roomRate prefBits hclock.size
  have eRate := expand_price_rate hclock
  exact ((pRate.widen hclock.sign).add ((Rate.c 1).widen hclock.sign)).add eRate

@[expose] def wideFromSavedPlanPrice (q : ProbePlanNumbersCm.Query) : ℕ :=
  ((decodeWithPrice (CofinalWideNumericCm.input q) (CofinalWideNumericCm.work q) + 1 +
    ResidentTreeProjectionCm.fee [false] (CofinalWideNumericCm.output q)) + 1 +
    ResidentTreeProjectionCm.fee [true] (CofinalWideNumericCm.output q))

open AuxiliaryFromPlanCm (empty) in
open private geometry probe from AuxiliaryFromPlanCm in
theorem wideFromSavedPlan_exec (q : ProbePlanNumbersCm.Query) :
    WideFromSavedPlanCm.block.Exec (WideFromSavedPlanCm.start q) (WideFromSavedPlanCm.finished q)
      (wideFromSavedPlanPrice q) := by
  let x := TreeIO.tape (CofinalWideNumericCm.input q)
  let y := CofinalWideNumericCm.output q
  let decoded := AuxiliaryFromPlanCm.bank x (TreeIO.tape y) [] [] [] empty
  let withGeo := AuxiliaryFromPlanCm.bank x (TreeIO.tape y) (TreeIO.tape y.left) [] [] empty
  have read := decodeWith_exec CofinalWideNumericCm.program _ _ (CofinalWideNumericCm.reached q)
  have geo := geometry.subrun (ResidentTreeProjectionCm.run [false] y)
    (m := decoded) (s := withGeo)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := geometry.forward ResidentTreeProjectionCm.result (.inl .geometry) rfl
        rw [hit] at off
        cases off
      · rfl)
  have packed := probe.subrun (ResidentTreeProjectionCm.run [true] y)
    (m := withGeo) (s := WideFromSavedPlanCm.finished q)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := probe.forward ResidentTreeProjectionCm.result (.inl .probe) rfl
        rw [hit] at off
        cases off
      · rfl)
  exact (read.seq geo).seq packed

def widePreparePrice (q : ProbePlanNumbersCm.Query) : ℕ :=
  (wideFromSavedPlanPrice q + 1 +
    probePrepPrice q.N (CofinalWideNumericCm.level q) (CofinalWideNumericCm.probeWidth q)
      (CofinalWideNumericCm.fuel q)) + 1 + 1

theorem widePrepare_exec (q : ProbePlanNumbersCm.Query) (j f : ℕ) :
    CofinalWideSetupCm.prepare.Exec (CofinalWideSetupCm.initial q j f)
      (CofinalWideSetupCm.ready q j f) (widePreparePrice q) := by
  let computed := WideFromSavedPlanCm.finished q
  let bare := FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank (Compact.source q.N j f) (FreshSetupEntryCm.blank [] 0) [] [])
    (fun _ => [])
  let a := CofinalFreshAuxCm.bank (ExactAuxProbeInputCm.start computed) bare
  let b := CofinalFreshAuxCm.bank
    (ExactAuxProbeInputCm.afterNumbers q.N (CofinalWideNumericCm.level q)
      (CofinalWideNumericCm.probeWidth q) (CofinalWideNumericCm.fuel q) computed) bare
  have first := decode.subrun (wideFromSavedPlan_exec q)
    (m := CofinalWideSetupCm.initial q j f) (s := a) (fun _ => rfl) (fun _ => rfl) (by
      rintro ((i | (_ | _)) | _) none
      · have impossible := none.symm.trans (decode.forward i (.inl (.inl i)) rfl)
        cases impossible
      · rfl
      · rfl
      · rfl)
  have second := numbers.subrun
    (exactAuxProbeInput_exec q.N (CofinalWideNumericCm.level q) (CofinalWideNumericCm.probeWidth q)
      (CofinalWideNumericCm.fuel q) computed rfl)
    (m := a) (s := b) (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) none
      · have impossible := none.symm.trans (numbers.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  have flag : (Order.Control.one arm).Exec b (CofinalWideSetupCm.ready q j f) 1 := by
    apply Order.Control.exec
    rintro (_ | (((i | _) | p) | _))
    · rfl
    · cases i <;> rfl
    · rfl
    · cases p <;> rfl
    · rfl
  exact (first.seq second).seq flag

open private fast from CofinalWideNumericCm in
theorem widePrepare_rate {X : ℕ → Type}
    (q : ∀ N, X N → ProbePlanNumbersCm.Query) (sameN : ∀ N x, (q N x).N = N)
    (literal : T) (fixed : ∀ N x, PlannedCompactSetupCm.schedulePlan (q N x) = literal) :
    Rate (5 / 8) (fun N x => widePreparePrice (q N x)) := by
  have wIn : Rate 0 (fun N x => TreeIO.width (CofinalWideNumericCm.input (q N x))) := by
    refine ((((Rate.c 4).left (Rate.bits (X := X))).add (Rate.c (TreeIO.width literal))).add (Rate.c 2)).mono ?_
    exact Eventually.of_forall fun N x => by
      change TreeIO.width (.pair (num (q N x).N) (PlannedCompactSetupCm.schedulePlan (q N x))) ≤ _
      rw [TreeIO.pair_width, fixed, sameN]
      have h := Genus.width_num N
      omega
  have hLev := (wide_level_and_fee_rate0 q sameN).1
  have hH : Rate 0 (fun N x => (CofinalWideNumericCm.height (q N x)).size) := by
    have hpos : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 0 < CofinalWideNumericCm.degree (q N x) :=
      Eventually.of_forall fun _ _ => by
        unfold CofinalWideNumericCm.degree ScheduledThresholdCm.degree BitSeedSelection.IntegerSchedule.degree
        omega
    have h1 := height_size_rate0 (X := X) (d := fun N x => CofinalWideNumericCm.degree (q N x)) hpos
    apply h1.mono
    exact Eventually.of_forall fun N x => by
      change (BitSeedSelection.IntegerSchedule.height (q N x).N
        (CofinalWideNumericCm.degree (q N x))).size ≤ _
      rw [sameN N x]
  have hBase : Rate 0 (fun N x => (CofinalWideNumericCm.probeWidth (q N x)).size) := Rate.c (1 : ℕ).size
  have hFuel : Rate (5 / 8) (fun N x => CofinalWideNumericCm.fuel (q N x)) := by
    simpa only [CofinalWideNumericCm.fuel, sameN] using FixedCompactProbeBudgetCm.fuel_rate (X := X)
  have wN := width_num_rate (Rate.bits (X := X))
  have wOut : Rate 0 (fun N x => TreeIO.width (CofinalWideNumericCm.output (q N x))) := by
    have wLeft : Rate 0 (fun N x => TreeIO.width
        (SetupFromGeometryCm.packet (q N x).N (CofinalWideNumericCm.level (q N x))
          (CofinalWideNumericCm.height (q N x)) 1)) := by
      have wqN : Rate 0 (fun N x => TreeIO.width (num (q N x).N)) := by
        simpa only [sameN] using wN
      exact width_pair_rate wqN (width_pair_rate (width_num_rate hLev.size)
        (width_pair_rate (width_num_rate hH) (Rate.c _)))
    have wRight : Rate 0 (fun N x => TreeIO.width
        (ProbePreparationPortsCm.packet (q N x).N (CofinalWideNumericCm.level (q N x))
          (CofinalWideNumericCm.probeWidth (q N x)) (CofinalWideNumericCm.fuel (q N x)))) := by
      have wqN : Rate 0 (fun N x => TreeIO.width (num (q N x).N)) := by
        simpa only [sameN] using wN
      exact width_pair_rate wqN (width_pair_rate (width_num_rate hLev.size)
        (width_pair_rate (width_num_rate hBase) (width_num_rate hFuel.size)))
    exact width_pair_rate wLeft wRight
  have wWork : Rate 0 (fun N x => CofinalWideNumericCm.work (q N x)) := by
    have hVis : Rate 0 (fun N x => (CofinalWideNumericCm.room (q N x) + 2) ^ BitYSeed.exp fast + 2) :=
      ((wIn.add (Rate.c 2)).pow _).add (Rate.c 2)
    exact treeIO_bill_rate0 CofinalWideNumericCm.program
      (fun N x => CofinalWideNumericCm.input (q N x))
      (fun N x => CofinalWideNumericCm.output (q N x))
      (fun _ _ => true) _ wIn wOut hVis
  have hDec : Rate 0 (fun N x => decodeWithPrice (CofinalWideNumericCm.input (q N x))
      (CofinalWideNumericCm.work (q N x))) :=
    (((((((Rate.c 3).left wIn).add (Rate.c 4)).add (Rate.c 1)).add (Rate.c 1)).add (Rate.c 1)).add wWork).add
      (Rate.c 1) |>.add (Rate.c 3)
  have hSaved : Rate 0 (fun N x => wideFromSavedPlanPrice (q N x)) :=
    (((hDec.add (Rate.c 1)).add (resident_proj_rate0 [false] wOut)).add (Rate.c 1)).add
      (resident_proj_rate0 [true] wOut)
  have hPrep : Rate (5 / 8) (fun N x => probePrepPrice (q N x).N (CofinalWideNumericCm.level (q N x))
      (CofinalWideNumericCm.probeWidth (q N x)) (CofinalWideNumericCm.fuel (q N x))) := by
    have := probePrep_rate hLev.size hBase hFuel
    simpa only [sameN] using this
  exact ((((hSaved.widen (by norm_num)).add ((Rate.c 1).widen (by norm_num))).add hPrep).add
    ((Rate.c 1).widen (by norm_num))).add ((Rate.c 1).widen (by norm_num))

/-! ### 2b. GroupedAux prepare and geometry ports explicit work & rates -/

open CofinalAuxInputCm (fast) in
def auxFromPlanPrice (p : CofinalAuxInputCm.Plan) : ℕ :=
  let work := TreeIO.bill CofinalAuxInputCm.program (CofinalAuxInputCm.input p)
    (CofinalAuxInputCm.output p) true
    ((CofinalAuxInputCm.width p + 2) ^ BitYSeed.exp fast + 2)
  (((decodeWithPrice (CofinalAuxInputCm.input p) work + 1 +
    ResidentTreeProjectionCm.fee [false, false] (CofinalAuxInputCm.output p)) + 1 +
    ResidentTreeProjectionCm.fee [false] (CofinalAuxInputCm.output p)) + 1 +
    ResidentTreeProjectionCm.fee [true] (CofinalAuxInputCm.output p))

open AuxiliaryFromPlanCm (empty) in
open private geometry bands probe from AuxiliaryFromPlanCm in
theorem auxFromPlan_exec (p : CofinalAuxInputCm.Plan) :
    AuxiliaryFromPlanCm.block.Exec (AuxiliaryFromPlanCm.start p) (AuxiliaryFromPlanCm.finished p)
      (auxFromPlanPrice p) := by
  let x := TreeIO.tape (CofinalAuxInputCm.input p)
  let y := CofinalAuxInputCm.output p
  let withGeo := AuxiliaryFromPlanCm.bank x (TreeIO.tape y) (TreeIO.tape y.left.left) [] [] empty
  let withBands := AuxiliaryFromPlanCm.bank x (TreeIO.tape y) (TreeIO.tape y.left.left) (TreeIO.tape y.left) [] empty
  have produced := decodeWith_exec CofinalAuxInputCm.program _ _ (CofinalAuxInputCm.run p)
  have geo := geometry.subrun (ResidentTreeProjectionCm.run [false, false] y)
    (m := AuxiliaryFromPlanCm.afterDecode p) (s := withGeo)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := geometry.forward ResidentTreeProjectionCm.result (.inl .geometry) rfl
        rw [hit] at off
        cases off
      · rfl)
  have schedule := bands.subrun (ResidentTreeProjectionCm.run [false] y)
    (m := withGeo) (s := withBands)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := bands.forward ResidentTreeProjectionCm.result (.inl .bands) rfl
        rw [hit] at off
        cases off
      · rfl)
  have prepared := probe.subrun (ResidentTreeProjectionCm.run [true] y)
    (m := withBands) (s := AuxiliaryFromPlanCm.finished p)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := probe.forward ResidentTreeProjectionCm.result (.inl .probe) rfl
        rw [hit] at off
        cases off
      · rfl)
  exact ((produced.seq geo).seq schedule).seq prepared

def freshAuxPreparePrice (p : CofinalFreshAuxCm.Plan) : ℕ :=
  (auxFromPlanPrice p + 1 +
    probePrepPrice p.N (CofinalFreshAuxCm.n p) (CofinalFreshAuxCm.cutoff p)
      (CofinalFreshAuxCm.fuel p)) + 1 + 1

theorem freshAuxPrepare_exec (p : CofinalFreshAuxCm.Plan) (j f : ℕ) :
    CofinalFreshAuxCm.prepare.Exec (CofinalFreshAuxCm.initial p j f)
      (CofinalFreshAuxCm.ready p j f) (freshAuxPreparePrice p) := by
  let common : Store CofinalFreshAuxCm.Setup Cell :=
    FreshAuxSetupFromGeometryCm.store
      (FreshSetupEntryCm.bank (Compact.source p.N j f) (FreshSetupEntryCm.blank [] 0) [] [])
      (fun _ => [])
  let a := CofinalFreshAuxCm.bank (ExactAuxProbeInputCm.start (AuxiliaryFromPlanCm.finished p)) common
  let b := CofinalFreshAuxCm.bank (ExactAuxProbeInputCm.after p (AuxiliaryFromPlanCm.finished p)) common
  have first := decode.subrun (auxFromPlan_exec p)
    (m := CofinalFreshAuxCm.initial p j f) (s := a)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((i | (t | u)) | _) none
      · have impossible := none.symm.trans (decode.forward i (.inl (.inl i)) rfl)
        cases impossible
      · cases t <;> rfl
      · cases u; rfl
      · rfl)
  have second := numbers.subrun
    (exactAuxProbeInput_exec p.N (CofinalFreshAuxCm.n p) (CofinalFreshAuxCm.cutoff p)
      (CofinalFreshAuxCm.fuel p) (AuxiliaryFromPlanCm.finished p) rfl)
    (m := a) (s := b)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) none
      · have impossible := none.symm.trans (numbers.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  have flag : (Order.Control.one arm).Exec b (CofinalFreshAuxCm.ready p j f) 1 := by
    apply Order.Control.exec
    rintro (_ | (((i | _) | a) | _))
    · rfl
    · cases i <;> rfl
    · rfl
    · cases a <;> rfl
    · rfl
  exact (first.seq second).seq flag

def groupedSizePrice (n : ℕ) : ℕ :=
  Pair.cost (TreeIO.token (num n)) 0
    (BitZGate.fuel (TreeNumericPortCm.code false) (TreeIO.token (num n)) 0
      (TreeNumericPortCm.visits (num n))) n 0 +
  1 + Expand.price n.size n

open private reader expand from GroupedAuxNumeralsCm in
theorem groupedSize_exec (n : ℕ) :
    GroupedAuxNumeralsCm.sizeBlock.Exec (GroupedAuxNumeralsCm.sizeStart n)
      (GroupedAuxNumeralsCm.sizeDone n) (groupedSizePrice n) := by
  let mid := GroupedAuxNumeralsCm.bank (Pair.setup (TreeIO.tape (num n)) [] (Compact.bin n) []) []
  have read := reader.subrun (TreeNumericPortCm.exec false (num n) n rfl)
    (m := GroupedAuxNumeralsCm.sizeStart n) (s := mid) (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) h
      · have impossible := h.symm.trans (reader.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  have count := expand.subrun (Expand.exec (Nat.lt_size_self n))
    (m := mid) (s := GroupedAuxNumeralsCm.sizeDone n)
    (by intro b; cases b <;> rfl) (by intro b; cases b <;> rfl) (by
      rintro (_ | i) h
      · rfl
      · cases i
        have impossible := h.symm.trans (expand.forward true (.inr ()) rfl)
        cases impossible)
  exact read.seq count

def groupedGeometryPortsPrice (N n h c : ℕ) : ℕ :=
  let pkt := SetupFromGeometryCm.packet N n h c
  let out := GroupedAuxNumeralsCm.output N n h c
  ((((((3 * TreeIO.width pkt + 4) + 1 + 1) + 1 +
    TreeIO.bill GroupedAuxNumeralsCm.program pkt out true (GroupedAuxNumeralsCm.visits N)) + 1 + 3) + 1 +
    ResidentTreeProjectionCm.fee [false] out) + 1 +
    ResidentTreeProjectionCm.fee [true] out) + 1 +
    groupedSizePrice c

open private prep clock reset decode geometry individualCount size from GroupedAuxGeometryPortsCm in
theorem groupedGeometryPorts_exec (N n h c : ℕ) :
    GroupedAuxGeometryPortsCm.block.Exec (GroupedAuxGeometryPortsCm.initial N n h c)
      (GroupedAuxGeometryPortsCm.settled N n h c) (groupedGeometryPortsPrice N n h c) := by
  let x := TreeIO.tape (SetupFromGeometryCm.packet N n h c)
  let y := GroupedAuxNumeralsCm.output N n h c
  let emptyP := RunBandPlanCm.emptyPair
  let flag := Pair.setup [] [] [] [.bit true]
  let copied := GroupedAuxGeometryPortsCm.bank emptyP x x [] [] []
  let armed := GroupedAuxGeometryPortsCm.bank flag x x [] [] []
  let decoded := GroupedAuxGeometryPortsCm.bank flag x (TreeIO.tape y) [] [] []
  let cleared := GroupedAuxGeometryPortsCm.bank emptyP x (TreeIO.tape y) [] [] []
  let hasGeometry := GroupedAuxGeometryPortsCm.bank emptyP x (TreeIO.tape y) (TreeIO.tape y.left) [] []
  let hasCount := GroupedAuxGeometryPortsCm.bank emptyP x (TreeIO.tape y) (TreeIO.tape y.left) (TreeIO.tape y.right) []
  have copyRun : prep.Exec (GroupedAuxGeometryPortsCm.initial N n h c) copied (3 * x.length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (i | i) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have flagRun : clock.Exec copied armed 1 := by
    apply Order.Control.exec
    rintro (i | i) <;> cases i <;> rfl
  have decodeRun := decode.subrun (GroupedAuxNumeralsCm.computed N n h c)
    (m := armed) (s := decoded) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i | i) off
      · rfl
      · cases i <;> try rfl
        have impossible := off.symm.trans (decode.forward .x (.inr .decoded) rfl)
        cases impossible)
  have resetRun : reset.Exec decoded cleared 3 := Block.clear_exec _ rfl rfl (by
    rintro (i | i) off
    · cases i <;> first | rfl | exact (off rfl).elim
    · cases i <;> rfl)
  have geoRun := geometry.subrun (ResidentTreeProjectionCm.run [false] y)
    (m := cleared) (s := hasGeometry)
    (by rintro (i | b) <;> cases ‹_› <;> rfl)
    (by rintro (i | b) <;> cases ‹_› <;> rfl) (by
      rintro (i | i) off
      · rfl
      · cases i <;> try rfl
        have impossible := off.symm.trans (geometry.forward (.inr true) (.inr .geometry) rfl)
        cases impossible)
  have countRun := individualCount.subrun (ResidentTreeProjectionCm.run [true] y)
    (m := hasGeometry) (s := hasCount)
    (by rintro (i | b) <;> cases ‹_› <;> rfl)
    (by rintro (i | b) <;> cases ‹_› <;> rfl) (by
      rintro (i | i) off
      · rfl
      · cases i <;> try rfl
        have impossible := off.symm.trans (individualCount.forward (.inr true) (.inr .individualCount) rfl)
        cases impossible)
  have last := size.subrun (groupedSize_exec c) (m := hasCount) (s := GroupedAuxGeometryPortsCm.settled N n h c)
    (by rintro (i | _); cases i <;> rfl; rfl)
    (by rintro (i | _); cases i <;> rfl; rfl) (by
      rintro (i | i) off
      · cases i <;> try rfl
        have impossible := off.symm.trans (size.forward (.inl .first) (.inl .first) rfl)
        cases impossible
      · cases i <;> try rfl
        have impossible := off.symm.trans (size.forward (.inr ()) (.inr .unary) rfl)
        cases impossible)
  have h := (((((copyRun.seq flagRun).seq decodeRun).seq resetRun).seq geoRun).seq countRun).seq last
  simpa only [x, y, TreeIO.tape_len, groupedGeometryPortsPrice, GroupedAuxGeometryPortsCm.block] using h

def groupedPreparePrice (p : CofinalGroupedAuxCm.Plan) : ℕ :=
  freshAuxPreparePrice p + 1 +
    groupedGeometryPortsPrice p.N (CofinalGroupedAuxCm.n p) (CofinalGroupedAuxCm.height p)
      (CofinalGroupedAuxCm.fields p)

private theorem groupedPrepare_exec (p : CofinalGroupedAuxCm.Plan) (j f : ℕ) :
    ((pre.subcall CofinalFreshAuxCm.prepare).seq
      (count.subcall GroupedAuxGeometryPortsCm.block)).Exec
      (CofinalGroupedAuxCm.start p j f) (CofinalGroupedAuxCm.prepared p j f)
      (groupedPreparePrice p) := by
  let emptyCounts : Store CofinalGroupedAuxCm.Counts Cell := fun _ => []
  let emptyScratch : Store CofinalGroupedAuxCm.Scratch Cell := fun _ => []
  let mid := CofinalGroupedAuxCm.bank (CofinalFreshAuxCm.ready p j f) emptyCounts emptyScratch
  have first := pre.subrun (freshAuxPrepare_exec p j f)
    (m := CofinalGroupedAuxCm.start p j f) (s := mid) (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) h
      · have impossible := h.symm.trans (pre.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  have second := count.subrun
    (groupedGeometryPorts_exec p.N (CofinalGroupedAuxCm.n p) (CofinalGroupedAuxCm.height p)
      (CofinalGroupedAuxCm.fields p))
    (m := mid) (s := CofinalGroupedAuxCm.prepared p j f)
    (by rintro (i | i) <;> cases ‹_› <;> rfl)
    (by rintro (i | i) <;> cases ‹_› <;> rfl) (by
      rintro (i | (i | i)) off
      · rfl
      · rcases i with (i | i)
        · have impossible := off.symm.trans (count.forward (.inl i) (.inr (.inl (.inl i))) rfl)
          cases impossible
        · cases i <;> try rfl
          all_goals
            first
            | have bad := off.symm.trans (count.forward (.inr .decoded) _ rfl)
              cases bad
            | have bad := off.symm.trans (count.forward (.inr .geometry) _ rfl)
              cases bad
            | have bad := off.symm.trans (count.forward (.inr .individualCount) _ rfl)
              cases bad
            | have bad := off.symm.trans (count.forward (.inr .unary) _ rfl)
              cases bad
      · rfl)
  exact first.seq second

open CofinalAuxInputCm (fast) in
theorem groupedPrepare_rate {X : ℕ → Type}
    (p : ∀ N, X N → CofinalGroupedAuxCm.Plan) (sameN : ∀ N x, (p N x).N = N)
    (planWidth : Rate 0 (fun N x => TreeIO.width (CofinalAuxInputCm.input (p N x))))
    (fieldsRate : Rate (13 / 100) (fun N x => CofinalGroupedAuxCm.fields (p N x))) :
    Rate (5 / 8) (fun N x => groupedPreparePrice (p N x)) := by
  have hLev := (grouped_level_and_fee_rate0 p sameN).1
  have hH : Rate 0 (fun N x => (CofinalGroupedAuxCm.height (p N x)).size) := by
    have hpos : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 0 < Wave3GExactAuxDegree.degree N :=
      Eventually.of_forall fun _ _ => by unfold Wave3GExactAuxDegree.degree; omega
    simpa only [CofinalGroupedAuxCm.height, CofinalFreshAuxCm.height, ExactAuxDegreeMountCm.height,
      CofinalAuxInputCm.Plan.numeric, sameN] using
      height_size_rate0 (X := X) (d := fun N _ => Wave3GExactAuxDegree.degree N) hpos
  have hCut : Rate 0 (fun N x => (CofinalGroupedAuxCm.cutoff (p N x)).size) := Rate.c (1 : ℕ).size
  have hFuel : Rate (5 / 8) (fun N x => CofinalGroupedAuxCm.fuel (p N x)) := by
    simpa only [CofinalGroupedAuxCm.fuel, CofinalFreshAuxCm.fuel, ExactAuxProbeInputCm.fuel, sameN] using
      FixedCompactProbeBudgetCm.fuel_rate (X := X)
  have wBands : Rate 0 (fun N x => TreeIO.width (ScaleBandPlanCm.specs (p N x).bands)) := by
    apply planWidth.mono
    exact Eventually.of_forall fun N x => by
      have h1 : ScaleBandPlanCm.specs (p N x).bands =
          (CofinalAuxInputCm.input (p N x)).right.right.right.right.right.right.right := rfl
      rw [h1]
      exact (width_right_le _).trans ((width_right_le _).trans ((width_right_le _).trans
        ((width_right_le _).trans ((width_right_le _).trans ((width_right_le _).trans
          (width_right_le _))))))
  have wN : Rate 0 (fun N x => TreeIO.width (num (p N x).N)) := by
    simpa only [sameN] using width_num_rate (Rate.bits (X := X))
  have wPkt : Rate 0 (fun N x => TreeIO.width
      (SetupFromGeometryCm.packet (p N x).N (CofinalGroupedAuxCm.n (p N x))
        (CofinalGroupedAuxCm.height (p N x)) (CofinalGroupedAuxCm.fields (p N x)))) :=
    width_pair_rate wN (width_pair_rate (width_num_rate hLev.size)
      (width_pair_rate (width_num_rate hH) (width_num_rate fieldsRate.size)))
  have wOut : Rate 0 (fun N x => TreeIO.width (CofinalAuxInputCm.output (p N x))) := by
    have wProbe : Rate 0 (fun N x => TreeIO.width
        (ProbePreparationPortsCm.packet (p N x).N (CofinalGroupedAuxCm.n (p N x))
          (CofinalGroupedAuxCm.cutoff (p N x)) (CofinalGroupedAuxCm.fuel (p N x)))) :=
      width_pair_rate wN (width_pair_rate (width_num_rate hLev.size)
        (width_pair_rate (width_num_rate hCut) (width_num_rate hFuel.size)))
    exact width_pair_rate (width_pair_rate wPkt wBands) wProbe
  have hAuxWork : Rate 0 (fun N x =>
      TreeIO.bill CofinalAuxInputCm.program (CofinalAuxInputCm.input (p N x))
        (CofinalAuxInputCm.output (p N x)) true
        ((CofinalAuxInputCm.width (p N x) + 2) ^ BitYSeed.exp fast + 2)) := by
    have hVis : Rate 0 (fun N x =>
        (CofinalAuxInputCm.width (p N x) + 2) ^ BitYSeed.exp fast + 2) :=
      ((planWidth.add (Rate.c 2)).pow _).add (Rate.c 2)
    exact treeIO_bill_rate0 CofinalAuxInputCm.program
      (fun N x => CofinalAuxInputCm.input (p N x))
      (fun N x => CofinalAuxInputCm.output (p N x))
      (fun _ _ => true) _ planWidth wOut hVis
  have hAuxPlan : Rate 0 (fun N x => auxFromPlanPrice (p N x)) := by
    have hDec : Rate 0 (fun N x => decodeWithPrice (CofinalAuxInputCm.input (p N x))
        (TreeIO.bill CofinalAuxInputCm.program (CofinalAuxInputCm.input (p N x))
          (CofinalAuxInputCm.output (p N x)) true
          ((CofinalAuxInputCm.width (p N x) + 2) ^ BitYSeed.exp fast + 2))) :=
      (((((((Rate.c 3).left planWidth).add (Rate.c 4)).add (Rate.c 1)).add (Rate.c 1)).add
        (Rate.c 1)).add hAuxWork).add (Rate.c 1) |>.add (Rate.c 3)
    exact (((((hDec.add (Rate.c 1)).add (resident_proj_rate0 [false, false] wOut)).add
      (Rate.c 1)).add (resident_proj_rate0 [false] wOut)).add (Rate.c 1)).add
      (resident_proj_rate0 [true] wOut)
  have hPrep : Rate (5 / 8) (fun N x => freshAuxPreparePrice (p N x)) := by
    have hpp : Rate (5 / 8) (fun N x => probePrepPrice (p N x).N (CofinalGroupedAuxCm.n (p N x))
        (CofinalGroupedAuxCm.cutoff (p N x)) (CofinalGroupedAuxCm.fuel (p N x))) := by
      have := probePrep_rate hLev.size hCut hFuel
      simpa only [sameN] using this
    exact ((((hAuxPlan.widen (by norm_num)).add ((Rate.c 1).widen (by norm_num))).add hpp).add
      ((Rate.c 1).widen (by norm_num))).add ((Rate.c 1).widen (by norm_num))
  have hGeoPorts : Rate (13 / 100) (fun N x => groupedGeometryPortsPrice (p N x).N
      (CofinalGroupedAuxCm.n (p N x)) (CofinalGroupedAuxCm.height (p N x))
      (CofinalGroupedAuxCm.fields (p N x))) := by
    have hGrp : Rate 0 (fun N x => (GroupedAuxNumeralsCm.groups (p N x).N).size) := by
      have g : Rate 0 (fun N x => GroupedAuxNumeralsCm.groups (p N x).N) := by
        simpa only [GroupedAuxNumeralsCm.groups, sameN] using (Rate.c 8).left (Rate.bits (X := X))
      exact g.size
    have wGOut : Rate 0 (fun N x => TreeIO.width
        (GroupedAuxNumeralsCm.output (p N x).N (CofinalGroupedAuxCm.n (p N x))
          (CofinalGroupedAuxCm.height (p N x)) (CofinalGroupedAuxCm.fields (p N x)))) :=
      width_pair_rate
        (width_pair_rate wN (width_pair_rate (width_num_rate hLev.size)
          (width_pair_rate (width_num_rate hH) (width_num_rate hGrp))))
        (width_num_rate fieldsRate.size)
    have hVis : Rate 0 (fun N x => GroupedAuxNumeralsCm.visits (p N x).N) := by
      simpa only [GroupedAuxNumeralsCm.visits, sameN] using
        (Rate.c 800).left ((Rate.bits (X := X)).add (Rate.c 1))
    have hBill := treeIO_bill_rate0 GroupedAuxNumeralsCm.program
      (fun N x => SetupFromGeometryCm.packet (p N x).N (CofinalGroupedAuxCm.n (p N x))
        (CofinalGroupedAuxCm.height (p N x)) (CofinalGroupedAuxCm.fields (p N x)))
      (fun N x => GroupedAuxNumeralsCm.output (p N x).N (CofinalGroupedAuxCm.n (p N x))
        (CofinalGroupedAuxCm.height (p N x)) (CofinalGroupedAuxCm.fields (p N x)))
      (fun _ _ => true) _ wPkt wGOut hVis
    have hFront : Rate 0 (fun N x =>
        ((((((3 * TreeIO.width (SetupFromGeometryCm.packet (p N x).N (CofinalGroupedAuxCm.n (p N x))
              (CofinalGroupedAuxCm.height (p N x)) (CofinalGroupedAuxCm.fields (p N x))) + 4) + 1 + 1) + 1 +
          TreeIO.bill GroupedAuxNumeralsCm.program _ _ true (GroupedAuxNumeralsCm.visits (p N x).N)) + 1 + 3) + 1 +
          ResidentTreeProjectionCm.fee [false] _) + 1 +
          ResidentTreeProjectionCm.fee [true] _)) :=
      ((((((((((((Rate.c 3).left wPkt).add (Rate.c 4)).add (Rate.c 1)).add (Rate.c 1)).add
        (Rate.c 1)).add hBill).add (Rate.c 1)).add (Rate.c 3)).add (Rate.c 1)).add
        (resident_proj_rate0 [false] wGOut)).add (Rate.c 1)).add (resident_proj_rate0 [true] wGOut)
    have hSize : Rate (13 / 100) (fun N x => groupedSizePrice (CofinalGroupedAuxCm.fields (p N x))) := by
      have wNum := width_num_rate fieldsRate.size
      have tokBits : Rate 0 (fun N x => (TreeIO.token (num (CofinalGroupedAuxCm.fields (p N x)))).size) := by
        simpa only [TreeIO.size] using wNum
      have vis : Rate 0 (fun N x => TreeNumericPortCm.visits (num (CofinalGroupedAuxCm.fields (p N x)))) :=
        ((Rate.c 40).left wNum).add (Rate.c 30)
      have pCost := pair_cost_rate0 (TreeNumericPortCm.code false)
        (fun N x => TreeIO.token (num (CofinalGroupedAuxCm.fields (p N x))))
        (fun _ _ => 0) _ (fun N x => CofinalGroupedAuxCm.fields (p N x)) (fun _ _ => 0)
        tokBits (Rate.c _) vis fieldsRate.size (Rate.c _)
      exact ((pCost.widen (by norm_num)).add ((Rate.c 1).widen (by norm_num))).add
        (expand_price_rate fieldsRate)
    exact ((hFront.widen (by norm_num)).add ((Rate.c 1).widen (by norm_num))).add hSize
  exact (hPrep.add ((Rate.c 1).widen (by norm_num))).add (hGeoPorts.widen (by norm_num))

/-! ### 2c. `WideCanonicalSetupFromGeometryCm.price` has `Rate 0` -/

theorem canonicalSetup_price_rate0 {X : ℕ → Type}
    {n h fields : Cost X}
    (hn : Rate 0 n)
    (hfee : Rate 0 (fun N x => BitYBinary.fee (n N x + 2)))
    (hh : Rate 0 (fun N x => (h N x).size))
    (hf : Rate 0 fields) :
    Rate 0 (fun N x => WideCanonicalSetupFromGeometryCm.price N (n N x) (h N x) (fields N x)) := by
  have wPay1 := WideActualFreshSetupGeometryCm.rate hn hh
  have wHeader : Rate 0 (fun N x => TreeIO.width
      (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])) :=
    wPay1.mono (Eventually.of_forall fun N x =>
      width_left_le (FreshSetupPacketCm.payload N (n N x) (h N x) 1
        (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x))))
  have wSeed : Rate 0 (fun N x => TreeIO.width
      (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))) :=
    wPay1.mono (Eventually.of_forall fun N x =>
      let pay := FreshSetupPacketCm.payload N (n N x) (h N x) 1
        (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x))
      (width_left_le pay.right).trans (width_right_le pay))
  have wPay : Rate 0 (fun N x => TreeIO.width
      (FreshSetupPacketCm.payload N (n N x) (h N x) (fields N x)
        (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))) :=
    width_pair_rate wHeader (width_pair_rate wSeed (width_num_rate hf.size))
  have wIn : Rate 0 (fun N x => TreeIO.width (FreshSetupPacketCm.input N (n N x) (h N x) (fields N x))) :=
    width_pair_rate (width_num_rate (Rate.bits (X := X)))
      (width_pair_rate (width_num_rate hn.size) (width_pair_rate (width_num_rate hh) (width_num_rate hf.size)))
  have hVisits : Rate 0 (fun N x => FreshSetupPacketCm.visits N (n N x)) := by
    have hSeed : Rate 0 (fun N x => FreshSeedMountCm.visits (n N x)) :=
      (BitYSeedBuild.price_rate (hn.add (Rate.c 2)) hfee).add (Rate.c 100)
    have hAux : Rate 0 (fun N (_ : X N) => (N.size + 2) ^ BitYSeed.exp BitYSeed.fast_auxScale) :=
      ((Rate.bits (X := X)).add (Rate.c 2)).pow _
    exact (((((((hSeed.add hAux).add (powCost_rate0 24)).add (powCost_rate0 3)).add
      (powCost_rate0 2)).add ((Rate.c 160).left (Rate.bits (X := X)))).add
      ((Rate.c 15).left (hn.add (Rate.c 2)).size)).add (Rate.c 500))
  have hBill := treeIO_bill_rate0 FreshSetupPacketCm.program
    (fun N x => FreshSetupPacketCm.input N (n N x) (h N x) (fields N x))
    (fun N x => FreshSetupPacketCm.payload N (n N x) (h N x) (fields N x)
      (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))
    (fun _ _ => false) _ wIn wPay hVisits
  have wMid : Rate 0 (fun N x => TreeIO.width
      (.pair (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])
        (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x))))) :=
    width_pair_rate wHeader wSeed
  have hSplit : Rate 0 (fun N x => SetupPacketSplitCm.price
      (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])
      (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))
      (fields N x)) := by
    let fvFun : Cost X := fun N x => SetupPacketSplitCm.firstVisits
      (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])
      (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))
      (fields N x)
    let svFun : Cost X := fun N x => SetupPacketSplitCm.secondVisits
      (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])
      (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))
    have fv : Rate 0 fvFun :=
      (((Rate.c 40).left wPay).add ((Rate.c 40).left wMid)).add (Rate.c 60)
    have sv : Rate 0 svFun :=
      ((((Rate.c 40).left wMid).add ((Rate.c 40).left wHeader)).add ((Rate.c 40).left wSeed)).add (Rate.c 60)
    have tokPay : Rate 0 (fun N x => (TreeIO.token (FreshSetupPacketCm.payload N (n N x) (h N x) (fields N x)
        (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))).size) := by
      simpa only [TreeIO.size] using wPay
    have tokMid : Rate 0 (fun N x => (TreeIO.token (.pair
        (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])
        (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x))))).size) := by
      simpa only [TreeIO.size] using wMid
    have tokH : Rate 0 (fun N x => (TreeIO.token (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])).size) := by
      simpa only [TreeIO.size] using wHeader
    have tokS : Rate 0 (fun N x => (TreeIO.token
        (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))).size) := by
      simpa only [TreeIO.size] using wSeed
    have p1 := pair_cost_rate0 SetupPacketSplitCm.firstCode
      (fun N x => TreeIO.token (FreshSetupPacketCm.payload N (n N x) (h N x) (fields N x)
        (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x))))
      (fun _ _ => 0) fvFun
      (fun N x => TreeIO.token (.pair
        (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])
        (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))))
      fields tokPay (Rate.c _) fv tokMid hf.size
    have p2 := pair_cost_rate0 SetupPacketSplitCm.secondCode
      (fun N x => TreeIO.token (.pair
        (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) [])
        (AddressPoolCm.seed N (n N x) (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x)))))
      (fun _ _ => 0) svFun
      (fun N x => TreeIO.token (ScanReader.buffer (FreshAddressTapeCm.header N (h N x)) []))
      (fun N x => TreeIO.token (AddressPoolCm.seed N (n N x)
        (WideActualFreshSetupGeometryCm.closure N (n N x) (h N x))))
      tokMid (Rate.c _) sv tokH tokS
    exact (((p1.add (Rate.c 1)).add p2).add (Rate.c 1)).add (expand_price_rate hf)
  exact (((hBill.add (Rate.c 1)).add hSplit).add (Rate.c 1)).add (Rate.c 1)

/-! ### 3. Explicit-work `CompactProbeArchiveCm.block` at `FixedCompactProbeBudgetCm.fuel N` -/

private theorem project_call_width {N n cap : ℕ}
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (bound : rows.length ≤ cap) :
    ∃ payload, Call AcceptedFieldArchiveCm.code (AcceptedFieldArchiveCm.cells rows)
        (.pair (num (AcceptedFieldArchiveCm.accepted outs).length) payload)
        (rows.length * AcceptedFieldArchiveCm.lapFee cap + 5) ∧
      RL (PricedRow n (BitYProbeCount.access (n + 3) + 20)) (AcceptedFieldArchiveCm.accepted outs) payload ∧
      TreeIO.width payload ≤ TreeIO.width (AcceptedFieldArchiveCm.cells rows) := by
  induction valid with
  | nil =>
    refine ⟨.nil, Call.body ((Within.arg.no Within.literal).mono (by simp)), rfl, le_rfl⟩
  | @cons x y xs ys related later ih =>
    obtain ⟨payload, rest, data, wPay⟩ := ih (by simpa using Nat.le_of_succ_le bound)
    obtain ⟨p, closure, equal, run⟩ := rest
    cases equal
    let ρ := TreeIO.frame body (AcceptedFieldArchiveCm.cells (y :: ys)) .nil
    have arg : Within .arg ρ (AcceptedFieldArchiveCm.cells (y :: ys)) 2 := Within.arg
    have tag : Within T.arg.fst.fst.fst ρ y.left 5 := arg.left.left.fst
    have self : Within .self ρ AcceptedFieldArchiveCm.code 2 := Within.self
    have recursed := Within.app self arg.right run
    have hstep : TreeIO.width (AcceptedFieldArchiveCm.cells (y :: ys)) =
        TreeIO.width y + 1 + 1 + TreeIO.width (AcceptedFieldArchiveCm.cells ys) + 1 := by
      simp [AcceptedFieldArchiveCm.cells, FieldArchiveDecodeCm.listTree, TreeIO.pair_width, TreeIO.nil_width]
    cases x with
    | failed =>
      have label : y.left = .nil := related.1
      rw [label] at tag
      refine ⟨payload, Call.body ((arg.yes (tag.no recursed)).mono ?_), data, by omega⟩
      unfold AcceptedFieldArchiveCm.lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | factor d proper =>
      have label : y.left = .tag 2 := related.1
      rw [label] at tag
      refine ⟨payload, Call.body ((arg.yes (tag.yes (tag.right.yes recursed))).mono ?_), data, by omega⟩
      unfold AcceptedFieldArchiveCm.lapFee
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | row a =>
      have label : y.left = .tag 1 := related.1
      rw [label] at tag
      let ctx := TreeIO.frame add (.pair (num (AcceptedFieldArchiveCm.accepted xs).length) payload) ρ
      have old : Within .outer ctx ρ 3 := Within.outer
      have row : Within T.outer.fst.fst.fst.snd.fst ctx y.right.left 8 :=
        old.left.left.left.snd.fst
      have count : Within T.arg.fst ctx (num (AcceptedFieldArchiveCm.accepted xs).length) 3 := Within.arg.left
      have output := (BitYPre.succ_apply count).mk (row.mk Within.arg.right)
      have whole : Within body ρ
          (.pair (num (AcceptedFieldArchiveCm.accepted (.row a :: xs)).length) (.pair y.right.left payload)) _ :=
        arg.yes (tag.yes (tag.right.no (Within.app Within.lam recursed output)))
      have hyrl : TreeIO.width y.right.left ≤ TreeIO.width y :=
        (width_left_le y.right).trans (width_right_le y)
      refine ⟨.pair y.right.left payload, Call.body (whole.mono ?_),
        ⟨y.right.left, payload, rfl, related.2.1.2, data⟩, ?_⟩
      · have aSize : (AcceptedFieldArchiveCm.accepted xs).length ≤ cap :=
          (List.length_filterMap_le _ _).trans
            (later.length_eq.trans_le (by simpa using Nat.le_of_succ_le bound))
        have width := Nat.size_le_size aSize
        unfold AcceptedFieldArchiveCm.lapFee
        simp only [List.length_cons, Nat.succ_mul]
        omega
      · rw [TreeIO.pair_width, hstep]
        omega

private theorem mount_call_width {N n cap : ℕ} (A : ℕ)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (bound : rows.length ≤ cap) :
    ∃ payload, let result := AcceptedFieldArchiveCm.ready N n A (AcceptedFieldArchiveCm.accepted outs).length payload
      Call AcceptedFieldArchiveCm.mountProgram
        (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells rows))
        (.pair result.1 (.bit result.2)) (AcceptedFieldArchiveCm.price rows.length cap) ∧
      RL (PricedRow n (BitYProbeCount.access (n + 3) + 20)) (AcceptedFieldArchiveCm.accepted outs) payload ∧
      TreeIO.width payload ≤ TreeIO.width (AcceptedFieldArchiveCm.cells rows) := by
  obtain ⟨payload, project, data, wPay⟩ := project_call_width valid bound
  refine ⟨payload, ?_, data, wPay⟩
  apply Call.body
  let ρ := TreeIO.frame mountBody (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells rows)) .nil
  have old : Within .arg ρ (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells rows)) 2 := Within.arg
  have read := project.run Within.literal old.right.right.right
  cases size : (AcceptedFieldArchiveCm.accepted outs).length with
  | zero =>
    rw [size] at read
    have finishRun : Within finish (TreeIO.frame finish (.pair (num 0) payload) ρ)
        (.pair .nil (.bit false)) 6 :=
      (Within.arg.left.no Within.literal).mono (by decide)
    exact (Within.app Within.lam read finishRun).mono (by unfold AcceptedFieldArchiveCm.price; omega)
  | succ m =>
    rw [size] at read
    let ctx := TreeIO.frame finish (.pair (num (m + 1)) payload) ρ
    have a : Within .arg ctx (.pair (num (m + 1)) payload) 2 := Within.arg
    have old : Within T.outer.fst ctx (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells rows)) 4 :=
      Within.outer.left
    have dec := BitYPre.pred_visit a.left
    rw [Nat.add_sub_cancel] at dec
    have packet := old.left.mk (old.right.left.mk (dec.mk (old.right.right.left.mk a.right)))
    have finishRun : Within finish ctx
        (.pair (SharedProbeTablesCm.input N n m A payload) (.bit true)) _ :=
      Within.positive a.left (Nat.succ_pos _) (packet.mk Within.literal)
    have sizeBound : (AcceptedFieldArchiveCm.accepted outs).length ≤ cap :=
      (List.length_filterMap_le _ _).trans (valid.length_eq.trans_le bound)
    have bits := Nat.size_le_size (size.symm ▸ sizeBound)
    exact (Within.app Within.lam read finishRun).mono (by unfold AcceptedFieldArchiveCm.price; omega)

theorem archive_length_le_cells (rows : List T) :
    (FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil)).length ≤
      TreeIO.width (AcceptedFieldArchiveCm.cells rows) := by
  induction rows with
  | nil => simp [FieldArchiveDecodeCm.archive, AcceptedFieldArchiveCm.cells, FieldArchiveDecodeCm.listTree]
  | cons y ys ih =>
    simp only [List.map_cons, FieldArchiveDecodeCm.archive, List.flatMap_cons, List.length_append,
      TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width, AcceptedFieldArchiveCm.cells,
      FieldArchiveDecodeCm.listTree, List.foldr_cons] at ih ⊢
    omega

theorem cells_width_le_of_bound (rows : List T) (rowW : ℕ) (h : ∀ y ∈ rows, TreeIO.width y ≤ rowW) :
    TreeIO.width (AcceptedFieldArchiveCm.cells rows) ≤ rows.length * (rowW + 3) + 1 := by
  induction rows with
  | nil => simp [AcceptedFieldArchiveCm.cells, FieldArchiveDecodeCm.listTree]
  | cons y ys ih =>
    have hy := h y List.mem_cons_self
    have hys := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [AcceptedFieldArchiveCm.cells, FieldArchiveDecodeCm.listTree, List.map_cons,
      List.foldr_cons, TreeIO.pair_width, TreeIO.nil_width, List.length_cons, Nat.succ_mul] at hys ⊢
    omega

theorem cells_width_rate {X : ℕ → Type} {a : ℝ}
    {rows : ∀ N, X N → List T} {slots rowW : Cost X}
    (hLen : ∀ᶠ N : ℕ in atTop, ∀ x : X N, (rows N x).length ≤ slots N x)
    (hElem : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ y ∈ rows N x, TreeIO.width y ≤ rowW N x)
    (hSlots : Rate a slots) (hRow : Rate 0 rowW) :
    Rate a (fun N x => TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))) := by
  apply ((hSlots.right (hRow.add (Rate.c 3))).add ((Rate.c 1).widen hSlots.sign)).mono
  filter_upwards [hLen, hElem] with N hl he x
  exact (cells_width_le_of_bound (rows N x) (rowW N x) (he x)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl x)) 1)

private def headerWidthBound (N n m A cellW : ℕ) : ℕ :=
  let s := 4 * N.size + 4 * n.size + 4 * n.size + cellW + 20
  let c := TreeIO.width BitYSetup.degree + TreeIO.width BitYSetup.absent +
    TreeIO.width BitYSetup.form + TreeIO.width BitYSetup.metadata
  4 * N.size + 4 * m.size + 4 * A.size + 4 * s + c + 30

private theorem probeHeader_width_le (N n m A : ℕ) {payload : T} {cellW : ℕ}
    (hp : TreeIO.width payload ≤ cellW) :
    TreeIO.width (FreshProbeTapeCm.header N m A (SharedProbeTablesCm.degrees N n payload)
      (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
      (SharedProbeTablesCm.sizes N n payload)) ≤ headerWidthBound N n m A cellW := by
  have wN := Genus.width_num N
  have wn := Genus.width_num n
  have wm := Genus.width_num m
  have wA := Genus.width_num A
  simp only [FreshProbeTapeCm.header, SharedProbeTablesCm.degrees, SharedProbeTablesCm.proposals,
    SharedProbeTablesCm.coeffs, SharedProbeTablesCm.sizes, BitYSetup.σ, TreeIO.pair_width,
    headerWidthBound]
  omega

private theorem compactHeader_width_le (N n m A : ℕ) {payload : T} {cellW : ℕ}
    (hp : TreeIO.width payload ≤ cellW) :
    TreeIO.width (Wave3GCompactProbeMount.header N m A (SharedProbeTablesCm.degrees N n payload)
      (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
      (SharedProbeTablesCm.sizes N n payload)) ≤ 2 * headerWidthBound N n m A cellW + 4 := by
  have h1 := probeHeader_width_le N n m A hp
  have wN := Genus.width_num N
  have wn := Genus.width_num n
  have wm := Genus.width_num m
  have wA := Genus.width_num A
  simp only [Wave3GCompactProbeMount.header, FreshProbeTapeCm.header, SharedProbeTablesCm.degrees,
    SharedProbeTablesCm.proposals, SharedProbeTablesCm.coeffs, SharedProbeTablesCm.sizes,
    BitYSetup.σ, TreeIO.pair_width, headerWidthBound] at h1 ⊢
  omega

private theorem buffer_nil_width (t : T) : TreeIO.width (ScanReader.buffer t []) = TreeIO.width t + 2 := by
  change TreeIO.width (.pair .nil t) = TreeIO.width t + 2
  rw [TreeIO.pair_width, TreeIO.nil_width]
  omega

def bookSetupCap (N n m A slots cellW flagLen : ℕ) : ℕ :=
  let beginCap := 2 * cellW + slots + 1 + 1 + (2 * (ProbeBookEntryCm.inputPrefix N n A).length + 2) + 1 + 1
  let mountW := 40 * (4 * N.size + 4 * n.size + 4 * A.size + cellW + 10) +
    40 * (4 * N.size + 4 * n.size + 4 * m.size + 4 * A.size + cellW + 15) +
    AcceptedFieldArchiveCm.price slots slots + 40
  let hCap := headerWidthBound N n m A cellW
  let instW := 40 * (4 * N.size + 4 * n.size + 4 * m.size + 4 * A.size + cellW + 15) +
    40 * hCap + 100 + 40
  let wrapW := 40 * hCap + 40 * (hCap + 2) + 7 + 40
  (beginCap + 1 + (TreeIO.cubic AcceptedFieldArchiveCm.mountProgram mountW + flagLen)) + 1 +
    ((TreeIO.cubic SharedProbeTablesCm.program instW + 1 + TreeIO.cubic wrapCode wrapW) + 2)

theorem wide_probe_book_setup_exec {N n slots : ℕ} (A : ℕ) (flags : List Cell)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ slots)
    {m : ℕ} (nonempty : (AcceptedFieldArchiveCm.accepted outs).length = m + 1) :
    ∃ payload cost,
      RL (PricedRow n (BitYProbeCount.access (n + 3) + 20)) (AcceptedFieldArchiveCm.accepted outs) payload ∧
      TreeIO.width payload ≤ TreeIO.width (AcceptedFieldArchiveCm.cells rows) ∧
      cost ≤ bookSetupCap N n m A slots (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) flags.length ∧
      ProbeBookEntryCm.block.Exec
        (ProbeBookEntryCm.bank (Pair.setup [] [] [] flags)
          (FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
          (ProbeBookEntryCm.inputPrefix N n A))
        (ProbeBookEntryCm.bank (ScanReader.waiting (FreshProbeTapeCm.header N m A
          (SharedProbeTablesCm.degrees N n payload) (SharedProbeTablesCm.proposals N n payload)
          (SharedProbeTablesCm.coeffs N n payload) (SharedProbeTablesCm.sizes N n payload)) []) [] []) cost := by
  obtain ⟨payload, mount, record, wPay⟩ := mount_call_width A valid length
  rw [nonempty] at mount
  let h := FreshProbeTapeCm.header N m A (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  let mid := ProbeBookEntryCm.bank (TreeIO.state (SharedProbeTablesCm.input N n m A payload) true) [] []
  have projectRun := pairLink.subrun (WideProbeBookInitialFlagCm.tree mount flags)
    (m := ProbeBookEntryCm.bank (Pair.setup (TreeIO.tape (AcceptedFieldArchiveCm.mountInput N n A
      (AcceptedFieldArchiveCm.cells rows))) [] [] (.bit true :: flags)) [] [])
    (s := mid) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | b) off
      · cases off
      · cases b <;> rfl)
  have installRun := pairLink.subrun (SharedProbeTablesCm.install_exec N n m A payload)
    (m := mid) (s := ProbeBookEntryCm.bank (TreeIO.state h true) [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | b) off
      · cases off
      · cases b <;> rfl)
  have wrapCall : Call wrapCode h (.pair (ScanReader.buffer h []) (.bit true)) 7 :=
    Call.body (((Within.literal.mk Within.arg).mk Within.literal).mono (by decide))
  have wrapped := pairLink.subrun (TreeIO.one wrapCall)
    (m := ProbeBookEntryCm.bank (TreeIO.state h true) [] [])
    (s := ProbeBookEntryCm.bank (ScanReader.waiting h []) [] [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | b) off; cases off; cases b <;> rfl)
  have next := Rational.Branch.choose_yes (D := skip) (cond := pass) rfl (installRun.seq wrapped)
  have whole := ((WideProbeBookInitialFlagCm.begin N n A (rows.map fun y => .pair y .nil) flags).seq
    projectRun).seq next
  refine ⟨payload, _, record, wPay, ?_, whole⟩
  have wN := Genus.width_num N
  have wn := Genus.width_num n
  have wm := Genus.width_num m
  have wA := Genus.width_num A
  have hBegin : ProbeBookEntryCm.price N n A (rows.map fun y => .pair y .nil) ≤
      2 * TreeIO.width (AcceptedFieldArchiveCm.cells rows) + slots + 1 + 1 +
        (2 * (ProbeBookEntryCm.inputPrefix N n A).length + 2) + 1 + 1 := by
    unfold ProbeBookEntryCm.price
    rw [List.length_map]
    change 2 * TreeIO.width (AcceptedFieldArchiveCm.cells rows) + rows.length + 1 + 1 +
      (2 * (ProbeBookEntryCm.inputPrefix N n A).length + 2) + 1 + 1 ≤ _
    omega
  have hMountIn : TreeIO.width (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells rows)) ≤
      4 * N.size + 4 * n.size + 4 * A.size + TreeIO.width (AcceptedFieldArchiveCm.cells rows) + 10 := by
    simp only [AcceptedFieldArchiveCm.mountInput, TreeIO.pair_width]
    omega
  have hSharedIn : TreeIO.width (SharedProbeTablesCm.input N n m A payload) ≤
      4 * N.size + 4 * n.size + 4 * m.size + 4 * A.size + TreeIO.width (AcceptedFieldArchiveCm.cells rows) + 15 := by
    simp only [SharedProbeTablesCm.input, TreeIO.pair_width]
    omega
  have hPriceLe : AcceptedFieldArchiveCm.price rows.length slots ≤ AcceptedFieldArchiveCm.price slots slots := by
    unfold AcceptedFieldArchiveCm.price
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) _) _
  have hProj : TreeIO.bill AcceptedFieldArchiveCm.mountProgram
      (AcceptedFieldArchiveCm.mountInput N n A (AcceptedFieldArchiveCm.cells rows))
      (SharedProbeTablesCm.input N n m A payload) true (AcceptedFieldArchiveCm.price rows.length slots) ≤
      TreeIO.cubic AcceptedFieldArchiveCm.mountProgram
        (40 * (4 * N.size + 4 * n.size + 4 * A.size + TreeIO.width (AcceptedFieldArchiveCm.cells rows) + 10) +
          40 * (4 * N.size + 4 * n.size + 4 * m.size + 4 * A.size +
            TreeIO.width (AcceptedFieldArchiveCm.cells rows) + 15) +
          AcceptedFieldArchiveCm.price slots slots + 40) :=
    TreeIO.cubic_bound _ _ _ _ _ _ (by unfold TreeIO.visits; omega)
  have hh : TreeIO.width h ≤ headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) :=
    probeHeader_width_le N n m A wPay
  have hInst : TreeIO.bill SharedProbeTablesCm.program (SharedProbeTablesCm.input N n m A payload) h true 100 ≤
      TreeIO.cubic SharedProbeTablesCm.program
        (40 * (4 * N.size + 4 * n.size + 4 * m.size + 4 * A.size +
            TreeIO.width (AcceptedFieldArchiveCm.cells rows) + 15) +
          40 * headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) + 100 + 40) :=
    TreeIO.cubic_bound _ _ _ _ _ _ (by unfold TreeIO.visits; omega)
  have hBuf : TreeIO.width (ScanReader.buffer h []) ≤
      headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) + 2 := by
    rw [buffer_nil_width]
    omega
  have hWrap : TreeIO.bill wrapCode h (ScanReader.buffer h []) true 7 ≤
      TreeIO.cubic wrapCode (40 * headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) +
        40 * (headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) + 2) + 7 + 40) :=
    TreeIO.cubic_bound _ _ _ _ _ _ (by unfold TreeIO.visits; omega)
  dsimp only [bookSetupCap, AcceptedFieldArchiveCm.ready, h] at hProj hInst hWrap ⊢
  omega

def compactProbeCap (N n m A L B H slots cellW flagLen fuel : ℕ) : ℕ :=
  let hCap := headerWidthBound N n m A cellW
  let extW := 40 * (hCap + 2) + 40 * (2 * hCap + 6) + 40 + 40
  let c := Wave3GCompactProbeMount.visit N m L B H
  let w := Wave3GCompactProbeMount.limitWidth N m
  let probeWork := fuel * 10 + 2 +
    BitTape.Private.Observe.fee Wave3GCompactProbeMount.program (2 * hCap + 4) c fuel w
  bookSetupCap N n m A slots cellW flagLen + 1 +
    ((TreeIO.cubic headerProgram extW + 1 + probeWork) + 2)

private theorem observe_fee_mono (p : T) {h1 h2 c m w : ℕ} (hh : h1 ≤ h2) :
    BitTape.Private.Observe.fee p h1 c m w ≤ BitTape.Private.Observe.fee p h2 c m w := by
  have hroom : BitTape.Private.Observe.room h1 c m w ≤ BitTape.Private.Observe.room h2 c m w := by
    unfold BitTape.Private.Observe.room
    omega
  unfold BitTape.Private.Observe.fee TreeIO.cubic TreeIO.gas
  dsimp only
  unfold Arena.segmentCost Boot.price Arena.work Arena.tick Extract.price Arena.price
  gcongr

set_option linter.constructorNameAsVariable false in
theorem wide_fixed_probe_archive_bounded {N n m : ℕ}
    (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
    (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
    (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N))
    (ok : Correct) (A : ℕ)
    {L K B H slots : ℕ} (w : Stream) (flags : List Cell)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ slots)
    (nonempty : (AcceptedFieldArchiveCm.accepted outs).length = m + 1)
    (tables : ∀ payload, RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
          (AcceptedFieldArchiveCm.accepted outs) payload →
      Resident P F same a cert ok A (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload) L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N n A (F i) (a i) 220 K ≤ B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H)
    (big : 64 ≤ N.size) (degrees : 2 * (n + 2) ≤ N.size)
    (coeff : ∀ i t, ((P i).form t).natAbs ≤ N) (fuel : ℕ)
    (enough : Wave3GCompactProbeMount.cap N m L B H ≤ fuel) :
    let word := BitZFair.readPrefix fuel w
    ∃ book tail,
      (FreshProbeTapeCm.reader P ok).read word = some (book, tail) ∧ Draw.Covers w 0 word ∧
      CompactProbeArchiveCm.block.Exec
        (ProbeArchiveRunCm.bank (ProbeBookEntryCm.bank (Pair.setup [] [] [] flags)
          (FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
          (ProbeBookEntryCm.inputPrefix N n A)) fuel)
        (ProbeArchiveRunCm.bank (ProbeBookEntryCm.bank
          (ScanReader.state word (Wave3GCompactProbeMount.encoded P book) false) [] []) 0)
        word
        (compactProbeCap N n m A L B H slots (TreeIO.width (AcceptedFieldArchiveCm.cells rows))
          flags.length fuel) := by
  intro word
  obtain ⟨payload, bookCost, archiveRows, wPay, hBookLe, installed⟩ :=
    wide_probe_book_setup_exec A flags valid length nonempty
  have res := tables payload archiveRows
  obtain ⟨book, tail, read, played, covers⟩ :=
    MainFixedProbePaidCm.mounted P F same a cert ok A res fees source big (fun _ => degrees) coeff w fuel enough
  have wrap := extend_exec N m A fuel (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  have prefetched := wrap.draw.seq played
  rw [List.nil_append] at prefetched
  have whole := ProbeArchiveRunCm.with_probe installed prefetched
  refine ⟨book, tail, read, covers, whole.mono ?_⟩
  have hh := probeHeader_width_le N n m A wPay
  have hh' := compactHeader_width_le N n m A wPay
  have hBuf1 : TreeIO.width (ScanReader.buffer (FreshProbeTapeCm.header N m A
      (SharedProbeTablesCm.degrees N n payload) (SharedProbeTablesCm.proposals N n payload)
      (SharedProbeTablesCm.coeffs N n payload) (SharedProbeTablesCm.sizes N n payload)) []) ≤
      headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) + 2 := by
    rw [buffer_nil_width]
    omega
  have hBuf2 : TreeIO.width (ScanReader.buffer (Wave3GCompactProbeMount.header N m A
      (SharedProbeTablesCm.degrees N n payload) (SharedProbeTablesCm.proposals N n payload)
      (SharedProbeTablesCm.coeffs N n payload) (SharedProbeTablesCm.sizes N n payload)) []) ≤
      2 * headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) + 6 := by
    rw [buffer_nil_width]
    omega
  have hExt : TreeIO.bill headerProgram
      (ScanReader.buffer (FreshProbeTapeCm.header N m A
        (SharedProbeTablesCm.degrees N n payload) (SharedProbeTablesCm.proposals N n payload)
        (SharedProbeTablesCm.coeffs N n payload) (SharedProbeTablesCm.sizes N n payload)) [])
      (ScanReader.buffer (Wave3GCompactProbeMount.header N m A
        (SharedProbeTablesCm.degrees N n payload) (SharedProbeTablesCm.proposals N n payload)
        (SharedProbeTablesCm.coeffs N n payload) (SharedProbeTablesCm.sizes N n payload)) []) true 40 ≤
      TreeIO.cubic headerProgram
        (40 * (headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) + 2) +
          40 * (2 * headerWidthBound N n m A (TreeIO.width (AcceptedFieldArchiveCm.cells rows)) + 6) + 40 + 40) :=
    TreeIO.cubic_bound _ _ _ _ _ _ (by unfold TreeIO.visits; omega)
  have hObs := observe_fee_mono Wave3GCompactProbeMount.program
    (c := Wave3GCompactProbeMount.visit N m L B H) (m := fuel)
    (w := Wave3GCompactProbeMount.limitWidth N m) hh'
  dsimp only [compactProbeCap, Wave3GFixedPrefix.work] at hExt hObs ⊢
  omega

theorem cap_rate_62 {X : ℕ → Type} {m L B H' : Cost X}
    (hm : Rate (13 / 100) m) (hL : Rate (13 / 100) L)
    (hB : Rate (49 / 100) B) (hH : Rate (49 / 100) H') :
    Rate (62 / 100) (fun N x => Wave3GCompactProbeMount.cap N (m N x) (L N x) (B N x) (H' N x)) := by
  have base := Wave3GProbeVisitRate.full_price_rate hm (hL.widen (by norm_num)) hB hH (by norm_num)
  rw [show (13 / 100 : ℝ) + 49 / 100 = 62 / 100 by norm_num] at base
  have cleanup := (Wave3GCompactProbeRate.collector_rate hm hL).widen
    (show (13 / 100 : ℝ) + 13 / 100 ≤ 62 / 100 by norm_num)
  have cRate : Rate (62 / 100) (fun N x => Wave3GCompactProbeMount.visit N (m N x) (L N x) (B N x) (H' N x)) :=
    ((base.add ((Rate.c 110).widen (by norm_num))).add cleanup).add ((Rate.c 150).widen (by norm_num))
  exact ((Rate.c 10).left cRate).add ((Rate.c 1).widen (by norm_num))

theorem compactProbeCap_rate {X : ℕ → Type}
    {n m A L B H' slots cellW flagLen : Cost X}
    (hn : Rate 0 (fun N x => (n N x).size))
    (hm : Rate (13 / 100) m)
    (hA : Rate 0 (fun N x => (A N x).size))
    (hL : Rate (13 / 100) L)
    (hB : Rate (49 / 100) B)
    (hH : Rate (49 / 100) H')
    (hSlots : Rate (13 / 100) slots)
    (hCellW : Rate (13 / 100) cellW)
    (hFlag : Rate 0 flagLen) :
    Rate (15 / 8) (fun N x => compactProbeCap N (n N x) (m N x) (A N x) (L N x) (B N x) (H' N x)
      (slots N x) (cellW N x) (flagLen N x) (FixedCompactProbeBudgetCm.fuel N)) := by
  have c13 (k : ℕ) : Rate (X := X) (13 / 100) (fun _ _ => k) := (Rate.c k).widen (by norm_num)
  have hN13 : Rate (X := X) (13 / 100) (fun N _ => N.size) := (Rate.bits (X := X)).widen (by norm_num)
  have hn13 := hn.widen (by norm_num : (0 : ℝ) ≤ 13 / 100)
  have hmS13 := hm.size.widen (by norm_num : (0 : ℝ) ≤ 13 / 100)
  have hA13 := hA.widen (by norm_num : (0 : ℝ) ≤ 13 / 100)
  have hHead : Rate (13 / 100) (fun N x => headerWidthBound N (n N x) (m N x) (A N x) (cellW N x)) := by
    have sRate : Rate (13 / 100) (fun N x => 4 * N.size + 4 * (n N x).size + 4 * (n N x).size + cellW N x + 20) :=
      (((((Rate.c 4).left hN13).add ((Rate.c 4).left hn13)).add ((Rate.c 4).left hn13)).add hCellW).add (c13 20)
    exact (((((((Rate.c 4).left hN13).add ((Rate.c 4).left hmS13)).add ((Rate.c 4).left hA13)).add
      ((Rate.c 4).left sRate)).add (c13 _)).add (c13 30))
  have hPref : Rate 0 (fun N x => (ProbeBookEntryCm.inputPrefix N (n N x) (A N x)).length) := by
    have wN := width_num_rate (Rate.bits (X := X))
    have wn := width_num_rate hn
    have wA := width_num_rate hA
    apply (((wN.add wn).add wA).add (Rate.c 3)).mono
    exact Eventually.of_forall fun N x => by
      simp [ProbeBookEntryCm.inputPrefix, TreeIO.tape_len]
      omega
  have hBook : Rate (39 / 100) (fun N x => bookSetupCap N (n N x) (m N x) (A N x)
      (slots N x) (cellW N x) (flagLen N x)) := by
    have hBegin : Rate (13 / 100) (fun N x => 2 * cellW N x + slots N x + 1 + 1 +
        (2 * (ProbeBookEntryCm.inputPrefix N (n N x) (A N x)).length + 2) + 1 + 1) :=
      (((((((Rate.c 2).left hCellW).add hSlots).add (c13 1)).add (c13 1)).add
        ((((Rate.c 2).left (hPref.widen (by norm_num))).add (c13 2)))).add (c13 1)).add (c13 1)
    have hPrice : Rate (13 / 100) (fun N x => AcceptedFieldArchiveCm.price (slots N x) (slots N x)) :=
      ((hSlots.right (((Rate.c 15).left hSlots.size).add (Rate.c 75))).add
        (((Rate.c 15).left hSlots.size).widen (by norm_num))).add (c13 120)
    have hMountW : Rate (13 / 100) (fun N x =>
        40 * (4 * N.size + 4 * (n N x).size + 4 * (A N x).size + cellW N x + 10) +
        40 * (4 * N.size + 4 * (n N x).size + 4 * (m N x).size + 4 * (A N x).size + cellW N x + 15) +
        AcceptedFieldArchiveCm.price (slots N x) (slots N x) + 40) := by
      have t1 := ((((Rate.c 4).left hN13).add ((Rate.c 4).left hn13)).add ((Rate.c 4).left hA13)).add
        hCellW |>.add (c13 10)
      have t2 := (((((Rate.c 4).left hN13).add ((Rate.c 4).left hn13)).add ((Rate.c 4).left hmS13)).add
        ((Rate.c 4).left hA13)).add hCellW |>.add (c13 15)
      exact ((((Rate.c 40).left t1).add ((Rate.c 40).left t2)).add hPrice).add (c13 40)
    have hInstW : Rate (13 / 100) (fun N x =>
        40 * (4 * N.size + 4 * (n N x).size + 4 * (m N x).size + 4 * (A N x).size + cellW N x + 15) +
        40 * headerWidthBound N (n N x) (m N x) (A N x) (cellW N x) + 100 + 40) := by
      have t2 := (((((Rate.c 4).left hN13).add ((Rate.c 4).left hn13)).add ((Rate.c 4).left hmS13)).add
        ((Rate.c 4).left hA13)).add hCellW |>.add (c13 15)
      exact ((((Rate.c 40).left t2).add ((Rate.c 40).left hHead)).add (c13 100)).add (c13 40)
    have hWrapW : Rate (13 / 100) (fun N x =>
        40 * headerWidthBound N (n N x) (m N x) (A N x) (cellW N x) +
        40 * (headerWidthBound N (n N x) (m N x) (A N x) (cellW N x) + 2) + 7 + 40) :=
      ((((Rate.c 40).left hHead).add ((Rate.c 40).left (hHead.add (c13 2)))).add (c13 7)).add (c13 40)
    have cM := TreeIO.cubic_rate AcceptedFieldArchiveCm.mountProgram hMountW
    have cI := TreeIO.cubic_rate SharedProbeTablesCm.program hInstW
    have cW := TreeIO.cubic_rate wrapCode hWrapW
    have h39 : (13 / 100 : ℝ) + (13 / 100 + 13 / 100) = 39 / 100 := by norm_num
    rw [h39] at cM cI cW
    exact (((hBegin.widen (by norm_num)).add ((Rate.c 1).widen (by norm_num))).add
      (cM.add (hFlag.widen (by norm_num)))).add ((Rate.c 1).widen (by norm_num)) |>.add
      (((cI.add ((Rate.c 1).widen (by norm_num))).add cW).add ((Rate.c 2).widen (by norm_num)))
  have hExt : Rate (39 / 100) (fun N x =>
      let hCap := headerWidthBound N (n N x) (m N x) (A N x) (cellW N x)
      TreeIO.cubic headerProgram (40 * (hCap + 2) + 40 * (2 * hCap + 6) + 40 + 40)) := by
    have hExtW : Rate (13 / 100) (fun N x =>
        40 * (headerWidthBound N (n N x) (m N x) (A N x) (cellW N x) + 2) +
        40 * (2 * headerWidthBound N (n N x) (m N x) (A N x) (cellW N x) + 6) + 40 + 40) :=
      ((((Rate.c 40).left (hHead.add (c13 2))).add
        ((Rate.c 40).left (((Rate.c 2).left hHead).add (c13 6)))).add (c13 40)).add (c13 40)
    have cE := TreeIO.cubic_rate headerProgram hExtW
    rwa [show (13 / 100 : ℝ) + (13 / 100 + 13 / 100) = 39 / 100 by norm_num] at cE
  have hProbe : Rate (15 / 8) (fun N x =>
      FixedCompactProbeBudgetCm.fuel N * 10 + 2 +
      BitTape.Private.Observe.fee Wave3GCompactProbeMount.program
        (2 * headerWidthBound N (n N x) (m N x) (A N x) (cellW N x) + 4)
        (Wave3GCompactProbeMount.visit N (m N x) (L N x) (B N x) (H' N x))
        (FixedCompactProbeBudgetCm.fuel N)
        (Wave3GCompactProbeMount.limitWidth N (m N x))) := by
    have base := Wave3GProbeVisitRate.full_price_rate hm (hL.widen (by norm_num)) hB hH (by norm_num)
    rw [show (13 / 100 : ℝ) + 49 / 100 = 62 / 100 by norm_num] at base
    have cleanup := (Wave3GCompactProbeRate.collector_rate hm hL).widen
      (show (13 / 100 : ℝ) + 13 / 100 ≤ 62 / 100 by norm_num)
    have cRate : Rate (5 / 8) (fun N x => Wave3GCompactProbeMount.visit N (m N x) (L N x) (B N x) (H' N x)) :=
      (((base.add ((Rate.c 110).widen (by norm_num))).add cleanup).add
        ((Rate.c 150).widen (by norm_num))).widen (by norm_num)
    have hh58 : Rate (5 / 8) (fun N x => 2 * headerWidthBound N (n N x) (m N x) (A N x) (cellW N x) + 4) :=
      (((Rate.c 2).left hHead).add (c13 4)).widen (by norm_num)
    have outRate : Rate (5 / 8) (fun N x => Wave3GCompactProbeMount.limitWidth N (m N x)) :=
      (Wave3GCompactProbeRate.packed_width_rate hm).widen (by norm_num)
    have fuel58 := FixedCompactProbeBudgetCm.fuel_rate (X := X)
    have c58 (k : ℕ) : Rate (X := X) (5 / 8) (fun _ _ => k) := (Rate.c k).widen (by norm_num)
    have room58 : Rate (5 / 8) (fun N x => BitTape.Private.Observe.room
        (2 * headerWidthBound N (n N x) (m N x) (A N x) (cellW N x) + 4)
        (Wave3GCompactProbeMount.visit N (m N x) (L N x) (B N x) (H' N x))
        (FixedCompactProbeBudgetCm.fuel N)
        (Wave3GCompactProbeMount.limitWidth N (m N x))) :=
      (((((Rate.c 80).left ((((Rate.c 4).left fuel58).add hh58).add (c58 2))).add
        ((Rate.c 40).left outRate)).add cRate).add ((Rate.c 24).left fuel58)).add (c58 130)
    have cubed := TreeIO.cubic_rate (BitTape.Private.Observe.code Wave3GCompactProbeMount.program) room58
    rw [show (5 / 8 : ℝ) + (5 / 8 + 5 / 8) = 15 / 8 by norm_num] at cubed
    exact (((fuel58.right (Rate.c 10)).add (c58 2)).widen (by norm_num)).add cubed
  exact ((hBook.widen (by norm_num)).add ((Rate.c 1).widen (by norm_num))).add
    ((((hExt.widen (by norm_num)).add ((Rate.c 1).widen (by norm_num))).add hProbe).add
      ((Rate.c 2).widen (by norm_num)))

/-! ### 4. Main Theorem 1: Wide setup (`CofinalWideSetupCm.block`) at `Rate (15 / 8)` -/

theorem wide_setup_rate_bounded {X : ℕ → Type}
    (q : ∀ N, X N → ProbePlanNumbersCm.Query) (sameN : ∀ N x, (q N x).N = N)
    (literal : T) (fixed : ∀ N x, PlannedCompactSetupCm.schedulePlan (q N x) = literal)
    (j f : Cost X) (w : ∀ N, X N → Stream)
    (outs : ∀ N (x : X N), List (Outcome N (Accepted (CofinalWideNumericCm.level (q N x)))))
    (rows : ∀ N, X N → List T)
    (P : ∀ N (x : X N), FieldSlot 0 → Proposal N (CofinalWideNumericCm.level (q N x)))
    (F : ∀ N (x : X N), FieldSlot 0 → FieldIncidences.Form (CofinalWideNumericCm.level (q N x) + 2))
    (sameF : ∀ N x i, F N x i = (P N x i).form)
    (a : ∀ N (x : X N), FieldSlot 0 → ProbeNumbers)
    (cert : ∀ N x i, a N x i = numbers (P N x i) (LateUniformProbeFamily.width N))
    (ok : ∀ N, X N → Correct)
    (L K B H' : Cost X)
    (fieldCoins : ∀ N, X N → List Bool) (fieldWork : Cost X)
    (hFieldWork : Rate (15 / 8) fieldWork)
    (hL : Rate (13 / 100) L) (hB : Rate (49 / 100) B) (hH : Rate (49 / 100) H')
    (hCells : Rate (13 / 100) (fun N x => TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))))
    (hTrace : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      let n := CofinalWideNumericCm.level (q N x)
      let h := CofinalWideNumericCm.height (q N x)
      let header := TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
      let seed := AddressPoolCm.seed N n (WideActualFreshSetupGeometryCm.closure N n h)
      let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
      FreshAuxPoolCm.Trace header (TreeIO.tape seed) 1 [] retained (w N x) (fieldCoins N x) (fieldWork N x))
    (hValid : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      List.Forall₂ (OutcomeR N (Strong (CofinalWideNumericCm.level (q N x)))) (outs N x) (rows N x))
    (hLen : ∀ᶠ N : ℕ in atTop, ∀ x : X N, (rows N x).length ≤ 1)
    (hNonempty : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (AcceptedFieldArchiveCm.accepted (outs N x)).length = 0 + 1)
    (hTables : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ payload,
      RL (PricedRow (CofinalWideNumericCm.level (q N x))
          (BitYProbeCount.access (CofinalWideNumericCm.level (q N x) + 3) + 20))
        (AcceptedFieldArchiveCm.accepted (outs N x)) payload →
      Resident (P N x) (F N x) (sameF N x) (a N x) (cert N x) (ok N x) (CofinalWideNumericCm.probeWidth (q N x))
        (SharedProbeTablesCm.degrees N (CofinalWideNumericCm.level (q N x)) payload)
        (SharedProbeTablesCm.proposals N (CofinalWideNumericCm.level (q N x)) payload)
        (SharedProbeTablesCm.coeffs N (CofinalWideNumericCm.level (q N x)) payload)
        (SharedProbeTablesCm.sizes N (CofinalWideNumericCm.level (q N x)) payload) (L N x) (K N x))
    (hFees : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i,
      BitYProbeCount.fieldPrice N (CofinalWideNumericCm.level (q N x))
        (CofinalWideNumericCm.probeWidth (q N x)) (F N x i) (a N x i) 220 (K N x) ≤ B N x)
    (hSource : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i,
      BitProbePaidCursor.fieldCap (CofinalWideNumericCm.probeWidth (q N x)) N (F N x i) (a N x i) ≤ H' N x)
    (hCoeff : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i t, ((P N x i).form t).natAbs ≤ N) :
    ∃ fee : Cost X, Rate (15 / 8) fee ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : X N,
        let n := CofinalWideNumericCm.level (q N x)
        let h := CofinalWideNumericCm.height (q N x)
        let built := WideLiteralFreshSeedCm.actual N n h
        let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
        let word := BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N)
          (Fair.drop (fieldCoins N x).length (w N x))
        ∃ out : Store WideEnumeratedSetupReceiptCm.Wide Cell,
          ∃ s : Store FreshAuxProbeMountCm.Tape Cell,
          ∃ book tail,
          CofinalWideSetupCm.block.Exec (CofinalWideSetupCm.initial (q N x) (j N x) (f N x))
            out (fieldCoins N x ++ word) (fee N x) ∧
          Draw.Covers (w N x) 0 (fieldCoins N x ++ word) ∧
          Coefficients N n built ∧
          out FreshAuxAfterMainCm.auxSaved = TreeIO.tape (ProbePlanNumbersCm.saved (q N x)) ∧
          out WideDirectContextWireCm.geometryAt =
            TreeIO.tape (FreshSetupPacketCm.payload N n h 1 (WideEnumeratedSetupReceiptCm.closure n built)) ∧
          (∀ i, out (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) = s i) ∧
          s (.inl (.inr none)) = retained ∧
          (FreshProbeTapeCm.reader (P N x) (ok N x)).read word = some (book, tail) ∧
          (∀ i, s (.inl (.inl (.inl i))) =
            ScanReader.state word (Wave3GCompactProbeMount.encoded (P N x) book) false i) ∧
          s (.inl (.inl (.inr (some false)))) =
            TreeIO.tape (ScanReader.buffer (SharedSlotTapeCm.header N n 0 0
              (WideActualFreshSetupGeometryCm.closure N n h)) []) := by
  let fee : Cost X := fun N x =>
    let n := CofinalWideNumericCm.level (q N x)
    let h := CofinalWideNumericCm.height (q N x)
    let A := CofinalWideNumericCm.probeWidth (q N x)
    let fuel := FixedCompactProbeBudgetCm.fuel N
    let headerLen := (TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])).length
    let cellW := TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))
    let probeWork := ((headerLen + 2 + 1 + (3 * cellW + 4)) + 1 +
      FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N n (WideActualFreshSetupGeometryCm.closure N n h))) + 1 +
      compactProbeCap N n 0 A (L N x) (B N x) (H' N x) 1 cellW 1 fuel
    let auxWork := fieldWork N x + 1 + 1 + (probeWork + 2)
    widePreparePrice (q N x) + 1 + (WideCanonicalSetupFromGeometryCm.price N n h 1 + 1 + auxWork)
  have hLevFee := wide_level_and_fee_rate0 q sameN
  have hHeight : Rate 0 (fun N x => (CofinalWideNumericCm.height (q N x)).size) := by
    have hpos : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 0 < CofinalWideNumericCm.degree (q N x) :=
      Eventually.of_forall fun _ _ => by
        unfold CofinalWideNumericCm.degree ScheduledThresholdCm.degree BitSeedSelection.IntegerSchedule.degree
        omega
    have h1 := height_size_rate0 (X := X) (d := fun N x => CofinalWideNumericCm.degree (q N x)) hpos
    apply h1.mono
    exact Eventually.of_forall fun N x => by
      change (BitSeedSelection.IntegerSchedule.height (q N x).N
        (CofinalWideNumericCm.degree (q N x))).size ≤ _
      rw [sameN N x]
  have hBase : Rate 0 (fun N x => (CofinalWideNumericCm.probeWidth (q N x)).size) := Rate.c (1 : ℕ).size
  have hFeeRate : Rate (15 / 8) fee := by
    have hPrep := (widePrepare_rate q sameN literal fixed).widen (by norm_num : (5 / 8 : ℝ) ≤ 15 / 8)
    have hCanon := (canonicalSetup_price_rate0 hLevFee.1 hLevFee.2 hHeight (Rate.c 1)).widen
      (by norm_num : (0 : ℝ) ≤ 15 / 8)
    have hHdrLen : Rate 0 (fun N x => (TreeIO.tape (ScanReader.buffer
        (FreshAddressTapeCm.header N (CofinalWideNumericCm.height (q N x))) [])).length) := by
      have wPay := WideActualFreshSetupGeometryCm.rate hLevFee.1 hHeight
      apply wPay.mono
      exact Eventually.of_forall fun N x => by
        rw [TreeIO.tape_len]
        exact width_left_le (FreshSetupPacketCm.payload N (CofinalWideNumericCm.level (q N x))
          (CofinalWideNumericCm.height (q N x)) 1
          (WideActualFreshSetupGeometryCm.closure N (CofinalWideNumericCm.level (q N x))
            (CofinalWideNumericCm.height (q N x))))
    have hCompact := compactProbeCap_rate (X := X) hLevFee.1.size
      ((Rate.c 0).widen (by norm_num)) hBase hL hB hH
      ((Rate.c 1).widen (by norm_num)) hCells (Rate.c 1)
    have hWrap : Rate 0 (fun N x => FreshAuxProbeMountCm.wrapFee
        (AddressPoolCm.seed N (CofinalWideNumericCm.level (q N x))
          (WideActualFreshSetupGeometryCm.closure N (CofinalWideNumericCm.level (q N x))
            (CofinalWideNumericCm.height (q N x))))) :=
      wrapFee_rate0 hLevFee.1 hHeight
    have c15 (k : ℕ) : Rate (X := X) (15 / 8) (fun _ _ => k) := (Rate.c k).widen (by norm_num)
    have hProbe : Rate (15 / 8) (fun N x =>
        (((TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalWideNumericCm.height (q N x))) [])).length +
          2 + 1 + (3 * TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x)) + 4)) + 1 +
          FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N (CofinalWideNumericCm.level (q N x))
            (WideActualFreshSetupGeometryCm.closure N (CofinalWideNumericCm.level (q N x))
              (CofinalWideNumericCm.height (q N x))))) + 1 +
        compactProbeCap N (CofinalWideNumericCm.level (q N x)) 0 (CofinalWideNumericCm.probeWidth (q N x))
          (L N x) (B N x) (H' N x) 1 (TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))) 1
          (FixedCompactProbeBudgetCm.fuel N)) :=
      ((((((((hHdrLen.widen (by norm_num)).add (c15 2)).add (c15 1)).add
        (((Rate.c 3).left (hCells.widen (by norm_num))).add (c15 4))).add (c15 1)).add
        (hWrap.widen (by norm_num))).add (c15 1)).add hCompact)
    have hAux : Rate (15 / 8) (fun N x => fieldWork N x + 1 + 1 +
        ((((TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalWideNumericCm.height (q N x))) [])).length +
          2 + 1 + (3 * TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x)) + 4)) + 1 +
          FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N (CofinalWideNumericCm.level (q N x))
            (WideActualFreshSetupGeometryCm.closure N (CofinalWideNumericCm.level (q N x))
              (CofinalWideNumericCm.height (q N x))))) + 1 +
        compactProbeCap N (CofinalWideNumericCm.level (q N x)) 0 (CofinalWideNumericCm.probeWidth (q N x))
          (L N x) (B N x) (H' N x) 1 (TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))) 1
          (FixedCompactProbeBudgetCm.fuel N) + 2)) :=
      ((hFieldWork.add (c15 1)).add (c15 1)).add (hProbe.add (c15 2))
    exact (hPrep.add (c15 1)).add ((hCanon.add (c15 1)).add hAux)
  refine ⟨fee, hFeeRate, ?_⟩
  have hEnough := FixedCompactProbeBudgetCm.enough
    (cap_rate_62 ((Rate.c (X := X) 0).widen (by norm_num)) hL hB hH)
  filter_upwards [eventually_ge_atTop (2 ^ 100), wide_degree_le_actual5,
    actual_degree_le_half_size (by norm_num : (0 : ℝ) ≤ 5) le_rfl,
    hEnough, hTrace, hValid, hLen, hNonempty, hTables, hFees, hSource, hCoeff] with
    N hNbig hDegLe hHalf hEn hTr hVal hL1 hNE hTab hFe hSrc hCo
  intro x
  have hBig64 : 64 ≤ N.size := by
    by_contra hlt
    have hlt' : N.size < 64 := Nat.lt_of_not_le hlt
    have h1 : N < 2 ^ N.size := Nat.lt_size_self N
    have h2 : 2 ^ N.size ≤ 2 ^ 100 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hDeg2 : 2 * (CofinalWideNumericCm.level (q N x) + 2) ≤ N.size := by
    have h3 : 3 ≤ CofinalWideNumericCm.degree (q N x) := by
      unfold CofinalWideNumericCm.degree ScheduledThresholdCm.degree BitSeedSelection.IntegerSchedule.degree
      omega
    have hle := hDegLe (q N x) (sameN N x)
    unfold CofinalWideNumericCm.level
    omega
  let n := CofinalWideNumericCm.level (q N x)
  let h := CofinalWideNumericCm.height (q N x)
  let A := CofinalWideNumericCm.probeWidth (q N x)
  let fuel := FixedCompactProbeBudgetCm.fuel N
  let built := WideLiteralFreshSeedCm.actual N n h
  let u := WideActualFreshSetupGeometryCm.closure N n h
  let header := TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
  let seed := AddressPoolCm.seed N n u
  let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
  let suffix := Fair.drop (fieldCoins N x).length (w N x)
  let word := BitZFair.readPrefix fuel suffix
  obtain ⟨book, tail, hRead, hProbeCov, hCompactExec⟩ :=
    wide_fixed_probe_archive_bounded (P N x) (F N x) (sameF N x) (a N x) (cert N x) (ok N x) A
      suffix [.bit true] (hVal x) (hL1 x) (hNE x) (hTab x) (hFe x) (hSrc x) hBig64 hDeg2 (hCo x)
      fuel (hEn x)
  have hProbeExec := WideProbeSavedRowCm.probe header retained (ProbeBookEntryCm.inputPrefix N n A)
    [.bit true] seed fuel hCompactExec
  have hRetNonempty : retained ≠ [] := by
    have hne : (rows N x) ≠ [] := by
      intro hnil
      have h1 := (hVal x).length_eq
      rw [hnil, List.length_nil] at h1
      have h2 : outs N x = [] := List.eq_nil_of_length_eq_zero h1
      have h3 := hNE x
      rw [h2] at h3
      simp [AcceptedFieldArchiveCm.accepted] at h3
    cases hrow : rows N x with
    | nil => exact (hne hrow).elim
    | cons r rs =>
      intro hemp
      have hl := congrArg List.length hemp
      simp only [retained, hrow, List.map_cons, FieldArchiveDecodeCm.archive, List.flatMap_cons,
        List.length_append, TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width, List.length_nil] at hl
      omega
  rw [← WideProbeSavedRowCm.fieldState header (ProbeBookEntryCm.inputPrefix N n A) [.bit true]
    retained seed fuel] at hProbeExec
  obtain ⟨hAuxExec, hAuxCov, hAuxPres⟩ := FreshAuxProbeMountCm.continued
    (SetupFromGeometryCm.readyBank N n h 1 A fuel built) rfl rfl rfl rfl (hTr x) hRetNonempty
    hProbeExec hProbeCov
  obtain ⟨next, hFreshExec, hFreshCov, hGeo, hBook⟩ :=
    WideCanonicalFreshOpenCm.opened N (j N x) (f N x) n h A fuel (w N x) hAuxExec hAuxCov
  have hPre := widePrepare_exec (q N x) (j N x) (f N x)
  let ready := CofinalWideSetupCm.ready (q N x) (j N x) (f N x)
  let final := overlay setup ready next
  have hSame : (q N x).N = N := sameN N x
  have hConn : ∀ i, FreshAuxSetupFromGeometryCm.initial N (j N x) (f N x) n h 1 A fuel i =
      ready (CofinalFreshAuxCm.port i) := by
    have hc := CofinalWideSetupCm.connected (q N x) (j N x) (f N x)
    simpa only [hSame, n, h, A, fuel, CofinalWideNumericCm.fuel] using hc
  have hMounted := drawSub setup CofinalFreshAuxCm.port (fun _ => rfl) hFreshExec hConn
  have hWhole := hPre.draw.seq hMounted
  rw [List.nil_append] at hWhole
  have hOff : setup.fromSlot FreshAuxAfterMainCm.auxSaved = none := by
    apply injection_off
    rintro (((c | (t | (_ | b))) | mid) | extra) same
    · cases c <;> cases same
    · cases same
    · cases same
    · cases b <;> cases same
    · cases mid <;> cases same
    · cases same
  have hCoeffBuilt : Coefficients N n built := (WideCanonicalSetupFromGeometryCm.exec N (j N x) (f N x) n h 1 A fuel).1
  have hRetLen : retained.length ≤ TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x)) :=
    archive_length_le_cells (rows N x)
  refine ⟨final, _, book, tail, hWhole.mono ?_, hFreshCov, hCoeffBuilt,
    (overlay_off setup ready next hOff).trans rfl,
    (overlay_at setup ready next (i := .inl (.inl (.inl .d))) rfl).trans hGeo,
    fun i => (overlay_at setup ready next (i := FreshAuxSetupFromGeometryCm.auxPort i) rfl).trans (hBook i),
    (hAuxPres (.inr none)).trans rfl, hRead,
    fun i => (hAuxPres (.inl (.inl i))).trans rfl,
    (hAuxPres (.inl (.inr (some false)))).trans rfl⟩
  dsimp only [fee, n, h, A, fuel, header, seed, u]
  have hfl : ([Cell.bit true] : List Cell).length = 1 := rfl
  rw [hfl]
  omega

/-! ### 5. Main Theorem 2: GroupedAux setup (`CofinalGroupedAuxCm.block`) at `Rate (15 / 8)` -/

private theorem grouped_outside {i : FreshAuxProbeMountCm.Base}
    (off : ∀ p, FreshAuxProbeMountCm.poolPort p ≠ .inl i) :
    groups.fromSlot (GroupedAuxProbeMountCm.basePort i) = none :=
  injection_off GroupedAuxProbeMountCm.groupPort
    (by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (poolPort_inj (Sum.inl.inj h))
      · cases h
      · cases h
      · exact congrArg Sum.inr (Sum.inr.inj h))
    (by
      rintro (p | u) h
      · exact off p (Sum.inl.inj h)
      · cases h)

theorem grouped_fieldState_eq (header setup flags retained : List Cell) (seed : T)
    (groupsCount size fuel : ℕ) :
    let init := FreshSetupPhaseCm.bank
      (AddressPoolCm.bank (Pair.setup header [] [] flags) seed groupsCount []) setup fuel []
    (fun i => GroupedAuxProbeMountCm.fieldState init header (TreeIO.tape seed) retained size
        (GroupedAuxProbeMountCm.basePort i)) =
      WideProbeSavedRowCm.input header retained setup flags seed fuel := by
  intro init
  funext i
  let st := GroupedAuxProbeMountCm.start init size
  let ended := GroupedAuxPoolCm.store (FreshAuxPoolCm.idle header (TreeIO.tape seed) 0 retained) size
  change overlay groups st ended (GroupedAuxProbeMountCm.basePort i) = _
  rcases i with ((port | counter) | extra)
  · cases port
    · exact overlay_at groups st ended (i := .inl (.inr (.inl false))) rfl
    · exact overlay_off groups st ended (grouped_outside (by
        rintro (_ | (b | b)) h; cases h; cases b <;> cases h; cases b <;> cases h))
    · exact overlay_off groups st ended (grouped_outside (by
        rintro (_ | (b | b)) h; cases h; cases b <;> cases h; cases b <;> cases h))
    · exact overlay_off groups st ended (grouped_outside (by
        rintro (_ | (b | b)) h; cases h; cases b <;> cases h; cases b <;> cases h))
  · rcases counter with (_ | b)
    · exact overlay_at groups st ended (i := .inl (.inr (.inr false))) rfl
    · cases b
      · exact overlay_at groups st ended (i := .inl (.inr (.inl true))) rfl
      · exact overlay_at groups st ended (i := .inl (.inr (.inr true))) rfl
  · exact (overlay_off groups st ended (grouped_outside (i := .inr extra)
      (by rintro (_ | (b | b)) h; cases h; cases b <;> cases h; cases b <;> cases h))).trans
      (by rcases extra with _ | _ | _ <;> rfl)

theorem groupedAuxSetupFromGeometry_opened (N index cutoff n h groupsCount size A fuel : ℕ) (w : Stream)
    {s : Store GroupedAuxProbeMountCm.Tape Cell} {bits : List Bool} {paid : ℕ}
    (run : GroupedAuxProbeMountCm.block.Exec
      (GroupedAuxProbeMountCm.start
        (SetupFromGeometryCm.readyBank N n h groupsCount A fuel (WideLiteralFreshSeedCm.actual N n h)) size)
      s bits paid)
    (fair : Draw.Covers w 0 bits) :
    ∃ out, GroupedAuxSetupFromGeometryCm.block.Exec
        (GroupedAuxSetupFromGeometryCm.initial N index cutoff n h groupsCount size A fuel)
        out bits (WideCanonicalSetupFromGeometryCm.price N n h groupsCount + 1 + paid) ∧
      Draw.Covers w 0 bits ∧
      Coefficients N n (WideLiteralFreshSeedCm.actual N n h) ∧
      ∀ i, out (GroupedAuxSetupFromGeometryCm.auxPort i) = s i := by
  obtain ⟨coeff, formed⟩ := WideCanonicalSetupFromGeometryCm.exec N index cutoff n h groupsCount A fuel
  let u := WideActualFreshSetupGeometryCm.closure N n h
  let data := FreshSetupPacketCm.payload N n h groupsCount u
  let header := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n u
  let publicState := FreshSetupBootCm.configured N index cutoff data false
  let mid := TreeIO.tape (.pair header seed)
  let countCell := Compact.bin groupsCount
  let armed := GroupedAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank publicState
      (SetupFromGeometryCm.readyBank N n h groupsCount A fuel (WideLiteralFreshSeedCm.actual N n h)) mid countCell)
    (GroupedAuxSetupFromGeometryCm.groupScratch size)
  let out := GroupedAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank publicState (fun i => s (.inl (.inl i))) mid countCell)
    (Sum.elim (fun i => s (.inl (.inr i))) (fun i => s (.inr i)))
  have front := boot.subrun formed
    (m := GroupedAuxSetupFromGeometryCm.initial N index cutoff n h groupsCount size A fuel) (s := armed)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) off <;> first | rfl | cases off)
  have second := aux.drawRun run (m := armed) (s := out)
    (by rintro ((_ | _) | _) <;> rfl) (by rintro ((_ | _) | _) <;> rfl)
    (by rintro (((_ | _) | j) | (_ | _)) off <;> first | rfl | (cases j <;> rfl) | cases off)
  have executed : GroupedAuxSetupFromGeometryCm.block.Exec
      (GroupedAuxSetupFromGeometryCm.initial N index cutoff n h groupsCount size A fuel) out bits
      (WideCanonicalSetupFromGeometryCm.price N n h groupsCount + 1 + paid) := by
    simpa only [GroupedAuxSetupFromGeometryCm.block, List.nil_append] using front.draw.seq second
  exact ⟨out, executed, fair, coeff, by rintro ((_ | _) | _) <;> rfl⟩

theorem grouped_setup_rate_bounded {X : ℕ → Type}
    (p : ∀ N, X N → CofinalGroupedAuxCm.Plan) (sameN : ∀ N x, (p N x).N = N)
    (planWidth : Rate 0 (fun N x => TreeIO.width (CofinalAuxInputCm.input (p N x))))
    (fieldsRate : Rate (13 / 100) (fun N x => CofinalGroupedAuxCm.fields (p N x)))
    (j f : Cost X) (w : ∀ N, X N → Stream)
    (m : Cost X) (hm : Rate (13 / 100) m)
    (outs : ∀ N (x : X N), List (Outcome N (Accepted (CofinalGroupedAuxCm.n (p N x)))))
    (rows : ∀ N, X N → List T)
    (P : ∀ N (x : X N), FieldSlot (m N x) → Proposal N (CofinalGroupedAuxCm.n (p N x)))
    (F : ∀ N (x : X N), FieldSlot (m N x) → FieldIncidences.Form (CofinalGroupedAuxCm.n (p N x) + 2))
    (sameF : ∀ N x i, F N x i = (P N x i).form)
    (a : ∀ N (x : X N), FieldSlot (m N x) → ProbeNumbers)
    (cert : ∀ N x i, a N x i = numbers (P N x i) (LateUniformProbeFamily.width N))
    (ok : ∀ N, X N → Correct)
    (L K B H' : Cost X)
    (fieldCoins : ∀ N, X N → List Bool) (fieldWork : Cost X)
    (hFieldWork : Rate (15 / 8) fieldWork)
    (hL : Rate (13 / 100) L) (hB : Rate (49 / 100) B) (hH : Rate (49 / 100) H')
    (hCells : Rate (13 / 100) (fun N x => TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))))
    (hTrace : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      let n := CofinalGroupedAuxCm.n (p N x)
      let h := CofinalGroupedAuxCm.height (p N x)
      let header := TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
      let seed := AddressPoolCm.seed N n (WideActualFreshSetupGeometryCm.closure N n h)
      let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
      GroupedAuxPoolCm.Trace header (TreeIO.tape seed) (CofinalGroupedAuxCm.fields (p N x))
        (GroupedAuxNumeralsCm.groups N) [] retained (w N x) (fieldCoins N x) (fieldWork N x))
    (hValid : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      List.Forall₂ (OutcomeR N (Strong (CofinalGroupedAuxCm.n (p N x)))) (outs N x) (rows N x))
    (hLen : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (rows N x).length ≤ GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields (p N x))
    (hNonempty : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (AcceptedFieldArchiveCm.accepted (outs N x)).length = m N x + 1)
    (hTables : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ payload,
      RL (PricedRow (CofinalGroupedAuxCm.n (p N x))
          (BitYProbeCount.access (CofinalGroupedAuxCm.n (p N x) + 3) + 20))
        (AcceptedFieldArchiveCm.accepted (outs N x)) payload →
      Resident (P N x) (F N x) (sameF N x) (a N x) (cert N x) (ok N x) (CofinalGroupedAuxCm.cutoff (p N x))
        (SharedProbeTablesCm.degrees N (CofinalGroupedAuxCm.n (p N x)) payload)
        (SharedProbeTablesCm.proposals N (CofinalGroupedAuxCm.n (p N x)) payload)
        (SharedProbeTablesCm.coeffs N (CofinalGroupedAuxCm.n (p N x)) payload)
        (SharedProbeTablesCm.sizes N (CofinalGroupedAuxCm.n (p N x)) payload) (L N x) (K N x))
    (hFees : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i,
      BitYProbeCount.fieldPrice N (CofinalGroupedAuxCm.n (p N x))
        (CofinalGroupedAuxCm.cutoff (p N x)) (F N x i) (a N x i) 220 (K N x) ≤ B N x)
    (hSource : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i,
      BitProbePaidCursor.fieldCap (CofinalGroupedAuxCm.cutoff (p N x)) N (F N x i) (a N x i) ≤ H' N x)
    (hCoeff : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i t, ((P N x i).form t).natAbs ≤ N) :
    ∃ fee : Cost X, Rate (15 / 8) fee ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : X N,
        let n := CofinalGroupedAuxCm.n (p N x)
        let h := CofinalGroupedAuxCm.height (p N x)
        let built := WideLiteralFreshSeedCm.actual N n h
        let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
        let word := BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N)
          (Fair.drop (fieldCoins N x).length (w N x))
        ∃ out : Store CofinalGroupedAuxCm.Carrier Cell,
          ∃ s : Store GroupedAuxProbeMountCm.Tape Cell,
          ∃ book tail,
          CofinalGroupedAuxCm.block.Exec (CofinalGroupedAuxCm.start (p N x) (j N x) (f N x))
            out (fieldCoins N x ++ word) (fee N x) ∧
          Draw.Covers (w N x) 0 (fieldCoins N x ++ word) ∧
          Coefficients N n built ∧
          (∀ i, out (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) = s i) ∧
          s (GroupedAuxProbeMountCm.basePort (.inr none)) = retained ∧
          (FreshProbeTapeCm.reader (P N x) (ok N x)).read word = some (book, tail) ∧
          (∀ i, s (GroupedAuxProbeMountCm.basePort (.inl (.inl i))) =
            ScanReader.state word (Wave3GCompactProbeMount.encoded (P N x) book) false i) ∧
          s (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
            TreeIO.tape (ScanReader.buffer (SharedSlotTapeCm.header N n 0 0
              (WideActualFreshSetupGeometryCm.closure N n h)) []) := by
  let slots : Cost X := fun N x => GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields (p N x)
  let fee : Cost X := fun N x =>
    let n := CofinalGroupedAuxCm.n (p N x)
    let h := CofinalGroupedAuxCm.height (p N x)
    let A := CofinalGroupedAuxCm.cutoff (p N x)
    let fuel := FixedCompactProbeBudgetCm.fuel N
    let headerLen := (TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])).length
    let cellW := TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))
    let probeWork := ((headerLen + 2 + 1 + (3 * cellW + 4)) + 1 +
      FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N n (WideActualFreshSetupGeometryCm.closure N n h))) + 1 +
      compactProbeCap N n (m N x) A (L N x) (B N x) (H' N x) (slots N x) cellW 1 fuel
    let auxWork := fieldWork N x + 1 + 1 + (probeWork + 2)
    groupedPreparePrice (p N x) + 1 +
      (WideCanonicalSetupFromGeometryCm.price N n h (GroupedAuxNumeralsCm.groups N) + 1 + auxWork)
  have hLevFee := grouped_level_and_fee_rate0 p sameN
  have hHeight : Rate 0 (fun N x => (CofinalGroupedAuxCm.height (p N x)).size) := by
    have hpos : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 0 < Wave3GExactAuxDegree.degree N :=
      Eventually.of_forall fun _ _ => by unfold Wave3GExactAuxDegree.degree; omega
    simpa only [CofinalGroupedAuxCm.height, CofinalFreshAuxCm.height, ExactAuxDegreeMountCm.height,
      CofinalAuxInputCm.Plan.numeric, sameN] using
      height_size_rate0 (X := X) (d := fun N _ => Wave3GExactAuxDegree.degree N) hpos
  have hCut : Rate 0 (fun N x => (CofinalGroupedAuxCm.cutoff (p N x)).size) := Rate.c (1 : ℕ).size
  have hGroups : Rate (X := X) 0 (fun N _ => GroupedAuxNumeralsCm.groups N) :=
    (Rate.c 8).left (Rate.bits (X := X))
  have hSlots : Rate (13 / 100) slots := hGroups.left fieldsRate
  have hFeeRate : Rate (15 / 8) fee := by
    have hPrep := (groupedPrepare_rate p sameN planWidth fieldsRate).widen
      (by norm_num : (5 / 8 : ℝ) ≤ 15 / 8)
    have hCanon := (canonicalSetup_price_rate0 hLevFee.1 hLevFee.2 hHeight hGroups).widen
      (by norm_num : (0 : ℝ) ≤ 15 / 8)
    have hHdrLen : Rate 0 (fun N x => (TreeIO.tape (ScanReader.buffer
        (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (p N x))) [])).length) := by
      have wPay := WideActualFreshSetupGeometryCm.rate hLevFee.1 hHeight
      apply wPay.mono
      exact Eventually.of_forall fun N x => by
        rw [TreeIO.tape_len]
        exact width_left_le (FreshSetupPacketCm.payload N (CofinalGroupedAuxCm.n (p N x))
          (CofinalGroupedAuxCm.height (p N x)) 1
          (WideActualFreshSetupGeometryCm.closure N (CofinalGroupedAuxCm.n (p N x))
            (CofinalGroupedAuxCm.height (p N x))))
    have hCompact := compactProbeCap_rate (X := X) hLevFee.1.size hm hCut hL hB hH
      hSlots hCells (Rate.c 1)
    have hWrap : Rate 0 (fun N x => FreshAuxProbeMountCm.wrapFee
        (AddressPoolCm.seed N (CofinalGroupedAuxCm.n (p N x))
          (WideActualFreshSetupGeometryCm.closure N (CofinalGroupedAuxCm.n (p N x))
            (CofinalGroupedAuxCm.height (p N x))))) :=
      wrapFee_rate0 hLevFee.1 hHeight
    have c15 (k : ℕ) : Rate (X := X) (15 / 8) (fun _ _ => k) := (Rate.c k).widen (by norm_num)
    have hProbe : Rate (15 / 8) (fun N x =>
        (((TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (p N x))) [])).length +
          2 + 1 + (3 * TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x)) + 4)) + 1 +
          FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N (CofinalGroupedAuxCm.n (p N x))
            (WideActualFreshSetupGeometryCm.closure N (CofinalGroupedAuxCm.n (p N x))
              (CofinalGroupedAuxCm.height (p N x))))) + 1 +
        compactProbeCap N (CofinalGroupedAuxCm.n (p N x)) (m N x) (CofinalGroupedAuxCm.cutoff (p N x))
          (L N x) (B N x) (H' N x) (slots N x) (TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))) 1
          (FixedCompactProbeBudgetCm.fuel N)) :=
      ((((((((hHdrLen.widen (by norm_num)).add (c15 2)).add (c15 1)).add
        (((Rate.c 3).left (hCells.widen (by norm_num))).add (c15 4))).add (c15 1)).add
        (hWrap.widen (by norm_num))).add (c15 1)).add hCompact)
    have hAux : Rate (15 / 8) (fun N x => fieldWork N x + 1 + 1 +
        ((((TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (p N x))) [])).length +
          2 + 1 + (3 * TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x)) + 4)) + 1 +
          FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N (CofinalGroupedAuxCm.n (p N x))
            (WideActualFreshSetupGeometryCm.closure N (CofinalGroupedAuxCm.n (p N x))
              (CofinalGroupedAuxCm.height (p N x))))) + 1 +
        compactProbeCap N (CofinalGroupedAuxCm.n (p N x)) (m N x) (CofinalGroupedAuxCm.cutoff (p N x))
          (L N x) (B N x) (H' N x) (slots N x) (TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x))) 1
          (FixedCompactProbeBudgetCm.fuel N) + 2)) :=
      ((hFieldWork.add (c15 1)).add (c15 1)).add (hProbe.add (c15 2))
    exact (hPrep.add (c15 1)).add ((hCanon.add (c15 1)).add hAux)
  refine ⟨fee, hFeeRate, ?_⟩
  have hEnough := FixedCompactProbeBudgetCm.enough (cap_rate_62 hm hL hB hH)
  have hk_pos : (0 : ℝ) < Coppersmith.kappa_u := by linarith only [Coppersmith.kappa_u_bounds.1]
  have hk_le5 : Coppersmith.kappa_u ≤ 5 := by linarith only [Coppersmith.kappa_u_bounds.2]
  filter_upwards [eventually_ge_atTop (2 ^ 100),
    actual_degree_le_half_size hk_pos.le hk_le5,
    hEnough, hTrace, hValid, hLen, hNonempty, hTables, hFees, hSource, hCoeff] with
    N hNbig hHalf hEn hTr hVal hL1 hNE hTab hFe hSrc hCo
  intro x
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hNbig
  have hBig64 : 64 ≤ N.size := by
    by_contra hlt
    have hlt' : N.size < 64 := Nat.lt_of_not_le hlt
    have h1 : N < 2 ^ N.size := Nat.lt_size_self N
    have h2 : 2 ^ N.size ≤ 2 ^ 100 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hDeg2 : 2 * (CofinalGroupedAuxCm.n (p N x) + 2) ≤ N.size := by
    have h3 : 3 ≤ Wave3GExactAuxDegree.degree N := by unfold Wave3GExactAuxDegree.degree; omega
    have heq : CofinalGroupedAuxCm.n (p N x) + 2 = Wave3GExactAuxDegree.degree N := by
      change Wave3GExactAuxDegree.degree (p N x).N - 2 + 2 = Wave3GExactAuxDegree.degree N
      rw [sameN N x]
      omega
    rw [heq, Wave3GExactAuxDegree.exact N hNpos]
    exact hHalf
  let n := CofinalGroupedAuxCm.n (p N x)
  let h := CofinalGroupedAuxCm.height (p N x)
  let A := CofinalGroupedAuxCm.cutoff (p N x)
  let cnt := CofinalGroupedAuxCm.fields (p N x)
  let grps := GroupedAuxNumeralsCm.groups N
  let fuel := FixedCompactProbeBudgetCm.fuel N
  let built := WideLiteralFreshSeedCm.actual N n h
  let u := WideActualFreshSetupGeometryCm.closure N n h
  let header := TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
  let seed := AddressPoolCm.seed N n u
  let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
  let suffix := Fair.drop (fieldCoins N x).length (w N x)
  let word := BitZFair.readPrefix fuel suffix
  obtain ⟨book, tail, hRead, hProbeCov, hCompactExec⟩ :=
    wide_fixed_probe_archive_bounded (P N x) (F N x) (sameF N x) (a N x) (cert N x) (ok N x) A
      suffix [.bit true] (hVal x) (hL1 x) (hNE x) (hTab x) (hFe x) (hSrc x) hBig64 hDeg2 (hCo x)
      fuel (hEn x)
  have hProbeExec := WideProbeSavedRowCm.probe header retained (ProbeBookEntryCm.inputPrefix N n A)
    [.bit true] seed fuel hCompactExec
  have hRetNonempty : retained ≠ [] := by
    have hne : (rows N x) ≠ [] := by
      intro hnil
      have h1 := (hVal x).length_eq
      rw [hnil, List.length_nil] at h1
      have h2 : outs N x = [] := List.eq_nil_of_length_eq_zero h1
      have h3 := hNE x
      rw [h2] at h3
      simp [AcceptedFieldArchiveCm.accepted] at h3
    cases hrow : rows N x with
    | nil => exact (hne hrow).elim
    | cons r rs =>
      intro hemp
      have hl := congrArg List.length hemp
      simp only [retained, hrow, List.map_cons, FieldArchiveDecodeCm.archive, List.flatMap_cons,
        List.length_append, TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width, List.length_nil] at hl
      omega
  rw [← grouped_fieldState_eq header (ProbeBookEntryCm.inputPrefix N n A) [.bit true]
    retained seed grps cnt fuel] at hProbeExec
  obtain ⟨hAuxExec, hAuxCov, hAuxPres⟩ := GroupedAuxProbeMountCm.continued
    (SetupFromGeometryCm.readyBank N n h grps A fuel built) rfl rfl rfl rfl (hTr x) hRetNonempty
    hProbeExec hProbeCov
  obtain ⟨next, hGrpExec, hGrpCov, hCoeffBuilt, hBook⟩ :=
    groupedAuxSetupFromGeometry_opened N (j N x) (f N x) n h grps cnt A fuel (w N x) hAuxExec hAuxCov
  have hPre := groupedPrepare_exec (p N x) (j N x) (f N x)
  let ready := CofinalGroupedAuxCm.prepared (p N x) (j N x) (f N x)
  let final := overlay run ready next
  have hSame : (p N x).N = N := sameN N x
  have hConn : ∀ i, GroupedAuxSetupFromGeometryCm.initial N (j N x) (f N x) n h grps cnt A fuel i =
      ready (CofinalGroupedAuxCm.openPort i) := by
    have hc := CofinalGroupedAuxCm.connected (p N x) (j N x) (f N x)
    simpa only [hSame, n, h, grps, cnt, A, fuel, CofinalGroupedAuxCm.fuel, CofinalFreshAuxCm.fuel,
      ExactAuxProbeInputCm.fuel] using hc
  have hMounted := drawSub run CofinalGroupedAuxCm.openPort (fun _ => rfl) hGrpExec hConn
  have hWhole := hPre.draw.seq hMounted
  rw [List.nil_append] at hWhole
  have hRetLen : retained.length ≤ TreeIO.width (AcceptedFieldArchiveCm.cells (rows N x)) :=
    archive_length_le_cells (rows N x)
  refine ⟨final, _, book, tail, hWhole.mono ?_, hGrpCov, hCoeffBuilt,
    fun i => (overlay_at run ready next (i := GroupedAuxSetupFromGeometryCm.auxPort i) rfl).trans (hBook i),
    (hAuxPres (.inr none)).trans rfl, hRead,
    fun i => (hAuxPres (.inl (.inl i))).trans rfl,
    (hAuxPres (.inl (.inr (some false)))).trans rfl⟩
  dsimp only [fee, slots, n, h, A, cnt, grps, fuel, header, seed, u]
  have hfl : ([Cell.bit true] : List Cell).length = 1 := rfl
  rw [hfl]
  omega

end Wave3GConcreteAuxWideSetupBoundsCm

#print axioms Wave3GConcreteAuxWideSetupBoundsCm.planWidth_of_fixed_schedulePlan
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.decodeWith_exec
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.probePrep_exec
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.probePrep_rate
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.widePrepare_exec
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.widePrepare_rate
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.groupedPrepare_exec
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.groupedPrepare_rate
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.canonicalSetup_price_rate0
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.wide_fixed_probe_archive_bounded
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.compactProbeCap_rate
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.wide_setup_rate_bounded
#print axioms Wave3GConcreteAuxWideSetupBoundsCm.grouped_setup_rate_bounded
