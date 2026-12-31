/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage2ReadyCm
public import Wave3GConcreteGoldenStage4ViewBridgeCm
public import Wave3GConcreteGoldenStage4ExecPackCm_draft
public import NarrowOddCommitOrdinalRateCm
public import CofinalWideDemandMeasureCm
public import BitTapeTreeCubic
public import BitTapePairCost
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteGoldenStage2ReadyCm
import all BitTapeTreeCubic
import all BitTapePairCost
public import PairedPrivateOrdinalMountCm
public import CofinalWinningMixedCm
import all CofinalWinningMixedCm
public import MixedExpandedResidentMountCm
public import HistoryDemandSurveyCm
public import CofinalMeasuredRadixWidthCm
import all CofinalMeasuredRadixWidthCm
public import Wave3GConcreteMainSetupBoundsCm
import all Wave3GConcreteMainSetupBoundsCm
public import CofinalPostNarrowRulesCm
import all CofinalPostNarrowRulesCm
public import PairedSubstitutionPeelCm
import all PairedSubstitutionPeelCm
public import CofinalPostNarrowRecipeSlotsCm
import all CofinalPostNarrowRecipeSlotsCm
public import CompactSourcePlanCm
import all CompactSourcePlanCm
public import CofinalNativeFieldFamilyCm
import all CofinalNativeFieldFamilyCm
public import CofinalLiveFieldFamilyCm
import all CofinalLiveFieldFamilyCm
public import CofinalPostNarrowArchiveCm
import all CofinalPostNarrowArchiveCm
public import CofinalPostNarrowProbeBooksCm
import all CofinalPostNarrowProbeBooksCm
public import CofinalCRTContextMountCm
import all CofinalCRTContextMountCm
public import CofinalMeasuredRadixBootCm
import all CofinalMeasuredRadixBootCm
public import CofinalWinningRecoveryBootCm
import all CofinalWinningRecoveryBootCm
public import CofinalWinningMeasuredBootCm
import all CofinalWinningMeasuredBootCm
public import CofinalRecoveryBootExecCm
import all CofinalRecoveryBootExecCm
public import CofinalMeasuredScalarBootExecCm
import all CofinalMeasuredScalarBootExecCm
public import CofinalNativePrivateLandingCm
public import CofinalMainSignedSchedulerCm
public import Wave3GConcreteGoldenStage2InstCm
import all Wave3GConcreteGoldenStage2InstCm
import all CofinalPostNarrowMultiRulesCm
import all CofinalMixedInstallJunctionsCm
import all CofinalMixedInstallBuffersCm
import all CofinalMainSignedSchedulerCm
import all MixedExpandedResidentMountCm
import all PairedPrivateOrdinalMountCm

public section

/-! Explicit closed-form work caps, bounded `.Exec` theorems, and `BitYBackend.Rate`
bounds for Bug #19 (without modifying any `a1_patches/` or `src/` file):
1. `firstWorkCap`, `multiRulesAndRecipes_exec_from_oddNarrow_bounded`, `firstWorkCap_rate`:
   exact closed-form work of `Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes`
   (`CofinalPostNarrowMultiRulesCm.block.seq CofinalPostNarrowRecipeSlotsCm.block`).
2. `mixWorkCap`, `wide_first_mixed_exec_exact_bounded`, `mixWorkCap_rate`:
   exact closed-form work of `CofinalMixedInstallExecCm.install_exec` + `CofinalWinningMixedCm.block`,
   yielding `CofinalWideFirstMixedCm.mixed.Exec` with `mixWork ≤ mixWorkCap ...`.
3. `stage2_fibre_replay_clearD_bounded`:
   per-fibre Stage-2 replay on `clearSourceD` exposing explicit work upper bounds on
   `wMainT`, `wRecT`, and `wPrepT` (without recompiling `Stage2ReadyCm`). -/

noncomputable section
namespace Wave3GConcreteGoldenPostScan2WorkCm

open Filter BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open BitTape.TreeIO (state tape width)
open BitYFeasible (Small)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off sub injection injection_off)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open RamifiedTranslation
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open Wave3GCRTEndpointCertificate (Fibre)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open MainResidentFloorWorkCm (fixed)
open MainHybridRunCm (Ready Paid desk fuel)
open ProbePlanNumbersCm (Query saved)
open MainSettledSettingCm (coordinates)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open ReachedNarrowMultiRuleFramesCm (Multi certificates rules count)
open CofinalWinningDriverCm (Tape canContinue)
open CofinalWinningMixedCm (Full Scratch FieldTrace packetAt residentAt familyAt familyInputs fieldFamilies install ordinals)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed archived booked bundled measured withContexts withRadix withScalar booted cleared withOrdinals)
open CofinalMixedInstallBuffersCm (write at_write away copy move moved pair_exec joinedView joinedOut family_added family_stage_aside family_stage_packet)
open CofinalMixedInstallJunctionsCm (armed callView callOut contextView contextOut bootView bootOut ordinalInput ordinalResult residentView residentOut call_exact call_aside context_exact marked when_marked ordinal_call boot_reached)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost flags_and_no_factor_of_map_frame_eq)
open Wave3GConcreteGoldenStage3InstCm (afterNarrowRules afterNarrowRecipes)
open Wave3GConcreteGoldenOddNarrowReachCm (TwoPassOddNarrowData buildOddNarrowReach returned_oddNarrow_stage4_ports)
open Wave3GConcreteGoldenStage4ExecPackCm (projectedPayload project_call_exact)

open PairedPrivateOrdinalMountCm (code)
open CofinalWinningMixedCm (ordinalProgram)
open MixedExpandedResidentMountCm (choose)
open HistoryDemandSurveyCm (mainCode)
open private fast from CofinalMeasuredRadixWidthCm
open private timeBits_rate from Wave3GConcreteMainSetupBoundsCm

set_option autoImplicit false
set_option maxRecDepth 40500
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 178000
open scoped Classical

local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq Full := Classical.decEq _
local instance : DecidableEq CofinalWinningRecoveryBootCm.Full := Classical.decEq _
local instance : DecidableEq CofinalPostNarrowArchiveCm.Full := Classical.decEq _
local instance : DecidableEq CofinalPostNarrowProbeBooksCm.Full := Classical.decEq _
local instance : DecidableEq CofinalPostNarrowArchiveCm.Joined := Classical.decEq _
local instance : DecidableEq CofinalCRTContextMountCm.Full := Classical.decEq _
local instance : DecidableEq CofinalWinningRecoveryBootCm.Port := Classical.decEq _
local instance : DecidableEq CofinalMeasuredRadixBootCm.Full := Classical.decEq _
local instance : DecidableEq CofinalPostNarrowRecipeSlotsCm.Full := Classical.decEq _

local instance : Fintype MixedExpandedResidentMountCm.Extra :=
  ⟨{.counts, .archive, .ordinals, .temp}, by rintro (_ | _ | _ | _) <;> simp⟩

local instance : Fintype CofinalPostNarrowArchiveCm.Resident :=
  Fintype.ofEquiv (Pair.Port ⊕ MixedExpandedResidentMountCm.Extra)
    { toFun := fun | .inl a => .inl a | .inr b => .inr b
      invFun := fun | .inl a => .inl a | .inr b => .inr b
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

local instance : Fintype CofinalPostNarrowArchiveCm.Joined :=
  Fintype.ofEquiv (Tape ⊕ CofinalPostNarrowArchiveCm.Resident)
    { toFun := fun | .inl a => .inl a | .inr b => .inr b
      invFun := fun | .inl a => .inl a | .inr b => .inr b
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

local instance : Fintype CofinalCRTContextMountCm.Tape :=
  Fintype.ofEquiv (CofinalPostNarrowArchiveCm.Joined ⊕ Unit)
    { toFun := fun | .inl a => .inl a | .inr b => .inr b
      invFun := fun | .inl a => .inl a | .inr b => .inr b
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }

/-! ### Generic Width & `Rate` Helpers -/

private theorem width_left_le (t : T) : width t.left ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b =>
    change width a ≤ width (.pair a b)
    rw [TreeIO.pair_width]
    omega

private theorem width_right_le (t : T) : width t.right ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b =>
    change width b ≤ width (.pair a b)
    rw [TreeIO.pair_width]
    omega

private theorem width_follow_le (path : List Bool) (t : T) :
    width (RunBandPlanCm.follow path t) ≤ width t := by
  induction path generalizing t with
  | nil => exact le_rfl
  | cons b path ih =>
    cases b
    · exact (ih t.left).trans (width_left_le t)
    · exact (ih t.right).trans (width_right_le t)

private theorem width_pair_rate {X : ℕ → Type} {a : ℝ} {f g : ∀ N, X N → T}
    (hf : Rate a (fun N x => width (f N x)))
    (hg : Rate a (fun N x => width (g N x))) :
    Rate a (fun N x => width (.pair (f N x) (g N x))) := by
  simpa only [TreeIO.pair_width] using (hf.add hg).add ((Rate.c 1).widen hf.sign)

private theorem width_num_rate {X : ℕ → Type} {k : Cost X}
    (hk : Rate 0 (fun N x => (k N x).size)) :
    Rate 0 (fun N x => width (num (k N x))) :=
  (((Rate.c 4).left hk).add (Rate.c 1)).mono (Eventually.of_forall fun N x => Genus.width_num (k N x))

private theorem treeIO_bill_rate {X : ℕ → Type} {a : ℝ}
    (p : T) (x y : ∀ N, X N → T) (b : ∀ N, X N → Bool) (n : Cost X)
    (hx : Rate a (fun N i => width (x N i)))
    (hy : Rate a (fun N i => width (y N i)))
    (hn : Rate a n) :
    Rate (a + (a + a)) (fun N i => TreeIO.bill p (x N i) (y N i) (b N i) (n N i)) := by
  let w : Cost X := fun N i => TreeIO.visits (x N i) (y N i) (n N i)
  have hw : Rate a w :=
    ((((Rate.c 40).left hx).add ((Rate.c 40).left hy)).add hn).add ((Rate.c 40).widen hx.sign)
  exact (TreeIO.cubic_rate p hw).mono
    (Eventually.of_forall fun N i => TreeIO.cubic_bound p (x N i) (y N i) (b N i) (n N i) (w N i) le_rfl)

private theorem treeIO_bill_rate0 {X : ℕ → Type}
    (p : T) (x y : ∀ N, X N → T) (b : ∀ N, X N → Bool) (n : Cost X)
    (hx : Rate 0 (fun N i => width (x N i)))
    (hy : Rate 0 (fun N i => width (y N i)))
    (hn : Rate 0 n) :
    Rate 0 (fun N i => TreeIO.bill p (x N i) (y N i) (b N i) (n N i)) := by
  simpa only [add_zero] using treeIO_bill_rate p x y b n hx hy hn

private theorem resident_proj_rate0 {X : ℕ → Type} (path : List Bool) {t : ∀ N, X N → T}
    (ht : Rate 0 (fun N x => width (t N x))) :
    Rate 0 (fun N x => ResidentTreeProjectionCm.fee path (t N x)) := by
  have hy : Rate 0 (fun N x => width (RunBandPlanCm.follow path (t N x))) :=
    ht.mono (Eventually.of_forall fun N x => width_follow_le path (t N x))
  have bill := treeIO_bill_rate0 (RunBandPlanCm.select path) t
    (fun N x => RunBandPlanCm.follow path (t N x)) (fun _ _ => false)
    (fun _ _ => RunBandPlanCm.selectFee path) ht hy (Rate.c _)
  unfold ResidentTreeProjectionCm.fee
  exact (((((((Rate.c 3).left ht).add (Rate.c 4)).add (Rate.c 1)).add (Rate.c 1)).add (Rate.c 1)).add bill).add
    ((Rate.c 1).add (((Rate.c 4).left hy).add (Rate.c 7))) |>.mono (Eventually.of_forall fun _ _ => by
      dsimp only; omega)

private theorem treeTapePair_rate {X : ℕ → Type} {a : ℝ} {t : ∀ N, X N → T}
    (ht : Rate a (fun N x => width (t N x))) :
    Rate a (fun N x => TreeTapePairCm.fee (t N x)) := by
  have h1 := ((Rate.c 3).left ht).add ((Rate.c 10).widen ht.sign)
  exact h1.mono (Eventually.of_forall fun N x => by unfold TreeTapePairCm.fee; omega)

private structure PairCostData where
  n : ℕ
  k : ℕ
  v : ℕ
  a : ℕ
  b : ℕ

private def PairCostData.base (d : PairCostData) : ℕ :=
  d.n.size + d.k.size + d.v + d.a.size + d.b.size

private theorem pairCostData_small (codeP : T) :
    Small PairCostData.base (fun d => Pair.cost d.n d.k (BitZGate.fuel codeP d.n d.k d.v) d.a d.b) := by
  have nBits : Small PairCostData.base (fun d => d.n.size) :=
    Small.scale.mono fun d => by unfold PairCostData.base; omega
  have kBits : Small PairCostData.base (fun d => d.k.size) :=
    Small.scale.mono fun d => by unfold PairCostData.base; omega
  have visit : Small PairCostData.base (fun d => d.v) :=
    Small.scale.mono fun d => by unfold PairCostData.base; omega
  have aBits : Small PairCostData.base (fun d => d.a.size) :=
    Small.scale.mono fun d => by unfold PairCostData.base; omega
  have bBits : Small PairCostData.base (fun d => d.b.size) :=
    Small.scale.mono fun d => by unfold PairCostData.base; omega
  have packed : Small PairCostData.base (fun d => (BitYBatch.pack d.k 0).size) := by
    simp only [BitYBatch.size_pack, Nat.size_zero, Nat.add_zero]
    exact ((Small.const 2).mul kBits).add (.const 2)
  have steps := ((((((Small.const (BitXCursor.Heap.mountOps codeP).length).add
    ((Small.const 9).mul nBits)).add ((Small.const 11).mul kBits)).add (.const 15)).add (.const 12)).add
    (.const 8)).add (((Small.const 93).mul visit).add (.const 6))
  exact Pair.price_small nBits packed steps aBits bBits

private theorem pair_cost_rate0 {X : ℕ → Type} (codeP : T)
    (n k v a b : Cost X)
    (hn : Rate 0 (fun N x => (n N x).size))
    (hk : Rate 0 (fun N x => (k N x).size))
    (hv : Rate 0 v)
    (ha : Rate 0 (fun N x => (a N x).size))
    (hb : Rate 0 (fun N x => (b N x).size)) :
    Rate 0 (fun N x => Pair.cost (n N x) (k N x)
      (BitZGate.fuel codeP (n N x) (k N x) (v N x)) (a N x) (b N x)) := by
  obtain ⟨deg, hdeg⟩ := pairCostData_small codeP
  let base : Cost X := fun N x =>
    (n N x).size + (k N x).size + v N x + (a N x).size + (b N x).size
  have hbase : Rate 0 base := (((hn.add hk).add hv).add ha).add hb
  exact ((hbase.add (Rate.c 2)).pow deg).mono
    (Eventually.of_forall fun N x => hdeg ⟨n N x, k N x, v N x, a N x, b N x⟩)

private theorem batch_length_le {α : Type} (f : α → T) (M : ℕ) (xs : List α)
    (hfit : ∀ a ∈ xs, width (f a) ≤ M) :
    (batch f xs).length ≤ xs.length * (M + 1) := by
  induction xs with
  | nil => simp [batch]
  | cons a xs ih =>
    have hcons : (batch f (a :: xs)).length = (Packing.segment (f a)).length + (batch f xs).length := by
      simp [batch]
    have hseg : (Packing.segment (f a)).length = width (f a) + 1 := by
      simp [Packing.segment, TreeIO.tape_len]
    have ha := hfit a List.mem_cons_self
    have hxs := ih (fun b hb => hfit b (List.mem_cons_of_mem _ hb))
    rw [hcons, hseg, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem fieldArchive_length_le (M : ℕ) (xs : List T)
    (hfit : ∀ t ∈ xs, width t ≤ M) :
    (FieldArchiveDecodeCm.archive xs).length ≤ xs.length * (M + 1) + 1 := by
  induction xs with
  | nil => simp [FieldArchiveDecodeCm.archive]
  | cons t xs ih =>
    have hcons : (FieldArchiveDecodeCm.archive (t :: xs)).length =
        width t + (FieldArchiveDecodeCm.archive xs).length := by
      simp [FieldArchiveDecodeCm.archive, TreeIO.tape_len]
    have ht := hfit t List.mem_cons_self
    have hxs := ih (fun u hu => hfit u (List.mem_cons_of_mem _ hu))
    rw [hcons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem hRatCutSz_rate0 {X : ℕ → Type} :
    Rate (X := X) 0 (fun N _ => (FifthOwnRationalPopulation.rationalCutoff N).size) := by
  have htb : Rate (X := X) 0 (fun N _ => FifthWindowCase.timeBits N) := timeBits_rate
  refine (((Rate.c 1300).left htb).add (Rate.c 2)).mono (Eventually.of_forall fun N _ => ?_)
  have hSz : (FifthOwnRationalPopulation.rationalCutoff N).size ≤ FifthOwnRationalPopulation.rationalBits N + 1 := by
    unfold FifthOwnRationalPopulation.rationalCutoff
    exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have hBits : FifthOwnRationalPopulation.rationalBits N ≤ 1300 * FifthWindowCase.timeBits N + 1 := by
    unfold FifthOwnRationalPopulation.rationalBits
    exact Nat.ceil_le.mpr (by
      push_cast
      have h0 : (0 : ℝ) ≤ (FifthWindowCase.timeBits N : ℝ) := Nat.cast_nonneg _
      linarith)
  omega

/-! ### Section 1. `firstWorkCap` & Bounded `multiRulesAndRecipes` -/

/-- Exact closed-form work of `CofinalPostNarrowMultiRulesCm.block`. -/
def multiRulesWork (N lo hi base room : ℕ) (key : T) (first later : List Multi) : ℕ :=
  let cLater := (certificates later).length
  let cFirst := (certificates first).length
  let wCompile :=
    (PairedPrivateOrdinalMountCm.loadFee N lo hi key base + 1 +
      (((3 * cLater + 4) + 1 + (cLater + 1)) + 1 + ((3 * cFirst + 4) + 1 + (cFirst + 1)))) + 1 +
    ReachedNarrowMultiRuleFramesCm.price room (first ++ later).length
  wCompile + 1 + ((tape (num (base + count (first ++ later)))).length + 2)

/-- Exact closed-form work of `CofinalPostNarrowRecipeSlotsCm.block`. -/
def recipeSlotsWork (room : ℕ) (rows : List T) (accCount : ℕ) : ℕ :=
  let archiveLen := (FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw)).length
  let framedLen := (batch NarrowAcceptedOrdinalCm.raw rows).length
  (((((3 * archiveLen + 4) + 1 + (2 * framedLen + rows.length + 2)) + 1 +
      (2 * (tape (num 1)).length + 1)) + 1 +
      Walk.price CofinalRecipeSlotFramesCm.program room rows.length) + 1 +
      (2 * CofinalRecipeSlotFramesCm.leading.length + 1)) + 1 +
      ((tape (num (1 + accCount))).length + 2)

/-- Exact closed-form work cap for `Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes`. -/
def firstWorkCap (N lo hi base room : ℕ) (key : T) (first later : List Multi)
    (rows : List T) (accCount : ℕ) : ℕ :=
  multiRulesWork N lo hi base room key first later + 1 + recipeSlotsWork room rows accCount

private theorem cert_append (first later : List Multi) :
    certificates (first ++ later) = certificates first ++ certificates later := by
  simp [certificates, PrivateCompletionDictionaryCm.frames, batch, List.flatMap_append]

section MultiRulesExact
open private band_apart wired counterAt clear from CofinalPostNarrowRulesCm
open private compilerLink copied pushed from PairedSubstitutionPeelCm

/-- Exact work-tracking replay of `CofinalPostNarrowMultiRulesCm.reached`. -/
theorem multiRules_exec_exact (m : Store Tape Cell) (N lo hi base room : ℕ) (key : T)
    (first later : List Multi)
    (cursor : m CofinalWidePortsMountCm.mainCursor = tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (firstRead : CofinalPostNarrowRulesCm.bandView m PrivateSeededPairedBandsCm.firstKeyPort = (certificates first).reverse)
    (laterRead : CofinalPostNarrowRulesCm.bandView m PrivateSeededPairedBandsCm.laterKeyPort = (certificates later).reverse)
    (fits : ReachedNarrowMultiRuleFramesCm.Fits room base (first ++ later))
    (blank : m CofinalPostNarrowRulesCm.narrowAt = []) :
    let fs := OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules base (first ++ later))
    CofinalPostNarrowMultiRulesCm.block.Exec m (CofinalWidePortsMountCm.write m CofinalPostNarrowRulesCm.narrowAt fs)
      (multiRulesWork N lo hi base room key first later) := by
  intro fs
  let b := CofinalPostNarrowRulesCm.bandView m
  let scratch : Store Walk.Port Cell := fun _ => []
  have start := PairedPrivateOrdinalMountCm.loaded b scratch N lo hi key base
    ((CofinalPostNarrowRulesCm.reads m).1.trans cursor)
  have a := copied b scratch PrivateSeededPairedBandsCm.laterKeyPort base [] (certificates later) laterRead
  have c := pushed b scratch base [] (certificates later)
  have d := copied b scratch PrivateSeededPairedBandsCm.firstKeyPort base (certificates later ++ [])
    (certificates first) firstRead
  have e := pushed b scratch base (certificates later ++ []) (certificates first)
  have ran := ReachedNarrowMultiRuleFramesCm.format (first ++ later) fits
  rw [cert_append, ← List.append_nil (certificates later)] at ran
  have emit := compilerLink.subrun ran
    (m := PairedSubstitutionPeelCm.bank b (Walk.place (certificates first ++ (certificates later ++ [])) (num base) []) scratch [])
    (s := PairedSubstitutionPeelCm.bank b (Walk.place fs (num (base + count (first ++ later))) []) scratch [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | (p | ⟨⟩))) off
      · rfl
      · cases off
      · cases p <;> rfl
      · rfl)
  have comp := (start.seq ((a.seq c).seq (d.seq e))).seq emit
  let value := tape (num (base + count (first ++ later)))
  let updated := CofinalWidePortsMountCm.write m CofinalPostNarrowRulesCm.narrowAt fs
  let intermediate : Store CofinalPostNarrowRulesCm.Full Cell :=
    fun p => if p = counterAt then value else Block.fill CofinalPostNarrowRulesCm.Native updated p
  have mounted := wired.subrun comp (m := Block.fill CofinalPostNarrowRulesCm.Native m) (s := intermediate) (by
    rintro (p | (p | p))
    · rfl
    · cases p <;> first | rfl | exact blank.symm
    · rcases p with (q | ⟨⟩)
      · cases q <;> rfl
      · rfl) (by
    rintro (p | (p | p))
    · change m (CofinalPostNarrowRulesCm.bandAt p) = intermediate (.inl (CofinalPostNarrowRulesCm.bandAt p))
      rw [show intermediate (.inl (CofinalPostNarrowRulesCm.bandAt p)) = updated (CofinalPostNarrowRulesCm.bandAt p) from
        ite_eq_right (by nofun)]
      exact (ite_eq_right (band_apart p)).symm
    · cases p <;> first
      | exact (ite_eq_left rfl).symm
      | exact (ite_eq_right (by nofun)).symm
    · rcases p with (_ | ⟨⟩) <;> exact (ite_eq_right (by nofun)).symm) (by
    rintro (p | p) off
    · have apart : p ≠ CofinalPostNarrowRulesCm.narrowAt := by
        intro eq
        subst p
        cases (off.symm.trans (wired.forward PairedSubstitutionPeelCm.compiled (.inl CofinalPostNarrowRulesCm.narrowAt) rfl))
      exact ((ite_eq_right (by nofun : (.inl p : CofinalPostNarrowRulesCm.Full) ≠ counterAt)).trans (ite_eq_right apart)).symm
    · have apart : (.inr p : CofinalPostNarrowRulesCm.Full) ≠ counterAt := by
        intro eq
        have same : p = (.inr (.inl .ctx) : CofinalPostNarrowRulesCm.Native) := Sum.inr.inj eq
        subst p
        cases (off.symm.trans (wired.forward (.inr (.inl .ctx)) counterAt rfl))
      exact (ite_eq_right apart).symm)
  have done : clear.Exec intermediate
      (Block.fill CofinalPostNarrowRulesCm.Native updated) (value.length + 2) := by
    convert Block.clear_exec (m := intermediate) (s := Block.fill CofinalPostNarrowRulesCm.Native updated)
      (a := value) counterAt (by simp [intermediate]) rfl (fun _ h => by simp [intermediate, Block.fill, h])
    unfold clear; congr 1; funext x y; exact Subsingleton.elim _ _
  exact BitTape.Mod.Mount.hide_exec (mounted.seq done)

end MultiRulesExact

section RecipeSlotsExact
open private framePort frameLink walkLink counter copy clear store prepended counterWritten from CofinalPostNarrowRecipeSlotsCm

/-- Exact work-tracking replay of `CofinalPostNarrowRecipeSlotsCm.reached`. -/
theorem recipeSlots_exec_exact {N n : ℕ} (m : Store Tape Cell) (M : ℕ)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (seen : m CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (blank : m CofinalPostNarrowRecipeSlotsCm.recipeSource = [])
    (wide : ∀ r ∈ rows, width (NarrowAcceptedOrdinalCm.raw r) ≤ M)
    (fits : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted outs).length →
      CofinalRecipeSlotFramesCm.numeric M j) :
    let accCount := (AcceptedFieldArchiveCm.accepted outs).length
    CofinalPostNarrowRecipeSlotsCm.block.Exec m
      (CofinalWidePortsMountCm.write m CofinalPostNarrowRecipeSlotsCm.recipeSource
        (CofinalPostNarrowRecipeSlotsCm.recipeTokens accCount))
      (recipeSlotsWork M rows accCount) := by
  intro accCount
  let archiveData := FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw)
  let framed := batch NarrowAcceptedOrdinalCm.raw rows
  let emitted := CofinalRecipeSlotFramesCm.slots 1 accCount
  let old := CofinalWidePortsMountCm.write m CofinalPostNarrowRecipeSlotsCm.recipeSource framed
  let ready := CofinalWidePortsMountCm.write m CofinalPostNarrowRecipeSlotsCm.recipeSource emitted
  let done := CofinalWidePortsMountCm.write m CofinalPostNarrowRecipeSlotsCm.recipeSource
    (CofinalPostNarrowRecipeSlotsCm.recipeTokens accCount)
  let finalCount := tape (num (1 + accCount))
  have a : copy.Exec (Block.fill CofinalPostNarrowRecipeSlotsCm.Scratch m)
      (store m archiveData []) (3 * archiveData.length + 4) :=
    Block.copy_exec _ _ _ seen rfl rfl (by
      rintro (_ | (p | q)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · cases q <;> simp [Block.fill, store, Walk.bank])
  have rawRun := NarrowCarrierArchiveFramesCm.reached (rows.map NarrowAcceptedOrdinalCm.raw)
  have shape : batch id (rows.map NarrowAcceptedOrdinalCm.raw) = framed := by
    simp only [framed, batch, List.flatMap_map, id_eq]
  rw [shape, List.length_map] at rawRun
  have b := frameLink.subrun rawRun (m := store m archiveData []) (s := store old [] [])
    (by intro p; cases p <;> first | rfl | exact blank.symm)
    (by intro p; cases p <;> first | rfl | exact (ite_eq_left rfl).symm) (by
    rintro (p | (i | _)) off
    · have apart : p ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource := by
        intro eq
        subst p
        cases (off.symm.trans (frameLink.forward .output (.inl CofinalPostNarrowRecipeSlotsCm.recipeSource) rfl))
      exact (ite_eq_right apart).symm
    · cases i <;> first | rfl | cases (off.symm.trans (frameLink.forward .source (framePort .source) rfl))
    · rfl)
  have c := counterWritten old (tape (num 1))
  have d := walkLink.subrun (CofinalRecipeSlotFramesCm.numbered valid 1 M wide fits)
    (m := store old [] (tape (num 1))) (s := store ready [] finalCount)
    (by intro p; cases p <;> first | rfl | exact (ite_eq_left rfl).symm)
    (by intro p; cases p <;> first | rfl | exact (ite_eq_left rfl).symm) (by
    rintro (p | (_ | i)) off
    · have apart : p ≠ CofinalPostNarrowRecipeSlotsCm.recipeSource := by
        intro eq
        subst p
        cases (off.symm.trans (walkLink.forward .src (.inl CofinalPostNarrowRecipeSlotsCm.recipeSource) rfl))
      exact (ite_eq_right apart).trans (ite_eq_right apart).symm
    · rfl
    · cases i <;> first | rfl | cases (off.symm.trans (walkLink.forward .ctx counter rfl)))
  have e := prepended m CofinalRecipeSlotFramesCm.leading finalCount emitted
  have f : clear.Exec (store done [] finalCount)
      (Block.fill CofinalPostNarrowRecipeSlotsCm.Scratch done) (finalCount.length + 2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (_ | (q | p)) off
      · rfl
      · cases q <;> simp [Block.fill, store, FieldArchiveDecodeCm.bank]
      · cases p <;> first | rfl | exact (off rfl).elim)
  exact BitTape.Mod.Mount.hide_exec (((((a.seq b).seq c).seq d).seq e).seq f)

end RecipeSlotsExact

/-- Bounded version of `Wave3GConcreteGoldenStage4ViewBridgeCm.multiRulesAndRecipes_exec_from_oddNarrow`,
delivering `firstWork ≤ firstWorkCap N lo hi base room key d.firstMulti d.laterMulti rows accCount`! -/
theorem multiRulesAndRecipes_exec_from_oddNarrow_bounded {N n : ℕ}
    (d : TwoPassOddNarrowData N)
    (lo hi base room : ℕ) (key : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (hCursor : CofinalOddNarrowRunCm.returned d.mInst
        (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
        CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (hFitRules : ReachedNarrowMultiRuleFramesCm.Fits room base (d.firstMulti ++ d.laterMulti))
    (hRulesFree : CofinalOddNarrowRunCm.returned d.mInst
        (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
        CofinalPostNarrowRulesCm.narrowAt = [])
    (hAccepted : List.Forall₂ (OutcomeR N (Strong n)) outs rows)
    (hArchiveRead : afterNarrowRules
        (CofinalOddNarrowRunCm.returned d.mInst
          (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)))
        base d.firstMulti d.laterMulti CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (hRecipeFree : afterNarrowRules
        (CofinalOddNarrowRunCm.returned d.mInst
          (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d)))
        base d.firstMulti d.laterMulti CofinalPostNarrowRecipeSlotsCm.recipeSource = [])
    (hWidths : ∀ r ∈ rows, width (NarrowAcceptedOrdinalCm.raw r) ≤ room)
    (hFitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted outs).length →
      CofinalRecipeSlotFramesCm.numeric room j) :
    let mNar := CofinalOddNarrowRunCm.returned d.mInst
      (CofinalOddNarrowReachedClockCm.done (buildOddNarrowReach d))
    let accCount := (AcceptedFieldArchiveCm.accepted outs).length
    ∃ firstWork,
      firstWork ≤ firstWorkCap N lo hi base room key d.firstMulti d.laterMulti rows accCount ∧
      Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec mNar
        (afterNarrowRecipes mNar base d.firstMulti d.laterMulti accCount) firstWork := by
  intro mNar accCount
  have hPorts := returned_oddNarrow_stage4_ports d
  have h1 := multiRules_exec_exact mNar N lo hi base room key d.firstMulti d.laterMulti
    hCursor hPorts.2.2.1 hPorts.2.2.2.1 hFitRules hRulesFree
  have h2 := recipeSlots_exec_exact
    (afterNarrowRules mNar base d.firstMulti d.laterMulti) room
    hAccepted hArchiveRead hRecipeFree hWidths hFitSlots
  exact ⟨firstWorkCap N lo hi base room key d.firstMulti d.laterMulti rows accCount,
    le_rfl, h1.seq h2⟩

/-- `BitYBackend.Rate` theorem for `firstWorkCap`: dominates at any `a ≥ 0` bounding
`(first ++ later).length`, `(certificates first).length`, `(certificates later).length`,
and `rows.length` while `room`, `lo.size`, `hi.size`, `base.size`, `width key`, `accCount.size`
are `Rate 0`! -/
theorem firstWorkCap_rate {X : ℕ → Type} {a : ℝ}
    (lo hi base room accCount : Cost X)
    (key : ∀ N, X N → T)
    (first later : ∀ N, X N → List Multi)
    (rows : ∀ N, X N → List T)
    (hLo : Rate 0 (fun N x => (lo N x).size))
    (hHi : Rate 0 (fun N x => (hi N x).size))
    (hBase : Rate 0 (fun N x => (base N x).size))
    (hRoom : Rate 0 room)
    (hKey : Rate 0 (fun N x => width (key N x)))
    (hFirstCerts : Rate a (fun N x => (certificates (first N x)).length))
    (hLaterCerts : Rate a (fun N x => (certificates (later N x)).length))
    (hRulesLen : Rate a (fun N x => (first N x ++ later N x).length))
    (hRulesCount : Rate a (fun N x => count (first N x ++ later N x)))
    (hRowsLen : Rate a (fun N x => (rows N x).length))
    (hAccSize : Rate 0 (fun N x => (accCount N x).size))
    (hRowWidth : ∀ᶠ N in atTop, ∀ x : X N, ∀ r ∈ rows N x,
      width (NarrowAcceptedOrdinalCm.raw r) ≤ room N x) :
    Rate a (fun N x => firstWorkCap N (lo N x) (hi N x) (base N x) (room N x)
      (key N x) (first N x) (later N x) (rows N x) (accCount N x)) := by
  have ha : 0 ≤ a := hRulesLen.sign
  have hCtxW : Rate 0 (fun N x => width (CappedPrivateDescendantWalkCm.context N (lo N x) (hi N x) (key N x) (base N x))) := by
    have hN := width_num_rate (Rate.bits (X := X))
    have hLoW := width_num_rate hLo
    have hHiW := width_num_rate hHi
    have hBaseW := width_num_rate hBase
    unfold CappedPrivateDescendantWalkCm.context BandLowerDependenciesCm.bounds
    exact width_pair_rate hN (width_pair_rate (width_pair_rate hBaseW hKey) (width_pair_rate hLoW hHiW))
  have hLoadFee : Rate 0 (fun N x => PairedPrivateOrdinalMountCm.loadFee N (lo N x) (hi N x) (key N x) (base N x)) := by
    have hBill := treeIO_bill_rate0 code
      (fun N x => CappedPrivateDescendantWalkCm.context N (lo N x) (hi N x) (key N x) (base N x))
      (fun N x => num (base N x)) (fun _ _ => false) (fun _ _ => 7)
      hCtxW (width_num_rate hBase) (Rate.c 7)
    unfold PairedPrivateOrdinalMountCm.loadFee PairedPrivateOrdinalMountCm.context
    exact ((((Rate.c 3).left hCtxW).add (Rate.c 4)).add (Rate.c 3)).add hBill |>.mono
      (Eventually.of_forall fun _ _ => by dsimp only [CappedPrivateDescendantWalkCm.context]; omega)
  have hOrd := NarrowOddCommitOrdinalRateCm.ordinal_rate room base
    (fun N x => first N x ++ later N x) hRoom hRulesLen hRulesCount hBase
  have hCounterW : Rate 0 (fun N x => (tape (num (base N x + count (first N x ++ later N x)))).length) := by
    simpa only [TreeIO.tape_len] using width_num_rate hOrd.2
  have hMulti : Rate a (fun N x => multiRulesWork N (lo N x) (hi N x) (base N x) (room N x)
      (key N x) (first N x) (later N x)) := by
    have hSum := (((hLoadFee.widen ha).add ((Rate.c 4).left hLaterCerts)).add
      ((Rate.c 4).left hFirstCerts)).add hOrd.1 |>.add (hCounterW.widen ha) |>.add ((Rate.c 25).widen ha)
    exact hSum.mono (Eventually.of_forall fun N x => by unfold multiRulesWork; dsimp only; omega)
  have hArchLen : Rate a (fun N x =>
      (FieldArchiveDecodeCm.archive ((rows N x).map NarrowAcceptedOrdinalCm.raw)).length) := by
    have hBound : Rate a (fun N x => (rows N x).length * (room N x + 1) + 1) :=
      (hRowsLen.right (hRoom.add (Rate.c 1))).add ((Rate.c 1).widen ha)
    refine hBound.mono (hRowWidth.mono fun N hN x => ?_)
    have h1 := fieldArchive_length_le (room N x) ((rows N x).map NarrowAcceptedOrdinalCm.raw) (by
      intro t ht
      rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩
      exact hN x r hr)
    simpa only [List.length_map] using h1
  have hFramedLen : Rate a (fun N x => (batch NarrowAcceptedOrdinalCm.raw (rows N x)).length) := by
    have hBound : Rate a (fun N x => (rows N x).length * (room N x + 1)) :=
      hRowsLen.right (hRoom.add (Rate.c 1))
    exact hBound.mono (hRowWidth.mono fun N hN x => batch_length_le _ (room N x) (rows N x) (hN x))
  have hWalkSlot : Rate a (fun N x => Walk.price CofinalRecipeSlotFramesCm.program (room N x) (rows N x).length) :=
    Walk.price_rate CofinalRecipeSlotFramesCm.program hRoom hRowsLen
  have hFinalCnt : Rate 0 (fun N x => (tape (num (1 + accCount N x))).length) := by
    have hSz : Rate 0 (fun N x => (1 + accCount N x).size) := by
      refine ((Rate.c 1).add hAccSize).add (Rate.c 1) |>.mono (Eventually.of_forall fun N x => ?_)
      have h := BitYArithmetic.size_add 1 (accCount N x)
      have h1 : (1 : ℕ).size = 1 := by decide
      omega
    simpa only [TreeIO.tape_len] using width_num_rate hSz
  have hRec : Rate a (fun N x => recipeSlotsWork (room N x) (rows N x) (accCount N x)) := by
    have hSum := (((((Rate.c 3).left hArchLen).add ((Rate.c 2).left hFramedLen)).add hRowsLen).add
      hWalkSlot).add (hFinalCnt.widen ha) |>.add
        ((Rate.c (2 * (tape (num 1)).length + 2 * CofinalRecipeSlotFramesCm.leading.length + 25)).widen ha)
    exact hSum.mono (Eventually.of_forall fun N x => by unfold recipeSlotsWork; dsimp only; omega)
  exact (hMulti.add ((Rate.c 1).widen ha)).add hRec

/-! ### Section 2. `mixWorkCap` & Bounded `wide_first_mixed_exec_exact` -/

/-- Exact closed-form work of `CofinalLiveFieldFamilyCm.block` on one family (`main`/`wide`/`narrow`). -/
def fieldFamilyWork {N n : ℕ} (hdrLen archLen cap : ℕ) (σ Q r : ℕ) (seed : T)
    (outs : List (Outcome N (Accepted n))) (rows : List T) : ℕ :=
  let payload := projectedPayload outs rows
  let wCopy := (3 * hdrLen + 4) + 1 + (3 * archLen + 4)
  let wArch := 3 * archLen + 4 + 1 + CompactSourcePlanCm.decodeFee (rows.map fun y => T.pair y .nil)
  let wAdd := 5 * hdrLen + 9
  let wCall := TreeIO.bill CofinalNativeFieldFamilyCm.program
    (CofinalNativeFieldFamilyCm.inputWith σ N n Q r seed rows)
    (ResidentAcceptedFamilyCm.output N n payload seed) true
    (CofinalNativeFieldFamilyCm.visits rows.length cap)
  wCopy + 1 + (((wArch + 1 + wAdd) + 1 + 1) + 1 + wCall)

/-- Exact closed-form work of `CofinalPostNarrowArchiveCm.block`. -/
@[expose] def archiveWork (old frontier : List CorrectedPrivateSurveyCm.Public) : ℕ :=
  let a := (CorrectedArchiveLedgerAppendCm.stream old).reverse
  let b := (CorrectedArchiveLedgerAppendCm.stream frontier).reverse
  let xs := old ++ frontier
  let tbl := PairedArchiveParityOrdinalCm.table 0 xs
  ((((((((3 * a.length + 4) + 1 + (3 * b.length + 4)) + 1 + (2 * b.length + 2)) + 1 +
      ReversePublicFrontierTreeCm.fee xs) + 1 + 1) + 1 + 1) + 1 +
      (4 * (tape tbl).length + 7)) + 1 + 3)

/-- Exact closed-form work of `CofinalPostNarrowProbeBooksCm.block`. -/
@[expose] def booksWork (M W A : T) : ℕ :=
  (((((((3 * (tape W).length + 4) + 1 + (3 * (tape A).length + 4)) + 1 + TreeTapePairCm.fee W) + 1 +
      (3 * (tape M).length + 4)) + 1 + TreeTapePairCm.fee M) + 1 +
      (4 * (tape (MixedProbeBooksCm.input M W A)).length + 7)) + 1 + 1)

/-- Exact closed-form work of `CofinalMixedInstallBuffersCm.family_input`. -/
def familyInputWork (a b c main wide narrow : T) : ℕ :=
  let p := MixedProbeBooksCm.input main wide narrow
  ((((3 * (tape p).length + 4) + 1 + ((3 * (tape c).length + 4) + 1 + TreeTapePairCm.fee c)) + 1 +
      ((3 * (tape b).length + 4) + 1 + TreeTapePairCm.fee b)) + 1 +
      ((3 * (tape a).length + 4) + 1 + TreeTapePairCm.fee a)) + 1 +
      (4 * (tape (CofinalMeasuredMixedInputsCm.input a b c main wide narrow)).length + 7)

/-- Exact closed-form work of `CofinalCRTContextMountCm.block`. -/
@[expose] def contextsWork (packet : T) : ℕ :=
  (((ResidentTreeProjectionCm.fee [false, false] packet + 1 +
      ResidentTreeProjectionCm.fee [false, true] packet) + 1 +
      ResidentTreeProjectionCm.fee [true, false] packet) + 1 + 1)

/-- Exact closed-form work of `CofinalMeasuredRadixBootCm.block`. -/
@[expose] def radixBootWork {N : ℕ} (lo firstLo firstHi limit k : ℕ) (f : T)
    (rs : List (Record N)) : ℕ :=
  let header := tape (Survey.state (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0)
  let data := (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) rs).reverse
  let info := WideMainDemandCm.info lo (FifthOwnRationalPopulation.rationalCutoff N) rs
  let requests := CappedPrivateDescendantDemandCm.requests lo (FifthOwnRationalPopulation.rationalCutoff N) rs
  let queued := Survey.records requests 0
  let x : CofinalMeasuredRadixWidthCm.Input := ⟨info, N.size⟩
  let pkt := CofinalCRTResidentContextsCm.output N N.size k f
  let bound := CofinalMeasuredRadixWidthCm.chosen x
  let wPrev := ((3 * header.length + 4) + 1 + (3 * data.length + 4)) + 1 +
    MainStockErasureRequestsCm.fee firstLo firstHi limit rs
  let wSetup :=
    ((((((((ResidentTreeProjectionCm.fee [false, true, false] pkt + 1 + (3 * (tape info.h).length + 4)) + 1 +
      TreeTapePairCm.fee info.h) + 1 + (4 * (tape (CofinalMeasuredRadixWidthCm.input x)).length + 7)) + 1 + 1) + 1 +
      CofinalMeasuredRadixWidthCm.bill x) + 1 + (10 * bound + 2)) + 1 +
      (3 * (tape (num bound)).length + 4)) + 1 + (3 * (CofinalMeasuredRadixWidthCm.zeros x).length + 4))
  let room := max data.length (max (tape info.h).length queued.length)
  (wPrev + 1 + wSetup) + 1 + (room + 1)

/-- Exact closed-form work of `CofinalRecoveryBootExecCm.constant`. -/
@[expose] def constantBootWork : ℕ :=
  ((((((((1 + 1 + 1) + 1 + 1) + 1 + 1) + 1 + 1) + 1 + 1) + 1 + 1) + 1 + 1) + 1 + 1) + 1 +
    (2 * (tape (Survey.state .nil 0 0)).length + 1)

/-- Exact closed-form work of `CofinalWinningMeasuredBootCm.scalar`. -/
@[expose] def scalarBootWork (N k : ℕ) (f seedModel : T) (seedA : ℕ) : ℕ :=
  let pkt := CofinalCRTResidentContextsCm.output N N.size k f
  let wDec := Pair.cost (TreeIO.token (num seedA)) 0
    (BitZGate.fuel (TreeNumericPortCm.code false) (TreeIO.token (num seedA)) 0
      (TreeNumericPortCm.visits (num seedA))) seedA 0
  ((((((((((ResidentTreeProjectionCm.fee [false, true, false] pkt + 1 +
      ResidentTreeProjectionCm.fee [false, true, false, false] seedModel) + 1 +
      (4 * (tape (num seedA)).length + 7)) + 1 + wDec) + 1 +
      ((tape (num seedA)).length + 2)) + 1 + (3 * N.size + 4)) + 1 + (5 * N.size + 10)) + 1 +
      (3 * (Compact.bin N).length + 4)) + 1 + (3 * (Compact.bin N).length + 4)) + 1 +
      (3 * (Compact.bin N).length + 4)) + 1 + constantBootWork)

/-- Exact closed-form work of `CofinalWinningMixedCm.ordinals`. -/
def ordinalsWork (N lo hi base high : ℕ) (key : T) : ℕ :=
  let cursor := CappedPrivateDescendantWalkCm.context N lo hi key base
  let stamp := T.pair (num 1) (num high)
  let data := T.pair (num base) (num high)
  ((((((3 * (tape cursor).length + 4) + 1 + (3 * (tape stamp).length + 4)) + 1 +
      TreeTapePairCm.fee cursor) + 1 + (4 * (tape (.pair cursor stamp)).length + 7)) + 1 + 1) + 1 +
      TreeIO.bill ordinalProgram (.pair cursor stamp) data false 13) + 1 +
      (4 * (tape data).length + 7)

/-- Exact closed-form work of `CofinalWinningMixedCm.bindParity` + `sendParity`. -/
def parityWork (c : MixedExpandedFlagsCm.Resident) (main wide narrow : T) : ℕ :=
  let packet := MixedProbeBooksCm.merged main wide narrow
  let orders := T.pair (num c.base) (num c.wideBase)
  let archive := PairedArchiveParityOrdinalCm.table 0 c.archive
  let counts := c.mixed.counts
  let wBind :=
    ((((((((TreeIO.bill MixedProbeBooksCm.program (MixedProbeBooksCm.input main wide narrow) packet true 64 + 1 +
      TreeIO.bill choose packet c.mixed.book false 6) + 1 + (3 * width counts + 4)) + 1 +
      TreeTapePairCm.fee c.mixed.book) + 1 + (4 * width c.mixed.tree + 7)) + 1 + (3 * width archive + 4)) + 1 +
      TreeTapePairCm.fee archive) + 1 + (3 * width orders + 4)) + 1 + TreeTapePairCm.fee orders)
  wBind + 1 + (4 * (tape c.tree).length + 7)

/-- Exact closed-form `mixWork` produced by `CofinalMixedInstallExecCm.install_exec` on
`(snap, ma, wi, na)` (with header sigma witnesses `σM, σW, σN`). -/
def mixWorkCap {N : ℕ} {mMir : Store Tape Cell} (limit : ℕ)
    (snap : Snapshot N mMir)
    (ma : FieldTrace N mMir .main) (wi : FieldTrace N mMir .wide) (na : FieldTrace N mMir .narrow)
    (σM σW σN : ℕ) : ℕ :=
  let aExact := projectedPayload ma.outs ma.rows
  let bExact := projectedPayload wi.outs wi.rows
  let cExact := projectedPayload na.outs na.rows
  let cpExact : na.AcceptedRows cExact := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows (na))
  let x := snapshotInput snap ma wi na aExact bExact cExact cpExact
  let wA := fieldFamilyWork (mMir (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort)).length
    (mMir (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort)).length
    ma.cap σM ma.Q ma.r ma.seed ma.outs ma.rows
  let wB := fieldFamilyWork (mMir (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort)).length
    (mMir (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort)).length
    wi.cap σW wi.Q wi.r wi.seed wi.outs wi.rows
  let wC := fieldFamilyWork (mMir (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort)).length
    (mMir (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort)).length
    na.cap σN na.Q na.r na.seed na.outs na.rows
  let wFams := (wA + 1 + wB) + 1 + wC
  let wArc := archiveWork x.past x.frontier
  let wBooks := booksWork x.mainBook x.wideBook x.groupBook
  let wFamIn := familyInputWork x.main x.wideFamily x.narrow x.mainBook x.wideBook x.groupBook
  let wMeas := TreeIO.bill CofinalMeasuredMixedInputsCm.program
    (CofinalMeasuredMixedInputsCm.input x.main x.wideFamily x.narrow x.mainBook x.wideBook x.groupBook)
    x.packet false
    (CofinalMeasuredMixedInputsCm.countFee x.narrowAccepted.length +
      15 * x.narrowAccepted.length.size + 38 * x.N.size + 460)
  let wCtx := contextsWork x.packet
  let wBoot := radixBootWork x.commonLo x.firstLo x.firstHi limit x.k x.family x.receipts + 1 +
    scalarBootWork x.N x.k x.family x.seedModel x.seedA
  let wClear := (tape x.packet).length + 2
  let wOrd := ordinalsWork x.N x.firstLo x.firstHi x.privateCount x.high x.mainKey
  let wPar := parityWork x.resident x.mainBook x.wideBook x.groupBook
  (((((wFams + 1 + wArc) + 1 + wBooks) + 1 +
      (((wFamIn + 1 + 1) + 1 + wMeas) + 1 + ((wCtx + 1 + wBoot) + 1 + wClear))) + 1 + wOrd) + 1 + wPar)

section FieldFamilyExact
open private archive_run add_run arm pairLink from CompactSourcePlanCm
open private family_call_sigma from CofinalNativeFieldFamilyCm
open private apart mount from CofinalLiveFieldFamilyCm

private theorem native_field_family_exec_work {N n : ℕ}
    (s : Store FreshSetupEntryCm.Tape Cell) (σ Q r cap : ℕ) (seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (typed : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    (archive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (header : s CompactSourcePlanCm.headerPort =
      tape (RetimedMainNoiseResidentCm.header σ N n Q r seed)) :
    let payload := projectedPayload outs rows
    RL (BitYSetup.PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) payload ∧
    CofinalNativeFieldFamilyCm.block.Exec (CompactSourcePlanCm.bank s [] [] [] [])
      (CompactSourcePlanCm.bank s
        (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true])
      (((3 * (s CompactSourcePlanCm.archivePort).length + 4 + 1 +
          CompactSourcePlanCm.decodeFee (rows.map fun y => T.pair y .nil) + 1 +
          (5 * (s CompactSourcePlanCm.headerPort).length + 9)) + 1 + 1) + 1 +
        TreeIO.bill CofinalNativeFieldFamilyCm.program
          (CofinalNativeFieldFamilyCm.inputWith σ N n Q r seed rows)
          (ResidentAcceptedFamilyCm.output N n payload seed) true
          (CofinalNativeFieldFamilyCm.visits rows.length cap)) := by
  intro payload
  obtain ⟨kept, _, repr⟩ := project_call_exact typed length
  let rowsTree := AcceptedFieldArchiveCm.cells rows
  let rawBytes := tape rowsTree
  let packed := Cell.bit false :: (s CompactSourcePlanCm.headerPort ++ rawBytes)
  let armed := CompactSourcePlanCm.bank s packed [] [] [.bit true]
  have decoded := CompactSourcePlanCm.decode_valid (rows.map fun y => T.pair y .nil)
  rw [← archive] at decoded
  have a := archive_run s [] rawBytes decoded
  have b := add_run s CompactSourcePlanCm.headerPort rawBytes []
  have c : arm.Exec (CompactSourcePlanCm.bank s packed [] [] []) armed 1 := by
    apply Order.Control.exec
    rintro (_ | p)
    · rfl
    · cases p <;> rfl
  have same : packed = tape (CofinalNativeFieldFamilyCm.inputWith σ N n Q r seed rows) := by
    simp [packed, header, rawBytes, rowsTree, CofinalNativeFieldFamilyCm.inputWith,
      tape, TreeIO.word, bits]
  have call := family_call_sigma σ N n Q r (AcceptedFieldArchiveCm.accepted outs).length
    seed payload rows cap kept
  have d := pairLink.subrun (TreeIO.one call) (m := armed)
    (s := CompactSourcePlanCm.bank s
      (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true])
    (by intro i; cases i <;> first | rfl | exact same.symm) (fun _ => rfl)
    (by rintro (_ | _) off; rfl; cases off)
  exact ⟨repr, ((a.seq b).seq c).seq d⟩

private theorem live_field_family_exec_work {N n : ℕ}
    (m : Store Tape Cell) (k : CofinalLiveFieldFamilyCm.Kind) (σ Q r cap : ℕ) (seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (typed : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    (archive : m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.archivePort) =
      FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (header : m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σ N n Q r seed)) :
    let payload := projectedPayload outs rows
    RL (BitYSetup.PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) payload ∧
    (CofinalLiveFieldFamilyCm.block k).Exec
      (Block.fill CofinalLiveFieldFamilyCm.Family m)
      (CofinalLiveFieldFamilyCm.bank m
        (CompactSourcePlanCm.bank (CofinalLiveFieldFamilyCm.setup m k)
          (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]))
      (fieldFamilyWork (m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.headerPort)).length
        (m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.archivePort)).length
        cap σ Q r seed outs rows) := by
  intro payload
  have hArchEq : CofinalLiveFieldFamilyCm.setup m k CompactSourcePlanCm.archivePort =
      m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.archivePort) :=
    (ite_eq_right apart.symm).trans (ite_eq_left rfl)
  have hHdrEq : CofinalLiveFieldFamilyCm.setup m k CompactSourcePlanCm.headerPort =
      m (CofinalLiveFieldFamilyCm.source k CompactSourcePlanCm.headerPort) :=
    ite_eq_left rfl
  obtain ⟨valid, ran⟩ := native_field_family_exec_work
    (CofinalLiveFieldFamilyCm.setup m k) σ Q r cap seed typed length
    (hArchEq.trans archive) (hHdrEq.trans header)
  rw [hArchEq, hHdrEq] at ran
  let done := CompactSourcePlanCm.bank (CofinalLiveFieldFamilyCm.setup m k)
    (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]
  have compiled := mount.subrun ran
    (m := CofinalLiveFieldFamilyCm.bank m (CofinalLiveFieldFamilyCm.entry m k))
    (s := CofinalLiveFieldFamilyCm.bank m done)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | i) off
      · rfl
      · cases (off.symm.trans (mount.forward i (.inr i) rfl)))
  exact ⟨valid, (CofinalLiveFieldFamilyCm.copied m k).seq compiled⟩

end FieldFamilyExact

section ArchiveExact
open CofinalWinningMixedCm (joinedPort)
open private joined from CofinalWinningMixedCm
open CofinalWinningMixedCm (archive)
open private raw pair rawLink pairLink reverseLink copyPast copyFront arm save clear store histories_append from CofinalPostNarrowArchiveCm

private theorem archive_exec_work (m : Store Full Cell)
    (old frontier : List CorrectedPrivateSurveyCm.Public)
    (past : joinedView m (.inl CofinalPostNarrowArchiveCm.pastAt) = (CorrectedArchiveLedgerAppendCm.stream old).reverse)
    (live : joinedView m (.inl CofinalPostNarrowArchiveCm.frontAt) = (CorrectedArchiveLedgerAppendCm.stream frontier).reverse)
    (blank : joinedView m (.inr CofinalPostNarrowArchiveCm.archiveAt) = []) :
    let top := fun p : Tape => joinedView m (.inl p)
    let resident := fun p : CofinalPostNarrowArchiveCm.Resident => joinedView m (.inr p)
    let done := CofinalPostNarrowArchiveCm.bank top (CofinalPostNarrowArchiveCm.installed resident (old ++ frontier))
    archive.Exec m (joinedOut m done) (archiveWork old frontier) := by
  intro top resident done
  let before := CofinalPostNarrowArchiveCm.bank top resident
  let a := (CorrectedArchiveLedgerAppendCm.stream old).reverse
  let b := (CorrectedArchiveLedgerAppendCm.stream frontier).reverse
  let rows := ReversePublicFrontierTreeCm.rows (old ++ frontier)
  let table := PairedArchiveParityOrdinalCm.table 0 (old ++ frontier)
  let empty : Store Pair.Port Cell := fun _ => []
  have first : copyPast.Exec (Block.fill CofinalPostNarrowArchiveCm.Scratch before)
      (store before [] a empty) (3 * a.length + 4) :=
    Block.copy_exec _ _ _ past rfl rfl (by
      rintro (_ | (p | _)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have next : copyFront.Exec (store before [] a empty)
      (store before b a empty) (3 * b.length + 4) :=
    Block.copy_exec _ _ _ live rfl rfl (by
      rintro (_ | (p | _)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have merged := rawLink.subrun (Wire.Cat.exec b a)
    (m := store before b a empty) (s := store before [] (b ++ a) empty)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (p | _)) off
      · rfl
      · cases (off.symm.trans (rawLink.forward p (raw p) rfl))
      · rfl)
  have ordered := ReversePublicFrontierTreeCm.run (old ++ frontier)
  rw [histories_append] at ordered
  have unpack := reverseLink.subrun ordered
    (m := store before [] (b ++ a) empty) (s := store before [] [] (state rows false))
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl) (by
      rintro (_ | (p | p)) off
      · rfl
      · cases p <;> first | rfl | cases (off.symm.trans (reverseLink.forward false (raw .out) rfl))
      · cases p <;> first | rfl | cases (off.symm.trans (reverseLink.forward true (pair .x) rfl)))
  have armed : arm.Exec (store before [] [] (state rows false))
      (store before [] [] (state rows true)) 1 := by
    apply Order.Control.exec
    rintro (_ | (_ | p))
    · rw [ite_eq_right (by intro h; cases h)]; rfl
    · rw [ite_eq_right (by intro h; cases h)]; rfl
    · (cases p <;> simp [pair, store, state, Cmd.act, Pair.setup, Compact.bin]); decide
  have built := pairLink.subrun (PairedArchiveParityOrdinalCm.indexed (old ++ frontier))
    (m := store before [] [] (state rows true)) (s := store before [] [] (state table true))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | p)) off
      · rfl
      · rfl
      · cases (off.symm.trans (pairLink.forward p (pair p) rfl)))
  let doneS := store done [] [] (Pair.setup [] [] [] [.bit true])
  have sent : save.Exec (store before [] [] (state table true)) doneS (4 * (tape table).length + 7) :=
    Block.move_exec (a := tape table) _ _ _ rfl blank rfl rfl (by
      rintro ((_ | (i | i)) | (_ | p)) off away
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (away rfl).elim
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  have clearedS : clear.Exec doneS (Block.fill CofinalPostNarrowArchiveCm.Scratch done) 3 :=
    Block.clear_exec (a := [Cell.bit true]) _ rfl rfl (by
      rintro (_ | (p | p)) off
      · rfl
      · cases p <;> rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  have ran : CofinalPostNarrowArchiveCm.block.Exec before done (archiveWork old frontier) :=
    BitTape.Mod.Mount.hide_exec (((((((first.seq next).seq merged).seq unpack).seq armed).seq built).seq sent).seq clearedS)
  exact sub joined joinedPort (fun _ => rfl) (m := m) ran (by rintro (_ | _) <;> rfl)

end ArchiveExact

section BooksExact
open CofinalWinningMixedCm (joinedPort)
open private joined from CofinalWinningMixedCm
open CofinalWinningMixedCm (books)
open private live scratch pair wide narrow main save arm staged from CofinalPostNarrowProbeBooksCm

private theorem books_exec_work (m : Store Full Cell) (M W A : T)
    (mainR : joinedView m (.inl CofinalPostNarrowProbeBooksCm.mainAt) = tape M)
    (wideR : joinedView m (.inl CofinalPostNarrowProbeBooksCm.wideAt) = tape W)
    (narrowR : joinedView m (.inl CofinalPostNarrowProbeBooksCm.narrowAt) = tape A)
    (blank : joinedView m (.inr (.inl .x)) = [])
    (flag : joinedView m (.inr (.inl .second)) = []) :
    let top := fun p : Tape => joinedView m (.inl p)
    let resident := fun p : CofinalPostNarrowArchiveCm.Resident => joinedView m (.inr p)
    let out := CofinalPostNarrowProbeBooksCm.stored resident (tape (MixedProbeBooksCm.input M W A)) [.bit true]
    books.Exec m (joinedOut m (CofinalPostNarrowArchiveCm.bank top out)) (booksWork M W A) := by
  intro top resident out
  let before := CofinalPostNarrowArchiveCm.bank top resident
  let booksData := tape (MixedProbeBooksCm.input M W A)
  let packed := tape (T.pair W A)
  let ready := CofinalPostNarrowArchiveCm.bank top (CofinalPostNarrowProbeBooksCm.stored resident booksData [])
  let final := CofinalPostNarrowArchiveCm.bank top out
  have a : wide.Exec (Block.fill Once.Port before) (staged before (tape W) []) (3 * (tape W).length + 4) :=
    Block.copy_exec _ _ _ wideR rfl rfl (by
      rintro (_ | i) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have b : narrow.Exec (staged before (tape W) []) (staged before (tape W) (tape A)) (3 * (tape A).length + 4) :=
    Block.copy_exec _ _ _ narrowR rfl rfl (by
      rintro (_ | i) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have pairRun (x y : T) : pair.Exec (staged before (tape x) (tape y))
      (staged before [] (tape (.pair x y))) (TreeTapePairCm.fee x) := by
    let copyLink := injection scratch (fun _ _ h => Sum.inr.inj h)
    exact copyLink.subrun (TreeTapePairCm.exec x y) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | i) off
      · rfl
      · cases (off.symm.trans (copyLink.forward i (scratch i) rfl)))
  have c : main.Exec (staged before [] packed) (staged before (tape M) packed) (3 * (tape M).length + 4) :=
    Block.copy_exec _ _ _ mainR rfl rfl (by
      rintro (_ | i) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have sent : save.Exec (staged before [] booksData) (staged ready [] [])
      (4 * booksData.length + 7) :=
    Block.move_exec (a := booksData) _ _ _ rfl blank rfl rfl (by
      rintro ((_ | (p | p)) | i) off other
      · rfl
      · cases p <;> first | rfl | exact flag | exact (other rfl).elim
      · cases p <;> rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have armed : arm.Exec (staged ready [] []) (Block.fill Once.Port final) 1 := by
    apply Order.Control.exec
    rintro ((_ | (p | p)) | i)
    · rw [ite_eq_right (by intro h; cases h)]; rfl
    · cases p <;> simp [live, staged, ready, final, CofinalPostNarrowArchiveCm.bank,
        CofinalPostNarrowProbeBooksCm.stored, Block.fill, Cmd.act, out, booksData]
    · cases p <;> (rw [ite_eq_right (by intro h; cases h)]; rfl)
    · cases i <;> (rw [ite_eq_right (by intro h; cases h)]; rfl)
  have ran : CofinalPostNarrowProbeBooksCm.block.Exec before final (booksWork M W A) :=
    BitTape.Mod.Mount.hide_exec ((((((a.seq b).seq (pairRun W A)).seq c).seq
      (pairRun M (.pair W A))).seq sent).seq armed)
  exact sub joined joinedPort (fun _ => rfl) (m := m) ran (by rintro (_ | _) <;> rfl)

end BooksExact

section FamilyInputExact
open CofinalWinningMixedCm (pairAt)

private theorem family_input_exec_work (m : Store Full Cell) (a b c main wide narrow : T)
    (ma : m (familyAt .main CofinalLiveFieldFamilyCm.descriptor) = tape a)
    (wi : m (familyAt .wide CofinalLiveFieldFamilyCm.descriptor) = tape b)
    (na : m (familyAt .narrow CofinalLiveFieldFamilyCm.descriptor) = tape c)
    (booksR : m (residentAt (.inl .x)) = tape (MixedProbeBooksCm.input main wide narrow))
    (left : m (pairAt .x) = []) (right : m (pairAt .out) = []) (packet : m packetAt = []) :
    familyInputs.Exec m (CofinalMixedInstallBuffersCm.familyStage m a b c main wide narrow)
      (familyInputWork a b c main wide narrow) := by
  let p := MixedProbeBooksCm.input main wide narrow
  let z := write m (pairAt .out) (tape p)
  let w := CofinalMixedInstallBuffersCm.withFamily z .narrow c p
  let y := CofinalMixedInstallBuffersCm.withFamily w .wide b (.pair c p)
  let x := CofinalMixedInstallBuffersCm.withFamily y .main a (.pair b (.pair c p))
  have pair_other (s : Store Full Cell) (k : CofinalLiveFieldFamilyCm.Kind) (u v : T) (i : Full)
      (hl : i ≠ pairAt .x) (hr : i ≠ pairAt .out) :
      CofinalMixedInstallBuffersCm.withFamily s k u v i = s i :=
    (away _ _ _ _ hr).trans ((away _ _ _ _ hl).trans (away _ _ _ _ hl))
  have pair_left (s : Store Full Cell) (k : CofinalLiveFieldFamilyCm.Kind) (u v : T) :
      CofinalMixedInstallBuffersCm.withFamily s k u v (pairAt .x) = [] :=
    (away _ _ _ _ (by nofun)).trans (at_write _ _ _)
  have pair_right (s : Store Full Cell) (k : CofinalLiveFieldFamilyCm.Kind) (u v : T) :
      CofinalMixedInstallBuffersCm.withFamily s k u v (pairAt .out) = tape (.pair u v) :=
    at_write _ _ _
  have start := copy (p := residentAt (.inl .x)) (q := pairAt .out) (by nofun) booksR right
  have nRead : z (familyAt .narrow CofinalLiveFieldFamilyCm.descriptor) = tape c :=
    (away m _ _ _ (by nofun)).trans na
  have n := family_added z .narrow c p nRead (at_write m _ _) ((away m _ _ _ (by nofun)).trans left)
  have wRead : w (familyAt .wide CofinalLiveFieldFamilyCm.descriptor) = tape b :=
    (pair_other _ _ _ _ _ (by nofun) (by nofun)).trans ((away m _ _ _ (by nofun)).trans wi)
  have q := family_added w .wide b (.pair c p) wRead (pair_right _ _ _ _) (pair_left _ _ _ _)
  have mRead : y (familyAt .main CofinalLiveFieldFamilyCm.descriptor) = tape a :=
    (pair_other _ _ _ _ _ (by nofun) (by nofun)).trans
      ((pair_other _ _ _ _ _ (by nofun) (by nofun)).trans ((away m _ _ _ (by nofun)).trans ma))
  have d := family_added y .main a (.pair b (.pair c p)) mRead (pair_right _ _ _ _) (pair_left _ _ _ _)
  have packetFree : x packetAt = [] :=
    (pair_other _ _ _ _ _ (by nofun) (by nofun)).trans
      ((pair_other _ _ _ _ _ (by nofun) (by nofun)).trans
        ((pair_other _ _ _ _ _ (by nofun) (by nofun)).trans ((away m _ _ _ (by nofun)).trans packet)))
  have last := move (p := pairAt .out) (q := packetAt) (by nofun)
    (pair_right y .main a (.pair b (.pair c p))) packetFree
  exact (((start.seq n).seq q).seq d).seq last

end FamilyInputExact

section ContextsExact
open private contextLink contextPort from CofinalWinningMixedCm
open CofinalWinningMixedCm (contexts)
open private push projected from CofinalCRTContextMountCm

private theorem contexts_exec_work (m : Store Full Cell) (packet : T)
    (stored : m packetAt = tape packet)
    (recipeFree : contextView m (.inl CofinalCRTContextMountCm.recipe) = [])
    (rationalFree : contextView m (.inl CofinalCRTContextMountCm.rational) = [])
    (countsFree : contextView m (.inl CofinalCRTContextMountCm.counts) = []) :
    let base := fun p : CofinalPostNarrowArchiveCm.Joined => contextView m (.inl p)
    let out := CofinalCRTContextMountCm.bank (CofinalCRTContextMountCm.installed base packet) (tape packet)
    contexts.Exec m (contextOut m out) (contextsWork packet) := by
  intro base out
  let a := CofinalCRTContextMountCm.write base CofinalCRTContextMountCm.recipe (tape packet.left.left)
  let b := CofinalCRTContextMountCm.write a CofinalCRTContextMountCm.rational (tape packet.left.right)
  let c := CofinalCRTContextMountCm.write b CofinalCRTContextMountCm.counts (tape packet.right.left)
  have first := projected base CofinalCRTContextMountCm.recipe [false, false] packet recipeFree
  have second := projected a CofinalCRTContextMountCm.rational [false, true] packet
    ((show a CofinalCRTContextMountCm.rational = base CofinalCRTContextMountCm.rational from
      ite_eq_right (by nofun)).trans rationalFree)
  have third := projected b CofinalCRTContextMountCm.counts [true, false] packet
    ((show b CofinalCRTContextMountCm.counts = a CofinalCRTContextMountCm.counts from
      ite_eq_right (by nofun)).trans
      ((show a CofinalCRTContextMountCm.counts = base CofinalCRTContextMountCm.counts from
        ite_eq_right (by nofun)).trans countsFree))
  have endRun : push.Exec
      (Block.fill Pair.Port (CofinalCRTContextMountCm.bank c (tape packet)))
      (Block.fill Pair.Port out) 1 := by
    apply Order.Control.exec
    rintro ((p | u) | q)
    · by_cases same : p = CofinalCRTContextMountCm.rational
      · subst p
        have rcount : CofinalCRTContextMountCm.rational ≠ CofinalCRTContextMountCm.counts := by nofun
        have rrec : CofinalCRTContextMountCm.rational ≠ CofinalCRTContextMountCm.recipe := by nofun
        simp [CofinalCRTContextMountCm.bank, c, b, a, out,
          CofinalCRTContextMountCm.installed, CofinalCRTContextMountCm.write, Block.fill, Cmd.act, rcount]
      · by_cases hit : p = CofinalCRTContextMountCm.counts
        · subst p
          have crat : CofinalCRTContextMountCm.counts ≠ CofinalCRTContextMountCm.rational := by nofun
          simp [CofinalCRTContextMountCm.bank, c, b, a, out,
            CofinalCRTContextMountCm.installed, CofinalCRTContextMountCm.write, Block.fill, Cmd.act, crat]
        · by_cases recp : p = CofinalCRTContextMountCm.recipe
          · subst p
            have rrat : CofinalCRTContextMountCm.recipe ≠ CofinalCRTContextMountCm.rational := by nofun
            have rcnt : CofinalCRTContextMountCm.recipe ≠ CofinalCRTContextMountCm.counts := by nofun
            simp [CofinalCRTContextMountCm.bank, c, b, a, out,
              CofinalCRTContextMountCm.installed, CofinalCRTContextMountCm.write, Block.fill, Cmd.act, rrat, rcnt]
          · simp [CofinalCRTContextMountCm.bank, c, b, a, out,
              CofinalCRTContextMountCm.installed, CofinalCRTContextMountCm.write, Block.fill, Cmd.act, same, hit, recp]
    · cases u; simp [Block.fill, Cmd.act]; rfl
    · cases q <;> simp [Block.fill, Cmd.act]
  have compiled : CofinalCRTContextMountCm.block.Exec (CofinalCRTContextMountCm.bank base (tape packet)) out
      (contextsWork packet) :=
    BitTape.Mod.Mount.hide_exec (((first.seq second).seq third).seq endRun)
  exact sub contextLink contextPort (fun _ => rfl) (m := m) compiled (by
    intro i; cases i with | inl p => rfl | inr _ => exact stored.symm)

end ContextsExact

section RadixBootExact
open CofinalMeasuredRadixBootCm (receipt)
open private cloneHeader cloneRows cloneMeasured previewLink pairLink walkLink callLink floorLink startPreview duplicateWidth duplicateZeros load arm walkAt oneAt from CofinalMeasuredRadixBootCm

private theorem radix_boot_exec_work {N : ℕ} (m : Store CofinalWinningRecoveryBootCm.Port Cell)
    (lo firstLo firstHi limit k : ℕ) (f : T) (rs : List (Record N))
    (packet : m (.inr ()) = tape (CofinalCRTResidentContextsCm.output N N.size k f))
    (readHeader : m (.inl CofinalWinningSurveyMountCm.maskAt) =
      tape (Survey.state (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0))
    (readRows : m (.inl CofinalPrepareReceiptsCm.stockReceipt) =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) rs).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) ≤ limit)
    (countR : rs.length.size ≤ limit)
    (fits : ∀ r ∈ rs, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ limit ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lo (FifthOwnRationalPopulation.rationalCutoff N) r) ≤ limit ∧
      HistoryDemandSurveyCm.mainFee lo (FifthOwnRationalPopulation.rationalCutoff N) r ≤ limit)
    (freeWidth : m (.inl CofinalWinningRecoveryBootCm.queryWidth) = [])
    (freeZeros : m (.inl CofinalWinningRecoveryBootCm.queryZeros) = [])
    (freeTable : m (.inl CofinalWinningRecoveryBootCm.tableWidth) = [])
    (freeCounter : m (.inl CofinalWinningRecoveryBootCm.regroupZeros) = []) :
    let info := WideMainDemandCm.info lo (FifthOwnRationalPopulation.rationalCutoff N) rs
    let x : CofinalMeasuredRadixWidthCm.Input := ⟨info, N.size⟩
    CofinalMeasuredRadixBootCm.block.Exec m (CofinalMeasuredRadixBootCm.installed m x)
      (radixBootWork lo firstLo firstHi limit k f rs) := by
  intro info x
  let header := tape (Survey.state (BandLowerDependenciesCm.bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0)
  let data := (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) rs).reverse
  let requests := CappedPrivateDescendantDemandCm.requests lo (FifthOwnRationalPopulation.rationalCutoff N) rs
  let queued := Survey.records requests 0
  let preserved := WideMainDemandCm.bank (receipt data) (WideDemandDictionaryCm.bank (tape info.h) [] [] queued) []
  let before := CofinalMeasuredRadixBootCm.store m (startPreview header []) (fun _ => []) (fun _ => [])
  let readyP := CofinalMeasuredRadixBootCm.store m (startPreview header data) (fun _ => []) (fun _ => [])
  let after := CofinalMeasuredRadixBootCm.store m preserved (fun _ => []) (fun _ => [])
  have h1 : cloneHeader.Exec (Block.fill CofinalMeasuredRadixBootCm.Scratch m) before (3 * header.length + 4) :=
    Block.copy_exec _ _ _ readHeader rfl rfl (by
      rintro (_ | ((p | ((i | i) | u)) | _)) off
      · rfl
      · simp [Block.fill, before, CofinalMeasuredRadixBootCm.store, startPreview, receipt, WideMainDemandCm.bank]
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases i <;> rfl
      · cases u; rfl
      · simp [Block.fill, before, CofinalMeasuredRadixBootCm.store])
  have r1 : cloneRows.Exec before readyP (3 * data.length + 4) :=
    Block.copy_exec _ _ _ readRows
      (by simp [before, CofinalMeasuredRadixBootCm.store, startPreview, receipt, WideMainDemandCm.bank,
        CofinalMeasuredRadixBootCm.previewAt, CofinalMeasuredRadixBootCm.rows])
      (by simp [readyP, CofinalMeasuredRadixBootCm.store, startPreview, receipt, WideMainDemandCm.bank,
        CofinalMeasuredRadixBootCm.previewAt, CofinalMeasuredRadixBootCm.rows]) (by
      rintro (_ | ((p | _) | _)) off
      · rfl
      · have apart : p ≠ CappedPrivateDescendantBatchCm.descendantPort :=
          fun eq => off (congrArg (fun q => CofinalMeasuredRadixBootCm.previewAt (.inl q)) eq)
        simp [before, readyP, CofinalMeasuredRadixBootCm.store, startPreview, WideMainDemandCm.bank, receipt, apart]
      · rfl
      · rfl)
  have scan := MainStockErasureRequestsCm.exec (receipt data) lo firstLo firstHi limit rs (ite_eq_left rfl) ctx countR fits
  have actual := previewLink.subrun scan (m := readyP) (s := after) (fun _ => rfl) (fun _ => rfl) (by
    rintro (_ | (i | _)) off
    · rfl
    · cases (off.symm.trans (previewLink.forward i (CofinalMeasuredRadixBootCm.previewAt i) rfl))
    · rfl)
  have beginRun := (h1.seq r1).seq actual
  let pkt := CofinalCRTResidentContextsCm.output N N.size k f
  let input := CofinalMeasuredRadixWidthCm.input x
  let output := CofinalMeasuredRadixWidthCm.output x
  let bound := CofinalMeasuredRadixWidthCm.chosen x
  let zero := CofinalMeasuredRadixWidthCm.zeros x
  let fd := tape (num x.modulusWidth)
  let u := CofinalMeasuredRadixBootCm.write m CofinalWinningRecoveryBootCm.queryWidth (tape input)
  let v := CofinalMeasuredRadixBootCm.write m CofinalWinningRecoveryBootCm.queryWidth (tape output)
  let w := CofinalMeasuredRadixBootCm.write m CofinalWinningRecoveryBootCm.queryWidth (tape (num bound))
  let z := CofinalMeasuredRadixBootCm.write w CofinalWinningRecoveryBootCm.queryZeros zero
  let t := CofinalMeasuredRadixBootCm.write z CofinalWinningRecoveryBootCm.tableWidth (tape (num bound))
  let last := CofinalMeasuredRadixBootCm.installed m x
  let emptyWalk : Store Walk.Port Cell := fun _ => []
  let flagged : Store Walk.Port Cell := Walk.bank [] [] [] [] [.bit true]
  let afterFloor := CofinalMeasuredRadixBootCm.store m preserved emptyWalk (Once.bank [] fd)
  let pairReady := CofinalMeasuredRadixBootCm.store m preserved emptyWalk (Once.bank (tape info.h) fd)
  let paired := CofinalMeasuredRadixBootCm.store m preserved emptyWalk (Once.bank [] (tape input))
  let loaded := CofinalMeasuredRadixBootCm.store u preserved emptyWalk (fun _ => [])
  let armed := CofinalMeasuredRadixBootCm.store u preserved flagged (fun _ => [])
  let compiled := CofinalMeasuredRadixBootCm.store v preserved emptyWalk (fun _ => [])
  let decoded := CofinalMeasuredRadixBootCm.store z preserved emptyWalk (fun _ => [])
  have floorRun := ResidentTreeProjectionCm.run [false, true, false] pkt
  rw [CofinalMeasuredRadixBootCm.matched_width N k f] at floorRun
  have sa := floorLink.subrun floorRun (m := after) (s := afterFloor)
    (by rintro (i | b); · cases i <;> first | rfl | exact freeWidth.symm | exact freeZeros.symm
        · cases b <;> first | rfl | exact packet.symm)
    (by rintro (i | b); · cases i <;> first | rfl | exact freeWidth.symm | exact freeZeros.symm
        · cases b <;> first | rfl | exact packet.symm)
    (by
      rintro (_ | (_ | (_ | i))) off
      · rfl
      · rfl
      · rfl
      · cases i <;> first | rfl | cases (off.symm.trans (floorLink.forward (.inr true) (oneAt .out) rfl)))
  have sb : cloneMeasured.Exec afterFloor pairReady (3 * (tape info.h).length + 4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (_ | (_ | (_ | i))) off
      · rfl
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have sc := pairLink.subrun (TreeTapePairCm.exec x.survey.h (num x.modulusWidth))
    (m := pairReady) (s := paired) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | (_ | i))) off
      · rfl
      · rfl
      · rfl
      · cases (off.symm.trans (pairLink.forward i (oneAt i) rfl)))
  have sd : load.Exec paired loaded (4 * (tape input).length + 7) :=
    Block.move_exec _ _ _ rfl freeWidth rfl (ite_eq_left rfl) (by
      rintro ((i | ⟨⟩) | (_ | (_ | j))) off dest
      · exact (ite_eq_right (fun h => dest (congrArg Sum.inl h))).symm
      · simp [paired, loaded, CofinalMeasuredRadixBootCm.store, u, CofinalMeasuredRadixBootCm.write]
      · rfl
      · rfl
      · cases j <;> first | rfl | exact (off rfl).elim)
  have se : arm.Exec loaded armed 1 := by
    apply Order.Control.exec
    rintro (_ | (_ | (i | _)))
    · simp [walkAt, loaded, armed, CofinalMeasuredRadixBootCm.store, Cmd.act]
    · simp [walkAt, loaded, armed, CofinalMeasuredRadixBootCm.store, Cmd.act]
    · cases i <;> simp [walkAt, loaded, armed, CofinalMeasuredRadixBootCm.store,
        flagged, emptyWalk, Walk.bank, Cmd.act]
    · simp [walkAt, loaded, armed, CofinalMeasuredRadixBootCm.store, Cmd.act]
  have sf := callLink.subrun (CofinalMeasuredRadixWidthCm.measured x)
    (m := armed) (s := compiled)
    (by intro i; cases i <;> first | rfl | exact (ite_eq_left rfl).symm | exact ((ite_eq_right (by nofun)).trans freeZeros).symm)
    (by intro i; cases i <;> first | rfl | exact (ite_eq_left rfl).symm | exact ((ite_eq_right (by nofun)).trans freeZeros).symm)
    (by
      rintro ((i | ⟨⟩) | (_ | (j | _))) off
      · have apart : (.inl i : CofinalWinningRecoveryBootCm.Port) ≠ .inl CofinalWinningRecoveryBootCm.queryWidth := by
          intro same; have eq := Sum.inl.inj same; subst i
          cases (off.symm.trans (callLink.forward .x (walkAt .ctx) rfl))
        exact (ite_eq_right apart).trans (ite_eq_right apart).symm
      · simp [armed, compiled, CofinalMeasuredRadixBootCm.store, u, v, CofinalMeasuredRadixBootCm.write]
      · rfl
      · cases j <;> first | rfl | cases (off.symm.trans (callLink.forward .second (walkAt .flag) rfl))
      · rfl)
  have sg := walkLink.subrun (CofinalMeasuredRadixWidthCm.decoded x)
    (m := compiled) (s := decoded)
    (by intro i; cases i <;> first | rfl | exact (ite_eq_left rfl).symm | exact ((ite_eq_right (by nofun)).trans freeZeros).symm)
    (by intro i; cases i <;> first | rfl | exact (ite_eq_left rfl).symm |
        exact ((ite_eq_right (by nofun)).trans (ite_eq_left rfl)).symm)
    (by
      rintro ((i | ⟨⟩) | (_ | (j | _))) off
      · have noWidth : (.inl i : CofinalWinningRecoveryBootCm.Port) ≠ .inl CofinalWinningRecoveryBootCm.queryWidth := by
          intro same; have eq := Sum.inl.inj same; subst i
          cases (off.symm.trans (walkLink.forward .ctx (walkAt .ctx) rfl))
        have noZeros : (.inl i : CofinalWinningRecoveryBootCm.Port) ≠ .inl CofinalWinningRecoveryBootCm.queryZeros := by
          intro same; have eq := Sum.inl.inj same; subst i
          cases (off.symm.trans (walkLink.forward .out (walkAt .out) rfl))
        exact (ite_eq_right noWidth).trans ((ite_eq_right noZeros).trans (ite_eq_right noWidth)).symm
      · simp [compiled, decoded, CofinalMeasuredRadixBootCm.store, v, z, w, CofinalMeasuredRadixBootCm.write]
      · rfl
      · rfl
      · rfl)
  have writtenWidth : z (.inl CofinalWinningRecoveryBootCm.queryWidth) = tape (num bound) :=
    (ite_eq_right (by nofun)).trans (ite_eq_left rfl)
  have blankTable : z (.inl CofinalWinningRecoveryBootCm.tableWidth) = [] :=
    (ite_eq_right (by nofun)).trans ((ite_eq_right (by nofun)).trans freeTable)
  have sh : duplicateWidth.Exec decoded (CofinalMeasuredRadixBootCm.store t preserved emptyWalk (fun _ => []))
      (3 * (tape (num bound)).length + 4) :=
    Block.copy_exec _ _ _ writtenWidth blankTable (ite_eq_left rfl) (by
      rintro ((i | ⟨⟩) | _) dis
      · exact (ite_eq_right (fun eq => dis (congrArg Sum.inl eq))).symm
      · simp [decoded, CofinalMeasuredRadixBootCm.store, t, z, w, CofinalMeasuredRadixBootCm.write]
      · rfl)
  have writtenZeros : t (.inl CofinalWinningRecoveryBootCm.queryZeros) = zero :=
    (ite_eq_right (by nofun)).trans (ite_eq_left rfl)
  have blankCounter : t (.inl CofinalWinningRecoveryBootCm.regroupZeros) = [] :=
    (ite_eq_right (by nofun)).trans ((ite_eq_right (by nofun)).trans ((ite_eq_right (by nofun)).trans freeCounter))
  have si : duplicateZeros.Exec (CofinalMeasuredRadixBootCm.store t preserved emptyWalk (fun _ => []))
      (CofinalMeasuredRadixBootCm.store last preserved emptyWalk (fun _ => [])) (3 * zero.length + 4) :=
    Block.copy_exec _ _ _ writtenZeros blankCounter (ite_eq_left rfl) (by
      rintro ((i | ⟨⟩) | _) dis
      · exact (ite_eq_right (fun eq => dis (congrArg Sum.inl eq))).symm
      · simp [CofinalMeasuredRadixBootCm.store, t, last, CofinalMeasuredRadixBootCm.installed, z, w,
          CofinalMeasuredRadixBootCm.write]
      · rfl)
  have readyRun := (((((((sa.seq sb).seq sc).seq sd).seq se).seq sf).seq sg).seq sh).seq si
  let room := max data.length (max (tape info.h).length queued.length)
  have capped : ∀ i, (CofinalMeasuredRadixBootCm.store last preserved emptyWalk (fun _ => []) (.inr i)).length ≤ room := by
    rintro ((i | ((u0 | v0) | ⟨⟩)) | (_ | _))
    · change (receipt data i).length ≤ room
      by_cases matchRow : i = CappedPrivateDescendantBatchCm.descendantPort
      · simp only [receipt, matchRow, ite_true]
        exact le_max_left _ _
      · simp only [receipt, matchRow, ite_false, List.length_nil, Nat.zero_le]
    · cases u0
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · cases v0 <;> exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  exact CofinalMeasuredRadixBootCm.hidden (beginRun.seq readyRun) (fun _ => rfl) capped

end RadixBootExact

section ScalarBootExact
open CofinalWinningRecoveryBootCm (publicAt constant)
open private scratch from CofinalWinningRecoveryBootCm
open private decodeSeedLink moveSeed decodeSeed clearSeed from CofinalWinningMeasuredBootCm
open private copy_exec copy_modulus set_blank pieces from CofinalRecoveryBootExecCm
open private width_exec seedProject_exec padSeed_exec write_idem write_same_eq from CofinalMeasuredScalarBootExecCm

private theorem constant_boot_exec_work (s : Store CofinalWinningRecoveryBootCm.Full Cell)
    (blank : CofinalRecoveryBootExecCm.ConstantBlank s) :
    constant.Exec s (CofinalRecoveryBootExecCm.constantState s) constantBootWork := by
  let a := CofinalRecoveryBootExecCm.marked s CofinalWinningRecoveryBootCm.rowsContext
  let b := CofinalRecoveryBootExecCm.marked a CofinalWinningRecoveryBootCm.peelContext
  let c := CofinalRecoveryBootExecCm.marked b CofinalWinningRecoveryBootCm.peelFlag
  let d := CofinalRecoveryBootExecCm.marked c CofinalWinningRecoveryBootCm.parityFlag
  let e := CofinalRecoveryBootExecCm.marked d CofinalWinningRecoveryBootCm.rationalView
  let f := CofinalRecoveryBootExecCm.marked e CofinalWinningRecoveryBootCm.rationalViewFlag
  let g := CofinalRecoveryBootExecCm.marked f CofinalWinningRecoveryBootCm.rationalEval
  let h := CofinalRecoveryBootExecCm.marked g CofinalWinningRecoveryBootCm.rationalEvalFlag
  let i := CofinalRecoveryBootExecCm.marked h CofinalWinningRecoveryBootCm.queryContext
  have ap (p : Tape) (off : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.rowsContext) : a (publicAt p) = s (publicAt p) :=
    CofinalRecoveryBootExecCm.marked_aside s _ _ off
  have bp (p : Tape) (h1 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.rowsContext)
      (h2 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.peelContext) : b (publicAt p) = s (publicAt p) :=
    (CofinalRecoveryBootExecCm.marked_aside a _ _ h2).trans (ap p h1)
  have cp (p : Tape) (h1 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.rowsContext)
      (h2 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.peelContext)
      (h3 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.peelFlag) : c (publicAt p) = s (publicAt p) :=
    (CofinalRecoveryBootExecCm.marked_aside b _ _ h3).trans (bp p h1 h2)
  have dp (p : Tape) (h1 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.rowsContext)
      (h2 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.peelContext)
      (h3 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.peelFlag)
      (h4 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.parityFlag) : d (publicAt p) = s (publicAt p) :=
    (CofinalRecoveryBootExecCm.marked_aside c _ _ h4).trans (cp p h1 h2 h3)
  have first := set_blank s CofinalWinningRecoveryBootCm.rowsContext (.bit true) blank.rows
  have second := set_blank a CofinalWinningRecoveryBootCm.peelContext (.bit true) ((ap _ (by nofun)).trans blank.peel)
  have third := set_blank b CofinalWinningRecoveryBootCm.peelFlag (.bit true) ((bp _ (by nofun) (by nofun)).trans blank.peelFlag)
  have fourth := set_blank c CofinalWinningRecoveryBootCm.parityFlag (.bit true) ((cp _ (by nofun) (by nofun) (by nofun)).trans blank.parity)
  have fifth := set_blank d CofinalWinningRecoveryBootCm.rationalView (.bit true)
    ((dp _ (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.view)
  have sixth := set_blank e CofinalWinningRecoveryBootCm.rationalViewFlag (.bit true)
    ((CofinalRecoveryBootExecCm.marked_aside d _ _ (by nofun)).trans
      ((dp _ (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.viewFlag))
  have seventh := set_blank f CofinalWinningRecoveryBootCm.rationalEval (.bit true)
    ((CofinalRecoveryBootExecCm.marked_aside e _ _ (by nofun)).trans
      ((CofinalRecoveryBootExecCm.marked_aside d _ _ (by nofun)).trans
        ((dp _ (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.eval)))
  have eighth := set_blank g CofinalWinningRecoveryBootCm.rationalEvalFlag (.bit true)
    ((CofinalRecoveryBootExecCm.marked_aside f _ _ (by nofun)).trans
      ((CofinalRecoveryBootExecCm.marked_aside e _ _ (by nofun)).trans
        ((CofinalRecoveryBootExecCm.marked_aside d _ _ (by nofun)).trans
          ((dp _ (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.evalFlag))))
  have ninth := set_blank h CofinalWinningRecoveryBootCm.queryContext (.bit true)
    ((CofinalRecoveryBootExecCm.marked_aside g _ _ (by nofun)).trans
      ((CofinalRecoveryBootExecCm.marked_aside f _ _ (by nofun)).trans
        ((CofinalRecoveryBootExecCm.marked_aside e _ _ (by nofun)).trans
          ((CofinalRecoveryBootExecCm.marked_aside d _ _ (by nofun)).trans
            ((dp _ (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.query)))))
  have readS : i (publicAt CofinalWinningRecoveryBootCm.sparseHeader) = [] :=
    (CofinalRecoveryBootExecCm.marked_aside h _ _ (by nofun)).trans
      ((CofinalRecoveryBootExecCm.marked_aside g _ _ (by nofun)).trans
        ((CofinalRecoveryBootExecCm.marked_aside f _ _ (by nofun)).trans
          ((CofinalRecoveryBootExecCm.marked_aside e _ _ (by nofun)).trans
            ((CofinalRecoveryBootExecCm.marked_aside d _ _ (by nofun)).trans
              ((dp _ (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.sparse)))))
  have same : CofinalRecoveryBootExecCm.write i (publicAt CofinalWinningRecoveryBootCm.sparseHeader) [] = i := by
    funext p
    by_cases eq : p = publicAt CofinalWinningRecoveryBootCm.sparseHeader
    · subst p; exact (CofinalRecoveryBootExecCm.here _ _ _).trans readS.symm
    · exact CofinalRecoveryBootExecCm.away _ _ _ _ eq
  have last := pieces i CofinalWinningRecoveryBootCm.sparseHeader (tape (Survey.state .nil 0 0)) []
  rw [same, List.append_nil] at last
  let beforeViews := (((first.seq second).seq third).seq fourth).seq fifth
  let beforeSurvey := (((beforeViews.seq sixth).seq seventh).seq eighth).seq ninth
  exact beforeSurvey.seq last

private theorem scalar_boot_exec_work (m : Store CofinalWinningRecoveryBootCm.Port Cell)
    (N k : ℕ) (f : T) (seedModel : T) (seedA : ℕ) (seedFit : seedA < N)
    (seedPath : RunBandPlanCm.follow [false, true, false, false] seedModel = num seedA)
    (seedRead : m (.inl CofinalWinningMeasuredBootCm.seedSource) = tape seedModel)
    (modulus : m (.inl CofinalWinningRecoveryBootCm.original) = Compact.bin N)
    (packet : m (.inr ()) = tape (CofinalCRTResidentContextsCm.output N N.size k f))
    (blank : CofinalMeasuredScalarBootExecCm.Blank m) :
    let start := Block.fill Pair.Port m
    let endState := CofinalRecoveryBootExecCm.constantState
      (CofinalMeasuredScalarBootExecCm.numericState start N seedA)
    CofinalWinningMeasuredBootCm.scalar.Exec m (CofinalRecoveryBootExecCm.expose endState)
      (scalarBootWork N k f seedModel seedA) := by
  intro start endState
  let w := CofinalRecoveryBootExecCm.write start (publicAt CofinalWinningRecoveryBootCm.scalarWidth) (tape (num N.size))
  have wScratch : ∀ p : Pair.Port, w (scratch p) = [] := fun p => CofinalRecoveryBootExecCm.away start _ _ _ (by nofun)
  have wSeedSrc : w (publicAt CofinalWinningMeasuredBootCm.seedSource) = tape seedModel :=
    (CofinalRecoveryBootExecCm.away start _ _ _ (by nofun)).trans seedRead
  have wAccBlank : w (publicAt CofinalWinningRecoveryBootCm.scalarAcc) = [] :=
    (CofinalRecoveryBootExecCm.away start _ _ _ (by nofun)).trans blank.acc
  have a := width_exec m N k f packet blank.width
  let s1 := CofinalRecoveryBootExecCm.write w (publicAt CofinalWinningRecoveryBootCm.scalarAcc) (tape (num seedA))
  have b1 := seedProject_exec w seedModel seedA seedPath wSeedSrc wAccBlank wScratch
  let s2 := CofinalRecoveryBootExecCm.write w (scratch .x) (tape (num seedA))
  have b2 : moveSeed.Exec s1 s2 (4 * (tape (num seedA)).length + 7) := by
    apply Block.move_exec (publicAt CofinalWinningRecoveryBootCm.scalarAcc) (scratch .x) (by nofun)
      (CofinalRecoveryBootExecCm.here w _ _)
      ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans (wScratch .x))
    · exact ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans wAccBlank)
    · exact CofinalRecoveryBootExecCm.here w _ _
    · intro i hi1 hi2
      exact (CofinalRecoveryBootExecCm.away w _ _ _ hi1).trans (CofinalRecoveryBootExecCm.away w _ _ _ hi2).symm
  let s3 := CofinalRecoveryBootExecCm.write s2 (publicAt CofinalWinningRecoveryBootCm.scalarAcc) (Compact.bin seedA)
  have b3 : decodeSeed.Exec s2 s3
      (Pair.cost (TreeIO.token (num seedA)) 0
        (BitZGate.fuel (TreeNumericPortCm.code false) (TreeIO.token (num seedA)) 0
          (TreeNumericPortCm.visits (num seedA))) seedA 0) := by
    have ran := TreeNumericPortCm.exec false (num seedA) seedA rfl
    apply decodeSeedLink.subrun ran
    · intro p; cases p
      · exact (CofinalRecoveryBootExecCm.here w _ _).symm
      · exact ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans (wScratch .arg)).symm
      · exact ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans wAccBlank).symm
      · exact ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans (wScratch .second)).symm
    · intro p; cases p
      · exact ((CofinalRecoveryBootExecCm.away s2 _ _ _ (by nofun)).trans (CofinalRecoveryBootExecCm.here w _ _)).symm
      · exact ((CofinalRecoveryBootExecCm.away s2 _ _ _ (by nofun)).trans
          ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans (wScratch .arg))).symm
      · exact (CofinalRecoveryBootExecCm.here _ _ _).symm
      · exact ((CofinalRecoveryBootExecCm.away s2 _ _ _ (by nofun)).trans
          ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans (wScratch .second))).symm
    · intro i off
      have apart : i ≠ publicAt CofinalWinningRecoveryBootCm.scalarAcc := by
        intro e; subst i
        cases (off.symm.trans (decodeSeedLink.forward .first (publicAt CofinalWinningRecoveryBootCm.scalarAcc) rfl))
      exact (CofinalRecoveryBootExecCm.away _ _ _ _ apart).symm
  let s4 := CofinalRecoveryBootExecCm.write w (publicAt CofinalWinningRecoveryBootCm.scalarAcc) (Compact.bin seedA)
  have b4 : clearSeed.Exec s3 s4 ((tape (num seedA)).length + 2) := by
    apply Block.clear_exec (scratch .x)
      ((CofinalRecoveryBootExecCm.away s2 _ _ _ (by nofun)).trans (CofinalRecoveryBootExecCm.here w _ _))
      ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans (wScratch .x))
    intro i hi
    by_cases hAcc : i = publicAt CofinalWinningRecoveryBootCm.scalarAcc
    · subst i; simp [CofinalRecoveryBootExecCm.write]
    · simp [s2, CofinalRecoveryBootExecCm.write, hAcc, hi]
  have s4Orig : s4 (publicAt CofinalWinningRecoveryBootCm.original) = Compact.bin N :=
    (CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans ((CofinalRecoveryBootExecCm.away start _ _ _ (by nofun)).trans modulus)
  have s4Arg : s4 (scratch .arg) = [] := (CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans (wScratch .arg)
  let s5 := CofinalRecoveryBootExecCm.write s4 (scratch .arg) (Compact.bin N)
  have b5 := copy_modulus s4 N s4Orig s4Arg
  let u := CofinalRecoveryBootExecCm.write w (publicAt CofinalWinningRecoveryBootCm.scalarAcc) (Pick.Scalar.num N.size seedA)
  have b6raw := padSeed_exec s5 N seedA seedFit (CofinalRecoveryBootExecCm.here s4 _ _)
    ((CofinalRecoveryBootExecCm.away s4 _ _ _ (by nofun)).trans (CofinalRecoveryBootExecCm.here w _ _))
  have s5Finish : CofinalRecoveryBootExecCm.write (CofinalRecoveryBootExecCm.write s5 (scratch .arg) [])
      (publicAt CofinalWinningRecoveryBootCm.scalarAcc) (Pick.Scalar.num N.size seedA) = u := by
    have hClearArg : CofinalRecoveryBootExecCm.write s5 (scratch .arg) [] = s4 := by
      rw [show s5 = CofinalRecoveryBootExecCm.write s4 (scratch .arg) (Compact.bin N) from rfl,
        write_idem, write_same_eq s4 _ s4Arg]
    rw [hClearArg]
    exact write_idem w (publicAt CofinalWinningRecoveryBootCm.scalarAcc) (Compact.bin seedA) (Pick.Scalar.num N.size seedA)
  rw [s5Finish] at b6raw
  let d := CofinalRecoveryBootExecCm.write u (publicAt CofinalWinningRecoveryBootCm.scalarMod) (Compact.bin N)
  let e := CofinalRecoveryBootExecCm.write d (publicAt CofinalWinningRecoveryBootCm.productMod) (Compact.bin N)
  have source : w (publicAt CofinalWinningRecoveryBootCm.original) = Compact.bin N :=
    (CofinalRecoveryBootExecCm.away start _ _ _ (by nofun)).trans modulus
  have mod1 := copy_exec u CofinalWinningRecoveryBootCm.original CofinalWinningRecoveryBootCm.scalarMod (by nofun)
    ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans ((CofinalRecoveryBootExecCm.away start _ _ _ (by nofun)).trans blank.modulus))
  have readU : u (publicAt CofinalWinningRecoveryBootCm.original) = Compact.bin N :=
    (CofinalRecoveryBootExecCm.away _ _ _ _ (by nofun)).trans source
  rw [readU] at mod1
  have mod2 := copy_exec d CofinalWinningRecoveryBootCm.original CofinalWinningRecoveryBootCm.productMod (by nofun)
    ((CofinalRecoveryBootExecCm.away u _ _ _ (by nofun)).trans
      ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans ((CofinalRecoveryBootExecCm.away start _ _ _ (by nofun)).trans blank.product)))
  have readD : d (publicAt CofinalWinningRecoveryBootCm.original) = Compact.bin N :=
    (CofinalRecoveryBootExecCm.away _ _ _ _ (by nofun)).trans readU
  rw [readD] at mod2
  have mod3 := copy_exec e CofinalWinningRecoveryBootCm.original CofinalWinningRecoveryBootCm.rationalMod (by nofun)
    ((CofinalRecoveryBootExecCm.away d _ _ _ (by nofun)).trans
      ((CofinalRecoveryBootExecCm.away u _ _ _ (by nofun)).trans
        ((CofinalRecoveryBootExecCm.away w _ _ _ (by nofun)).trans
          ((CofinalRecoveryBootExecCm.away start _ _ _ (by nofun)).trans blank.rational))))
  have readE : e (publicAt CofinalWinningRecoveryBootCm.original) = Compact.bin N :=
    (CofinalRecoveryBootExecCm.away _ _ _ _ (by nofun)).trans readD
  rw [readE] at mod3
  have readyBlank : CofinalRecoveryBootExecCm.ConstantBlank
      (CofinalMeasuredScalarBootExecCm.numericState start N seedA) := by
    have keep (p : Tape)
        (h1 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.scalarWidth)
        (h2 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.scalarAcc)
        (h3 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.scalarMod)
        (h4 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.productMod)
        (h5 : publicAt p ≠ publicAt CofinalWinningRecoveryBootCm.rationalMod) :
        CofinalMeasuredScalarBootExecCm.numericState start N seedA (publicAt p) = start (publicAt p) :=
      CofinalMeasuredScalarBootExecCm.aside start N seedA (publicAt p) h1 h2 h3 h4 h5
    exact
      { rows := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.rows
        peel := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.peel
        peelFlag := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.peelFlag
        parity := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.parity
        view := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.view
        viewFlag := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.viewFlag
        eval := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.eval
        evalFlag := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.evalFlag
        query := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.query
        sparse := (keep _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans blank.constants.sparse }
  have constRun := constant_boot_exec_work (CofinalMeasuredScalarBootExecCm.numericState start N seedA) readyBlank
  have clean : endState = Block.fill Pair.Port (CofinalRecoveryBootExecCm.expose endState) := by
    funext p
    cases p with
    | inl q => rfl
    | inr q =>
      change CofinalRecoveryBootExecCm.constantState (CofinalMeasuredScalarBootExecCm.numericState start N seedA) (.inr q) = []
      unfold CofinalRecoveryBootExecCm.constantState CofinalRecoveryBootExecCm.marked CofinalRecoveryBootExecCm.write
      repeat rw [ite_eq_right (by nofun : (.inr q : CofinalWinningRecoveryBootCm.Full) ≠ publicAt _)]
      exact (CofinalMeasuredScalarBootExecCm.aside start N seedA (.inr q)
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans rfl
  have clean' : CofinalRecoveryBootExecCm.constantState (CofinalMeasuredScalarBootExecCm.numericState start N seedA) =
      Block.fill Pair.Port (CofinalRecoveryBootExecCm.expose endState) := clean
  have full := (((((((((a.seq b1).seq b2).seq b3).seq b4).seq b5).seq b6raw).seq mod1).seq mod2).seq mod3).seq constRun
  rw [clean'] at full
  exact BitTape.Mod.Mount.hide_exec full

end ScalarBootExact

section OrdinalsAndParityExact
open CofinalWinningMixedCm (pairAt callAt)
open private callLink bootLink clearPacket residentLink lift_family from CofinalWinningMixedCm
open CofinalWinningMixedCm (bindParity sendParity)
open CofinalWinningRecoveryBootCm (publicAt)

private theorem ordinals_exec_work (m : Store Full Cell) (N lo hi base high : ℕ) (key : T)
    (readCursor : m (.inl CofinalWidePortsMountCm.mainCursor) = tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (readStamp : m (.inl CofinalWidePortsMountCm.stampAt) = tape (.pair (num 1) (num high)))
    (left : m (pairAt .x) = []) (right : m (pairAt .out) = []) (packet : m packetAt = [])
    (arg : m (callAt .arg) = []) (first : m (callAt .first) = []) (flag : m (callAt .second) = [])
    (free : m (residentAt (.inr .ordinals)) = []) :
    let cursor := CappedPrivateDescendantWalkCm.context N lo hi key base
    let stamp := T.pair (num 1) (num high)
    ordinals.Exec m (ordinalResult m cursor stamp base high) (ordinalsWork N lo hi base high key) := by
  intro cursor stamp
  let a := write m (pairAt .x) (tape cursor)
  let b := write a (pairAt .out) (tape stamp)
  let c := CofinalMixedInstallBuffersCm.pairResult b (.pair cursor stamp)
  let d := ordinalInput m cursor stamp
  let data := T.pair (num base) (num high)
  have ac := copy (p := .inl CofinalWidePortsMountCm.mainCursor) (q := pairAt .x) (by nofun) readCursor left
  have bc := copy (p := .inl CofinalWidePortsMountCm.stampAt) (q := pairAt .out) (by nofun)
    ((away m (pairAt .x) (.inl CofinalWidePortsMountCm.stampAt) (tape cursor) (by nofun)).trans readStamp)
    ((away m (pairAt .x) (pairAt .out) (tape cursor) (by nofun)).trans right)
  have cc := pair_exec b cursor stamp ((away a _ _ _ (by nofun)).trans (at_write m _ _)) (at_write a _ _)
  have other (p : Full) (pL : p ≠ pairAt .x) (pR : p ≠ pairAt .out) : c p = m p :=
    (away _ _ _ _ pR).trans ((away _ _ _ _ pL).trans ((away _ _ _ _ pR).trans (away _ _ _ _ pL)))
  have dc := move (p := pairAt .out) (q := packetAt) (by nofun) (at_write _ _ _)
    ((other _ (by nofun) (by nofun)).trans packet)
  have dOther (p : Full) (pL : p ≠ pairAt .x) (pR : p ≠ pairAt .out) (pK : p ≠ packetAt) : d p = m p :=
    (away _ _ _ _ pK).trans ((away _ _ _ _ pR).trans (other _ pL pR))
  have flagFree : d (callAt .second) = [] := (dOther _ (by nofun) (by nofun) (by nofun)).trans flag
  have dView : callView d = state (.pair cursor stamp) false := by
    funext p
    cases p
    · exact at_write _ _ _
    · exact (dOther _ (by nofun) (by nofun) (by nofun)).trans arg
    · exact (dOther _ (by nofun) (by nofun) (by nofun)).trans first
    · exact flagFree
  have ec := marked d flagFree
  have fc := sub callLink callAt (fun _ => rfl) (m := armed d)
    (TreeIO.one (ordinal_call N lo hi base high key))
    (fun i => congrFun (when_marked d _ dView).symm i)
  have targetFree : callOut (armed d) (state data false) (residentAt (.inr .ordinals)) = [] :=
    (call_aside _ _ _ (by intro i; cases i <;> nofun)).trans
      ((away _ _ _ _ (by nofun)).trans ((dOther _ (by nofun) (by nofun) (by nofun)).trans free))
  have gc := move (p := packetAt) (q := residentAt (.inr .ordinals)) (by nofun)
    (call_exact (armed d) (state data false) .x) targetFree
  exact (((((ac.seq bc).seq cc).seq dc).seq ec).seq fc).seq gc

private theorem parity_exec_work (m : Store Full Cell) (c : MixedExpandedFlagsCm.Resident) (main wide narrow : T)
    (book : c.mixed.book = (MixedProbeBooksCm.merged main wide narrow).left.left)
    (ready : residentView m = MixedExpandedResidentMountCm.bank (state (MixedProbeBooksCm.input main wide narrow) true)
      (tape c.mixed.counts) (tape (PairedArchiveParityOrdinalCm.table 0 c.archive)) (tape (.pair (num c.base) (num c.wideBase))) [])
    (blank : m (.inl CofinalPostNarrowRulesCm.mixedAt) = []) :
    let resident := MixedExpandedResidentMountCm.bank (state c.tree false) (tape c.mixed.counts)
      (tape (PairedArchiveParityOrdinalCm.table 0 c.archive)) (tape (.pair (num c.base) (num c.wideBase))) []
    let done := moved (residentOut m resident) (residentAt (.inl .x)) (.inl CofinalPostNarrowRulesCm.mixedAt) (tape c.tree)
    ∃ w1 w2, w1 + 1 + w2 = parityWork c main wide narrow ∧
      bindParity.Exec m (residentOut m resident) w1 ∧
      sendParity.Exec (residentOut m resident) done w2 := by
  intro resident done
  have packed := MixedExpandedResidentMountCm.mounted c main wide narrow book
  have lifted := sub residentLink residentAt (fun _ => rfl) (m := m) packed (fun p => congrFun ready.symm p)
  have clear : (residentOut m resident) (.inl CofinalPostNarrowRulesCm.mixedAt) = [] :=
    (overlay_off residentLink m resident (injection_off _ _ (by intro i; nofun))).trans blank
  have read : residentOut m resident (residentAt (.inl .x)) = tape c.tree :=
    overlay_at residentLink m resident (i := .inl .x) rfl
  have sent := move (p := residentAt (.inl .x)) (q := .inl CofinalPostNarrowRulesCm.mixedAt) (by nofun) read clear
  exact ⟨_, _, rfl, lifted, sent⟩

/-- Bounded version of `Wave3GConcreteGoldenStage4ExecPackCm.wide_first_mixed_exec_exact`,
producing the exact same post-install `out := installed fields u` WITH `mixWork ≤ mixWorkCap ...`! -/
theorem wide_first_mixed_exec_exact_bounded {N : ℕ} {m source : Store Tape Cell}
    {firstWork : ℕ}
    (first : Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec m source firstWork)
    (wideFree : source CofinalPostNarrowRulesCm.wideAt = [])
    (limit : ℕ)
    (snap : Snapshot N (Wave3GConcreteMultiMixedExecCm.mirrored source))
    (sized : SurveyFit snap limit)
    (ma : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .main)
    (wi : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .wide)
    (na : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .narrow)
    (σM σW σN : ℕ)
    (hHdrM : Wave3GConcreteMultiMixedExecCm.mirrored source
        (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σM N ma.degree ma.Q ma.r ma.seed))
    (hHdrW : Wave3GConcreteMultiMixedExecCm.mirrored source
        (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σW N wi.degree wi.Q wi.r wi.seed))
    (hHdrN : Wave3GConcreteMultiMixedExecCm.mirrored source
        (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σN N na.degree na.Q na.r na.seed)) :
    let aExact := projectedPayload ma.outs ma.rows
    let bExact := projectedPayload wi.outs wi.rows
    let cExact := projectedPayload na.outs na.rows
    ∃ (cpExact : na.AcceptedRows cExact) (mixWork : ℕ),
      mixWork ≤ mixWorkCap limit snap ma wi na σM σW σN ∧
      ma.AcceptedRows aExact ∧ wi.AcceptedRows bExact ∧
      let u := snapshotInput snap ma wi na aExact bExact cExact cpExact
      let fields := CofinalWinningMixedCm.store
        (Wave3GConcreteMultiMixedExecCm.mirrored source)
        (readyFields ma wi na aExact bExact cExact) (fun _ => [])
      let out := installed fields u
      CofinalWideFirstMixedCm.mixed.Exec m (fun p => out (.inl p))
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound source firstWork mixWork) := by
  intro aExact bExact cExact
  let mMir := Wave3GConcreteMultiMixedExecCm.mirrored source
  obtain ⟨ha, aRun⟩ := live_field_family_exec_work (n := ma.degree) mMir .main σM ma.Q ma.r ma.cap ma.seed
    ma.typed ma.fit ma.archive hHdrM
  obtain ⟨hb, bRun⟩ := live_field_family_exec_work (n := wi.degree) mMir .wide σW wi.Q wi.r wi.cap wi.seed
    wi.typed wi.fit wi.archive hHdrW
  obtain ⟨hc, cRun⟩ := live_field_family_exec_work (n := na.degree) mMir .narrow σN na.Q na.r na.cap na.seed
    na.typed na.fit na.archive hHdrN
  let rest : Store CofinalWinningMixedCm.Remainder Cell := fun _ => []
  let f1 : CofinalLiveFieldFamilyCm.Kind → Store CofinalLiveFieldFamilyCm.Family Cell :=
    fun | .main => ma.ready aExact | _ => CofinalWinningMixedCm.empty
  let f2 : CofinalLiveFieldFamilyCm.Kind → Store CofinalLiveFieldFamilyCm.Family Cell :=
    fun | .main => ma.ready aExact | .wide => wi.ready bExact | _ => CofinalWinningMixedCm.empty
  let f3 := readyFields ma wi na aExact bExact cExact
  have r1 := lift_family mMir (fun _ => CofinalWinningMixedCm.empty) f1 rest .main aRun
    (fun _ => rfl) (by intro j apart'; cases j <;> first | rfl | exact (apart' rfl).elim)
  have r2 := lift_family mMir f1 f2 rest .wide bRun
    (fun _ => rfl) (by intro j apart'; cases j <;> first | rfl | exact (apart' rfl).elim)
  have r3 := lift_family mMir f2 f3 rest .narrow cRun
    (fun _ => rfl) (by intro j apart'; cases j <;> first | rfl | exact (apart' rfl).elim)
  have famComplete := (r1.seq r2).seq r3
  let x := snapshotInput snap ma wi na aExact bExact cExact hc
  let s := CofinalWinningMixedCm.store mMir f3 rest
  have hStartEq : Block.fill Scratch mMir =
      CofinalWinningMixedCm.store mMir (fun _ => CofinalWinningMixedCm.empty) rest := by
    funext i; rcases i with (_ | (_ | _)) <;> rfl
  have normalized := hStartEq.symm ▸ famComplete
  have live : CofinalMixedSourcesLiveCm.Live mMir f3 x :=
    ⟨snap.pastRead, snap.frontRead, snap.mainRead, snap.wideRead, snap.narrowRead,
      rfl, rfl, rfl, snap.recipeFree, snap.rationalFree⟩
  have stock : CofinalMixedSourcesLiveCm.Stock mMir x limit :=
    ⟨snap.stockHeader, snap.stockRows, sized.context, sized.count, sized.fits,
      snap.original, snap.bootFree, snap.seedFit, snap.seedPath, snap.seedRead⟩
  have ends : CofinalMixedEndLiveCm.EndLive mMir x :=
    ⟨snap.cursor, snap.stamp, snap.parityFree⟩
  have sources := CofinalMixedSourcesLiveCm.sources mMir f3 x live
  have radix := CofinalMixedSourcesLiveCm.radix mMir s x limit (fun _ => rfl) stock
  have ready := CofinalMixedEndLiveCm.end_layout mMir f3 x ends
  have a := archive_exec_work s x.past x.frontier sources.past sources.frontier sources.archiveFree
  have b := books_exec_work (archived s x) x.mainBook x.wideBook x.groupBook
    sources.mainBook sources.wideBook sources.narrowBook sources.bookFree sources.bookFlagFree
  have bookRead : booked s x (residentAt (.inl .x)) = tape (MixedProbeBooksCm.input x.mainBook x.wideBook x.groupBook) :=
    CofinalMixedInstallBuffersCm.joined_exact _ _ (.inr (.inl .x))
  have c := family_input_exec_work (booked s x) x.main x.wideFamily x.narrow
    x.mainBook x.wideBook x.groupBook sources.mainFamily sources.wideFamily sources.narrowFamily bookRead
    sources.pairLeftFree sources.pairRightFree sources.packetFree
  have emptyFlag : bundled s x (callAt .second) = [] :=
    (family_stage_aside _ _ _ _ _ _ _ _ (by nofun) (by nofun) (by nofun)).trans sources.callFlagFree
  have d := marked (bundled s x) emptyFlag
  have packetReady : callView (bundled s x) = state
      (CofinalMeasuredMixedInputsCm.input x.main x.wideFamily x.narrow x.mainBook x.wideBook x.groupBook) false := by
    funext p
    cases p
    · exact family_stage_packet _ _ _ _ _ _ _
    · exact (family_stage_aside _ _ _ _ _ _ _ _ (by nofun) (by nofun) (by nofun)).trans sources.callArgFree
    · exact (family_stage_aside _ _ _ _ _ _ _ _ (by nofun) (by nofun) (by nofun)).trans sources.callFirstFree
    · exact emptyFlag
  have e := sub callLink callAt (fun _ => rfl) (m := armed (bundled s x))
    (CofinalMeasuredMixedInputsCm.reached x.N x.firstDegree x.mainRows x.mainSeed x.narrowSeed
      x.narrowTyped x.wideFamily x.mainBook x.wideBook x.groupBook)
    (fun p => congrFun (when_marked _ _ packetReady).symm p)
  have packetOut : measured s x packetAt = tape x.packet := call_exact _ _ .x
  have f := contexts_exec_work (measured s x) x.packet packetOut
    sources.recipeFree sources.rationalFree sources.countsFree
  have packetKeep : bootView (withContexts s x) (.inr ()) = tape x.packet := context_exact _ _ (.inr ())
  have radixRun := radix_boot_exec_work (bootView (withContexts s x)) x.commonLo x.firstLo x.firstHi
    limit x.k x.family x.receipts packetKeep radix.stockHeader radix.stockRows radix.ctx radix.count radix.fits
    radix.widthFree radix.zerosFree radix.tableFree radix.counterFree
  have packetAfter : withRadix s x (.inr ()) = tape x.packet := by
    simpa only [withRadix, CofinalMeasuredRadixBootCm.installed, CofinalMeasuredRadixBootCm.write,
      reduceCtorEq, ↓reduceIte] using packetKeep
  have scalarRun := scalar_boot_exec_work (withRadix s x) x.N x.k x.family
    x.seedModel x.seedA radix.seedFit radix.seedPath radix.seedRead radix.original packetAfter radix.scalarFree
  have g := boot_reached (withContexts s x) (withScalar s x) _
    (CofinalWinningMeasuredBootCm.preserves_choice radixRun scalarRun)
  have hPktLen : ((booted s x) packetAt).length = (tape x.packet).length := by
    have hEq : booted s x packetAt = tape x.packet := by
      have h1 : booted s x packetAt = withScalar s x (.inr ()) :=
        overlay_at bootLink (withContexts s x) (withScalar s x) (i := .inr ()) rfl
      rw [h1]
      unfold withScalar CofinalRecoveryBootExecCm.expose CofinalRecoveryBootExecCm.constantState
        CofinalRecoveryBootExecCm.marked CofinalRecoveryBootExecCm.write
      repeat rw [ite_eq_right (by nofun : (.inl (.inr ()) : CofinalWinningRecoveryBootCm.Full) ≠ publicAt _)]
      exact (CofinalMeasuredScalarBootExecCm.aside (Block.fill Pair.Port (withRadix s x)) x.N x.seedA (.inl (.inr ()))
        (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans packetAfter
    rw [hEq]
  have h : clearPacket.Exec (booted s x) (cleared s x) ((tape x.packet).length + 2) := by
    rw [← hPktLen]
    exact Block.clear_exec _ rfl (at_write _ _ _) (fun i hi => (away _ _ _ _ hi).symm)
  have i := ordinals_exec_work (cleared s x) x.N x.firstLo x.firstHi x.privateCount x.high x.mainKey
    ready.cursor ready.stamp ready.ordinalLeftFree ready.ordinalRightFree (at_write _ _ _)
    ready.ordinalArgFree ready.ordinalFirstFree ready.ordinalFlagFree ready.ordinalRoom
  obtain ⟨wPar1, wPar2, hwParEq, jf1, jf2⟩ := parity_exec_work (withOrdinals s x) x.resident x.mainBook x.wideBook x.groupBook
    rfl ready.parity ready.parityFree
  have ranCore : install.Exec (Block.fill Scratch mMir) (installed s x)
      (mixWorkCap limit snap ma wi na σM σW σN) := by
    have hSeq := ((((((normalized.seq a).seq b).seq (((c.seq d).seq e).seq ((f.seq g).seq h))).seq i).seq jf1).seq jf2)
    refine hSeq.mono ?_
    have hAssoc : ∀ (A w1 w2 : ℕ), (A + 1 + w1) + 1 + w2 = A + 1 + (w1 + 1 + w2) :=
      fun _ _ _ => by omega
    rw [hAssoc, hwParEq]
    exact le_rfl
  have visRun : CofinalWinningMixedCm.block.Exec mMir
      (fun p => (installed s x) (.inl p)) (2 * mixWorkCap limit snap ma wi na σM σW σN + 2) :=
    (CofinalWinningMixedCm.reached (room := mixWorkCap limit snap ma wi na σM σW σN) ranCore
      (fun _ => rfl) (fun p => by
        have hlen := ranCore.length (.inr p)
        change _ ≤ 0 + mixWorkCap limit snap ma wi na σM σW σN at hlen
        simpa only [Nat.zero_add] using hlen)).mono (by omega)
  have copyW := CofinalPostNarrowRulesCm.wide_mirrored source wideFree
  exact ⟨hc, mixWorkCap limit snap ma wi na σM σW σN, le_rfl, ha, hb, (first.seq copyW).seq visRun⟩

end OrdinalsAndParityExact

private theorem rowsFee_le (xs : List CorrectedPrivateSurveyCm.Public) :
    ReversePublicFrontierTreeCm.rowsFee xs ≤
      width (ReversePublicFrontierTreeCm.rows xs) + 2 * xs.length := by
  induction xs with
  | nil => simp [ReversePublicFrontierTreeCm.rowsFee, ReversePublicFrontierTreeCm.rows]
  | cons r rs ih =>
    simp only [ReversePublicFrontierTreeCm.rowsFee, ReversePublicFrontierTreeCm.rows,
      List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons, TreeIO.pair_width] at *
    omega

private theorem width_rows_reverse (xs : List CorrectedPrivateSurveyCm.Public) :
    width (ReversePublicFrontierTreeCm.rows xs.reverse) =
      width (ReversePublicFrontierTreeCm.rows xs) := by
  have hsum : ∀ ys : List CorrectedPrivateSurveyCm.Public,
      width (ReversePublicFrontierTreeCm.rows ys) =
        (ys.map fun r => width (CorrectedPublicLowerDemandCm.frame r) + 1).sum + 1 := by
    intro ys
    induction ys with
    | nil => rfl
    | cons r rs ih =>
      simp only [ReversePublicFrontierTreeCm.rows, List.foldr_cons, TreeIO.pair_width,
        List.map_cons, List.sum_cons] at ih ⊢
      omega
  rw [hsum, hsum, List.map_reverse, List.sum_reverse]

/-- `Rate 0` helper for `fieldFamilyWork` on a Stage-1 family (`main`, `wide`, or `narrow`). -/
theorem fieldFamilyWork_rate0 {X : ℕ → Type}
    (n : ℕ → ℕ)
    (hdrLen archLen cap σ Q r : Cost X)
    (seed : ∀ N, X N → T)
    (outs : ∀ N, X N → List (Outcome N (Accepted (n N))))
    (rows : ∀ N, X N → List T)
    (hHdr : Rate 0 hdrLen)
    (hArch : Rate 0 archLen)
    (hCap : Rate 0 cap)
    (hRowsLen : Rate 0 (fun N x => (rows N x).length))
    (hInW : Rate 0 (fun N x => width (CofinalNativeFieldFamilyCm.inputWith (σ N x) N (n N) (Q N x) (r N x) (seed N x) (rows N x))))
    (hOutW : Rate 0 (fun N x => width (ResidentAcceptedFamilyCm.output N (n N) (projectedPayload (outs N x) (rows N x)) (seed N x))))
    (hListW : Rate 0 (fun N x => width (FieldArchiveDecodeCm.listTree ((rows N x).map fun y => T.pair y .nil)))) :
    Rate 0 (fun N x => fieldFamilyWork (hdrLen N x) (archLen N x) (cap N x) (σ N x) (Q N x) (r N x) (seed N x) (outs N x) (rows N x)) := by
  have hDec : Rate 0 (fun N x => CompactSourcePlanCm.decodeFee ((rows N x).map fun y => T.pair y .nil)) := by
    have h1 := (((Rate.c 2).left hListW).add hRowsLen).add (Rate.c 10)
    exact h1.mono (Eventually.of_forall fun N x => by
      unfold CompactSourcePlanCm.decodeFee
      simp only [List.length_map]
      omega)
  have hVis : Rate 0 (fun N x => CofinalNativeFieldFamilyCm.visits (rows N x).length (cap N x)) := by
    have hLap : Rate 0 (fun N x => AcceptedFieldArchiveCm.lapFee (cap N x)) := by
      unfold AcceptedFieldArchiveCm.lapFee
      exact ((Rate.c 15).left hCap.size).add (Rate.c 75)
    unfold CofinalNativeFieldFamilyCm.visits
    exact (hRowsLen.left hLap).add (Rate.c 160)
  have hBill := treeIO_bill_rate0 CofinalNativeFieldFamilyCm.program
    (fun N x => CofinalNativeFieldFamilyCm.inputWith (σ N x) N (n N) (Q N x) (r N x) (seed N x) (rows N x))
    (fun N x => ResidentAcceptedFamilyCm.output N (n N) (projectedPayload (outs N x) (rows N x)) (seed N x))
    (fun _ _ => true)
    (fun N x => CofinalNativeFieldFamilyCm.visits (rows N x).length (cap N x))
    hInW hOutW hVis
  have hSum := ((((Rate.c 8).left hHdr).add ((Rate.c 6).left hArch)).add hDec).add hBill |>.add (Rate.c 30)
  exact hSum.mono (Eventually.of_forall fun N x => by unfold fieldFamilyWork; dsimp only; omega)

/-- `BitYBackend.Rate` theorem for `mixWorkCap`:
- `a ≥ 0` bounds the Narrow public archive (`past ++ frontier`) width/length -> `PairedArchiveParityOrdinalCm.indexed` gives `Rate (a + (a + a))` (`= 3 * a`; e.g. for `a ≤ 1/2`, `3 * a ≤ 3/2 < 19/10 ≤ 2 * B_priv`!),
- `b ≥ 0` bounds the Main trimmed stock `records` length/stream -> `CofinalMeasuredRadixBootCm` gives `Rate b`,
- All Stage-1 families, probe books, contexts, seed, and scalar boot are `Rate 0`!
Result: `Rate (max (a + (a + a)) b)`! -/
theorem mixWorkCap_rate {X : ℕ → Type} {a b : ℝ}
    (limit σM σW σN : Cost X)
    (mMir : ∀ N, X N → Store Tape Cell)
    (snap : ∀ N (x : X N), Snapshot N (mMir N x))
    (ma : ∀ N (x : X N), FieldTrace N (mMir N x) .main)
    (wi : ∀ N (x : X N), FieldTrace N (mMir N x) .wide)
    (na : ∀ N (x : X N), FieldTrace N (mMir N x) .narrow)
    -- `Rate 0` bounds on Stage-1 families, probe books, contexts, seed, and `limit`
    (hLimit : Rate 0 limit)
    (hMainFam : Rate 0 (fun N x => fieldFamilyWork
      (mMir N x (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort)).length
      (mMir N x (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort)).length
      (ma N x).cap (σM N x) (ma N x).Q (ma N x).r (ma N x).seed (ma N x).outs (ma N x).rows))
    (hWideFam : Rate 0 (fun N x => fieldFamilyWork
      (mMir N x (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort)).length
      (mMir N x (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort)).length
      (wi N x).cap (σW N x) (wi N x).Q (wi N x).r (wi N x).seed (wi N x).outs (wi N x).rows))
    (hNarFam : Rate 0 (fun N x => fieldFamilyWork
      (mMir N x (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort)).length
      (mMir N x (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort)).length
      (na N x).cap (σN N x) (na N x).Q (na N x).r (na N x).seed (na N x).outs (na N x).rows))
    (hBooks : Rate 0 (fun N x =>
      width (snap N x).M + width (snap N x).W + width (snap N x).A))
    (hFamsOut : Rate 0 (fun N x =>
      width (ResidentAcceptedFamilyCm.output N (ma N x).degree (projectedPayload (ma N x).outs (ma N x).rows) (ma N x).seed) +
      width (ResidentAcceptedFamilyCm.output N (wi N x).degree (projectedPayload (wi N x).outs (wi N x).rows) (wi N x).seed) +
      width (ResidentAcceptedFamilyCm.output N (na N x).degree (projectedPayload (na N x).outs (na N x).rows) (na N x).seed)))
    (hNarAcc : Rate 0 (fun N x => (AcceptedFieldArchiveCm.accepted (na N x).outs).length))
    (hSeedModel : Rate 0 (fun N x => width (snap N x).seedModel))
    (hSeedA : Rate 0 (fun N x => (snap N x).seedA.size))
    (hScalarParams : Rate 0 (fun N x =>
      (snap N x).commonLo.size + (snap N x).firstLo.size + (snap N x).firstHi.size +
      (snap N x).privateCount.size + width (snap N x).key +
      width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h +
      (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).d))
    -- `Rate a` bounds on Narrow `past ++ frontier` archive
    (hPastStream : Rate a (fun N x => (CorrectedArchiveLedgerAppendCm.stream (snap N x).past).length))
    (hFrontStream : Rate a (fun N x => (CorrectedArchiveLedgerAppendCm.stream (snap N x).frontier).length))
    (hArcLen : Rate a (fun N x => ((snap N x).past ++ (snap N x).frontier).length))
    (hArcRowsW : Rate a (fun N x => width (ReversePublicFrontierTreeCm.rows ((snap N x).past ++ (snap N x).frontier))))
    (hArcTblW : Rate a (fun N x => width (PairedArchiveParityOrdinalCm.table 0 ((snap N x).past ++ (snap N x).frontier))))
    -- `Rate b` bounds on Main trimmed stock `records`
    (hRecLen : Rate b (fun N x => (snap N x).records.length))
    (hRecData : Rate b (fun N x => (batch (HistoryDemandSurveyCm.mainFrame (snap N x).firstLo (snap N x).firstHi) (snap N x).records).length))
    (hReqLen : Rate b (fun N x => (Survey.records (CappedPrivateDescendantDemandCm.requests (snap N x).commonLo
      (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records) 0).length))
    (hResCountsW : Rate 0 (fun N x =>
      let aE := projectedPayload (ma N x).outs (ma N x).rows
      let bE := projectedPayload (wi N x).outs (wi N x).rows
      let cE := projectedPayload (na N x).outs (na N x).rows
      let cpE := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows ((na N x)))
      width (snapshotInput (snap N x) (ma N x) (wi N x) (na N x) aE bE cE cpE).resident.mixed.counts))
    (hPktW : Rate 0 (fun N x =>
      let aE := projectedPayload (ma N x).outs (ma N x).rows
      let bE := projectedPayload (wi N x).outs (wi N x).rows
      let cE := projectedPayload (na N x).outs (na N x).rows
      let cpE := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows ((na N x)))
      width (snapshotInput (snap N x) (ma N x) (wi N x) (na N x) aE bE cE cpE).packet)) :
    Rate (max (a + (a + a)) b) (fun N x => mixWorkCap (limit N x) (snap N x) (ma N x) (wi N x) (na N x) (σM N x) (σW N x) (σN N x)) := by
  let r := max (a + (a + a)) b
  have ha : 0 ≤ a := hArcLen.sign
  have hb : 0 ≤ b := hRecLen.sign
  have ha3 : a ≤ a + (a + a) := by linarith
  have ha3_le : a + (a + a) ≤ r := le_max_left _ _
  have ha_le : a ≤ r := ha3.trans ha3_le
  have hb_le : b ≤ r := le_max_right _ _
  have hr : 0 ≤ r := hb.trans hb_le
  let inp : ∀ N, X N → CofinalMixedInstallExecCm.Input := fun N x =>
    let aE := projectedPayload (ma N x).outs (ma N x).rows
    let bE := projectedPayload (wi N x).outs (wi N x).rows
    let cE := projectedPayload (na N x).outs (na N x).rows
    snapshotInput (snap N x) (ma N x) (wi N x) (na N x) aE bE cE
      (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows ((na N x)))
  -- 1. `wFams` (`Rate 0`)
  have hwFams : Rate 0 (fun N x =>
      (fieldFamilyWork (mMir N x (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort)).length
        (mMir N x (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.archivePort)).length
        (ma N x).cap (σM N x) (ma N x).Q (ma N x).r (ma N x).seed (ma N x).outs (ma N x).rows + 1 +
       fieldFamilyWork (mMir N x (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort)).length
        (mMir N x (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.archivePort)).length
        (wi N x).cap (σW N x) (wi N x).Q (wi N x).r (wi N x).seed (wi N x).outs (wi N x).rows) + 1 +
       fieldFamilyWork (mMir N x (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort)).length
        (mMir N x (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.archivePort)).length
        (na N x).cap (σN N x) (na N x).Q (na N x).r (na N x).seed (na N x).outs (na N x).rows) :=
    ((hMainFam.add (Rate.c 1)).add hWideFam).add (Rate.c 1) |>.add hNarFam
  -- 2. `wArc` (`Rate (a + (a + a))`)
  have hRevFee : Rate a (fun N x => ReversePublicFrontierTreeCm.fee ((snap N x).past ++ (snap N x).frontier)) := by
    have hBound := (hArcRowsW.add ((Rate.c 2).left hArcLen)).add ((Rate.c 2).widen ha)
    exact hBound.mono (Eventually.of_forall fun N x => by
      unfold ReversePublicFrontierTreeCm.fee
      have h1 := rowsFee_le ((snap N x).past ++ (snap N x).frontier).reverse
      rw [width_rows_reverse, List.length_reverse] at h1
      omega)
  have hwArc : Rate (a + (a + a)) (fun N x => archiveWork (inp N x).past (inp N x).frontier) := by
    have hSum := (((((Rate.c 3).left hPastStream).add ((Rate.c 5).left hFrontStream)).add hRevFee).add
      ((Rate.c 4).left hArcTblW) |>.add ((Rate.c 36).widen ha)).widen ha3
    exact hSum.mono (Eventually.of_forall fun N x => by
      change archiveWork (snap N x).past (snap N x).frontier ≤ _
      unfold archiveWork
      dsimp only
      simp only [List.length_reverse, TreeIO.tape_len]
      omega)
  -- 3. `wBooks`, `wFamIn`, `wMeas`, `wCtx` (`Rate 0`)
  have hBM : Rate 0 (fun N x => width (snap N x).M) :=
    hBooks.mono (Eventually.of_forall fun _ _ => by omega)
  have hBW : Rate 0 (fun N x => width (snap N x).W) :=
    hBooks.mono (Eventually.of_forall fun _ _ => by omega)
  have hBA : Rate 0 (fun N x => width (snap N x).A) :=
    hBooks.mono (Eventually.of_forall fun _ _ => by omega)
  have hBooksInW : Rate 0 (fun N x => width (MixedProbeBooksCm.input (snap N x).M (snap N x).W (snap N x).A)) :=
    width_pair_rate hBM (width_pair_rate hBW hBA)
  have hwBooks : Rate 0 (fun N x => booksWork (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook) := by
    have hSum := (((((Rate.c 3).left hBW).add ((Rate.c 3).left hBA)).add (treeTapePair_rate hBW)).add
      ((Rate.c 3).left hBM)).add (treeTapePair_rate hBM) |>.add ((Rate.c 4).left hBooksInW) |>.add (Rate.c 30)
    exact hSum.mono (Eventually.of_forall fun N x => by
      change booksWork (snap N x).M (snap N x).W (snap N x).A ≤ _
      unfold booksWork
      simp only [TreeIO.tape_len]
      omega)
  have hFM : Rate 0 (fun N x => width (inp N x).main) :=
    hFamsOut.mono (Eventually.of_forall fun N x => by
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.main]
      omega)
  have hFW : Rate 0 (fun N x => width (inp N x).wideFamily) :=
    hFamsOut.mono (Eventually.of_forall fun N x => by
      dsimp only [inp, snapshotInput]
      omega)
  have hFN : Rate 0 (fun N x => width (inp N x).narrow) :=
    hFamsOut.mono (Eventually.of_forall fun N x => by
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.narrow]
      omega)
  have hMeasInW : Rate 0 (fun N x => width (CofinalMeasuredMixedInputsCm.input (inp N x).main (inp N x).wideFamily
      (inp N x).narrow (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)) :=
    width_pair_rate hFM (width_pair_rate hFW (width_pair_rate hFN hBooksInW))
  have hwFamIn : Rate 0 (fun N x => familyInputWork (inp N x).main (inp N x).wideFamily (inp N x).narrow
      (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook) := by
    have hSum := ((((((Rate.c 3).left hBooksInW).add ((Rate.c 3).left hFN)).add (treeTapePair_rate hFN)).add
      (((Rate.c 3).left hFW).add (treeTapePair_rate hFW))).add
      (((Rate.c 3).left hFM).add (treeTapePair_rate hFM))).add ((Rate.c 4).left hMeasInW) |>.add (Rate.c 35)
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold familyInputWork
      dsimp only [inp, snapshotInput]
      simp only [TreeIO.tape_len]
      omega)
  have hwMeas : Rate 0 (fun N x => TreeIO.bill CofinalMeasuredMixedInputsCm.program
      (CofinalMeasuredMixedInputsCm.input (inp N x).main (inp N x).wideFamily (inp N x).narrow
        (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
      (inp N x).packet false
      (CofinalMeasuredMixedInputsCm.countFee (inp N x).narrowAccepted.length +
        15 * (inp N x).narrowAccepted.length.size + 38 * (inp N x).N.size + 460)) := by
    have hCnt : Rate 0 (fun N x => CofinalMeasuredMixedInputsCm.countFee (inp N x).narrowAccepted.length +
        15 * (inp N x).narrowAccepted.length.size + 38 * (inp N x).N.size + 460) := by
      have h1 : Rate 0 (fun N x => CofinalMeasuredMixedInputsCm.countFee (inp N x).narrowAccepted.length) := by
        have hSz := hNarAcc.size
        have hB := ((Rate.c 48).left (hNarAcc.left hSz)).add ((Rate.c 100).left hNarAcc) |>.add (Rate.c 20)
        refine hB.mono (Eventually.of_forall fun N x => ?_)
        have hCF : ∀ m, CofinalMeasuredMixedInputsCm.countFee m ≤ 48 * (m * m.size) + 100 * m + 20 := by
          intro m
          induction m with
          | zero => unfold CofinalMeasuredMixedInputsCm.countFee; omega
          | succ m ih =>
            unfold CofinalMeasuredMixedInputsCm.countFee
            have hLe : m.size ≤ (m + 1).size := Nat.size_le_size (Nat.le_succ m)
            have hStep : (m + 1) * (m + 1).size = m * (m + 1).size + (m + 1).size := by ring
            have hMul2 : m * m.size ≤ m * (m + 1).size := Nat.mul_le_mul_left m hLe
            omega
        exact hCF (AcceptedFieldArchiveCm.accepted (na N x).outs).length
      exact ((h1.add ((Rate.c 15).left hNarAcc.size)).add ((Rate.c 38).left (Rate.bits (X := X)))).add (Rate.c 460)
    exact treeIO_bill_rate0 CofinalMeasuredMixedInputsCm.program _ (fun N x => (inp N x).packet) _ _
      hMeasInW hPktW hCnt
  have hwCtx : Rate 0 (fun N x => contextsWork (inp N x).packet) := by
    have hSum := ((resident_proj_rate0 [false, false] hPktW).add (resident_proj_rate0 [false, true] hPktW)).add
      (resident_proj_rate0 [true, false] hPktW) |>.add (Rate.c 4)
    exact hSum.mono (Eventually.of_forall fun N x => by unfold contextsWork; dsimp only [inp, snapshotInput]; omega)
  -- 4. `wRadix` (`Rate b`) + `wScalar` (`Rate 0`) + `wClear` (`Rate 0`)
  have hComLo : Rate 0 (fun N x => (snap N x).commonLo.size) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hFstLo : Rate 0 (fun N x => (snap N x).firstLo.size) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hFstHi : Rate 0 (fun N x => (snap N x).firstHi.size) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hPrivCnt : Rate 0 (fun N x => (snap N x).privateCount.size) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hKeyW : Rate 0 (fun N x => width (snap N x).key) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hInfoH : Rate 0 (fun N x =>
      width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hInfoD : Rate 0 (fun N x =>
      (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).d) :=
    hScalarParams.mono (Eventually.of_forall fun _ _ => by omega)
  have hRatCutSz : Rate 0 (fun N (_ : X N) => (FifthOwnRationalPopulation.rationalCutoff N).size) :=
    hRatCutSz_rate0
  have hHdrSurvW : Rate 0 (fun N x =>
      width (Survey.state (BandLowerDependenciesCm.bounds (snap N x).commonLo
        (FifthOwnRationalPopulation.rationalCutoff N)) 0 0)) := by
    unfold Survey.state BandLowerDependenciesCm.bounds
    exact width_pair_rate (Rate.c _) (width_pair_rate (Rate.c _)
      (width_pair_rate (width_num_rate hComLo) (width_num_rate hRatCutSz)))
  have hChosen : Rate 0 (fun N x => CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo) := by
    exact (hInfoD.add (Rate.bits (X := X))).mono (Eventually.of_forall fun N x => by
      change max (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).d N.size ≤ _
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have hRadixInW : Rate 0 (fun N x => width (CofinalMeasuredRadixWidthCm.input (inp N x).widthInfo)) :=
    width_pair_rate hInfoH (width_num_rate (Rate.bits (X := X)).size)
  have hRadixOutW : Rate 0 (fun N x => width (CofinalMeasuredRadixWidthCm.output (inp N x).widthInfo)) := by
    unfold CofinalMeasuredRadixWidthCm.output
    have hCellsW : Rate 0 (fun N x => width (Walk.cells (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo))) :=
      (((Rate.c 10).left hChosen).add (Rate.c 1)).mono (Eventually.of_forall fun N x => by
        have h1 := Walk.cells_length (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo)
        have hZ : (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo).length =
            CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo := by
          simp [CofinalMeasuredRadixWidthCm.zeros]
        omega)
    exact width_pair_rate hCellsW (width_num_rate hChosen.size)
  have hRadixBill : Rate 0 (fun N x => CofinalMeasuredRadixWidthCm.bill (inp N x).widthInfo) := by
    have hRoomR : Rate 0 (fun N x => CofinalMeasuredRadixWidthCm.room (inp N x).widthInfo) :=
      hRadixInW.add hChosen
    have hVis : Rate 0 (fun N x => (CofinalMeasuredRadixWidthCm.room (inp N x).widthInfo + 2) ^
        BitYSeed.exp fast + 2) :=
      ((hRoomR.add (Rate.c 2)).pow _).add (Rate.c 2)
    exact treeIO_bill_rate0 CofinalMeasuredRadixWidthCm.program
      (fun N x => CofinalMeasuredRadixWidthCm.input (inp N x).widthInfo)
      (fun N x => CofinalMeasuredRadixWidthCm.output (inp N x).widthInfo)
      (fun _ _ => false) _ hRadixInW hRadixOutW hVis
  have hMainSurvPrice : Rate b (fun N x => HistoryDemandSurveyCm.mainPrice (limit N x) (snap N x).records.length) := by
    have hSurveyCap : Rate 0 (fun N x => Survey.cap (limit N x)) := by
      unfold Survey.cap
      exact ((Rate.c 30).left hLimit).add (Rate.c 30)
    exact Walk.price_rate (Survey.solver mainCode).code ((Survey.solver mainCode).fee_rate hSurveyCap) hRecLen
  have hwRadix : Rate b (fun N x => radixBootWork (inp N x).commonLo (inp N x).firstLo (inp N x).firstHi
      (limit N x) (inp N x).k (inp N x).family (inp N x).receipts) := by
    have hSetup0 : Rate 0 (fun N x =>
        ((((((((ResidentTreeProjectionCm.fee [false, true, false] (inp N x).packet + 1 +
          (3 * (tape (inp N x).widthInfo.survey.h).length + 4)) + 1 +
          TreeTapePairCm.fee (inp N x).widthInfo.survey.h) + 1 +
          (4 * (tape (CofinalMeasuredRadixWidthCm.input (inp N x).widthInfo)).length + 7)) + 1 + 1) + 1 +
          CofinalMeasuredRadixWidthCm.bill (inp N x).widthInfo) + 1 +
          (10 * CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo + 2)) + 1 +
          (3 * (tape (num (CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo))).length + 4)) + 1 +
          (3 * (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo).length + 4))) := by
      have hSum := (((((((resident_proj_rate0 [false, true, false] hPktW).add ((Rate.c 3).left hInfoH)).add
        (treeTapePair_rate hInfoH)).add ((Rate.c 4).left hRadixInW)).add hRadixBill).add
        ((Rate.c 13).left hChosen)).add ((Rate.c 3).left (width_num_rate hChosen.size))).add (Rate.c 40)
      exact hSum.mono (Eventually.of_forall fun N x => by
        have hZ : (CofinalMeasuredRadixWidthCm.zeros (inp N x).widthInfo).length =
            CofinalMeasuredRadixWidthCm.chosen (inp N x).widthInfo := by
          simp [CofinalMeasuredRadixWidthCm.zeros]
        simp only [TreeIO.tape_len, hZ]
        dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.widthInfo, CofinalMixedInstallExecCm.Input.packet]
        omega)
    have hSum := (((((Rate.c 3).left hHdrSurvW).widen hb).add ((Rate.c 8).left hRecData)).add hMainSurvPrice).add
      (hSetup0.widen hb) |>.add (hInfoH.widen hb) |>.add hReqLen |>.add ((Rate.c 35).widen hb)
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold radixBootWork MainStockErasureRequestsCm.fee
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.widthInfo, CofinalMixedInstallExecCm.Input.packet]
      simp only [List.length_reverse, TreeIO.tape_len]
      have hMax : max (batch (HistoryDemandSurveyCm.mainFrame (snap N x).firstLo (snap N x).firstHi) (snap N x).records).length
          (max (width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h)
            (Survey.records (CappedPrivateDescendantDemandCm.requests (snap N x).commonLo
              (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records) 0).length) ≤
          (batch (HistoryDemandSurveyCm.mainFrame (snap N x).firstLo (snap N x).firstHi) (snap N x).records).length +
          width (WideMainDemandCm.info (snap N x).commonLo (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records).h +
          (Survey.records (CappedPrivateDescendantDemandCm.requests (snap N x).commonLo
            (FifthOwnRationalPopulation.rationalCutoff N) (snap N x).records) 0).length := by omega
      omega)
  have hwScalar : Rate 0 (fun N x => scalarBootWork (inp N x).N (inp N x).k (inp N x).family
      (inp N x).seedModel (inp N x).seedA) := by
    have hSeedW := width_num_rate hSeedA
    have hTokSz : Rate 0 (fun N x => (TreeIO.token (num (snap N x).seedA)).size) := by
      exact hSeedW.mono (Eventually.of_forall fun N x => by rw [TreeIO.size])
    have hVisDec : Rate 0 (fun N x => TreeNumericPortCm.visits (num (snap N x).seedA)) := by
      have hB := ((Rate.c 40).left hSeedW).add (Rate.c 40)
      exact hB.mono (Eventually.of_forall fun N x => by
        unfold TreeNumericPortCm.visits; omega)
    have hDec := pair_cost_rate0 (TreeNumericPortCm.code false)
      (fun N x => TreeIO.token (num (snap N x).seedA)) (fun _ _ => 0)
      (fun N x => TreeNumericPortCm.visits (num (snap N x).seedA))
      (fun N x => (snap N x).seedA) (fun _ _ => 0)
      hTokSz (Rate.c 0) hVisDec hSeedA (Rate.c 0)
    have hSum := (((((resident_proj_rate0 [false, true, false] hPktW).add
      (resident_proj_rate0 [false, true, false, false] hSeedModel)).add
      ((Rate.c 5).left hSeedW)).add hDec).add ((Rate.c 17).left (Rate.bits (X := X)))).add
      (Rate.c (constantBootWork + 55))
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold scalarBootWork
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.packet]
      simp only [TreeIO.tape_len, Compact.bin_len]
      omega)
  have hwClear : Rate 0 (fun N x => (tape (inp N x).packet).length + 2) := by
    simpa only [TreeIO.tape_len] using hPktW.add (Rate.c 2)
  -- 5. `wOrd` (`Rate 0`)
  have hHighSz : Rate 0 (fun N x => (inp N x).high.size) := by
    have hB := (hPrivCnt.add (Rate.bits (X := X))).add (Rate.c 4)
    exact hB.mono (Eventually.of_forall fun N x => by
      change (WideAuxJobInputCm.origin (snap N x).privateCount N).size ≤ _
      unfold WideAuxJobInputCm.origin
      have h2eq : 2 * N = N + N := by omega
      rw [h2eq]
      have h1 := BitYArithmetic.size_add (snap N x).privateCount (N + N)
      have h2 := BitYArithmetic.size_add N N
      omega)
  have hCurW : Rate 0 (fun N x => width (inp N x).cursor) := by
    change Rate 0 (fun N x => width (CappedPrivateDescendantWalkCm.context N
      (snap N x).firstLo (snap N x).firstHi (snap N x).key (snap N x).privateCount))
    unfold CappedPrivateDescendantWalkCm.context BandLowerDependenciesCm.bounds
    exact width_pair_rate (width_num_rate (Rate.bits (X := X)))
      (width_pair_rate (width_pair_rate (width_num_rate hPrivCnt) hKeyW)
        (width_pair_rate (width_num_rate hFstLo) (width_num_rate hFstHi)))
  have hStmW : Rate 0 (fun N x => width (inp N x).stamp) :=
    width_pair_rate (Rate.c _) (width_num_rate hHighSz)
  have hDataW : Rate 0 (fun N x => width (T.pair (num (inp N x).privateCount) (num (inp N x).high))) :=
    width_pair_rate (width_num_rate hPrivCnt) (width_num_rate hHighSz)
  have hwOrd : Rate 0 (fun N x => ordinalsWork (inp N x).N (inp N x).firstLo (inp N x).firstHi
      (inp N x).privateCount (inp N x).high (inp N x).mainKey) := by
    have hBill := treeIO_bill_rate0 ordinalProgram
      (fun N x => T.pair (inp N x).cursor (inp N x).stamp)
      (fun N x => T.pair (num (inp N x).privateCount) (num (inp N x).high))
      (fun _ _ => false) (fun _ _ => 13)
      (width_pair_rate hCurW hStmW) hDataW (Rate.c 13)
    have hSum := (((((Rate.c 3).left hCurW).add ((Rate.c 3).left hStmW)).add (treeTapePair_rate hCurW)).add
      ((Rate.c 4).left (width_pair_rate hCurW hStmW))).add hBill |>.add ((Rate.c 4).left hDataW) |>.add (Rate.c 35)
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold ordinalsWork
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.cursor,
        CofinalMixedInstallExecCm.Input.stamp, CofinalMixedInstallExecCm.Input.high]
      simp only [TreeIO.tape_len]
      omega)
  -- 6. `wPar` (`Rate a`)
  have hMergedW : Rate 0 (fun N x => width (MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)) := by
    have hB := (hBM.add hBW).add ((Rate.c 2).left hBA) |>.add
      (Rate.c (width BitTape.Probe.Cache.choose + 2 * width BitTape.Probe.Cache.dispatch + 20))
    exact hB.mono (Eventually.of_forall fun N x => by
      change width (MixedProbeBooksCm.merged (snap N x).M (snap N x).W (snap N x).A) ≤ _
      unfold MixedProbeBooksCm.merged MixedProbeBooksCm.packet BitTape.Probe.Cache.cons
      dsimp only
      simp only [TreeIO.pair_width]
      have h1 := width_left_le (snap N x).M
      have h2 := width_right_le (snap N x).M.left.left
      have h3 := width_left_le (snap N x).M.left
      have h4 := width_left_le (snap N x).M.left.left.right
      have h5 := width_left_le (snap N x).W
      have h6 := width_left_le (snap N x).W.left
      have h7 := width_right_le (snap N x).W.left.left
      have h8 := width_left_le (snap N x).W.left.left.right
      have h9 := width_left_le (snap N x).A
      have h10 := width_left_le (snap N x).A.left
      have h11 := width_right_le (snap N x).A.left.left
      have h12 := width_left_le (snap N x).A.left.left.right
      have h13 := width_right_le (snap N x).A.left.left.right
      have hNil : width T.nil = 1 := rfl
      omega)
  have hBookW : Rate 0 (fun N x => width (inp N x).resident.mixed.book) :=
    hMergedW.mono (Eventually.of_forall fun N x => by
      change width ((MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook).left.left) ≤ _
      exact (width_left_le _).trans (width_left_le _))
  have hMixedTreeW : Rate 0 (fun N x => width (inp N x).resident.mixed.tree) :=
    width_pair_rate hBookW hResCountsW
  have hResTreeW : Rate a (fun N x => width (inp N x).resident.tree) := by
    have hOrdW : Rate 0 (fun N x => width (T.pair (num (inp N x).resident.base) (num (inp N x).resident.wideBase))) :=
      hDataW
    exact width_pair_rate (hOrdW.widen ha) (width_pair_rate hArcTblW (hMixedTreeW.widen ha))
  have hwPar : Rate a (fun N x => parityWork (inp N x).resident (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook) := by
    have hBill1 := treeIO_bill_rate0 MixedProbeBooksCm.program
      (fun N x => MixedProbeBooksCm.input (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
      (fun N x => MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
      (fun _ _ => true) (fun _ _ => 64) hBooksInW hMergedW (Rate.c 64)
    have hBill2 := treeIO_bill_rate0 choose
      (fun N x => MixedProbeBooksCm.merged (inp N x).mainBook (inp N x).wideBook (inp N x).groupBook)
      (fun N x => (inp N x).resident.mixed.book)
      (fun _ _ => false) (fun _ _ => 6) hMergedW hBookW (Rate.c 6)
    have hSum0 := ((((hBill1.add hBill2).add ((Rate.c 3).left hResCountsW)).add (treeTapePair_rate hBookW)).add
      ((Rate.c 4).left hMixedTreeW)).add (((Rate.c 3).left hDataW).add (treeTapePair_rate hDataW)) |>.add (Rate.c 60)
    have hSum := (((hSum0.widen ha).add ((Rate.c 3).left hArcTblW)).add (treeTapePair_rate hArcTblW)).add
      ((Rate.c 4).left hResTreeW)
    exact hSum.mono (Eventually.of_forall fun N x => by
      unfold parityWork
      dsimp only [inp, snapshotInput, CofinalMixedInstallExecCm.Input.resident,
        CofinalMixedInstallExecCm.Input.high]
      simp only [TreeIO.tape_len]
      omega)
  -- Combine all 11 components at rate `r = max (a + (a + a)) b`!
  have hAll :=
    ((((((((((hwFams.widen hr).add (hwArc.widen ha3_le)).add (hwBooks.widen hr)).add (hwFamIn.widen hr)).add
      (hwMeas.widen hr)).add (hwCtx.widen hr)).add (hwRadix.widen hb_le)).add (hwScalar.widen hr)).add
      (hwClear.widen hr)).add (hwOrd.widen hr)).add (hwPar.widen ha_le) |>.add ((Rate.c 25).widen hr)
  exact hAll.mono (Eventually.of_forall fun N x => by
    unfold mixWorkCap
    dsimp only [inp]
    omega)

/-! ### Section 3. Bounded Per-Fibre Stage-2 Replay (`stage2_fibre_replay_clearD_bounded`) -/

section Stage2Bounded
open CofinalNativePrivateLandingCm (searchStart mainStart mainRest)
open CofinalMainSignedSchedulerCm (link)
open private main_fromSlot_inr_inr mainPort_nonCompact from Wave3GConcreteGoldenStage2ReadyCm
open private batch_picked_receipt_eq from Wave3GConcreteGoldenStage2InstCm

/-- Exact upper bound on Stage-2 `wRecT` in terms of `rowsT.length` and `M`. -/
@[expose] def stage2RecWorkCap (rowsLen M : ℕ) : ℕ :=
  CofinalPublicReceiptCostCm.receiptWork (rowsLen * (M + 1)) (rowsLen * M) rowsLen M

/-- Exact upper bound on Stage-2 `wMainT` in terms of `keyWorkT`, `fare`, `loadPrice`,
`rowsT.length`, `overhead`, `N.size`, and `top + fixed W (fuel N)`. -/
@[expose] def stage2MainWorkCap {N : ℕ} (keyWorkT fare loadPrice rowsLen overhead top W fuelN : ℕ) : ℕ :=
  Wave3GConcreteStages23ExecCm.mainRestWork keyWorkT fare loadPrice
    (rowsLen * (overhead + N.size * (top + fixed W fuelN)))

/-- Bounded version of `Wave3GConcreteGoldenStage2ReadyCm.stage2_fibre_replay_clearD`,
exposing explicit work bounds `wMainT ≤ stage2MainWorkCap ...`, `wRecT ≤ stage2RecWorkCap rowsT.length M`,
and `wPrepT ≤ wPrepCap` (without editing or recompiling `Stage2ReadyCm`)! -/
theorem stage2_fibre_replay_clearD_bounded
    {u v k S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (startClass : Classes u v) {rawLen : ℕ} (draws : Fin rawLen → Classes u v)
    (aBits afterA : List Bool) (hA : History)
    (hreadA : (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (draws i)) empty).read aBits = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : A u v))
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (lo hi M minRows : ℕ) (rowsA : List (Row q.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMain tailMain : List Bool) (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMain ++ tailMain)
    (completedA : List (ReachedRow q.N)) (numberedA : List (Record q.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (t : Fibre startClass (endpointClasses startClass draws)) :
    ∃ hT : History,
      (screens rh cg (classEquiv.symm startClass)
        (fun i => classEquiv.symm (t i).val) empty).read aBits = some (.complete hT, afterA) ∧
      ReachedNarrowCRTPrivatePrefixCm.observed hT = ReachedNarrowCRTPrivatePrefixCm.observed hA ∧
      ∀ (rowsT : List (Row q.N)),
        (hqN ▸ rowsT : List (Row (u * v))).map
          (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap →
        (∀ row ∈ rowsT, row.original.endpoint.a ≤ q.N) →
        ∀ (startStore : Store Compact.Stack Cell)
          (outPreludeT : Store CofinalGroupedAndWideCm.Tape Cell) (keyWorkT overheadT wPrepCap : ℕ),
          let outPreludeT' := CofinalMainResidentFeedCm.clearSourceD outPreludeT
          CofinalMainSignedSchedulerCm.admitted
            (peek (overlay link (mainStart startStore) outPreludeT)) = true →
          CofinalMainResidentFeedCm.block.Exec
            (overlay link (mainStart startStore) outPreludeT)
            (CofinalMainSignedContextCm.start outPreludeT' a.key lo hi []) keyWorkT →
          outPreludeT savedPlanPort = tape (saved q) →
          outPreludeT (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
            (PrivateArchiveCapCm.stream
              (rowsT.map fun row => FullPrivateParityCm.augmented row.retained)).reverse →
          (∀ completedT : List (ReachedRow q.N),
            completedT.map ReachedRow.row = rowsT →
            completedT.map ReachedRow.index = List.range' 0 rowsT.length →
            completedT.map (ReachedRow.receipt lo hi) = receipts →
            MainReceiptProjectionCm.fits lo hi M completedT) →
          (∀ completedT : List (ReachedRow q.N),
            completedT.map ReachedRow.row = rowsT →
            completedT.map ReachedRow.index = List.range' 0 rowsT.length →
            completedT.map (ReachedRow.receipt lo hi) = receipts →
            ∀ data ∈ completedT, ∀ {answer coins tail},
              BitDirectPrivateSlots.primes (MainHybridReaderCm.source c a) data.row.factors coins =
                some (answer, tail) →
              MainPaidSignedLedgerCm.lapPrice 0 coordinates a.key lo hi
                data.index a.s.Q a.s.r 20 W 0 data.row answer + 2 ≤ overheadT) →
          ∀ (mPrepT : Store Tape Cell)
            (historyFirstT : Store CofinalHistoryJobsMountCm.History Cell),
            (∀ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N)),
              completedT.map ReachedRow.row = rowsT →
              completedT.map (ReachedRow.receipt lo hi) = receipts →
              receipts = numberedT.map (frame lo hi) →
              let outMainT := CofinalMainSignedContextCm.bank
                (CofinalMainSignedMountCm.finishStore outPreludeT' q.N lo hi rowsT.length a.key
                  (batch (ReachedRow.output 0 lo hi) completedT).reverse)
                (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
              let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
              let mRecT := overlay CofinalWinningDriverCm.receipt mST
                (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
                  (batch (ReachedRow.receipt lo hi) completedT).reverse)
              mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
                mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
              mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
                mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
              mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
              (∃ wPrepT, wPrepT ≤ wPrepCap ∧
                (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
                  mRecT mPrepT [] wPrepT ∧
                Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)) →
            ∃ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N))
              (mRecT : Store Tape Cell) (wMainT wRecT wPrepT : ℕ),
              let outMainT := CofinalMainSignedContextCm.bank
                (CofinalMainSignedMountCm.finishStore outPreludeT' q.N lo hi rowsT.length a.key
                  (batch (ReachedRow.output 0 lo hi) completedT).reverse)
                (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
              wMainT ≤ stage2MainWorkCap (N := q.N) keyWorkT
                (CofinalMainSignedContextCm.fare q a.key lo hi)
                (CappedPrivateDescendantBatchCm.loadPrice rowsT) rowsT.length overheadT top W (fuel q.N) ∧
              wRecT ≤ stage2RecWorkCap rowsT.length M ∧
              wPrepT ≤ wPrepCap ∧
              mainRest.Exec
                (overlay link (mainStart startStore) outPreludeT) outMainT cMain wMainT ∧
              canContinue
                (peek (overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT)) = true ∧
              (CofinalWinningDriverCm.receipt.subcall CofinalMainReceiptMountCm.block).Exec
                (overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT) mRecT wRecT ∧
              (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
                mRecT mPrepT [] wPrepT ∧
              completedT.map (ReachedRow.receipt lo hi) = receipts ∧
              MainOutcomeBitsCm.flags numberedT = MainOutcomeBitsCm.flags numberedA ∧
              MainFactorPickCm.first numberedT = none ∧
              mPrepT CofinalOversampleMainTrimCm.driverHistoryAt =
                mPrepA CofinalOversampleMainTrimCm.driverHistoryAt ∧
              mPrepT CofinalOversampleMainTrimCm.driverWideAt =
                mPrepA CofinalOversampleMainTrimCm.driverWideAt ∧
              mPrepT CofinalPrepareReceiptsCm.stockReceipt =
                mPrepA CofinalPrepareReceiptsCm.stockReceipt ∧
              mPrepT CofinalPrepareReceiptsCm.solverQuota =
                mPrepA CofinalPrepareReceiptsCm.solverQuota ∧
              mPrepT (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) =
                mPrepA (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt) ∧
              mPrepT (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) =
                mPrepA (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt) ∧
              mPrepT CofinalWidePortsMountCm.planAt = mPrepA CofinalWidePortsMountCm.planAt ∧
              mPrepT CofinalWidePortsMountCm.stampAt = mPrepA CofinalWidePortsMountCm.stampAt ∧
              ((((completedT.zip (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take
                (2 * minRows)).map Prod.fst).Sublist completedT ∧
              (∀ (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap (hqN ▸ completedT))
                  (l : PrivateMixedDriverTailCm.Ledger (u * v)),
                l.original.Sublist
                  ((((((hqN ▸ completedT : List (ReachedRow (u * v))).zip
                    (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take (2 * minRows)).map Prod.fst)) →
                Nonempty (ReachedNarrowCRTSelectionCm.Aligned startClass t
                  (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap src.flags) l)) := by
  rcases q with ⟨qN, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩
  change qN = u * v at hqN
  revert hqpos hqknobs hqa hqb hqden hqbnd hqtail c a mounted ready paid inputFits outputFits
    rowsA hCapA hObsA completedA numberedA hRecsA hPrintedA hNoFactorA hPostA
  revert qN
  rintro _ rfl hqpos hqknobs hqa hqb hqden hqbnd hqtail c a mounted ready paid inputFits outputFits
    rowsA hObsA completedA numberedA hRecsA hPrintedA hNoFactorA hPostA hCapA
  obtain ⟨hT, hreadT, hobsT, _, hAgree⟩ :=
    Wave3GConcreteStages23ExecCm.stage23_fibre_main_reader_agree
      rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot cap lo hi c a rowsA hCapA t
  refine ⟨hT, hreadT, hobsT, ?_⟩
  intro rowsT hCapT hFitT startStore outPreludeT keyWorkT overheadT wPrepCap outPreludeT'
    hLiveT hKeyT hPlanT hSavedRowsT hRecFitsT hLocalFitsT mPrepT historyFirstT hPrepStepT
  obtain ⟨hPubRows, hReaderEq⟩ := hAgree rowsT hCapT
  have hLenRows : rowsT.length = rowsA.length := hPubRows.length_eq.symm
  have hObsT : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsT).read afterWideProbe =
      some (receipts, tailMain) := by
    rw [← hReaderEq]; exact hObsA
  obtain ⟨completedT, cMainT, numberedT, hRowsT, hIdxT, hRecsT, hPrintedT, _, _, hPaidT,
    hSplitT, hMainExecT, hContT⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_mainRest_exec_clearD mounted ready paid inputFits outputFits
      startStore outPreludeT hLiveT lo hi [] hKeyT hPlanT hFitT hSavedRowsT hObsT
  simp only [List.append_nil] at hMainExecT hContT
  have hcMainEq : cMainT = cMain := by
    have h := hSplitT.symm.trans hSplitA
    simpa using h
  subst hcMainEq
  have hCompLen : completedT.length = rowsT.length := by
    have h := congrArg List.length hRowsT
    simpa only [List.length_map] using h
  have hMainWorkLe :
      Wave3GConcreteStages23ExecCm.mainRestWork keyWorkT
        (CofinalMainSignedContextCm.fare ⟨u * v, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩ a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rowsT) (completedT.map ReachedRow.work).sum ≤
      stage2MainWorkCap (N := u * v) keyWorkT
        (CofinalMainSignedContextCm.fare ⟨u * v, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩ a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rowsT) rowsT.length overheadT top W (fuel (u * v)) := by
    have hSumLe := MainPaidSignedLedgerCm.work_bound 0 coordinates
      a.key lo hi a.s.Q a.s.r 20 W (top + fixed W (fuel (u * v))) overheadT
      (MainHybridReaderCm.source c a) completedT hPaidT
      (hLocalFitsT completedT hRowsT hIdxT hRecsT)
    rw [hCompLen] at hSumLe
    dsimp only at hSumLe
    unfold stage2MainWorkCap Wave3GConcreteStages23ExecCm.mainRestWork
    omega
  obtain ⟨hFlagsEq, hNoFacImpl⟩ := flags_and_no_factor_of_map_frame_eq lo hi numberedA numberedT
    (hPrintedA.symm.trans hPrintedT)
  have hNoFacT : MainFactorPickCm.first numberedT = none := hNoFacImpl hNoFactorA
  let outMainT := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPreludeT' (u * v) lo hi rowsT.length a.key
      (batch (ReachedRow.output 0 lo hi) completedT).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
  have hEmptyHT : mST (.inr CofinalMainReceiptMountCm.historyAt) = [] :=
    overlay_off _ _ _ (main_fromSlot_inr_inr _)
  have hEmptyWT : mST (.inr CofinalMainReceiptMountCm.wideAt) = [] :=
    overlay_off _ _ _ (main_fromSlot_inr_inr _)
  have hMainSignedPort : CofinalWinningDriverCm.mainPort CofinalMainSignedContextCm.signedPort =
      .inr CofinalMainReceiptMountCm.signedAt :=
    mainPort_nonCompact (by rintro ⟨i, h⟩; cases h)
  have hSavedST : mST (.inr CofinalMainReceiptMountCm.signedAt) =
      (batch (ReachedRow.output 0 lo hi) completedT).reverse :=
    overlay_at CofinalWinningDriverCm.main (searchStart startStore)
      outMainT (i := CofinalMainSignedContextCm.signedPort) (congrArg some hMainSignedPort)
  have hFitsT := hRecFitsT completedT hRowsT hIdxT hRecsT
  obtain ⟨hRecExecT, _, _, _⟩ :=
    Wave3GConcreteStages23ExecCm.stage2_receipt_mount_exec mST lo hi M completedT
      hSavedST hEmptyHT hEmptyWT hFitsT
  have hRecWorkLe :
      CofinalPublicReceiptCostCm.receiptWork
        (batch (ReachedRow.output 0 lo hi) completedT).length
        (batch (ReachedRow.receipt lo hi) completedT).length completedT.length M ≤
      stage2RecWorkCap rowsT.length M := by
    have hOutLe : (batch (ReachedRow.output 0 lo hi) completedT).length ≤ rowsT.length * (M + 1) := by
      rw [← hCompLen]
      exact batch_length_le _ M completedT (fun r hr => (hFitsT r hr).2.1)
    have hRcpLe : (batch (ReachedRow.receipt lo hi) completedT).length ≤ rowsT.length * M := by
      rw [← hCompLen]
      have hGen : ∀ xs : List (ReachedRow (u * v)),
          (∀ r ∈ xs, (Packing.segment (r.receipt lo hi)).length ≤ M) →
          (batch (ReachedRow.receipt lo hi) xs).length ≤ xs.length * M := by
        intro xs hxs
        induction xs with
        | nil => simp [batch]
        | cons r rs ih =>
          simp only [batch, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
          have h1 := hxs r List.mem_cons_self
          have h2 := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
          rw [Nat.add_mul, Nat.one_mul]
          omega
      exact hGen completedT (fun r hr => (hFitsT r hr).2.2.2)
    rw [hCompLen]
    unfold stage2RecWorkCap CofinalPublicReceiptCostCm.receiptWork
    omega
  let mRecT := overlay CofinalWinningDriverCm.receipt mST
    (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
      (batch (ReachedRow.receipt lo hi) completedT).reverse)
  obtain ⟨hGeoEq, hRowEq, hSavEq, wPrepT, hwPrepLe, hPrepExecT, hPostT⟩ :=
    hPrepStepT completedT numberedT hRowsT hRecsT hPrintedT
  have hRecPairEq : completedA.map (ReachedRow.receipt lo hi) =
      completedT.map (ReachedRow.receipt lo hi) := hRecsA.trans hRecsT.symm
  have hBatchRecEq :
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
        (((completedT.zip (MainOutcomeBitsCm.flags numberedT)).filter Prod.snd).take (2 * minRows))).reverse =
      (batch (ReachedRow.receipt lo hi ∘ Prod.fst)
        (((completedA.zip (MainOutcomeBitsCm.flags numberedA)).filter Prod.snd).take (2 * minRows))).reverse := by
    rw [← hFlagsEq]
    exact congrArg List.reverse
      (batch_picked_receipt_eq lo hi (2 * minRows) completedT completedA
        (MainOutcomeBitsCm.flags numberedA) hRecPairEq.symm)
  refine ⟨completedT, numberedT, mRecT, _, _, wPrepT,
    hMainWorkLe, hRecWorkLe, hwPrepLe,
    hMainExecT, hContT, hRecExecT, hPrepExecT, hRecsT, hFlagsEq.symm, hNoFacT,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completedT (MainOutcomeBitsCm.flags numberedT) (2 * minRows),
    ?_⟩
  · rw [hPostT.driver_receipts_eq.2.1, hPostA.driver_receipts_eq.2.1]; exact hBatchRecEq
  · rw [hPostT.driver_receipts_eq.2.2, hPostA.driver_receipts_eq.2.2]; exact hBatchRecEq
  · rw [hPostT.picked_eq.2.1, hPostA.picked_eq.2.1]; exact hBatchRecEq
  · rw [hPostT.picked_eq.2.2, hPostA.picked_eq.2.2]
  · rw [hPostT.wide_ports_eq.1, hPostA.wide_ports_eq.1]; exact hGeoEq
  · rw [hPostT.wide_ports_eq.2.1, hPostA.wide_ports_eq.2.1]; exact hRowEq
  · rw [hPostT.wide_ports_eq.2.2.1, hPostA.wide_ports_eq.2.2.1]; exact hSavEq
  · rw [hPostT.wide_ports_eq.2.2.2, hPostA.wide_ports_eq.2.2.2, hLenRows]
  · intro src l hlsub
    have hsub := hlsub.trans
      (Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completedT (MainOutcomeBitsCm.flags numberedT) (2 * minRows))
    exact ⟨Wave3GConcreteTrimmedAlignmentCm.aligned_of_sublist src src.flags rfl l hsub⟩

end Stage2Bounded

end Wave3GConcreteGoldenPostScan2WorkCm

#print axioms Wave3GConcreteGoldenPostScan2WorkCm.multiRules_exec_exact
#print axioms Wave3GConcreteGoldenPostScan2WorkCm.recipeSlots_exec_exact
#print axioms Wave3GConcreteGoldenPostScan2WorkCm.multiRulesAndRecipes_exec_from_oddNarrow_bounded
#print axioms Wave3GConcreteGoldenPostScan2WorkCm.firstWorkCap_rate
#print axioms Wave3GConcreteGoldenPostScan2WorkCm.wide_first_mixed_exec_exact_bounded
#print axioms Wave3GConcreteGoldenPostScan2WorkCm.fieldFamilyWork_rate0
#print axioms Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap_rate
#print axioms Wave3GConcreteGoldenPostScan2WorkCm.stage2_fibre_replay_clearD_bounded
