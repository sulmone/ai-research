/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenNarrowPlanBridgeCm
public import CofinalOddNarrowReachedClockCm
public import NarrowOddReentryCostCm
public import NarrowOddCommitOrdinalRateCm
public import NarrowPacketControlRateCm
public import NarrowPaidGroupRateCm
public import NarrowSizedPlannerBudgetCm
public import BulkMarkedBatchRateCm
public import NarrowOddTicketChargeCm
public import NarrowOddTrieEnvelopeCm
public import NarrowOrderedGroupDepthCm
public import NarrowUniformCarrierRateCm
public import NarrowFieldPacketWidthCm
public import Batteries.Tactic.OpenPrivate
import all NarrowUniformCarrierRateCm
public import NarrowBandCommitQueueCm
import all NarrowBandCommitQueueCm
public import BandShellRequestsCm
import all BandShellRequestsCm
public import NarrowSourceTicketCellsCm
import all NarrowSourceTicketCellsCm
public import BulkMarkedRadixEmitCm
import all BulkMarkedRadixEmitCm
public import NarrowOddSourceNeedCm
import all NarrowOddSourceNeedCm
public import NarrowOddHitSelectCm
import all NarrowOddHitSelectCm
public import NarrowAllHitChronologyCm
import all NarrowAllHitChronologyCm
public import CompactSourceTemplateCm
import all CompactSourceTemplateCm
public import NarrowCensusCapsWireCm
import all NarrowCensusCapsWireCm
public import CompactIndexedSourceScanCm
import all CompactIndexedSourceScanCm
public import NarrowSourceTicketBatchCm
import all NarrowSourceTicketBatchCm
public import BulkMarkedReportBatchCm
import all BulkMarkedReportBatchCm
public import NarrowHistoryCapsMountCm
import all NarrowHistoryCapsMountCm
public import NarrowHistoryBandWireMountCm
import all NarrowHistoryBandWireMountCm
import all NarrowOddHistoryCallbackCm
import all NarrowOddCertificateCommitCm
import all NarrowOddLiveCommitCm
import all NarrowOddTargetCommitQueueCm
import all NarrowCensusFieldsCm
import all BandCandidateCm

public section

/-! Foundational Closed-Form Work Bounds & `Rate` Primitives for Odd-Narrow Single-Band Execution
(`Wave3GConcreteGoldenSingleBandWorkBaseCm`):

1. General `BitTape` deterministic uniqueness (`block_exec_unique`), 1-cell-per-tick tape growth
   bounds (`block_exec_tape_len_le`, `draw_block_exec_tape_len_le`), `foldr max` majorants, and
   `segment`/`batch`/`archive`/`factorsTree` structural width and length bounds.
2. `TreeIO.cubic_bound` + `TreeIO.cubic_rate` closed-form bounds for `shiftBookFee` (`Rate (3 * η)`)
   and per-slot `NarrowOddTargetCommitQueueCm` / `NarrowOddLedgerCommitCm.price` (`Rate (3 * max η η_v)`),
   avoiding opaque `(TreeIO.each _).choose` exponents on `width grpBook` (`Rate (13 / 100)`).
3. Coin-independent `Rate 0` decoded archive-tree room (`decodedArchiveRoom N L`) and automatic
   per-item local room majorants (`shellFrameRoomCap`, `srcTicketItemRoomCap`, `ordEmitItemRoomCap`,
   `sourceFencesItemRoomCap`, `markedWitnessByteRoomCap`, `sourceLapEnvelopeRoomCap`,
   `certRecordRoomCap`, `denseRowRoomCap`) together with bounded `.Exec` lemmas for the deterministic
   mounts (`NarrowOrdinalPlanMountCm`, `NarrowHistoryCapsMountCm`, `NarrowHistoryBandWireMountCm`,
   `NarrowHistoryWidthMountCm`). -/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 3000000

noncomputable section
namespace Wave3GConcreteGoldenSingleBandWorkBaseCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open FairStoppedSuffix (Reader)
open TreeIO (tape width word)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request Label)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)
open NarrowOddHistoryCallbackCm (shiftedBook shiftBookFee shiftBookProgram)
open NarrowOrderedGroupReaderCm (Plan)
open NarrowAddressRunsCm (Group joined requests)
open CompactSourceTemplateCm (Window)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open private project projected from NarrowBandCommitQueueCm
open private job_rate fs_rate from NarrowUniformCarrierRateCm
open private primeLength from BandShellRequestsCm

open private addressesFast from BandShellRequestsCm in
def shellAddressesExp : ℕ := BitYSeed.exp addressesFast

open private fast from NarrowSourceTicketCellsCm in
def ticketCellExp : ℕ := BitYSeed.exp fast

open private packetFast from BulkMarkedRadixEmitCm in
def bulkEmitExp : ℕ := BitYSeed.exp packetFast

open private packed from NarrowOddSourceNeedCm in
def sourceNeedExp : ℕ := BitYSeed.exp packed

open private payload from NarrowOddHitSelectCm in
def hitSelectExp : ℕ := BitYSeed.exp payload

open private packer from NarrowAllHitChronologyCm in
theorem hitChronology_price_rate {X : ℕ → Type} {a : ℝ} {M count : Cost X}
    (hM : Rate 0 M) (hCount : Rate a count) :
    Rate a (fun N x => NarrowAllHitChronologyCm.price (M N x) (count N x)) := by
  apply (Walk.price_rate packer.code (packer.fee_rate hM) hCount).mono
  exact Eventually.of_forall fun N x => by unfold NarrowAllHitChronologyCm.price Walk.price; omega

open private outputFast from CompactSourceTemplateCm in
def templateOutputExp : ℕ := BitYSeed.exp outputFast

open private computed from NarrowCensusCapsWireCm in
def censusCapsExp : ℕ := BitYSeed.exp computed

open private swap from CompactIndexedSourceScanCm in
def indexSwapCode : T := swap

/-! ### Section 1. General `BitTape` Uniqueness, Tape-Length Growth & Tree/Archive Helpers -/

/-- One deterministic `Cmd.act` increases list length by at most `1`. -/
theorem cmd_act_length_le {Γ : Type} (c : Cmd Γ) (xs : List Γ) :
    (c.act xs).length ≤ xs.length + 1 := by
  cases c with
  | stay => exact Nat.le_succ _
  | pop =>
    cases xs with
    | nil => simp [Cmd.act]
    | cons _ _ => simp [Cmd.act]; omega
  | push _ => exact le_rfl

/-- Any deterministic `BitTape.Runs` of `n` ticks grows every stack by at most `n` cells. -/
theorem runs_tape_len_le {I Γ Q : Type} {P : Rule I Γ Q} {q r : Q} {m s : Store I Γ} {n : ℕ}
    (h : BitTape.Runs P q m r s n) :
    ∀ i : I, (s i).length ≤ (m i).length + n := by
  induction h with
  | refl => intro i; simp
  | @single q₀ m₀ r₀ s₀ hEq =>
    intro i
    have hs : s₀ = BitTape.update (P q₀ (BitTape.peek m₀)).2 m₀ := (Prod.mk.inj hEq).2.symm
    rw [hs]
    exact cmd_act_length_le _ _
  | trans _ _ ih1 ih2 =>
    intro i
    have h1 := ih1 i
    have h2 := ih2 i
    omega
  | mono _ hle ih =>
    intro i
    have h1 := ih i
    omega

/-- Any `BitTape.Block.Exec` of `n` ticks grows every external stack by at most `n` cells. -/
theorem block_exec_tape_len_le {I : Type} (B : BitTape.Block I) {m s : Store I Cell} {n : ℕ}
    (h : B.Exec m s n) (i : I) :
    (s i).length ≤ (m i).length + n :=
  runs_tape_len_le h (.inl i)

/-- Any fair-draw `BitTape.Draw.Runs` of `n` ticks grows every stack by at most `n` cells. -/
theorem draw_runs_tape_len_le {I Γ Q : Type} {P : BitTape.Draw.Rule I Γ Q}
    {q r : Q} {m s : Store I Γ} {bs : List Bool} {n : ℕ}
    (h : BitTape.Draw.Runs P q m r s bs n) :
    ∀ i : I, (s i).length ≤ (m i).length + n := by
  induction h with
  | refl => intro i; simp
  | @single q₀ m₀ r₀ s₀ bs₀ b hEq =>
    intro i
    have hs : s₀ = (BitTape.Draw.step P q₀ m₀ b).2.1 := (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
    rw [hs]
    exact cmd_act_length_le _ _
  | trans _ _ ih1 ih2 =>
    intro i
    have h1 := ih1 i
    have h2 := ih2 i
    omega
  | mono _ hle ih =>
    intro i
    have h1 := ih i
    omega

/-- Any `BitTape.Draw.Block.Exec` of `n` ticks grows every external stack by at most `n` cells. -/
theorem draw_block_exec_tape_len_le {I : Type} (B : BitTape.Draw.Block I)
    {m s : Store I Cell} {bs : List Bool} {n : ℕ}
    (h : B.Exec m s bs n) (i : I) :
    (s i).length ≤ (m i).length + n :=
  draw_runs_tape_len_le h (.inl i)

private def stepPair {I Γ Q : Type} (P : Rule I Γ Q) (st : Q × Store I Γ) : Q × Store I Γ :=
  BitTape.step P st.1 st.2

private theorem stopped_stepPair {I Γ Q : Type} {P : Rule I Γ Q} {q : Q}
    (hst : BitTape.Stopped P q) (m : Store I Γ) :
    stepPair P (q, m) = (q, m) := by
  unfold stepPair BitTape.step
  rw [hst (BitTape.peek m)]
  ext1
  · rfl
  · funext i; rfl

private theorem runs_exists_iterate {I Γ Q : Type} {P : Rule I Γ Q}
    {q r : Q} {m s : Store I Γ} {n : ℕ}
    (h : BitTape.Runs P q m r s n) :
    ∃ k ≤ n, (stepPair P)^[k] (q, m) = (r, s) := by
  induction h with
  | refl => exact ⟨0, le_rfl, rfl⟩
  | single hEq => exact ⟨1, le_rfl, hEq⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨k₁, hk₁, heq₁⟩ := ih1
    obtain ⟨k₂, hk₂, heq₂⟩ := ih2
    refine ⟨k₂ + k₁, by omega, ?_⟩
    rw [Function.iterate_add_apply, heq₁, heq₂]
  | mono _ hle ih =>
    obtain ⟨k, hk, heq⟩ := ih
    exact ⟨k, hk.trans hle, heq⟩

/-- Any deterministic `BitTape.Block` has at most one halted output store from a given input store. -/
theorem block_exec_unique {I : Type} (B : BitTape.Block I) {m s₁ s₂ : Store I Cell} {n₁ n₂ : ℕ}
    (h₁ : B.Exec m s₁ n₁) (h₂ : B.Exec m s₂ n₂) :
    s₁ = s₂ := by
  obtain ⟨k₁, _, heq₁⟩ := runs_exists_iterate h₁
  obtain ⟨k₂, _, heq₂⟩ := runs_exists_iterate h₂
  have hFix₁ : Function.IsFixedPt (stepPair B.rule) (B.done, Block.fill B.Aux s₁) :=
    stopped_stepPair B.stopped _
  have hFix₂ : Function.IsFixedPt (stepPair B.rule) (B.done, Block.fill B.Aux s₂) :=
    stopped_stepPair B.stopped _
  let K := max k₁ k₂
  have hAtK₁ : (stepPair B.rule)^[K] (B.start, Block.fill B.Aux m) =
      (B.done, Block.fill B.Aux s₁) := by
    have hSplit : K = (K - k₁) + k₁ := (Nat.sub_add_cancel (le_max_left k₁ k₂)).symm
    rw [hSplit, Function.iterate_add_apply, heq₁, hFix₁.iterate (K - k₁)]
  have hAtK₂ : (stepPair B.rule)^[K] (B.start, Block.fill B.Aux m) =
      (B.done, Block.fill B.Aux s₂) := by
    have hSplit : K = (K - k₂) + k₂ := (Nat.sub_add_cancel (le_max_right k₁ k₂)).symm
    rw [hSplit, Function.iterate_add_apply, heq₂, hFix₂.iterate (K - k₂)]
  have hFillEq : Block.fill B.Aux s₁ = Block.fill B.Aux s₂ :=
    (Prod.mk.inj (hAtK₁.symm.trans hAtK₂)).2
  funext i
  exact congrFun hFillEq (.inl i)

/-- Universal upper bound on `List.foldr (fun a acc => max acc (f a)) base`. -/
theorem foldr_max_le {α : Type*} (f : α → ℕ) (base M : ℕ) (xs : List α)
    (hbase : base ≤ M) (hxs : ∀ x ∈ xs, f x ≤ M) :
    xs.foldr (fun a acc => max acc (f a)) base ≤ M := by
  induction xs with
  | nil => exact hbase
  | cons a rest ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)), hxs a List.mem_cons_self⟩

/-- Universal upper bound on `List.sum` of a mapped list. -/
theorem list_map_sum_le {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hd := hB x List.mem_cons_self
    have tl := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Every tree has positive `TreeIO.width` (`≥ 1`). -/
theorem width_pos (t : T) : 1 ≤ width t := by
  cases t <;> simp only [TreeIO.nil_width, TreeIO.pair_width] <;> omega

theorem width_left_le (t : T) : width t.left ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => rw [TreeIO.pair_width]; change width a ≤ _; omega

theorem width_right_le (t : T) : width t.right ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => rw [TreeIO.pair_width]; change width b ≤ _; omega

private theorem bits_len_le_width (xs : List Bool) : xs.length ≤ width (.bits xs) := by
  induction xs with
  | nil => simp
  | cons b tl ih =>
    change tl.length + 1 ≤ width (.pair (.bit b) (.bits tl))
    rw [TreeIO.pair_width]
    omega

/-- Every encoded natural `num n` has `n.size ≤ width (num n)`. -/
theorem size_le_width_num (n : ℕ) : n.size ≤ width (num n) := by
  have h := bits_len_le_width (BitXHeap.encode n.size n)
  rw [BitXHeap.encode_length] at h
  exact h

/-- `TreeIO.cubic p` is monotone in its visits/gas bound. -/
theorem treeIO_cubic_mono (p : T) {a b : ℕ} (h : a ≤ b) :
    TreeIO.cubic p a ≤ TreeIO.cubic p b := by
  have hg : TreeIO.gas p a ≤ TreeIO.gas p b := by unfold TreeIO.gas; gcongr
  unfold TreeIO.cubic
  dsimp only
  unfold Arena.segmentCost Boot.price Arena.work Arena.tick Extract.price Arena.price
  gcongr

theorem walk_unit_mono (p : T) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Walk.unit p m₁ ≤ Walk.unit p m₂ := by
  have hCub := treeIO_cubic_mono p (show 600 * (m₁ + 1) ≤ 600 * (m₂ + 1) by omega)
  unfold Walk.unit
  omega

theorem walk_price_mono (p : T) {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    Walk.price p m₁ n₁ ≤ Walk.price p m₂ n₂ := by
  have hu := walk_unit_mono p hm
  have hMul1 := Nat.mul_le_mul hn (Nat.add_le_add_right hu 2)
  have hMul2 := Nat.mul_le_mul hn hm
  unfold Walk.price
  omega

theorem emits_fee_mono {α : Type} {f ctx : α → T} {w : α → ℕ} {g : α → List Cell} {next : α → T}
    (v : Emits f ctx w g next) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    v.fee m₁ ≤ v.fee m₂ :=
  Nat.add_le_add (Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.add_le_add_right hm 2) (BitYSeed.exp v)) 2) hm

open private packer from NarrowAllHitChronologyCm in
theorem hitChronology_price_mono {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    NarrowAllHitChronologyCm.price m₁ n₁ ≤ NarrowAllHitChronologyCm.price m₂ n₂ := by
  have hFee := emits_fee_mono packer hm
  have hu := walk_unit_mono packer.code hFee
  unfold NarrowAllHitChronologyCm.price
  exact Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add_right hu 2)) 1

/-- `FieldArchiveDecodeCm.archive xs` has length at least `xs.length` and bounds `(batch id xs).length`. -/
theorem archive_length_bounds (xs : List T) :
    xs.length ≤ (FieldArchiveDecodeCm.archive xs).length ∧
    (batch id xs).length ≤ 2 * (FieldArchiveDecodeCm.archive xs).length := by
  induction xs with
  | nil => simp [FieldArchiveDecodeCm.archive, batch]
  | cons x rest ih =>
    have hw : 1 ≤ (tape x).length := by rw [TreeIO.tape_len]; exact width_pos x
    dsimp only [FieldArchiveDecodeCm.archive, batch] at ih ⊢
    simp only [List.flatMap_cons, List.length_append, Packing.segment, id_eq,
      List.length_cons] at ih ⊢
    have hNil : ([] : List Cell).length = 0 := rfl
    omega

/-- Upper bound on `(FieldArchiveDecodeCm.archive xs).length` when every element has `width ≤ W`. -/
theorem archive_length_le_mul (xs : List T) (W : ℕ) (hW : ∀ x ∈ xs, width x ≤ W) :
    (FieldArchiveDecodeCm.archive xs).length ≤ xs.length * W := by
  induction xs with
  | nil => simp [FieldArchiveDecodeCm.archive]
  | cons x rest ih =>
    have hx : (tape x).length ≤ W := by rw [TreeIO.tape_len]; exact hW x List.mem_cons_self
    have htl := ih (fun y hy => hW y (List.mem_cons_of_mem _ hy))
    dsimp only [FieldArchiveDecodeCm.archive] at htl ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul] at htl ⊢
    omega

/-- Prefix-free injectivity of `TreeIO.tape`. -/
theorem tape_prefix_inj : ∀ (x y : T) (xs ys : List Cell),
    tape x ++ xs = tape y ++ ys → x = y ∧ xs = ys
  | .nil, .nil, xs, ys, h => by simpa [TreeIO.tape, TreeIO.word, bits] using h
  | .nil, .pair _ _, _, _, h => by simp [TreeIO.tape, TreeIO.word, bits] at h
  | .pair _ _, .nil, _, _, h => by simp [TreeIO.tape, TreeIO.word, bits] at h
  | .pair a b, .pair c d, xs, ys, h => by
    simp only [TreeIO.tape, TreeIO.word, bits, List.map_cons, List.map_append, List.cons_append,
      List.append_assoc, List.cons.injEq] at h
    obtain ⟨rfl, h1⟩ := tape_prefix_inj a c _ _ h.2
    obtain ⟨rfl, h2⟩ := tape_prefix_inj b d _ _ h1
    exact ⟨rfl, h2⟩

theorem archive_inj : ∀ (xs ys : List T),
    FieldArchiveDecodeCm.archive xs = FieldArchiveDecodeCm.archive ys → xs = ys
  | [], [], _ => rfl
  | [], y :: _, h => by cases y <;> simp [FieldArchiveDecodeCm.archive, TreeIO.tape, TreeIO.word, bits] at h
  | x :: _, [], h => by cases x <;> simp [FieldArchiveDecodeCm.archive, TreeIO.tape, TreeIO.word, bits] at h
  | x :: xs, y :: ys, h => by
    dsimp only [FieldArchiveDecodeCm.archive] at h
    simp only [List.flatMap_cons] at h
    obtain ⟨rfl, hTail⟩ := tape_prefix_inj x y _ _ h
    exact congrArg (x :: ·) (archive_inj xs ys hTail)

theorem segment_append_inj (x y : T) (xs ys : List Cell)
    (h : Packing.segment x ++ xs = Packing.segment y ++ ys) :
    x = y ∧ xs = ys := by
  simp only [Packing.segment, List.append_assoc, List.singleton_append] at h
  obtain ⟨rfl, hRest⟩ := tape_prefix_inj x y (.last :: xs) (.last :: ys) h
  exact ⟨rfl, (List.cons.inj hRest).2⟩

theorem batch_id_inj : ∀ (xs ys : List T), batch id xs = batch id ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [batch, Packing.segment] at h
  | _ :: _, [], h => by simp [batch, Packing.segment] at h
  | x :: xs, y :: ys, h => by
    dsimp only [batch] at h
    simp only [List.flatMap_cons, id_eq] at h
    obtain ⟨rfl, hTail⟩ := segment_append_inj x y _ _ h
    exact congrArg (x :: ·) (batch_id_inj xs ys hTail)

/-- Length and prime/exponent bit-size bounds from `width (BitYPrivate.factorsTree fs)`. -/
theorem factorsTree_len_le (fs : SmallPart.Factors) :
    fs.length ≤ width (BitYPrivate.factorsTree fs) := by
  induction fs with
  | nil => simp [BitYPrivate.factorsTree]
  | cons pe rest ih =>
    change rest.length + 1 ≤ width (.pair (.pair (num pe.1) (num pe.2)) (BitYPrivate.factorsTree rest))
    simp only [TreeIO.pair_width]
    omega

theorem factorsTree_mem_sizes_le (fs : SmallPart.Factors) {pe : ℕ × ℕ} (h : pe ∈ fs) :
    pe.1.size ≤ width (BitYPrivate.factorsTree fs) ∧
    pe.2.size ≤ width (BitYPrivate.factorsTree fs) := by
  induction fs with
  | nil => nomatch h
  | cons hd rest ih =>
    dsimp only [BitYPrivate.factorsTree]
    simp only [TreeIO.pair_width]
    rcases List.mem_cons.mp h with rfl | htl
    · have h1 := size_le_width_num pe.1
      have h2 := size_le_width_num pe.2
      omega
    · obtain ⟨h1, h2⟩ := ih htl
      omega

theorem bitFlagScan_factors_bits_le (fs : SmallPart.Factors) :
    (BitFlagScan.walk BitFlagScan.pair fs).bits ≤ 3 * width (BitYPrivate.factorsTree fs) + 1 := by
  induction fs with
  | nil =>
    change (0 : ℕ).size + 1 ≤ 3 * 1 + 1
    decide
  | cons pe rest ih =>
    have h1 := size_le_width_num pe.1
    have h2 := size_le_width_num pe.2
    have hpos1 := width_pos (num pe.1)
    have hpos2 := width_pos (num pe.2)
    change ((pe.1.size + 1) + (pe.2.size + 1) + 1) + (BitFlagScan.walk BitFlagScan.pair rest).bits + 1 ≤
      3 * width (.pair (.pair (num pe.1) (num pe.2)) (BitYPrivate.factorsTree rest)) + 1
    simp only [TreeIO.pair_width]
    omega

/-- All component bit-sizes and factor-list widths of an `Archive` bounded by `width a.tree`. -/
theorem archive_components_le (a : Archive) :
    a.field.size ≤ width a.tree ∧
    a.point.1.size ≤ width a.tree ∧
    a.point.2.size ≤ width a.tree ∧
    a.parent.size ≤ width a.tree ∧
    a.slope.size ≤ width a.tree ∧
    width (BitYPrivate.factorsTree a.rational.factors) ≤ width a.tree ∧
    width (BitYPrivate.factorsTree a.algebraic.factors) ≤ width a.tree ∧
    a.algebraic.factors.length ≤ width a.tree := by
  have hMeta : width a.metadata ≤ width a.tree := width_left_le a.tree
  have hFacs : width (.pair (BitYPrivate.factorsTree a.rational.factors)
      (BitYPrivate.factorsTree a.algebraic.factors)) ≤ width a.tree := width_right_le a.tree
  have hRat : width (BitYPrivate.factorsTree a.rational.factors) ≤ width a.tree :=
    (width_left_le _).trans hFacs
  have hAlg : width (BitYPrivate.factorsTree a.algebraic.factors) ≤ width a.tree :=
    (width_right_le _).trans hFacs
  have hFld := (size_le_width_num a.field).trans ((width_left_le a.metadata).trans hMeta)
  have hPtTree : width (BitYPublic.Floor.Rank.encode a.point) ≤ width a.metadata :=
    (width_left_le _).trans (width_right_le a.metadata)
  have hP1 := (size_le_width_num a.point.1).trans ((width_left_le _).trans (hPtTree.trans hMeta))
  have hP2 := (size_le_width_num a.point.2).trans ((width_right_le _).trans (hPtTree.trans hMeta))
  have hParSlp : width (.pair (num a.parent) (num a.slope)) ≤ width a.metadata :=
    (width_right_le _).trans ((width_right_le _).trans (width_right_le a.metadata))
  have hPar := (size_le_width_num a.parent).trans ((width_left_le _).trans (hParSlp.trans hMeta))
  have hSlp := (size_le_width_num a.slope).trans ((width_right_le _).trans (hParSlp.trans hMeta))
  exact ⟨hFld, hP1, hP2, hPar, hSlp, hRat, hAlg, (factorsTree_len_le _).trans hAlg⟩

/-! ### Section 2. Cubic Caps & `Rate` Bounds for `shiftBookFee` and `NarrowOddLedgerCommitCm.price` -/

/-- Constant structural overhead in `width (shiftedBook book)`. -/
@[expose] def shiftedBookBaseConst : ℕ :=
  width BitTape.Probe.Cache.choose + 2 * width BitTape.Probe.Cache.dispatch + 20

/-- Explicit `width (shiftedBook book)` bound linear in `width book`. -/
theorem width_shiftedBook_le (book : T) :
    width (shiftedBook book) ≤ 4 * width book + shiftedBookBaseConst := by
  have hsub1 : width book.left.left.right.left ≤ width book :=
    ((width_left_le _).trans (width_right_le _)).trans ((width_left_le _).trans (width_left_le _))
  have hsub2 : width book.left.left.right.right ≤ width book :=
    ((width_right_le _).trans (width_right_le _)).trans ((width_left_le _).trans (width_left_le _))
  have h1 : width (shiftedBook book) ≤
      3 * width book.left.left.right.left +
        width book.left.left.right.right + shiftedBookBaseConst := by
    simp only [NarrowOddHistoryCallbackCm.shiftedBook_eq, MixedProbeBooksCm.packet,
      BitTape.Probe.Cache.cons, TreeIO.pair_width, TreeIO.nil_width, shiftedBookBaseConst]
    omega
  omega

/-- Monotone cubic upper bound on `shiftBookFee book` avoiding `(TreeIO.each _).choose`! -/
@[expose] def shiftBookFeeCap (bookWidth : ℕ) : ℕ :=
  3 * bookWidth + 7 +
    TreeIO.cubic shiftBookProgram
      (40 * bookWidth + 40 * (4 * bookWidth + shiftedBookBaseConst) + 64 + 40)

theorem shiftBookFeeCap_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) :
    shiftBookFeeCap w₁ ≤ shiftBookFeeCap w₂ := by
  unfold shiftBookFeeCap
  have h1 : 40 * w₁ + 40 * (4 * w₁ + shiftedBookBaseConst) + 64 + 40 ≤
      40 * w₂ + 40 * (4 * w₂ + shiftedBookBaseConst) + 64 + 40 := by omega
  have h2 := treeIO_cubic_mono shiftBookProgram h1
  omega

theorem shiftBookFee_le_cap (book : T) {bookWidth : ℕ} (hw : width book ≤ bookWidth) :
    shiftBookFee book ≤ shiftBookFeeCap bookWidth := by
  have hShifted := (width_shiftedBook_le book).trans (by omega :
    4 * width book + shiftedBookBaseConst ≤ 4 * bookWidth + shiftedBookBaseConst)
  have hBill : TreeIO.bill shiftBookProgram book (shiftedBook book) true 64 ≤
      TreeIO.cubic shiftBookProgram
        (40 * bookWidth + 40 * (4 * bookWidth + shiftedBookBaseConst) + 64 + 40) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    omega
  unfold shiftBookFee shiftBookFeeCap
  rw [TreeIO.tape_len]
  omega

/-- `shiftBookFeeCap` has `Rate (3 * η)` whenever `bookWidth` has `Rate η` (e.g. `3 * 13/100 = 39/100`)! -/
theorem shiftBookFeeCap_rate {X : ℕ → Type} {η : ℝ} {bookWidth : Cost X}
    (hBook : Rate η bookWidth) :
    Rate (3 * η) (fun N x => shiftBookFeeCap (bookWidth N x)) := by
  let c := Rate.c (X := X)
  have hSign : 0 ≤ η := hBook.sign
  have h3Sign : 0 ≤ 3 * η := by linarith
  have hWiden : η ≤ 3 * η := by linarith
  have hGas : Rate η (fun N x =>
      40 * bookWidth N x + 40 * (4 * bookWidth N x + shiftedBookBaseConst) + 64 + 40) := by
    have hS : Rate η (fun N x => 4 * bookWidth N x + shiftedBookBaseConst) :=
      ((c 4).left hBook).add ((c shiftedBookBaseConst).widen hSign)
    exact ((((c 40).left hBook).add ((c 40).left hS)).add ((c 64).widen hSign)).add
      ((c 40).widen hSign)
  have hCub : Rate (3 * η) (fun N x =>
      TreeIO.cubic shiftBookProgram
        (40 * bookWidth N x + 40 * (4 * bookWidth N x + shiftedBookBaseConst) + 64 + 40)) :=
    (TreeIO.cubic_rate shiftBookProgram hGas).widen (by linarith)
  exact ((((c 3).left hBook).widen hWiden).add ((c 7).widen h3Sign)).add hCub

/-- Linear width bound on `Walk.cells cs` for any `cs : List Cell`. -/
theorem width_walk_cells_le (cs : List Cell) :
    width (Walk.cells cs) ≤ 12 * cs.length + 1 := by
  induction cs with
  | nil => simp [Walk.cells, TreeIO.nil_width]
  | cons c tl ih =>
    have hc : width (Walk.glyph c) ≤ 10 := by
      cases c with
      | bit b => cases b <;> decide
      | sep | mark | last => decide
    change width (.pair (Walk.glyph c) (Walk.cells tl)) ≤ 12 * (tl.length + 1) + 1
    rw [TreeIO.pair_width]
    omega

/-- Monotone cubic upper bound on one committed target slot's `NarrowOddTargetCommitQueueCm.fee`
(wrapping `NarrowOddLedgerCommitCm.price`), using `TreeIO.cubic` on BOTH `project` and
`NarrowOddCertificateSurveyCm.program` (zero `(TreeIO.each _).choose`!). -/
def commitSlotFeeCap (certWidth bookWidth displayLen surveyVisits : ℕ) : ℕ :=
  2 * certWidth + 14 +
    TreeIO.cubic project (40 * (certWidth + 3) + 40 * (certWidth + 1) + 6 + 40) +
    (6 * certWidth + 3 * (4 * bookWidth + shiftedBookBaseConst) + 30 +
      TreeIO.cubic NarrowOddCertificateSurveyCm.program
        (40 * (certWidth + (4 * bookWidth + shiftedBookBaseConst) + 1) +
          40 * ((12 * displayLen + 1) + 2) + surveyVisits + 40) +
      12 * displayLen)

theorem commitSlotFeeCap_mono {c₁ c₂ b₁ b₂ d₁ d₂ v₁ v₂ : ℕ}
    (hc : c₁ ≤ c₂) (hb : b₁ ≤ b₂) (hd : d₁ ≤ d₂) (hv : v₁ ≤ v₂) :
    commitSlotFeeCap c₁ b₁ d₁ v₁ ≤ commitSlotFeeCap c₂ b₂ d₂ v₂ := by
  unfold commitSlotFeeCap
  have hCub1 := treeIO_cubic_mono NarrowOddCertificateSurveyCm.program
    (show 40 * (c₁ + (4 * b₁ + shiftedBookBaseConst) + 1) + 40 * ((12 * d₁ + 1) + 2) + v₁ + 40 ≤
        40 * (c₂ + (4 * b₂ + shiftedBookBaseConst) + 1) + 40 * ((12 * d₂ + 1) + 2) + v₂ + 40 by omega)
  have hCub2 := treeIO_cubic_mono project
    (show 40 * (c₁ + 3) + 40 * (c₁ + 1) + 6 + 40 ≤ 40 * (c₂ + 3) + 40 * (c₂ + 1) + 6 + 40 by omega)
  omega

/-- Every hit slot `(source, bulk, xs)` committed against `shiftedBook book` costs at most
`commitSlotFeeCap` whenever `width (record c) ≤ certWidth`, `width book ≤ bookWidth`,
`(display xs).length ≤ displayLen`, and `NarrowOddCertificateSurveyCm.visits xs ≤ surveyVisits`! -/
theorem hit_slot_fee_le_cap (c : Certificate) (book : T)
    (xs : List NarrowOddCertificateSurveyCm.Item)
    {certWidth bookWidth displayLen surveyVisits : ℕ}
    (hCert : width (record c) ≤ certWidth)
    (hBook : width book ≤ bookWidth)
    (hDisp : (NarrowOddCertificateSurveyCm.display xs).length ≤ displayLen)
    (hVis : NarrowOddCertificateSurveyCm.visits xs ≤ surveyVisits) :
    NarrowOddTargetCommitQueueCm.fee (record c)
      (NarrowOddLedgerCommitCm.price c (shiftedBook book) xs) ≤
    commitSlotFeeCap certWidth bookWidth displayLen surveyVisits := by
  have hSBook : width (shiftedBook book) ≤ 4 * bookWidth + shiftedBookBaseConst :=
    (width_shiftedBook_le book).trans (by omega)
  have hCells : width (Walk.cells (NarrowOddCertificateSurveyCm.display xs)) ≤ 12 * displayLen + 1 :=
    (width_walk_cells_le _).trans (by omega)
  have hSurvBill : TreeIO.bill NarrowOddCertificateSurveyCm.program
      (.pair (record c) (shiftedBook book))
      (.pair (Walk.cells (NarrowOddCertificateSurveyCm.display xs)) .nil)
      false (NarrowOddCertificateSurveyCm.visits xs) ≤
      TreeIO.cubic NarrowOddCertificateSurveyCm.program
        (40 * (certWidth + (4 * bookWidth + shiftedBookBaseConst) + 1) +
          40 * ((12 * displayLen + 1) + 2) + surveyVisits + 40) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    simp only [TreeIO.pair_width, TreeIO.nil_width]
    omega
  have hProjBill : TreeIO.bill project (.pair (record c) .nil) (record c) false 6 ≤
      TreeIO.cubic project (40 * (certWidth + 3) + 40 * (certWidth + 1) + 6 + 40) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    simp only [TreeIO.pair_width, TreeIO.nil_width]
    omega
  have hPrice : NarrowOddLedgerCommitCm.price c (shiftedBook book) xs ≤
      6 * certWidth + 3 * (4 * bookWidth + shiftedBookBaseConst) + 30 +
        TreeIO.cubic NarrowOddCertificateSurveyCm.program
          (40 * (certWidth + (4 * bookWidth + shiftedBookBaseConst) + 1) +
            40 * ((12 * displayLen + 1) + 2) + surveyVisits + 40) +
        12 * displayLen := by
    unfold NarrowOddLedgerCommitCm.price TreeTapePairCm.fee
    omega
  have hRet : (if NarrowOddTargetCommitQueueCm.retained (record c) then 3 else 2) ≤ 3 := by
    split <;> decide
  unfold NarrowOddTargetCommitQueueCm.fee commitSlotFeeCap
  omega

private theorem miss_slot_arith (a b r c w1 w2 w3 : ℕ) (hab : a ≤ b) (hr : r ≤ 3) :
    1 + 1 + (2 * 1 + 2) + 1 + a + 1 + 1 + 1 + 5 + 1 + r ≤
      (2 * c + 14 + b + (6 * c + 3 * w1 + 30 + w2 + w3)) + 20 := by
  omega

/-- Every miss slot (`.nil`, work `5`) also costs at most `commitSlotFeeCap + 20`. -/
theorem miss_slot_fee_le_cap (certWidth bookWidth displayLen surveyVisits : ℕ) :
    NarrowOddTargetCommitQueueCm.fee T.nil 5 ≤
      commitSlotFeeCap certWidth bookWidth displayLen surveyVisits + 20 := by
  have hProjNil : TreeIO.bill project (.pair T.nil .nil) T.nil false 6 ≤
      TreeIO.cubic project (40 * (certWidth + 3) + 40 * (certWidth + 1) + 6 + 40) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    have h1 : width (T.pair T.nil .nil) = 3 := rfl
    have h2 : width T.nil = 1 := rfl
    rw [h1, h2]
    omega
  have hRet : (if NarrowOddTargetCommitQueueCm.retained T.nil then 3 else 2) ≤ 3 := by
    split
    · exact le_rfl
    · exact Nat.le_succ 2
  unfold NarrowOddTargetCommitQueueCm.fee commitSlotFeeCap
  rw [TreeIO.nil_width]
  exact miss_slot_arith _ _ _ _ _ _ _ hProjNil hRet

/-- `commitSlotFeeCap` has `Rate (3 * η_max)` whenever `certWidth` and `displayLen` have `Rate 0`,
`bookWidth` has `Rate η_b`, `surveyVisits` has `Rate η_v`, and `max η_b η_v ≤ η_max`! -/
theorem commitSlotFeeCap_rate {X : ℕ → Type} {η_b η_v η_max : ℝ}
    {certWidth bookWidth displayLen surveyVisits : Cost X}
    (hCert : Rate 0 certWidth)
    (hBook : Rate η_b bookWidth)
    (hDisp : Rate 0 displayLen)
    (hVis : Rate η_v surveyVisits)
    (hbLe : η_b ≤ η_max) (hvLe : η_v ≤ η_max) :
    Rate (3 * η_max) (fun N x =>
      commitSlotFeeCap (certWidth N x) (bookWidth N x) (displayLen N x) (surveyVisits N x)) := by
  let c := Rate.c (X := X)
  have hMaxSign : 0 ≤ η_max := le_trans hBook.sign hbLe
  have h3Sign : 0 ≤ 3 * η_max := by linarith
  have hBookM : Rate η_max bookWidth := hBook.widen hbLe
  have hVisM : Rate η_max surveyVisits := hVis.widen hvLe
  have hCertM : Rate η_max certWidth := hCert.widen hMaxSign
  have hDispM : Rate η_max displayLen := hDisp.widen hMaxSign
  have hSBook : Rate η_max (fun N x => 4 * bookWidth N x + shiftedBookBaseConst) :=
    ((c 4).left hBookM).add ((c shiftedBookBaseConst).widen hMaxSign)
  have hSurvIn : Rate η_max (fun N x =>
      certWidth N x + (4 * bookWidth N x + shiftedBookBaseConst) + 1) :=
    (hCertM.add hSBook).add ((c 1).widen hMaxSign)
  have hSurvOut : Rate η_max (fun N x => (12 * displayLen N x + 1) + 2) :=
    (((c 12).left hDispM).add ((c 1).widen hMaxSign)).add ((c 2).widen hMaxSign)
  have hSurvGas : Rate η_max (fun N x =>
      40 * (certWidth N x + (4 * bookWidth N x + shiftedBookBaseConst) + 1) +
        40 * ((12 * displayLen N x + 1) + 2) + surveyVisits N x + 40) :=
    ((((c 40).left hSurvIn).add ((c 40).left hSurvOut)).add hVisM).add ((c 40).widen hMaxSign)
  have hSurvCub : Rate (3 * η_max) (fun N x =>
      TreeIO.cubic NarrowOddCertificateSurveyCm.program
        (40 * (certWidth N x + (4 * bookWidth N x + shiftedBookBaseConst) + 1) +
          40 * ((12 * displayLen N x + 1) + 2) + surveyVisits N x + 40)) :=
    (TreeIO.cubic_rate NarrowOddCertificateSurveyCm.program hSurvGas).widen (by linarith)
  have hProjGas : Rate 0 (fun N x => 40 * (certWidth N x + 3) + 40 * (certWidth N x + 1) + 6 + 40) :=
    ((((c 40).left (hCert.add (c 3))).add ((c 40).left (hCert.add (c 1)))).add (c 6)).add (c 40)
  have hProjCub0 : Rate 0 (fun N x =>
      TreeIO.cubic project (40 * (certWidth N x + 3) + 40 * (certWidth N x + 1) + 6 + 40)) :=
    (TreeIO.cubic_rate project hProjGas).widen (by linarith)
  have hLedger : Rate (3 * η_max) (fun N x =>
      6 * certWidth N x + 3 * (4 * bookWidth N x + shiftedBookBaseConst) + 30 +
        TreeIO.cubic NarrowOddCertificateSurveyCm.program
          (40 * (certWidth N x + (4 * bookWidth N x + shiftedBookBaseConst) + 1) +
            40 * ((12 * displayLen N x + 1) + 2) + surveyVisits N x + 40) +
        12 * displayLen N x) :=
    ((((((c 6).left hCertM).add ((c 3).left hSBook)).add ((c 30).widen hMaxSign)).widen
      (by linarith)).add hSurvCub).add (((c 12).left hDispM).widen (by linarith))
  exact (((((c 2).left hCert).add (c 14)).add hProjCub0).widen h3Sign).add hLedger

/-- Bound `NarrowOddCertificateSurveyCm.visits xs` from `xs.length ≤ maxItems`, per-item `oneFee ≤ oneFeeCap`,
and per-item `width (CorrectedArchiveFrameCm.frame it.job) ≤ frameWidthCap`. -/
@[expose] def slotSurveyVisitsCap (maxItems oneFeeCap frameWidthCap : ℕ) : ℕ :=
  maxItems * (oneFeeCap + 48 * (frameWidthCap + 2) + 50) + 23

theorem slotSurveyVisitsCap_mono {m₁ m₂ f₁ f₂ w₁ w₂ : ℕ}
    (hm : m₁ ≤ m₂) (hf : f₁ ≤ f₂) (hw : w₁ ≤ w₂) :
    slotSurveyVisitsCap m₁ f₁ w₁ ≤ slotSurveyVisitsCap m₂ f₂ w₂ := by
  unfold slotSurveyVisitsCap
  have h1 : f₁ + 48 * (w₁ + 2) + 50 ≤ f₂ + 48 * (w₂ + 2) + 50 := by omega
  exact Nat.add_le_add_right (Nat.mul_le_mul hm h1) 23

theorem survey_visits_le_cap (xs : List NarrowOddCertificateSurveyCm.Item)
    {maxItems oneFeeCap frameWidthCap : ℕ}
    (hLen : xs.length ≤ maxItems)
    (hOne : ∀ it ∈ xs, NarrowOddCertificateSurveyCm.oneFee it ≤ oneFeeCap)
    (hFrm : ∀ it ∈ xs, width (CorrectedArchiveFrameCm.frame it.job) ≤ frameWidthCap) :
    NarrowOddCertificateSurveyCm.visits xs ≤
      slotSurveyVisitsCap maxItems oneFeeCap frameWidthCap := by
  have hList : NarrowOddCertificateSurveyCm.listFee xs ≤
      xs.length * (oneFeeCap + 48 * (frameWidthCap + 2) + 50) + 5 := by
    clear hLen
    induction xs with
    | nil => simp [NarrowOddCertificateSurveyCm.listFee]
    | cons x tl ih =>
      have hx := hOne x List.mem_cons_self
      have hfw : (Packing.segment (CorrectedArchiveFrameCm.frame x.job)).length ≤ frameWidthCap + 1 := by
        simp only [Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len]
        have := hFrm x List.mem_cons_self
        omega
      have htl := ih (fun y hy => hOne y (List.mem_cons_of_mem _ hy))
        (fun y hy => hFrm y (List.mem_cons_of_mem _ hy))
      dsimp only [NarrowOddCertificateSurveyCm.listFee]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hMul := Nat.mul_le_mul_right (oneFeeCap + 48 * (frameWidthCap + 2) + 50) hLen
  unfold NarrowOddCertificateSurveyCm.visits slotSurveyVisitsCap
  omega

theorem survey_display_len_le (xs : List NarrowOddCertificateSurveyCm.Item)
    {maxItems frameWidthCap : ℕ}
    (hLen : xs.length ≤ maxItems)
    (hFrm : ∀ it ∈ xs, width (CorrectedArchiveFrameCm.frame it.job) ≤ frameWidthCap) :
    (NarrowOddCertificateSurveyCm.display xs).length ≤ maxItems * (frameWidthCap + 1) := by
  have h1 : (NarrowOddCertificateSurveyCm.display xs).length ≤ xs.length * (frameWidthCap + 1) := by
    clear hLen
    induction xs with
    | nil => simp [NarrowOddCertificateSurveyCm.display, NarrowOddCertificateSurveyCm.rows,
        CorrectedArchiveLedgerAppendCm.stream, batch]
    | cons x tl ih =>
      have hfw := hFrm x List.mem_cons_self
      have htl := ih (fun y hy => hFrm y (List.mem_cons_of_mem _ hy))
      have hCons : NarrowOddCertificateSurveyCm.display (x :: tl) =
          Packing.segment (CorrectedArchiveFrameCm.frame x.job) ++
            NarrowOddCertificateSurveyCm.display tl := by
        simp only [NarrowOddCertificateSurveyCm.display, NarrowOddCertificateSurveyCm.rows,
          CorrectedArchiveLedgerAppendCm.stream, batch, List.map_cons, List.flatMap_cons,
          NarrowOddCertificateSurveyCm.Item.row,
          CorrectedArchiveFrameCm.survey_input x.job x.bound x.fit]
      rw [hCons, List.length_append, List.length_cons, Nat.succ_mul]
      simp only [Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len]
      omega
  exact h1.trans (Nat.mul_le_mul_right _ hLen)

/-! ### Section 3. Automatic `Rate 0` Decoded Archive Room (`decodedArchiveRoom`) & Per-Item Caps -/

/-- Coin-independent `Rate 0` upper bound on `width r.archive.tree` for every request `r`
decoded from any `NarrowOrderedGroupReaderCm.reader` pass at trial limit `L`! -/
@[expose] def decodedArchiveRoom (N L : ℕ) : ℕ :=
  BandCandidateCm.jobWidth N L + NarrowRationalCarrierWidthCm.room N L +
    Trial.fs (3 * N.size + 1) + 3

theorem decodedArchiveRoom_mono (N : ℕ) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    decodedArchiveRoom N L₁ ≤ decodedArchiveRoom N L₂ := by
  have hRaw : BitYSource.Rank.Request.pointCap true L₁ ≤ BitYSource.Rank.Request.pointCap true L₂ := by
    unfold BitYSource.Rank.Request.pointCap BitYSource.Rank.Request.maxJob; gcongr
  have hAlg : BitYSource.Rank.Request.pointCap false L₁ ≤ BitYSource.Rank.Request.pointCap false L₂ := by
    unfold BitYSource.Rank.Request.pointCap BitYSource.Rank.Request.maxJob; gcongr
  have hJob : BandCandidateCm.jobWidth N L₁ ≤ BandCandidateCm.jobWidth N L₂ := by
    unfold BandCandidateCm.jobWidth; gcongr
  have hCar := NarrowUniformCarrierFareCm.retained_room_mono N h
  unfold decodedArchiveRoom
  omega

theorem decodedArchiveRoom_rate {X : ℕ → Type} {L : Cost X} (hL : Rate 0 L) :
    Rate 0 (fun N x => decodedArchiveRoom N (L N x)) := by
  let c := Rate.c (X := X)
  have hJob := job_rate hL
  have hCar := NarrowUniformCarrierRateCm.retainedRoom_rate hL
  have hFs := fs_rate (((c 3).left Rate.bits).add (c 1))
  exact ((hJob.add hCar).add hFs).add (c 3)

private theorem scan_trees_width {N : ℕ} {e : T} {R : BitYSource.Rank.Request N}
    {rs : List (NarrowCensusFieldsScreenCm.Carrier R)}
    {f : NarrowCensusFieldsScreenCm.Field e R} {ys : List T} {w : Stream} {bits : List Bool}
    {rh : RiemannHypothesis} {cg : CharacterAbel.GRH} {L : ℕ}
    (hFLim : f.limit ≤ L)
    (hCarW : ∀ c ∈ rs, width c.tree ≤ NarrowRationalCarrierWidthCm.room N L)
    (scan : NarrowGroupedStripAlgebraicTranscriptCm.Scan f rh cg rs ys w bits) :
    ∀ y ∈ ys, width y ≤ decodedArchiveRoom N L := by
  induction scan with
  | done _ => intro y hy; nomatch hy
  | @next c cs tailYs a w' used left after read cov rest ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | htl
    · have hProper : BitYSource.Point.proper N a :=
        BitYSource.Point.report_ok rh cg
          (NarrowGroupedStripAlgebraicTranscriptCm.job f c).fast N
          (NarrowGroupedStripAlgebraicTranscriptCm.job f c).base
          (NarrowGroupedStripAlgebraicTranscriptCm.job f c).cutoff
          (NarrowGroupedStripAlgebraicTranscriptCm.job f c).cofactor a (used ++ left) left read
      have hRank : c.ordinal.size ≤ BitYSource.Rank.width f.request.s :=
        f.sameStrip.symm ▸ c.width
      have hMeta : width (BandCandidateCm.metadata false f.id f.request c.ordinal) ≤
          BandCandidateCm.jobWidth N L := by
        have h1 := NarrowUniformCarrierWidthCm.metadata_width false f.ready hRank
        have hRaw : BitYSource.Rank.Request.pointCap true f.limit ≤
            BitYSource.Rank.Request.pointCap true L := by
          unfold BitYSource.Rank.Request.pointCap BitYSource.Rank.Request.maxJob; gcongr
        have hAlg : BitYSource.Rank.Request.pointCap false f.limit ≤
            BitYSource.Rank.Request.pointCap false L := by
          unfold BitYSource.Rank.Request.pointCap BitYSource.Rank.Request.maxJob; gcongr
        have h2 : BandCandidateCm.jobWidth N f.limit ≤ BandCandidateCm.jobWidth N L := by
          unfold BandCandidateCm.jobWidth; gcongr
        exact h1.trans h2
      have hRatTree : width (BitYPrivate.factorsTree c.rational.factors) ≤
          NarrowRationalCarrierWidthCm.room N L :=
        (width_left_le (ScreenReport.output c.rational)).trans
          (((width_right_le c.tree.right).trans (width_right_le c.tree)).trans
            (hCarW c List.mem_cons_self))
      have hAlgTree : width (BitYPrivate.factorsTree a.factors) ≤ Trial.fs (3 * N.size + 1) := by
        have h1 := Trial.factors_size hProper.1
        rwa [← Trial.factors] at h1
      unfold NarrowCensusFieldsScreenCm.reply decodedArchiveRoom
      split
      · unfold BandCandidateArchiveCm.row
        simp only [TreeIO.pair_width]
        omega
      · rw [TreeIO.nil_width]
        omega
    · exact ih (fun d hd => hCarW d (List.mem_cons_of_mem _ hd)) y htl

private theorem batch_trees_width {N : ℕ} {e : T} {R : BitYSource.Rank.Request N}
    {rs : List (NarrowCensusFieldsScreenCm.Carrier R)}
    {fs : List (NarrowCensusFieldsScreenCm.Field e R)} {yss : List (List T)}
    {w : Stream} {bits : List Bool} {rh : RiemannHypothesis} {cg : CharacterAbel.GRH} {L : ℕ}
    (hFLims : ∀ f ∈ fs, f.limit ≤ L)
    (hCarW : ∀ c ∈ rs, width c.tree ≤ NarrowRationalCarrierWidthCm.room N L)
    (batchRead : NarrowGroupedStripBatchCm.Read e R rs rh cg fs yss w bits) :
    ∀ y ∈ yss.flatten.reverse, width y ≤ decodedArchiveRoom N L := by
  have hFlat : ∀ y ∈ yss.flatten, width y ≤ decodedArchiveRoom N L := by
    induction batchRead with
    | done _ => intro y hy; simp at hy
    | @next f rest ys groups w' used later pass tail ih =>
      intro y hy
      simp only [List.flatten_cons, List.mem_append] at hy
      rcases hy with hHd | hTl
      · exact scan_trees_width (hFLims f List.mem_cons_self) hCarW pass y hHd
      · exact ih (fun g hg => hFLims g (List.mem_cons_of_mem _ hg)) y hTl
  intro y hy
  exact hFlat y (List.mem_reverse.mp hy)

/-- Sized refinement of `decode_ordered_reader`: in addition to `out = archive (rs.map raw)`,
proves that `out.length` (and hence `rs.length` and `(rs.filterMap id).length`) is bounded by
`NarrowOrderedGroupDepthCm.allowance`, AND every decoded `r ∈ rs.filterMap id` satisfies
`width r.archive.tree ≤ decodedArchiveRoom N L`! -/
theorem decode_ordered_reader_sized
    {N nGrp m lo hi yCut YCut hHeight par vSpan cap L C rawRoom maxFields : ℕ}
    {acc : List (Accepted nGrp)} {bulk : Bool} {rh : RiemannHypothesis} {cg : CharacterAbel.GRH}
    (plans : List (@Plan N NarrowPacketGroupedPassCm.entry cap L C rawRoom))
    (hFieldsLe : (joined (plans.map Plan.group)).length ≤ maxFields)
    (hFProps : ∀ p ∈ plans, ∀ f ∈ p.ready.fields,
      2 ≤ f.id ∧ f.id ≤ m + 2 ∧ f.request.params.y = yCut ∧ f.request.params.Y = YCut ∧
      f.request.s.M = hHeight ∧ f.request.s.q = par ∧ f.request.s.V = vSpan ∧
      0 < f.request.s.q ∧ f.request.s.slope < f.request.s.q ∧
      ∃ hIdx : f.id - 2 < acc.length,
        f.request.s.Q = (acc[f.id - 2]'hIdx).Q ∧
        f.request.s.r = (acc[f.id - 2]'hIdx).r ∧
        ∀ v, FieldIncidences.norm f.request.F v = FieldIncidences.norm (acc[f.id - 2]'hIdx).field v)
    (hHeadY : ∀ p ∈ plans, p.group.head.request.params.y = yCut)
    {fair : Stream} {word tail : List Bool} {out : List Cell}
    (hCov : Draw.Covers fair 0 word)
    (hRead : (NarrowOrderedGroupReaderCm.reader rh cg bulk plans).read word = some (out, tail)) :
    let rs := Wave3GConcreteGoldenNarrowPlanBridgeCm.canonShellList (N := N) acc m lo hi yCut YCut
      par vSpan (maxFields * cap) bulk out
    let allow := NarrowOrderedGroupDepthCm.allowance
      NarrowPacketGroupedPassCm.entry bulk N L C cap rawRoom
      plans.length (joined (plans.map Plan.group)).length
    out.length ≤ allow ∧
    rs.length ≤ allow ∧
    (batch NarrowShellRequestFramesCm.raw rs).length ≤ 2 * allow ∧
    (rs.filterMap id).length ≤ allow ∧
    (∀ y ∈ rs.map NarrowShellRequestFramesCm.raw, width y ≤ decodedArchiveRoom N L) ∧
    (∀ r ∈ rs.filterMap id, width r.archive.tree ≤ decodedArchiveRoom N L) := by
  intro rs allow
  have hDec := Wave3GConcreteGoldenNarrowPlanBridgeCm.decode_ordered_reader (lo := lo) (hi := hi)
    plans hFieldsLe hFProps hHeadY hCov hRead
  change out = FieldArchiveDecodeCm.archive (rs.map NarrowShellRequestFramesCm.raw) ∧ _ at hDec
  obtain ⟨usedQ, qWork, hWordQ, hQRun, hFairQ, hQBill⟩ :=
    NarrowOrderedGroupDepthCm.mounted (prior := []) hCov hRead
  have hTapeOut := draw_block_exec_tape_len_le _ hQRun NarrowGroupQueueCm.output
  have hStartEmpty : NarrowGroupQueueCm.start (requests cap (plans.map Plan.group)) []
      NarrowGroupQueueCm.output = [] := rfl
  have hEndOut : NarrowGroupQueueCm.start [] (out ++ []) NarrowGroupQueueCm.output = out := by
    change out ++ [] = out; exact List.append_nil out
  rw [hStartEmpty, hEndOut, List.length_nil, Nat.zero_add] at hTapeOut
  have hOutLe : out.length ≤ allow := hTapeOut.trans hQBill
  have ⟨hArchLen1, hArchLen2⟩ := archive_length_bounds (rs.map NarrowShellRequestFramesCm.raw)
  rw [← hDec.1, List.length_map] at hArchLen1
  rw [← hDec.1, show batch id (rs.map NarrowShellRequestFramesCm.raw) =
      batch NarrowShellRequestFramesCm.raw rs by simp [batch, List.flatMap_map]] at hArchLen2
  have hRsLen : rs.length ≤ allow := hArchLen1.trans hOutLe
  have hFiltLen : (rs.filterMap id).length ≤ allow := (List.length_filterMap_le _ _).trans hRsLen
  have hExTrees : ∃ ts : List T, out = FieldArchiveDecodeCm.archive ts ∧
      ∀ y ∈ ts, width y ≤ decodedArchiveRoom N L := by
    clear hDec hQRun hQBill hTapeOut hOutLe hArchLen1 hArchLen2 hRsLen hFiltLen rs allow
      hFieldsLe hFProps hHeadY hStartEmpty hEndOut qWork usedQ hWordQ hFairQ
    induction plans generalizing fair word tail out with
    | nil =>
      simp only [NarrowOrderedGroupReaderCm.reader, Reader.read, Option.some.injEq,
        Prod.mk.injEq] at hRead
      obtain ⟨rfl, rfl⟩ := hRead
      exact ⟨[], rfl, by intro y hy; nomatch hy⟩
    | cons a rest ih =>
      simp only [NarrowOrderedGroupReaderCm.reader, FairCursorLaw.mapped, Reader.execute_bind] at hRead
      cases hOne : (NarrowOneGroupReaderCm.reader a.ready rh cg bulk).read word with
      | none => simp [hOne] at hRead
      | some p1 =>
        obtain ⟨ys, next⟩ := p1
        simp only [hOne] at hRead
        cases hRest : (NarrowOrderedGroupReaderCm.reader rh cg bulk rest).read next with
        | none => simp [hRest] at hRead
        | some p2 =>
          obtain ⟨tailOut, finish⟩ := p2
          simp only [hRest, Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
          obtain ⟨rfl, rfl⟩ := hRead
          have hOne' := hOne
          simp only [NarrowOneGroupReaderCm.reader, Reader.execute_bind] at hOne'
          cases hRat : (NarrowRationalReaderReachedCm.census rh cg a.group.head.request bulk
              a.ready.field 0 (NarrowCarrierRankWalkCm.fuel a.group.head.request.s)).read word with
          | none => simp [hRat] at hOne'
          | some pRat =>
            obtain ⟨answers, afterRat⟩ := pRat
            simp only [hRat] at hOne'
            obtain ⟨first, hWordEq, hLen, hActual⟩ := NarrowRationalReaderReachedCm.observed (by simp) hRat
            rw [hWordEq] at hCov
            obtain ⟨_, hCov2⟩ := Draw.covers_append.mp hCov
            have hAfterRat : Draw.Covers (Fair.drop first.length fair) 0 afterRat :=
              (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero, Nat.zero_add] using hCov2)
            have hScan := NarrowPaidRationalCensusCm.full a.ready.ready a.ready.stock a.ready.counts
              a.ready.slots hLen hActual
            have hChecked := (NarrowGroupedStripRationalTranscriptCm.Scan.project a.ready.ready hScan).2
            simp only [NarrowOneGroupReaderCm.finish, dite_eq_left hChecked] at hOne'
            obtain ⟨last, hNextEq, hBatch⟩ := NarrowAlgebraicReaderReachedCm.batch_reached hAfterRat hOne'
            have hCarriersEq : (NarrowOneGroupReaderCm.carriers hChecked cap).map
                NarrowCensusFieldsScreenCm.Carrier.tree =
                NarrowCensusFieldMountCm.entries 0 (NarrowGroupedStripClipCm.clip cap answers) :=
              (NarrowGroupedStripCarriersCm.receipt
                (NarrowGroupedStripClipCm.typed
                  (NarrowGroupedStripRationalSoundCm.encoded hChecked) cap)).choose_spec.1
            have hReadyOk : Trial.Ok NarrowPacketGroupedPassCm.entry
                (.pair (num a.ready.field) a.ready.context) a.group.head.request L :=
              a.ready.same ▸ a.ready.ready
            have hCarW := NarrowRationalCarrierWidthCm.reached_carriers rh cg hReadyOk
              hChecked (NarrowOneGroupReaderCm.carriers hChecked cap) hCarriersEq
            have hHdW := batch_trees_width (fun f hf => (a.ready.widths f hf).1) hCarW hBatch
            have hNextCov : Draw.Covers (Fair.drop (first ++ last).length fair) 0 next := by
              rw [hNextEq] at hAfterRat
              have h2 := (Draw.covers_append.mp hAfterRat).2
              rw [List.length_append]
              exact (Fair.covers_drop _ _ _ _).mpr (by
                have h3 := (Fair.covers_drop _ _ _ _).mp h2
                simpa only [Nat.add_zero, Nat.zero_add, Nat.add_assoc] using h3)
            obtain ⟨tlTrees, hTlEq, hTlW⟩ := ih hNextCov hRest
            refine ⟨tlTrees ++ ys.flatten.reverse, ?_, ?_⟩
            · rw [hTlEq]
              simp only [FieldArchiveDecodeCm.archive, NarrowCensusFieldsCm.archives, List.flatMap_append]
            · intro y hy
              rcases List.mem_append.mp hy with h1 | h2
              · exact hTlW y h1
              · exact hHdW y h2
  obtain ⟨ts, hTsEq, hTsW⟩ := hExTrees
  have hMapEq : rs.map NarrowShellRequestFramesCm.raw = ts := archive_inj _ _ (hDec.1.symm.trans hTsEq)
  have hRawW : ∀ y ∈ rs.map NarrowShellRequestFramesCm.raw, width y ≤ decodedArchiveRoom N L := by
    rw [hMapEq]; exact hTsW
  refine ⟨hOutLe, hRsLen, hArchLen2.trans (Nat.mul_le_mul_left 2 hOutLe), hFiltLen, hRawW, ?_⟩
  intro r hr
  obtain ⟨o, ho, hId⟩ := List.mem_filterMap.mp hr
  cases o with
  | none => simp at hId
  | some r' =>
    simp only [id_eq, Option.some.injEq] at hId; subst r'
    exact hRawW r.archive.tree (List.mem_map_of_mem (f := NarrowShellRequestFramesCm.raw) ho)

/-! ### Section 4A. Automatic `Rate 0` Per-Item Room Majorants & Bounded Source-Queue Trace -/

theorem arith_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) :
    BitYReconstructEncounter.arith w₁ ≤ BitYReconstructEncounter.arith w₂ := by
  unfold BitYReconstructEncounter.arith
  gcongr

theorem arith_rate {X : ℕ → Type} {w : Cost X} (hw : Rate 0 w) :
    Rate 0 (fun N x => BitYReconstructEncounter.arith (w N x)) := by
  let c := Rate.c (X := X)
  have h2 := hw.add (c 2)
  exact ((h2.left (((c 64).left h2).add (c 60))).add ((c 500).left hw)).add (c 1000)

/-- Component bit-sizes and `encodeFee` bound from `BulkMarkedDictionaryCm.key l < 2 ^ w`. -/
theorem label_sizes_of_key_lt {l : Label} {w : ℕ} (hk : BulkMarkedDictionaryCm.key l < 2 ^ w) :
    l.field.size ≤ w ∧
    l.prime.size ≤ w ∧
    l.slope.size ≤ w ∧
    (Nat.pair l.prime l.slope).size ≤ w ∧
    BulkMarkedDictionaryCm.room l ≤ 4 * w ∧
    ∀ v : ℕ, BulkMarkedDictionaryCm.encodeFee l v ≤
      36 * v + 90 + 5 * BitYReconstructEncounter.arith (4 * w) := by
  have hF : l.field < 2 ^ w := (Nat.left_le_pair _ _).trans_lt hk
  have hPS : Nat.pair l.prime l.slope < 2 ^ w := (Nat.right_le_pair _ _).trans_lt hk
  have hP : l.prime < 2 ^ w := (Nat.left_le_pair _ _).trans_lt hPS
  have hS : l.slope < 2 ^ w := (Nat.right_le_pair _ _).trans_lt hPS
  have sF := Nat.size_le.mpr hF
  have sPS := Nat.size_le.mpr hPS
  have sP := Nat.size_le.mpr hP
  have sS := Nat.size_le.mpr hS
  have hRoom : BulkMarkedDictionaryCm.room l ≤ 4 * w := by
    unfold BulkMarkedDictionaryCm.room; omega
  refine ⟨sF, sP, sS, sPS, hRoom, fun v => ?_⟩
  have hAr := arith_mono hRoom
  unfold BulkMarkedDictionaryCm.encodeFee
  omega

/-- Upper bound on `width (BandShellRequestsCm.input r)` when `width r.archive.tree ≤ A`. -/
@[expose] def shellInputWidthCap (A loSize hiSize : ℕ) : ℕ :=
  A + 4 * loSize + 4 * hiSize + 4

/-- Upper bound on `BandShellRequestsCm.room r` when `width r.archive.tree ≤ A`. -/
@[expose] def shellBasicRoomCap (A loSize hiSize : ℕ) : ℕ :=
  6 * A + loSize + hiSize + 2

theorem shell_request_basic_bounds (r : Request) {A loSize hiSize : ℕ}
    (hTree : width r.archive.tree ≤ A)
    (hLo : r.lower.size ≤ loSize) (hHi : r.upper.size ≤ hiSize) :
    width (BandLowerDependenciesCm.bounds r.lower r.upper) ≤ 4 * loSize + 4 * hiSize + 3 ∧
    width (BandShellRequestsCm.input r) ≤ shellInputWidthCap A loSize hiSize ∧
    BandShellRequestsCm.room r ≤ shellBasicRoomCap A loSize hiSize ∧
    BandShellRequestsCm.visits r ≤ (shellBasicRoomCap A loSize hiSize + 2) ^ shellAddressesExp ∧
    (BandShellRequestsCm.labels r).length ≤ A := by
  have ⟨hFld, hP1, hP2, _, _, _, hAlgW, hAlgLen⟩ := archive_components_le r.archive
  have hLoW := Genus.width_num r.lower
  have hHiW := Genus.width_num r.upper
  have hBndW : width (BandLowerDependenciesCm.bounds r.lower r.upper) ≤ 4 * loSize + 4 * hiSize + 3 := by
    unfold BandLowerDependenciesCm.bounds
    rw [TreeIO.pair_width]
    omega
  have hInpW : width (BandShellRequestsCm.input r) ≤ shellInputWidthCap A loSize hiSize := by
    change width (.pair (BandLowerDependenciesCm.bounds r.lower r.upper) r.archive.tree) ≤ _
    rw [TreeIO.pair_width]
    unfold shellInputWidthCap
    omega
  have hBits := (bitFlagScan_factors_bits_le r.archive.algebraic.factors).trans
    (by omega : 3 * width (BitYPrivate.factorsTree r.archive.algebraic.factors) + 1 ≤ 3 * A + 1)
  have hRoom : BandShellRequestsCm.room r ≤ shellBasicRoomCap A loSize hiSize := by
    unfold BandShellRequestsCm.room shellBasicRoomCap
    omega
  have hVis : BandShellRequestsCm.visits r ≤
      (shellBasicRoomCap A loSize hiSize + 2) ^ shellAddressesExp :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hRoom 2) shellAddressesExp
  have hLabLen : (BandShellRequestsCm.labels r).length ≤ A := by
    have hPr := primeLength r.lower r.upper r.archive.algebraic.factors
    have h1 : (BandShellRequestsCm.labels r).length ≤ r.archive.algebraic.factors.length := by
      simpa only [BandShellRequestsCm.labels, List.length_map, BandShellRequestsCm.selected] using hPr
    exact h1.trans (hAlgLen.trans hTree)
  exact ⟨hBndW, hInpW, hRoom, hVis, hLabLen⟩

/-- 1. `Rate 0` majorant for `NarrowPacketShellPassCm.fits lo hi M rs`. -/
@[expose] def shellFrameRoomCap (A loSize hiSize : ℕ) : ℕ :=
  100 * (shellInputWidthCap A loSize hiSize + 1) + 60

theorem shellFrameRoomCap_mono {A₁ A₂ l₁ l₂ h₁ h₂ : ℕ}
    (hA : A₁ ≤ A₂) (hl : l₁ ≤ l₂) (hh : h₁ ≤ h₂) :
    shellFrameRoomCap A₁ l₁ h₁ ≤ shellFrameRoomCap A₂ l₂ h₂ := by
  unfold shellFrameRoomCap shellInputWidthCap; omega

theorem shellFrameRoomCap_rate {X : ℕ → Type} {A loSize hiSize : Cost X}
    (hA : Rate 0 A) (hl : Rate 0 loSize) (hh : Rate 0 hiSize) :
    Rate 0 (fun N x => shellFrameRoomCap (A N x) (loSize N x) (hiSize N x)) := by
  let c := Rate.c (X := X)
  have hInp : Rate 0 (fun N x => shellInputWidthCap (A N x) (loSize N x) (hiSize N x)) :=
    ((hA.add ((c 4).left hl)).add ((c 4).left hh)).add (c 4)
  exact ((c 100).left (hInp.add (c 1))).add (c 60)

theorem shellFrameRoomCap_fits (lo hi : ℕ) (rs : List (Option Request))
    {A loSize hiSize : ℕ} (hLo : lo.size ≤ loSize) (hHi : hi.size ≤ hiSize)
    (hTrees : ∀ r ∈ rs.filterMap id, width r.archive.tree ≤ A)
    (hBounds : ∀ r ∈ rs.filterMap id, r.lower = lo ∧ r.upper = hi) :
    NarrowPacketShellPassCm.fits lo hi (shellFrameRoomCap A loSize hiSize) rs := by
  have hLoW := Genus.width_num lo
  have hHiW := Genus.width_num hi
  have hBndW : width (NarrowShellRequestFramesCm.bounds lo hi) ≤ shellFrameRoomCap A loSize hiSize := by
    unfold NarrowShellRequestFramesCm.bounds BandLowerDependenciesCm.bounds
      shellFrameRoomCap shellInputWidthCap
    rw [TreeIO.pair_width]
    omega
  intro opt hOpt
  cases opt with
  | none =>
    refine ⟨?_, ?_, hBndW, ?_, by intro a ha; simp at ha⟩
    · change 12 ≤ _; unfold shellFrameRoomCap; omega
    · change width T.nil ≤ _; rw [TreeIO.nil_width]; unfold shellFrameRoomCap; omega
    · change ([] : List Cell).length ≤ _; exact Nat.zero_le _
  | some r =>
    have hr : r ∈ rs.filterMap id := List.mem_filterMap.mpr ⟨some r, hOpt, rfl⟩
    obtain ⟨rLo, rHi⟩ := hBounds r hr
    have hBasic := shell_request_basic_bounds r (hTrees r hr) (rLo ▸ hLo) (rHi ▸ hHi)
    refine ⟨?_, ?_, hBndW, ?_, ?_⟩
    · change 100 * (width (BandShellRequestsCm.input r) + 1) + 50 ≤ _
      unfold shellFrameRoomCap
      have := hBasic.2.1
      omega
    · change width r.archive.tree ≤ _
      have := hTrees r hr
      unfold shellFrameRoomCap shellInputWidthCap
      omega
    · change (Packing.segment (BandShellRequestsCm.input r)).length ≤ _
      simp only [Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len]
      have := hBasic.2.1
      unfold shellFrameRoomCap
      omega
    · intro a ha
      simp only [Option.toList_some, List.mem_singleton] at ha
      subst ha
      exact ⟨rLo, rHi⟩

/-- 2. `Rate 0` majorant for `MOrdT` (`hSrcTicketFits` in `NarrowHistoryBulkInputCm.reached`). -/
def srcTicketOneCellCap (wNum : ℕ) : ℕ :=
  ((wNum + 198 + 5 * BitYReconstructEncounter.arith (4 * wNum)) + 2) ^ ticketCellExp +
    60 * (wNum + 2) + 50

def srcTicketItemRoomCap (A loSize hiSize wNum : ℕ) : ℕ :=
  shellInputWidthCap A loSize hiSize + (4 * wNum + 1) + A * (wNum + 1) +
    (10 + A * srcTicketOneCellCap wNum +
      (shellBasicRoomCap A loSize hiSize + 2) ^ shellAddressesExp + 30)

theorem srcTicketItemRoomCap_mono {A₁ A₂ l₁ l₂ h₁ h₂ w₁ w₂ : ℕ}
    (hA : A₁ ≤ A₂) (hl : l₁ ≤ l₂) (hh : h₁ ≤ h₂) (hw : w₁ ≤ w₂) :
    srcTicketItemRoomCap A₁ l₁ h₁ w₁ ≤ srcTicketItemRoomCap A₂ l₂ h₂ w₂ := by
  have hSh : shellBasicRoomCap A₁ l₁ h₁ ≤ shellBasicRoomCap A₂ l₂ h₂ := by
    unfold shellBasicRoomCap; omega
  have hInp : shellInputWidthCap A₁ l₁ h₁ ≤ shellInputWidthCap A₂ l₂ h₂ := by
    unfold shellInputWidthCap; omega
  have hAr := arith_mono (show 4 * w₁ ≤ 4 * w₂ by omega)
  have hPow1 := Nat.pow_le_pow_left
    (show (w₁ + 198 + 5 * BitYReconstructEncounter.arith (4 * w₁)) + 2 ≤
      (w₂ + 198 + 5 * BitYReconstructEncounter.arith (4 * w₂)) + 2 by omega) ticketCellExp
  have hPow2 := Nat.pow_le_pow_left (Nat.add_le_add_right hSh 2) shellAddressesExp
  have hMul1 : A₁ * (w₁ + 1) ≤ A₂ * (w₂ + 1) := Nat.mul_le_mul hA (by omega)
  have hMul2 : A₁ * srcTicketOneCellCap w₁ ≤ A₂ * srcTicketOneCellCap w₂ :=
    Nat.mul_le_mul hA (by unfold srcTicketOneCellCap; omega)
  unfold srcTicketItemRoomCap
  omega

theorem srcTicketItemRoomCap_rate {X : ℕ → Type} {A loSize hiSize wNum : Cost X}
    (hA : Rate 0 A) (hl : Rate 0 loSize) (hh : Rate 0 hiSize) (hw : Rate 0 wNum) :
    Rate 0 (fun N x => srcTicketItemRoomCap (A N x) (loSize N x) (hiSize N x) (wNum N x)) := by
  let c := Rate.c (X := X)
  have hInp : Rate 0 (fun N x => shellInputWidthCap (A N x) (loSize N x) (hiSize N x)) :=
    ((hA.add ((c 4).left hl)).add ((c 4).left hh)).add (c 4)
  have hSh : Rate 0 (fun N x => shellBasicRoomCap (A N x) (loSize N x) (hiSize N x)) :=
    ((((c 6).left hA).add hl).add hh).add (c 2)
  have hAr := arith_rate ((c 4).left hw)
  have hPow1 := (((hw.add (c 198)).add ((c 5).left hAr)).add (c 2)).pow ticketCellExp
  have hOne : Rate 0 (fun N x => srcTicketOneCellCap (wNum N x)) :=
    (hPow1.add ((c 60).left (hw.add (c 2)))).add (c 50)
  have hPow2 := (hSh.add (c 2)).pow shellAddressesExp
  exact (((hInp.add (((c 4).left hw).add (c 1))).add (hA.right (hw.add (c 1)))).add
    ((((c 10).add (hA.right hOne)).add hPow2).add (c 30)))

private theorem tickets_plain_len (w : ℕ) (ks : List ℕ) :
    (Tickets.plain w ks).length = ks.length * (w + 1) := by
  induction ks with
  | nil => simp [Tickets.plain]
  | cons k rest ih =>
    have hRow : (ScaleRun.maskRow (low k w)).length = w + 1 := by
      simp [ScaleRun.maskRow, bits, low]
    change (ScaleRun.maskRow (low k w) ++ Tickets.plain w rest).length = (rest.length + 1) * (w + 1)
    rw [List.length_append, hRow, ih, Nat.add_one_mul]
    omega

open private fees from NarrowSourceTicketBatchCm in
theorem srcTicketItemRoomCap_fits (srcReports : List NarrowSourceTicketBatchCm.Report)
    {A loSize hiSize wNum : ℕ}
    (hW : ∀ r ∈ srcReports, r.w = wNum)
    (hTrees : ∀ r ∈ srcReports, width r.shell.archive.tree ≤ A ∧
      r.shell.lower.size ≤ loSize ∧ r.shell.upper.size ≤ hiSize) :
    ∀ r ∈ srcReports,
      r.w = wNum ∧
      NarrowSourceTicketBatchCm.visits r ≤ srcTicketItemRoomCap A loSize hiSize wNum ∧
      width (BandShellRequestsCm.input r.shell) ≤ srcTicketItemRoomCap A loSize hiSize wNum ∧
      width (num wNum) ≤ srcTicketItemRoomCap A loSize hiSize wNum ∧
      (NarrowSourceTicketBatchCm.output r).length ≤ srcTicketItemRoomCap A loSize hiSize wNum := by
  intro r hr
  have hrW := hW r hr
  obtain ⟨hTr, hLo, hHi⟩ := hTrees r hr
  have ⟨_, hInpW, _, hShVis, hLabLen⟩ := shell_request_basic_bounds r.shell hTr hLo hHi
  have hNumW := (Genus.width_num wNum).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (BitYSparse.self_size wNum)) 1)
  have hOutLen : (NarrowSourceTicketBatchCm.output r).length ≤ A * (wNum + 1) := by
    unfold NarrowSourceTicketBatchCm.output
    rw [hrW, tickets_plain_len, BulkMarkedRadixCm.keys, List.length_map]
    exact Nat.mul_le_mul_right (wNum + 1) hLabLen
  have hItemsFee : ∀ js : List NarrowSourceTicketCellsCm.Job,
      (∀ j ∈ js, j.w = wNum) →
      fees js ≤ 10 + js.length * srcTicketOneCellCap wNum := by
    intro js hJW
    induction js with
    | nil => simp [fees]
    | cons j rest ih =>
      have hjW : j.w = wNum := hJW j List.mem_cons_self
      have hKey : BulkMarkedDictionaryCm.key j.label < 2 ^ wNum := hjW ▸ j.fit
      have hEnc := (label_sizes_of_key_lt hKey).2.2.2.2.2 3
      have hJRoom : NarrowSourceTicketCellsCm.room j ≤
          wNum + 198 + 5 * BitYReconstructEncounter.arith (4 * wNum) := by
        unfold NarrowSourceTicketCellsCm.room
        rw [hjW]
        omega
      have hJVis : NarrowSourceTicketCellsCm.visits j ≤
          ((wNum + 198 + 5 * BitYReconstructEncounter.arith (4 * wNum)) + 2) ^ ticketCellExp :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hJRoom 2) ticketCellExp
      have hJOut : (NarrowSourceTicketCellsCm.output j).length = wNum + 1 := by
        unfold NarrowSourceTicketCellsCm.output
        rw [hjW, tickets_plain_len]
        simp
      have hRest := ih (fun x hx => hJW x (List.mem_cons_of_mem _ hx))
      dsimp only [fees]
      rw [hJOut]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hOne : NarrowSourceTicketCellsCm.visits j + 60 * (wNum + 1 + 1) + 50 ≤
          srcTicketOneCellCap wNum := by
        unfold srcTicketOneCellCap; omega
      omega
  have hFeesR : fees (NarrowSourceTicketBatchCm.items r) ≤ 10 + A * srcTicketOneCellCap wNum := by
    have h1 := hItemsFee (NarrowSourceTicketBatchCm.items r) (fun j hj => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj; exact hrW)
    have hLen : (NarrowSourceTicketBatchCm.items r).length ≤ A := by
      simpa only [NarrowSourceTicketBatchCm.items, List.length_map, List.length_attach] using hLabLen
    exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) 10)
  have hVisR : NarrowSourceTicketBatchCm.visits r ≤ srcTicketItemRoomCap A loSize hiSize wNum := by
    unfold NarrowSourceTicketBatchCm.visits srcTicketItemRoomCap
    omega
  refine ⟨hrW, hVisR, ?_, ?_, ?_⟩
  · unfold srcTicketItemRoomCap; omega
  · unfold srcTicketItemRoomCap; omega
  · unfold srcTicketItemRoomCap; omega

/-- 3. `Rate 0` majorant for `width (BulkMarkedArchiveCm.marked ordinary tag).tree` (`bOrd` & `OOrd`). -/
@[expose] def markedWitnessByteRoomCap (A wNum : ℕ) : ℕ :=
  7 * A + 12 * wNum + 20

theorem markedWitnessByteRoomCap_mono {A₁ A₂ w₁ w₂ : ℕ} (hA : A₁ ≤ A₂) (hw : w₁ ≤ w₂) :
    markedWitnessByteRoomCap A₁ w₁ ≤ markedWitnessByteRoomCap A₂ w₂ := by
  unfold markedWitnessByteRoomCap; omega

theorem markedWitnessByteRoomCap_rate {X : ℕ → Type} {A wNum : Cost X}
    (hA : Rate 0 A) (hw : Rate 0 wNum) :
    Rate 0 (fun N x => markedWitnessByteRoomCap (A N x) (wNum N x)) :=
  (((Rate.c 7).left hA).add ((Rate.c 12).left hw)).add (Rate.c 20)

private theorem remove_factorsTree_width_le (p : ℕ) (fs : SmallPart.Factors) :
    width (BitYPrivate.factorsTree (BulkReportPeelCm.remove p fs)) ≤
      5 * width (BitYPrivate.factorsTree fs) := by
  induction fs with
  | nil => simp [BulkReportPeelCm.remove, BitYPrivate.factorsTree, TreeIO.nil_width]
  | cons pe rest ih =>
    obtain ⟨q, e⟩ := pe
    have hE1 : width (num (e - 1)) ≤ 4 * width (num e) + 1 := by
      have hSz : (e - 1).size ≤ e.size := Nat.size_le_size (Nat.sub_le e 1)
      have hESz := size_le_width_num e
      have hW := Genus.width_num (e - 1)
      omega
    by_cases hPQ : p = q
    · by_cases hOne : e = 1
      · simp only [BulkReportPeelCm.remove, hPQ, hOne, ite_true]
        dsimp only [BitYPrivate.factorsTree]
        simp only [TreeIO.pair_width]
        omega
      · simp only [BulkReportPeelCm.remove, hPQ, ite_true, ite_eq_right hOne]
        dsimp only [BitYPrivate.factorsTree]
        simp only [TreeIO.pair_width]
        omega
    · simp only [BulkReportPeelCm.remove, ite_eq_right hPQ]
      dsimp only [BitYPrivate.factorsTree]
      simp only [TreeIO.pair_width]
      omega

private theorem remove_len_le (p : ℕ) (fs : SmallPart.Factors) :
    (BulkReportPeelCm.remove p fs).length ≤ fs.length := by
  induction fs with
  | nil => simp [BulkReportPeelCm.remove]
  | cons pe rest ih =>
    obtain ⟨q, e⟩ := pe
    by_cases hPQ : p = q
    · by_cases hOne : e = 1
      · simp [BulkReportPeelCm.remove, hPQ, hOne]
      · simp [BulkReportPeelCm.remove, hPQ, hOne]
    · simp only [BulkReportPeelCm.remove, ite_eq_right hPQ, List.length_cons]
      omega

theorem marked_archive_width_le (ordinary : Archive) (tag : Label) {A wNum : ℕ}
    (hOrd : width ordinary.tree ≤ A)
    (hKey : BulkMarkedDictionaryCm.key tag < 2 ^ wNum) :
    width (BulkMarkedArchiveCm.marked ordinary tag).tree ≤ markedWitnessByteRoomCap A wNum := by
  have ⟨sF, sP, sS, _, _, _⟩ := label_sizes_of_key_lt hKey
  have ⟨_, _, _, _, _, hRatW, hAlgW, _⟩ := archive_components_le ordinary
  have hPtTree : width (BitYPublic.Floor.Rank.encode ordinary.point) ≤ A :=
    ((width_left_le _).trans (width_right_le ordinary.metadata)).trans
      ((width_left_le ordinary.tree).trans hOrd)
  have hRemW := (remove_factorsTree_width_le tag.prime ordinary.algebraic.factors).trans
    (Nat.mul_le_mul_left 5 (hAlgW.trans hOrd))
  have hFW := Genus.width_num tag.field
  have hPW := Genus.width_num tag.prime
  have hSW := Genus.width_num tag.slope
  have hBit : width (T.bit true) = 3 := rfl
  change width (T.pair
    (.pair (num tag.field) (.pair (BitYPublic.Floor.Rank.encode ordinary.point)
      (.pair (.bit true) (.pair (num tag.prime) (num tag.slope)))))
    (.pair (BitYPrivate.factorsTree ordinary.rational.factors)
      (BitYPrivate.factorsTree (BulkReportPeelCm.remove tag.prime ordinary.algebraic.factors)))) ≤ _
  simp only [TreeIO.pair_width, hBit]
  unfold markedWitnessByteRoomCap
  omega

/-- 4. `Rate 0` majorant for `MOrd = ordReportCap wNum ordReports` in `NarrowOddOrdinarySupplyCm.reached`. -/
@[expose] def ordEmitJobRoomCap (A loSize wNum : ℕ) : ℕ :=
  wNum + markedWitnessByteRoomCap A wNum +
    (A * (300 * (wNum + 2 * A + 1)) + 98) +
    (A * (100 * loSize + 150) + 10) +
    (270 + 5 * BitYReconstructEncounter.arith (4 * wNum)) + 150

@[expose] def ordEmitJobOutCap (A wNum : ℕ) : ℕ :=
  wNum + markedWitnessByteRoomCap A wNum + 3

def ordEmitOneJobCap (A loSize wNum : ℕ) : ℕ :=
  (ordEmitJobRoomCap A loSize wNum + 2) ^ bulkEmitExp + 2 +
    60 * (ordEmitJobOutCap A wNum + 1) + 100

def ordEmitItemRoomCap (A loSize hiSize wNum : ℕ) : ℕ :=
  shellInputWidthCap A loSize hiSize + (4 * wNum + 1) + A * ordEmitJobOutCap A wNum +
    (10 + A * ordEmitOneJobCap A loSize wNum +
      (shellBasicRoomCap A loSize hiSize + 2) ^ shellAddressesExp + 40)

theorem ordEmitItemRoomCap_mono {A₁ A₂ l₁ l₂ h₁ h₂ w₁ w₂ : ℕ}
    (hA : A₁ ≤ A₂) (hl : l₁ ≤ l₂) (hh : h₁ ≤ h₂) (hw : w₁ ≤ w₂) :
    ordEmitItemRoomCap A₁ l₁ h₁ w₁ ≤ ordEmitItemRoomCap A₂ l₂ h₂ w₂ := by
  have hb := markedWitnessByteRoomCap_mono hA hw
  have hAr := arith_mono (show 4 * w₁ ≤ 4 * w₂ by omega)
  have hInp : shellInputWidthCap A₁ l₁ h₁ ≤ shellInputWidthCap A₂ l₂ h₂ := by
    unfold shellInputWidthCap; omega
  have hSh : shellBasicRoomCap A₁ l₁ h₁ ≤ shellBasicRoomCap A₂ l₂ h₂ := by
    unfold shellBasicRoomCap; omega
  have hPeel : A₁ * (300 * (w₁ + 2 * A₁ + 1)) ≤ A₂ * (300 * (w₂ + 2 * A₂ + 1)) :=
    Nat.mul_le_mul hA (by omega)
  have hCut : A₁ * (100 * l₁ + 150) ≤ A₂ * (100 * l₂ + 150) :=
    Nat.mul_le_mul hA (by omega)
  have hJR : ordEmitJobRoomCap A₁ l₁ w₁ ≤ ordEmitJobRoomCap A₂ l₂ w₂ := by
    unfold ordEmitJobRoomCap; omega
  have hJO : ordEmitJobOutCap A₁ w₁ ≤ ordEmitJobOutCap A₂ w₂ := by
    unfold ordEmitJobOutCap; omega
  have hPow1 := Nat.pow_le_pow_left (Nat.add_le_add_right hJR 2) bulkEmitExp
  have hPow2 := Nat.pow_le_pow_left (Nat.add_le_add_right hSh 2) shellAddressesExp
  have hOne : ordEmitOneJobCap A₁ l₁ w₁ ≤ ordEmitOneJobCap A₂ l₂ w₂ := by
    unfold ordEmitOneJobCap; omega
  have hMulOut := Nat.mul_le_mul hA hJO
  have hMulJob := Nat.mul_le_mul hA hOne
  unfold ordEmitItemRoomCap
  omega

theorem ordEmitItemRoomCap_rate {X : ℕ → Type} {A loSize hiSize wNum : Cost X}
    (hA : Rate 0 A) (hl : Rate 0 loSize) (hh : Rate 0 hiSize) (hw : Rate 0 wNum) :
    Rate 0 (fun N x => ordEmitItemRoomCap (A N x) (loSize N x) (hiSize N x) (wNum N x)) := by
  let c := Rate.c (X := X)
  have hb := markedWitnessByteRoomCap_rate hA hw
  have hInp : Rate 0 (fun N x => shellInputWidthCap (A N x) (loSize N x) (hiSize N x)) :=
    ((hA.add ((c 4).left hl)).add ((c 4).left hh)).add (c 4)
  have hSh : Rate 0 (fun N x => shellBasicRoomCap (A N x) (loSize N x) (hiSize N x)) :=
    ((((c 6).left hA).add hl).add hh).add (c 2)
  have hAr := arith_rate ((c 4).left hw)
  have hPeel := (hA.right ((c 300).left ((hw.add ((c 2).left hA)).add (c 1)))).add (c 98)
  have hCut := (hA.right (((c 100).left hl).add (c 150))).add (c 10)
  have hEnc := (c 270).add ((c 5).left hAr)
  have hJR : Rate 0 (fun N x => ordEmitJobRoomCap (A N x) (loSize N x) (wNum N x)) :=
    (((((hw.add hb).add hPeel).add hCut).add hEnc).add (c 150))
  have hJOut : Rate 0 (fun N x => ordEmitJobOutCap (A N x) (wNum N x)) := (hw.add hb).add (c 3)
  have hOneJob : Rate 0 (fun N x => ordEmitOneJobCap (A N x) (loSize N x) (wNum N x)) :=
    ((((hJR.add (c 2)).pow bulkEmitExp).add (c 2)).add
      ((c 60).left (hJOut.add (c 1)))).add (c 100)
  have hPow2 := (hSh.add (c 2)).pow shellAddressesExp
  exact (((hInp.add (((c 4).left hw).add (c 1))).add (hA.right hJOut)).add
    ((((c 10).add (hA.right hOneJob)).add hPow2).add (c 40)))

private theorem peel_fee_le (p : ℕ) (fs : SmallPart.Factors) {P W : ℕ}
    (hp : p.size ≤ P) (hfs : ∀ pe ∈ fs, pe.1.size ≤ W ∧ pe.2.size ≤ W) :
    BulkReportPeelCm.fee p fs ≤ fs.length * (300 * (P + 2 * W + 1)) + 8 := by
  induction fs with
  | nil => simp [BulkReportPeelCm.fee]
  | cons pe rest ih =>
    obtain ⟨q, e⟩ := pe
    have ⟨hq, he⟩ := hfs (q, e) List.mem_cons_self
    dsimp only at hq he
    have htl := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))
    dsimp only [BulkReportPeelCm.fee]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    have hStep : 300 * (p.size + q.size + e.size + 1) ≤ 300 * (P + 2 * W + 1) :=
      Nat.mul_le_mul_left 300 (by omega)
    omega

open private fee from BulkMarkedReportBatchCm in
theorem ordReportCap_le_room (wNum : ℕ) (ordReports : List BulkMarkedReportBatchCm.Report)
    {A loSize hiSize : ℕ}
    (hW : ∀ r ∈ ordReports, r.width = wNum)
    (hTrees : ∀ r ∈ ordReports, width r.shell.archive.tree ≤ A ∧
      r.shell.lower.size ≤ loSize ∧ r.shell.upper.size ≤ hiSize) :
    Wave3GConcreteGoldenOddNarrowBandExecCm.ordReportCap wNum ordReports ≤
      ordEmitItemRoomCap A loSize hiSize wNum := by
  apply foldr_max_le _ 0 _ ordReports (Nat.zero_le _)
  intro r hr
  have hrW := hW r hr
  obtain ⟨hTr, hLo, hHi⟩ := hTrees r hr
  have ⟨_, hInpW, _, hShVis, hLabLen⟩ := shell_request_basic_bounds r.shell hTr hLo hHi
  have ⟨_, _, _, _, _, _, hAlgW, hAlgLen⟩ := archive_components_le r.shell.archive
  have hNumW := (Genus.width_num wNum).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (BitYSparse.self_size wNum)) 1)
  have hJobBounds : ∀ j ∈ BulkMarkedReportBatchCm.jobs r,
      BulkMarkedRadixEmitCm.room j ≤ ordEmitJobRoomCap A loSize wNum ∧
      (BulkMarkedRadixEmitCm.output j).length ≤ ordEmitJobOutCap A wNum := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
    dsimp only [BulkMarkedReportBatchCm.item]
    have hKey : BulkMarkedDictionaryCm.key a.val < 2 ^ wNum := hrW ▸ r.fit a.val a.property
    have ⟨_, sP, _, _, _, hEnc⟩ := label_sizes_of_key_lt hKey
    have hMarkedW := marked_archive_width_le r.shell.archive a.val hTr hKey
    have hFacSizes : ∀ pe ∈ r.shell.archive.algebraic.factors, pe.1.size ≤ A ∧ pe.2.size ≤ A := by
      intro pe hpe
      have ⟨h1, h2⟩ := factorsTree_mem_sizes_le r.shell.archive.algebraic.factors hpe
      exact ⟨h1.trans (hAlgW.trans hTr), h2.trans (hAlgW.trans hTr)⟩
    have hPeel := (peel_fee_le a.val.prime r.shell.archive.algebraic.factors sP hFacSizes).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hAlgLen.trans hTr)) 8)
    have hArchFee : BulkMarkedArchiveCm.fee r.shell.archive a.val ≤
        A * (300 * (wNum + 2 * A + 1)) + 98 := by
      unfold BulkMarkedArchiveCm.fee; omega
    have hRemLen : (BulkMarkedArchiveCm.marked r.shell.archive a.val).algebraic.factors.length ≤ A :=
      (remove_len_le _ _).trans (hAlgLen.trans hTr)
    have hCutFee : BulkReportCutoffCm.fee r.shell.lower
        (BulkMarkedArchiveCm.marked r.shell.archive a.val).algebraic.factors ≤
        A * (100 * loSize + 150) + 10 := by
      unfold BulkReportCutoffCm.fee
      exact Nat.add_le_add_right (Nat.mul_le_mul hRemLen (by omega)) 10
    have hEnc5 := hEnc 5
    have hRoomLe : BulkMarkedRadixEmitCm.room
        (BulkMarkedReportBatchCm.item r a.val a.property) ≤ ordEmitJobRoomCap A loSize wNum := by
      unfold BulkMarkedRadixEmitCm.room BulkMarkedReportBatchCm.item
        BulkMarkedRadixEmitCm.Job.marked ordEmitJobRoomCap
      dsimp only
      rw [hrW]
      omega
    have hOutLe : (BulkMarkedRadixEmitCm.output
        (BulkMarkedReportBatchCm.item r a.val a.property)).length ≤ ordEmitJobOutCap A wNum := by
      unfold BulkMarkedRadixEmitCm.output
      split
      · simp only [BitTape.input, BitTape.block, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, BitTape.length_stage]
        change r.width + (word (BulkMarkedArchiveCm.marked r.shell.archive a.val).tree).length + 3 ≤
          ordEmitJobOutCap A wNum
        rw [hrW]
        have hWordEq : (word (BulkMarkedArchiveCm.marked r.shell.archive a.val).tree).length =
            width (BulkMarkedArchiveCm.marked r.shell.archive a.val).tree := rfl
        rw [hWordEq]
        unfold ordEmitJobOutCap
        omega
      · exact Nat.zero_le _
    exact ⟨hRoomLe, hOutLe⟩
  have hFeeJobs : ∀ js : List BulkMarkedRadixEmitCm.Job,
      (∀ j ∈ js, BulkMarkedRadixEmitCm.room j ≤ ordEmitJobRoomCap A loSize wNum ∧
        (BulkMarkedRadixEmitCm.output j).length ≤ ordEmitJobOutCap A wNum) →
      fee js ≤ 10 + js.length * ordEmitOneJobCap A loSize wNum ∧
      (js.flatMap BulkMarkedRadixEmitCm.output).length ≤ js.length * ordEmitJobOutCap A wNum := by
    intro js hJ
    induction js with
    | nil => simp [fee]
    | cons j rest ih =>
      obtain ⟨hjR, hjO⟩ := hJ j List.mem_cons_self
      obtain ⟨ihF, ihO⟩ := ih (fun x hx => hJ x (List.mem_cons_of_mem _ hx))
      have hjVis : BulkMarkedRadixEmitCm.visits j ≤
          (ordEmitJobRoomCap A loSize wNum + 2) ^ bulkEmitExp + 2 := by
        unfold BulkMarkedRadixEmitCm.visits
        exact Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right hjR 2) bulkEmitExp) 2
      have hStep : BulkMarkedRadixEmitCm.visits j +
          60 * ((BulkMarkedRadixEmitCm.output j).length + 1) + 100 ≤
          ordEmitOneJobCap A loSize wNum := by
        unfold ordEmitOneJobCap; omega
      constructor
      · dsimp only [fee]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  have hJobsLen : (BulkMarkedReportBatchCm.jobs r).length ≤ A := by
    simpa only [BulkMarkedReportBatchCm.jobs, List.length_map, List.length_attach] using hLabLen
  obtain ⟨hF1, hO1⟩ := hFeeJobs (BulkMarkedReportBatchCm.jobs r) hJobBounds
  have hF2 : fee (BulkMarkedReportBatchCm.jobs r) ≤ 10 + A * ordEmitOneJobCap A loSize wNum :=
    hF1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hJobsLen) 10)
  have hO2 : (BulkMarkedReportBatchCm.output r).length ≤ A * ordEmitJobOutCap A wNum :=
    hO1.trans (Nat.mul_le_mul_right _ hJobsLen)
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BulkMarkedReportBatchCm.visits ordEmitItemRoomCap
    omega
  · change width (BandShellRequestsCm.input r.shell) ≤ _
    unfold ordEmitItemRoomCap; omega
  · unfold ordEmitItemRoomCap; omega
  · unfold ordEmitItemRoomCap; omega

/-- 5. `Rate 0` majorant for `UOrd = sourceFencesCap wNum srcReqs hSpanFit`. -/
@[expose] def sourceFencesItemRoomCap (A loSize hiSize wNum : ℕ) : ℕ :=
  (shellBasicRoomCap A loSize hiSize + A + 2 * wNum + A + 50) +
    shellInputWidthCap A loSize hiSize + 8 * wNum + 10

theorem sourceFencesItemRoomCap_mono {A₁ A₂ l₁ l₂ h₁ h₂ w₁ w₂ : ℕ}
    (hA : A₁ ≤ A₂) (hl : l₁ ≤ l₂) (hh : h₁ ≤ h₂) (hw : w₁ ≤ w₂) :
    sourceFencesItemRoomCap A₁ l₁ h₁ w₁ ≤ sourceFencesItemRoomCap A₂ l₂ h₂ w₂ := by
  unfold sourceFencesItemRoomCap shellInputWidthCap shellBasicRoomCap; omega

theorem sourceFencesItemRoomCap_rate {X : ℕ → Type} {A loSize hiSize wNum : Cost X}
    (hA : Rate 0 A) (hl : Rate 0 loSize) (hh : Rate 0 hiSize) (hw : Rate 0 wNum) :
    Rate 0 (fun N x => sourceFencesItemRoomCap (A N x) (loSize N x) (hiSize N x) (wNum N x)) := by
  let c := Rate.c (X := X)
  have hInp : Rate 0 (fun N x => shellInputWidthCap (A N x) (loSize N x) (hiSize N x)) :=
    ((hA.add ((c 4).left hl)).add ((c 4).left hh)).add (c 4)
  have hSh : Rate 0 (fun N x => shellBasicRoomCap (A N x) (loSize N x) (hiSize N x)) :=
    ((((c 6).left hA).add hl).add hh).add (c 2)
  have hBase := (((hSh.add hA).add ((c 2).left hw)).add hA).add (c 50)
  exact ((hBase.add hInp).add ((c 8).left hw)).add (c 10)

private theorem mem_boundedJobs {w : ℕ} :
    ∀ (start : ℕ) (rs : List Request) (fit : start + NarrowSourceRepliesFencesCm.span rs < 2 ^ w)
      (j : NarrowSourceRepliesFencesCm.Job),
      j ∈ NarrowSourceRepliesFencesCm.boundedJobs w start rs fit →
      j.source ∈ rs ∧ j.width = w
  | _, [], _, _, hj => nomatch hj
  | start, r :: rs, fit, j, hj => by
    simp only [NarrowSourceRepliesFencesCm.boundedJobs, List.mem_cons] at hj
    rcases hj with rfl | htl
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨hm, hw⟩ := mem_boundedJobs _ rs _ j htl
      exact ⟨List.mem_cons_of_mem _ hm, hw⟩

theorem sourceFencesCap_le_room (wNum : ℕ) (srcReqs : List Request)
    (total : NarrowSourceRepliesFencesCm.span srcReqs < 2 ^ wNum)
    {A loSize hiSize : ℕ}
    (hTrees : ∀ r ∈ srcReqs, width r.archive.tree ≤ A ∧
      r.lower.size ≤ loSize ∧ r.upper.size ≤ hiSize) :
    Wave3GConcreteGoldenOddNarrowBandExecCm.sourceFencesCap wNum srcReqs total ≤
      sourceFencesItemRoomCap A loSize hiSize wNum := by
  apply foldr_max_le _ 0 _ _ (Nat.zero_le _)
  intro j hj
  obtain ⟨hMem, hjW⟩ := mem_boundedJobs 0 srcReqs _ j hj
  obtain ⟨hTr, hLo, hHi⟩ := hTrees j.source hMem
  have ⟨_, hInpW, hShR, _, hLabLen⟩ := shell_request_basic_bounds j.source hTr hLo hHi
  have hEndLt : NarrowSourceRepliesFencesCm.lastTicket j.start j.source < 2 ^ wNum := hjW ▸ j.fits
  have hStartLt : j.start < 2 ^ wNum := (Nat.le_add_right _ _).trans_lt hEndLt
  have hEndSz : (NarrowSourceRepliesFencesCm.lastTicket j.start j.source).size ≤ wNum :=
    Nat.size_le.mpr hEndLt
  have hStartSz : j.start.size ≤ wNum := Nat.size_le.mpr hStartLt
  have hWSz : wNum.size ≤ wNum := BitYSparse.self_size wNum
  have hStartW := Genus.width_num j.start
  have hEndW := Genus.width_num (NarrowSourceRepliesFencesCm.lastTicket j.start j.source)
  have hNumW := Genus.width_num wNum
  have hJRoom : NarrowSourceRepliesFencesCm.room j ≤
      shellBasicRoomCap A loSize hiSize + A + 2 * wNum + A + 50 := by
    unfold NarrowSourceRepliesFencesCm.room
    rw [hjW]
    omega
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold NarrowOddSourceFencesCm.fullRoom NarrowSourceRepliesFencesCm.input sourceFencesItemRoomCap
    omega
  · unfold NarrowSourceRepliesFencesCm.input sourceFencesItemRoomCap
    omega
  · unfold NarrowSourceRepliesFencesCm.context sourceFencesItemRoomCap
    rw [hjW, TreeIO.pair_width]
    omega
  · unfold NarrowSourceRepliesFencesCm.endContext sourceFencesItemRoomCap
    rw [hjW, TreeIO.pair_width]
    omega
  · unfold NarrowOddSourceFencesCm.output NarrowOddSourceFencesCm.fence
    simp only [BitTape.ready, BitTape.length_stage]
    have hWordLen : (word (BandShellRequestsCm.input j.source)).length =
        width (BandShellRequestsCm.input j.source) := rfl
    rw [hjW, hWordLen]
    unfold sourceFencesItemRoomCap
    omega

/-- 6. Explicit `Rate 0` per-source room majorants `(OOrd, WOrd, SOrd, BOrd)` and envelope for
`NarrowOddSourceQueueCm.Trace` + `NarrowOddSourceLapCm.price`. -/
@[expose] def sourceTrieWidthCap (A : ℕ) : ℕ :=
  1 + A * (4 * A + 8)

@[expose] def sourceHeaderWidthCap (A : ℕ) : ℕ :=
  A + (4 * A + 1) + (sourceTrieWidthCap A + (4 * A + 1) + 1) + 2

def sourceScanRoomCap (A wNum : ℕ) : ℕ :=
  ((markedWitnessByteRoomCap A wNum +
    2 * (sourceTrieWidthCap A + (4 * A + 1) + 1) + 1) + 2) ^ hitSelectExp +
    80 * markedWitnessByteRoomCap A wNum + 15 * A + 260 +
    sourceHeaderWidthCap A + markedWitnessByteRoomCap A wNum + 10

@[expose] def sourceCollectRoomCap (A wNum : ℕ) : ℕ :=
  80 + markedWitnessByteRoomCap A wNum +
    (2 * (4 * A + 1) + A + (A * (markedWitnessByteRoomCap A wNum + 1) + 1) + 4)

@[expose] def certRecordRoomCap (A wNum : ℕ) : ℕ :=
  (4 * A + 1) + (A + 1 + A * (markedWitnessByteRoomCap A wNum + 1) + 1) + 2

def sourceLapEnvelopeRoomCap (A loSize hiSize wNum : ℕ) : ℕ :=
  let bCap := markedWitnessByteRoomCap A wNum
  let OOrd := bCap + 1
  let SOrd := sourceScanRoomCap A wNum
  let BOrd := sourceCollectRoomCap A wNum
  let sInp := shellInputWidthCap A loSize hiSize
  let hdrW := sourceHeaderWidthCap A
  let ctxEndW := sourceCollectRoomCap A wNum
  let certW := certRecordRoomCap A wNum
  let needR := sInp + (3 * A + 1) + 1
  let initVis := (needR + 2) ^ sourceNeedExp + BitYFlag.reduceCost A A +
    (10 + A * (150 * (loSize + hiSize + 2 * A + 2) + 250)) + 80
  let commitVis := 76 * A + 30 * A + 220
  let feeInitCap := 2 + TreeIO.cubic NarrowOddLiveCommitCm.initProgram
    (40 * sInp + 40 * (hdrW + 2) + initVis + 40)
  let feePrepCap := 2 + TreeIO.cubic NarrowOddLiveCommitCm.prepareProgram
    (40 * hdrW + 40 * (ctxEndW + 2) + 24 + 40)
  let feeCommitCap := Walk.price NarrowOddCertificateCommitCm.collectProgram BOrd A + 3 +
    TreeIO.cubic NarrowOddCertificateCommitCm.commitProgram
      (40 * ctxEndW + 40 * (certW + 2) + commitVis + 40)
  let localCap := 4 * wNum + 2 * sInp + feeInitCap + feePrepCap + feeCommitCap + certW + 22
  let hitCap := NarrowOddNativeLocalRateCm.hitFee wNum bCap OOrd SOrd A
  localCap + hitCap

theorem certRecordRoomCap_mono {A₁ A₂ w₁ w₂ : ℕ} (hA : A₁ ≤ A₂) (hw : w₁ ≤ w₂) :
    certRecordRoomCap A₁ w₁ ≤ certRecordRoomCap A₂ w₂ := by
  have hb := markedWitnessByteRoomCap_mono hA hw
  have hMul : A₁ * (markedWitnessByteRoomCap A₁ w₁ + 1) ≤
      A₂ * (markedWitnessByteRoomCap A₂ w₂ + 1) := Nat.mul_le_mul hA (by omega)
  unfold certRecordRoomCap; omega

theorem certRecordRoomCap_rate {X : ℕ → Type} {A wNum : Cost X}
    (hA : Rate 0 A) (hw : Rate 0 wNum) :
    Rate 0 (fun N x => certRecordRoomCap (A N x) (wNum N x)) := by
  let c := Rate.c (X := X)
  have hb := markedWitnessByteRoomCap_rate hA hw
  exact ((((c 4).left hA).add (c 1)).add
    (((hA.add (c 1)).add (hA.right (hb.add (c 1)))).add (c 1))).add (c 2)

theorem sourceLapEnvelopeRoomCap_mono {A₁ A₂ l₁ l₂ h₁ h₂ w₁ w₂ : ℕ}
    (hA : A₁ ≤ A₂) (hl : l₁ ≤ l₂) (hh : h₁ ≤ h₂) (hw : w₁ ≤ w₂) :
    sourceLapEnvelopeRoomCap A₁ l₁ h₁ w₁ ≤ sourceLapEnvelopeRoomCap A₂ l₂ h₂ w₂ := by
  have hb := markedWitnessByteRoomCap_mono hA hw
  have hCert := certRecordRoomCap_mono hA hw
  have hInp : shellInputWidthCap A₁ l₁ h₁ ≤ shellInputWidthCap A₂ l₂ h₂ := by
    unfold shellInputWidthCap; omega
  have hTrie : sourceTrieWidthCap A₁ ≤ sourceTrieWidthCap A₂ := by
    unfold sourceTrieWidthCap
    exact Nat.add_le_add_left (Nat.mul_le_mul hA (by omega)) 1
  have hHdr : sourceHeaderWidthCap A₁ ≤ sourceHeaderWidthCap A₂ := by
    unfold sourceHeaderWidthCap; omega
  have hScan : sourceScanRoomCap A₁ w₁ ≤ sourceScanRoomCap A₂ w₂ := by
    unfold sourceScanRoomCap
    have hPow := Nat.pow_le_pow_left
      (show markedWitnessByteRoomCap A₁ w₁ + 2 * (sourceTrieWidthCap A₁ + (4 * A₁ + 1) + 1) + 1 + 2 ≤
        markedWitnessByteRoomCap A₂ w₂ + 2 * (sourceTrieWidthCap A₂ + (4 * A₂ + 1) + 1) + 1 + 2 by omega)
      hitSelectExp
    omega
  have hColl : sourceCollectRoomCap A₁ w₁ ≤ sourceCollectRoomCap A₂ w₂ := by
    unfold sourceCollectRoomCap
    have hMul : A₁ * (markedWitnessByteRoomCap A₁ w₁ + 1) ≤
        A₂ * (markedWitnessByteRoomCap A₂ w₂ + 1) := Nat.mul_le_mul hA (by omega)
    omega
  have hRed : BitYFlag.reduceCost A₁ A₁ ≤ BitYFlag.reduceCost A₂ A₂ := by
    unfold BitYFlag.reduceCost BitYSparseMount.unit; gcongr
  have hNeedF : A₁ * (150 * (l₁ + h₁ + 2 * A₁ + 2) + 250) ≤
      A₂ * (150 * (l₂ + h₂ + 2 * A₂ + 2) + 250) := Nat.mul_le_mul hA (by omega)
  have hNeedPow := Nat.pow_le_pow_left
    (show shellInputWidthCap A₁ l₁ h₁ + (3 * A₁ + 1) + 1 + 2 ≤
      shellInputWidthCap A₂ l₂ h₂ + (3 * A₂ + 1) + 1 + 2 by omega) sourceNeedExp
  have hCubInit := treeIO_cubic_mono NarrowOddLiveCommitCm.initProgram
    (show 40 * shellInputWidthCap A₁ l₁ h₁ + 40 * (sourceHeaderWidthCap A₁ + 2) +
        ((shellInputWidthCap A₁ l₁ h₁ + (3 * A₁ + 1) + 1 + 2) ^ sourceNeedExp +
          BitYFlag.reduceCost A₁ A₁ + (10 + A₁ * (150 * (l₁ + h₁ + 2 * A₁ + 2) + 250)) + 80) + 40 ≤
      40 * shellInputWidthCap A₂ l₂ h₂ + 40 * (sourceHeaderWidthCap A₂ + 2) +
        ((shellInputWidthCap A₂ l₂ h₂ + (3 * A₂ + 1) + 1 + 2) ^ sourceNeedExp +
          BitYFlag.reduceCost A₂ A₂ + (10 + A₂ * (150 * (l₂ + h₂ + 2 * A₂ + 2) + 250)) + 80) + 40
      by omega)
  have hCubPrep := treeIO_cubic_mono NarrowOddLiveCommitCm.prepareProgram
    (show 40 * sourceHeaderWidthCap A₁ + 40 * (sourceCollectRoomCap A₁ w₁ + 2) + 24 + 40 ≤
      40 * sourceHeaderWidthCap A₂ + 40 * (sourceCollectRoomCap A₂ w₂ + 2) + 24 + 40 by omega)
  have hCubComm := treeIO_cubic_mono NarrowOddCertificateCommitCm.commitProgram
    (show 40 * sourceCollectRoomCap A₁ w₁ + 40 * (certRecordRoomCap A₁ w₁ + 2) +
        (76 * A₁ + 30 * A₁ + 220) + 40 ≤
      40 * sourceCollectRoomCap A₂ w₂ + 40 * (certRecordRoomCap A₂ w₂ + 2) +
        (76 * A₂ + 30 * A₂ + 220) + 40 by omega)
  have hWalkColl := walk_price_mono NarrowOddCertificateCommitCm.collectProgram hColl hA
  have hHit : NarrowOddNativeLocalRateCm.hitFee w₁ (markedWitnessByteRoomCap A₁ w₁)
      (markedWitnessByteRoomCap A₁ w₁ + 1) (sourceScanRoomCap A₁ w₁) A₁ ≤
      NarrowOddNativeLocalRateCm.hitFee w₂ (markedWitnessByteRoomCap A₂ w₂)
      (markedWitnessByteRoomCap A₂ w₂ + 1) (sourceScanRoomCap A₂ w₂) A₂ := by
    have hChg : BulkMatchedCollectAllCm.charge w₁ (markedWitnessByteRoomCap A₁ w₁) A₁ ≤
        BulkMatchedCollectAllCm.charge w₂ (markedWitnessByteRoomCap A₂ w₂) A₂ := by
      unfold BulkMatchedCollectAllCm.charge
      exact Nat.add_le_add_right (Nat.mul_le_mul hA (by omega)) 1
    have hOrd := hitChronology_price_mono (Nat.add_le_add_right hb 1) hA
    have hScn := walk_price_mono NarrowOddLiveCommitCm.scanProgram hScan hA
    unfold NarrowOddNativeLocalRateCm.hitFee
    omega
  unfold sourceLapEnvelopeRoomCap
  dsimp only
  omega

theorem sourceLapEnvelopeRoomCap_rate {X : ℕ → Type} {A loSize hiSize wNum : Cost X}
    (hA : Rate 0 A) (hl : Rate 0 loSize) (hh : Rate 0 hiSize) (hw : Rate 0 wNum) :
    Rate 0 (fun N x => sourceLapEnvelopeRoomCap (A N x) (loSize N x) (hiSize N x) (wNum N x)) := by
  let c := Rate.c (X := X)
  have hb := markedWitnessByteRoomCap_rate hA hw
  have hO := hb.add (c 1)
  have hCert := certRecordRoomCap_rate hA hw
  have hInp : Rate 0 (fun N x => shellInputWidthCap (A N x) (loSize N x) (hiSize N x)) :=
    ((hA.add ((c 4).left hl)).add ((c 4).left hh)).add (c 4)
  have hTrie : Rate 0 (fun N x => sourceTrieWidthCap (A N x)) :=
    (c 1).add (hA.right (((c 4).left hA).add (c 8)))
  have hCtxW := (hTrie.add (((c 4).left hA).add (c 1))).add (c 1)
  have hHdr : Rate 0 (fun N x => sourceHeaderWidthCap (A N x)) :=
    ((hA.add (((c 4).left hA).add (c 1))).add hCtxW).add (c 2)
  have hScan : Rate 0 (fun N x => sourceScanRoomCap (A N x) (wNum N x)) := by
    have hVR := (hb.add ((c 2).left hCtxW)).add (c 1)
    exact (((((((hVR.add (c 2)).pow hitSelectExp).add ((c 80).left hb)).add
      ((c 15).left hA)).add (c 260)).add hHdr).add hb).add (c 10)
  have hColl : Rate 0 (fun N x => sourceCollectRoomCap (A N x) (wNum N x)) :=
    ((c 80).add hb).add (((((c 2).left (((c 4).left hA).add (c 1))).add hA).add
      ((hA.right (hb.add (c 1))).add (c 1))).add (c 4))
  have hRed : Rate 0 (fun N x => BitYFlag.reduceCost (A N x) (A N x)) :=
    (hA.right ((hA.right (((c 76).left hA).add (c 140))).add (c 55))).add (c 6)
  have hNeedR := (hInp.add (((c 3).left hA).add (c 1))).add (c 1)
  have hInitVis := ((((hNeedR.add (c 2)).pow sourceNeedExp).add hRed).add
    ((c 10).add (hA.right (((c 150).left (((hl.add hh).add ((c 2).left hA)).add (c 2))).add
      (c 250))))).add (c 80)
  have hCommitVis := (((c 76).left hA).add ((c 30).left hA)).add (c 220)
  have hInitGas := ((((c 40).left hInp).add ((c 40).left (hHdr.add (c 2)))).add hInitVis).add (c 40)
  have hPrepGas := ((((c 40).left hHdr).add ((c 40).left (hColl.add (c 2)))).add (c 24)).add (c 40)
  have hCommGas := ((((c 40).left hColl).add ((c 40).left (hCert.add (c 2)))).add hCommitVis).add (c 40)
  have hFeeInit := (c 2).add ((TreeIO.cubic_rate NarrowOddLiveCommitCm.initProgram hInitGas).widen (by linarith))
  have hFeePrep := (c 2).add ((TreeIO.cubic_rate NarrowOddLiveCommitCm.prepareProgram hPrepGas).widen (by linarith))
  have hFeeComm := ((Walk.price_rate NarrowOddCertificateCommitCm.collectProgram hColl hA).add (c 3)).add
    ((TreeIO.cubic_rate NarrowOddCertificateCommitCm.commitProgram hCommGas).widen (by linarith))
  have hLoc := ((((((((c 4).left hw).add ((c 2).left hInp)).add hFeeInit).add hFeePrep).add
    hFeeComm).add hCert).add (c 22))
  have hHit := NarrowOddNativeLocalRateCm.hit_rate wNum
    (fun N x => markedWitnessByteRoomCap (A N x) (wNum N x))
    (fun N x => markedWitnessByteRoomCap (A N x) (wNum N x) + 1)
    (fun N x => sourceScanRoomCap (A N x) (wNum N x)) A hw hb hO hScan hA
  exact hLoc.add hHit

/-- 7. `Rate 0` majorant for `MDense = denseRowCap denseJobs` in `NarrowOddTargetDenseSupplyCm.reached`. -/
@[expose] def denseRowRoomCap (A wNum wTarget : ℕ) : ℕ :=
  wTarget + certRecordRoomCap A wNum + (4 * wTarget + 1) + 40

theorem denseRowRoomCap_mono {A₁ A₂ w₁ w₂ t₁ t₂ : ℕ}
    (hA : A₁ ≤ A₂) (hw : w₁ ≤ w₂) (ht : t₁ ≤ t₂) :
    denseRowRoomCap A₁ w₁ t₁ ≤ denseRowRoomCap A₂ w₂ t₂ := by
  have hc := certRecordRoomCap_mono hA hw
  unfold denseRowRoomCap; omega

theorem denseRowRoomCap_rate {X : ℕ → Type} {A wNum wTarget : Cost X}
    (hA : Rate 0 A) (hw : Rate 0 wNum) (ht : Rate 0 wTarget) :
    Rate 0 (fun N x => denseRowRoomCap (A N x) (wNum N x) (wTarget N x)) := by
  let c := Rate.c (X := X)
  have hc := certRecordRoomCap_rate hA hw
  exact ((ht.add hc).add (((c 4).left ht).add (c 1))).add (c 40)

private theorem listTree_archive_width_le (as : List Archive) {B : ℕ}
    (hB : ∀ a ∈ as, width a.tree ≤ B) :
    width (BitYPrivate.listTree Archive.tree as) ≤ as.length * (B + 1) + 1 := by
  induction as with
  | nil => simp [BitYPrivate.listTree, TreeIO.nil_width]
  | cons a rest ih =>
    have ha := hB a List.mem_cons_self
    have htl := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    change width (.pair a.tree (BitYPrivate.listTree Archive.tree rest)) ≤ _
    rw [TreeIO.pair_width, List.length_cons, Nat.succ_mul]
    omega

private theorem flags_mem_terms {s : Request} {p : ℕ}
    (hp : p ∈ SparseParityRuns.flags id (NarrowOddSourceNeedCm.terms s)) :
    ∃ pe ∈ s.archive.algebraic.factors, pe.1 = p := by
  have hLabeled := (SparseParityRuns.mem_flags id Function.injective_id
    (NarrowOddSourceNeedCm.terms s) p).mp hp
  by_contra hNo
  apply hLabeled
  unfold SparseParityRuns.weight
  have hZero : (NarrowOddSourceNeedCm.terms s).map (fun e => if id e.1 = id p then e.2 else 0) =
      (NarrowOddSourceNeedCm.terms s).map (fun _ => 0) := by
    apply List.map_congr_left
    intro e he
    refine ite_eq_right fun hEq => ?_
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp he
    exact hNo ⟨pe, hpe, hEq⟩
  rw [hZero]
  simp

private theorem flags_terms_len_le (s : Request) :
    (SparseParityRuns.flags id (NarrowOddSourceNeedCm.terms s)).length ≤
      s.archive.algebraic.factors.length := by
  let fs := NarrowOddSourceNeedCm.terms s
  let odd := SparseParityRuns.flags id fs
  have hSub : odd.toFinset ⊆ (fs.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨pe, hpe, rfl⟩ := flags_mem_terms (List.mem_toFinset.mp hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(pe.1, (pe.2 : ZMod 2)),
      List.mem_map_of_mem hpe, rfl⟩)
  have hCard := Finset.card_le_card hSub
  rw [List.toFinset_card_of_nodup (SparseParityRuns.flags_nodup id fs)] at hCard
  have hMap : (fs.map Prod.fst).toFinset.card ≤ s.archive.algebraic.factors.length := by
    have h1 := List.toFinset_card_le (fs.map Prod.fst)
    simpa only [fs, NarrowOddSourceNeedCm.terms, List.length_map] using h1
  exact hCard.trans hMap

private theorem sourceNeed_fee_le (lo hi : ℕ) (ps : List ℕ) {loSize hiSize A : ℕ}
    (hLo : lo.size ≤ loSize) (hHi : hi.size ≤ hiSize)
    (hPs : ∀ p ∈ ps, p.size ≤ A) (hLen : ps.length ≤ A) :
    NarrowOddSourceNeedCm.fee lo hi ps ≤
      10 + A * (150 * (loSize + hiSize + 2 * A + 2) + 250) := by
  have hCountLe : ∀ qs : List ℕ, (NarrowOddSourceNeedCm.need lo hi qs).count ≤ qs.length := by
    intro qs
    induction qs with
    | nil => simp [NarrowOddSourceNeedCm.need]
    | cons q tl ih =>
      simp only [NarrowOddSourceNeedCm.need, List.length_cons]
      by_cases hIn : BandLowerDependenciesCm.within lo hi q = true
      · simp only [hIn, ite_true]; omega
      · simp only [hIn, Bool.false_eq_true, ite_false]; omega
  have h1 : NarrowOddSourceNeedCm.fee lo hi ps ≤
      10 + ps.length * (150 * (loSize + hiSize + 2 * A + 2) + 250) := by
    induction ps with
    | nil => simp [NarrowOddSourceNeedCm.fee]
    | cons p tl ih =>
      have hp := hPs p List.mem_cons_self
      have htlLen : tl.length ≤ A := Nat.le_of_succ_le hLen
      have htl := ih (fun q hq => hPs q (List.mem_cons_of_mem _ hq)) htlLen
      have hCntSz : (NarrowOddSourceNeedCm.need lo hi tl).count.size ≤ A :=
        (BitYSparse.self_size _).trans ((hCountLe tl).trans htlLen)
      have hStep : 150 * (lo.size + hi.size + p.size +
          (NarrowOddSourceNeedCm.need lo hi tl).count.size + 2) + 250 ≤
          150 * (loSize + hiSize + 2 * A + 2) + 250 := by omega
      dsimp only [NarrowOddSourceNeedCm.fee]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) 10)

private theorem source_trie_width_le (s : Request) {A : ℕ} (hTree : width s.archive.tree ≤ A) :
    width (NarrowOddLiveCommitCm.start s).need ≤ sourceTrieWidthCap A := by
  have ⟨_, _, _, _, _, _, hAlgW, hAlgLen⟩ := archive_components_le s.archive
  let ps := SparseParityRuns.flags id (NarrowOddSourceNeedCm.terms s)
  have hNeed := NarrowOddTrieEnvelopeCm.need_width s.lower s.upper ps
  have hSubLen : (ps.filter (BandLowerDependenciesCm.within s.lower s.upper)).length ≤ A :=
    (List.length_filter_le _ _).trans ((flags_terms_len_le s).trans (hAlgLen.trans hTree))
  have hEach : ∀ p ∈ ps.filter (BandLowerDependenciesCm.within s.lower s.upper),
      NarrowOddTrieEnvelopeCm.keyWidth p ≤ 4 * A + 8 := by
    intro p hp
    obtain ⟨pe, hpe, rfl⟩ := flags_mem_terms (List.mem_of_mem_filter hp)
    have hSz := (factorsTree_mem_sizes_le s.archive.algebraic.factors hpe).1.trans (hAlgW.trans hTree)
    unfold NarrowOddTrieEnvelopeCm.keyWidth
    have hBit : width (T.bit true) = 3 := rfl
    rw [hBit]
    omega
  have hSum := (list_map_sum_le _ _ (4 * A + 8) hEach).trans
    (Nat.mul_le_mul_right (4 * A + 8) hSubLen)
  change width (NarrowOddSourceNeedCm.need s.lower s.upper ps).need ≤ 1 + A * (4 * A + 8)
  omega

private theorem after_count_le :
    ∀ (ctx : NarrowOddHitSelectCm.Context) (hits : List Archive),
      (NarrowOddHitSelectCm.final ctx hits).count ≤ ctx.count + hits.length
  | ctx, [] => by simp [NarrowOddHitSelectCm.final]
  | ctx, a :: tl => by
    simp only [NarrowOddHitSelectCm.final, List.length_cons]
    have htl := after_count_le (NarrowOddHitSelectCm.after ctx a) tl
    have h1 : (NarrowOddHitSelectCm.after ctx a).count ≤ ctx.count + 1 := by
      unfold NarrowOddHitSelectCm.after
      by_cases hr : NarrowOddHitSelectCm.required ctx a.parent
      · simp only [hr, ite_true]; omega
      · simp only [hr, ite_false]; omega
    omega

private theorem scanFits_of_rooms (s : Request) (hits : List Archive) {A wNum : ℕ}
    (hTree : width s.archive.tree ≤ A)
    (hHitsLen : hits.length ≤ A)
    (hHitsW : ∀ a ∈ hits, width a.tree ≤ markedWitnessByteRoomCap A wNum) :
    NarrowOddLiveCommitCm.ScanFits (sourceScanRoomCap A wNum)
      s.archive (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.start s) hits := by
  have ⟨_, _, _, _, _, _, _, hAlgLen⟩ := archive_components_le s.archive
  have hWantedLe : NarrowOddLiveCommitCm.wanted s ≤ A :=
    (NarrowOddTrieEnvelopeCm.wanted_bound s).trans (hAlgLen.trans hTree)
  have hWantedW : width (num (NarrowOddLiveCommitCm.wanted s)) ≤ 4 * A + 1 :=
    (Genus.width_num _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 ((BitYSparse.self_size _).trans hWantedLe)) 1)
  have hTrie0 := source_trie_width_le s hTree
  have go : ∀ (ctx : NarrowOddHitSelectCm.Context) (rem : List Archive),
      width ctx.need ≤ sourceTrieWidthCap A →
      ctx.count + rem.length ≤ A →
      (∀ a ∈ rem, width a.tree ≤ markedWitnessByteRoomCap A wNum) →
      NarrowOddLiveCommitCm.ScanFits (sourceScanRoomCap A wNum)
        s.archive (NarrowOddLiveCommitCm.wanted s) ctx rem := by
    intro ctx rem
    induction rem generalizing ctx with
    | nil => intros; trivial
    | cons a tl ih =>
      intro hNeedW hCntRem hRemW
      simp only [List.length_cons] at hCntRem
      have haW := hRemW a List.mem_cons_self
      have haParSz : a.parent.size ≤ markedWitnessByteRoomCap A wNum :=
        (archive_components_le a).2.2.2.1.trans haW
      have hNextNeedW : width (NarrowOddHitSelectCm.after ctx a).need ≤ sourceTrieWidthCap A :=
        (NarrowOddTrieEnvelopeCm.hit_width ctx a).trans hNeedW
      have hNextCnt : (NarrowOddHitSelectCm.after ctx a).count ≤ ctx.count + 1 := by
        unfold NarrowOddHitSelectCm.after
        by_cases hr : NarrowOddHitSelectCm.required ctx a.parent
        · simp only [hr, ite_true]; omega
        · simp only [hr, ite_false]; omega
      have hCntW : width (num ctx.count) ≤ 4 * A + 1 :=
        (Genus.width_num _).trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left 4 ((BitYSparse.self_size _).trans (by omega))) 1)
      have hNextCntW : width (num (NarrowOddHitSelectCm.after ctx a).count) ≤ 4 * A + 1 :=
        (Genus.width_num _).trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left 4 ((BitYSparse.self_size _).trans (by omega))) 1)
      have hCtxTreeW : width ctx.tree ≤ sourceTrieWidthCap A + (4 * A + 1) + 1 := by
        unfold NarrowOddHitSelectCm.Context.tree; rw [TreeIO.pair_width]; omega
      have hNextTreeW : width (NarrowOddHitSelectCm.after ctx a).tree ≤
          sourceTrieWidthCap A + (4 * A + 1) + 1 := by
        unfold NarrowOddHitSelectCm.Context.tree; rw [TreeIO.pair_width]; omega
      have hHdr1 : width (NarrowOddLiveCommitCm.header s.archive
          (NarrowOddLiveCommitCm.wanted s) ctx) ≤ sourceHeaderWidthCap A := by
        unfold NarrowOddLiveCommitCm.header sourceHeaderWidthCap
        simp only [TreeIO.pair_width]; omega
      have hHdr2 : width (NarrowOddLiveCommitCm.header s.archive
          (NarrowOddLiveCommitCm.wanted s) (NarrowOddHitSelectCm.after ctx a)) ≤
          sourceHeaderWidthCap A := by
        unfold NarrowOddLiveCommitCm.header sourceHeaderWidthCap
        simp only [TreeIO.pair_width]; omega
      have hVRoom : NarrowOddHitSelectCm.Visit.room ⟨a, ctx⟩ ≤
          markedWitnessByteRoomCap A wNum +
            2 * (sourceTrieWidthCap A + (4 * A + 1) + 1) + 1 := by
        unfold NarrowOddHitSelectCm.Visit.room; dsimp only; omega
      have hVPow := Nat.pow_le_pow_left (Nat.add_le_add_right hVRoom 2) hitSelectExp
      have hCntSz : ctx.count.size ≤ A := (BitYSparse.self_size _).trans (by omega)
      have hScanVis : NarrowOddLiveCommitCm.scanVisits ⟨a, ctx⟩ ≤ sourceScanRoomCap A wNum := by
        change (NarrowOddHitSelectCm.Visit.room ⟨a, ctx⟩ + 2) ^ hitSelectExp +
          80 * a.parent.size + 15 * ctx.count.size + 200 + 60 ≤ sourceScanRoomCap A wNum
        unfold sourceScanRoomCap
        omega
      have hSelLen : (NarrowOddHitSelectCm.selected ctx a).length ≤ sourceScanRoomCap A wNum := by
        unfold NarrowOddHitSelectCm.selected
        split
        · simp only [Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len]
          unfold sourceScanRoomCap; omega
        · exact Nat.zero_le _
      refine ⟨hScanVis, ?_, ?_, ?_, hSelLen,
        ih (NarrowOddHitSelectCm.after ctx a) hNextNeedW (by omega)
          (fun x hx => hRemW x (List.mem_cons_of_mem _ hx))⟩
      · unfold sourceScanRoomCap; omega
      · unfold sourceScanRoomCap; omega
      · unfold sourceScanRoomCap; omega
  exact go (NarrowOddLiveCommitCm.start s) hits hTrie0 (by simpa [NarrowOddLiveCommitCm.start] using hHitsLen) hHitsW

private theorem keepList_mem_sub :
    ∀ (ctx : NarrowOddHitSelectCm.Context) (xs : List Archive) (a : Archive),
      a ∈ NarrowOddHitSelectCm.keepList ctx xs → a ∈ xs
  | _, [], _, h => nomatch h
  | ctx, x :: xs, a, h => by
    simp only [NarrowOddHitSelectCm.keepList] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (keepList_mem_sub _ xs a htl)
    · exact List.mem_cons_of_mem _ (keepList_mem_sub _ xs a h)

private theorem collectFits_of_rooms (s : Request) (hits : List Archive) {A wNum : ℕ}
    (hTree : width s.archive.tree ≤ A)
    (hHitsLen : hits.length ≤ A)
    (hHitsW : ∀ a ∈ hits, width a.tree ≤ markedWitnessByteRoomCap A wNum) :
    NarrowOddCertificateCommitCm.CollectFits (sourceCollectRoomCap A wNum)
      s.archive (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits)
      [] (NarrowOddLiveCommitCm.chosen s hits) := by
  have ⟨_, _, _, _, _, _, _, hAlgLen⟩ := archive_components_le s.archive
  have hWantedLe : NarrowOddLiveCommitCm.wanted s ≤ A :=
    (NarrowOddTrieEnvelopeCm.wanted_bound s).trans (hAlgLen.trans hTree)
  have hFoundLe : NarrowOddLiveCommitCm.found s hits ≤ A := by
    have h1 := after_count_le (NarrowOddLiveCommitCm.start s) hits
    change (NarrowOddHitSelectCm.final (NarrowOddLiveCommitCm.start s) hits).count ≤ A
    have h0 : (NarrowOddLiveCommitCm.start s).count = 0 := rfl
    omega
  have hChosenLen : (NarrowOddLiveCommitCm.chosen s hits).length ≤ A :=
    (NarrowOddNativeLocalRateCm.chosen_le s hits).trans hWantedLe
  have hChosenW : ∀ a ∈ NarrowOddLiveCommitCm.chosen s hits,
      width a.tree ≤ markedWitnessByteRoomCap A wNum :=
    fun a ha => hHitsW a (keepList_mem_sub _ _ a ha)
  have hWW : width (num (NarrowOddLiveCommitCm.wanted s)) ≤ 4 * A + 1 :=
    (Genus.width_num _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 ((BitYSparse.self_size _).trans hWantedLe)) 1)
  have hFW : width (num (NarrowOddLiveCommitCm.found s hits)) ≤ 4 * A + 1 :=
    (Genus.width_num _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 ((BitYSparse.self_size _).trans hFoundLe)) 1)
  have go : ∀ (rev sel : List Archive),
      rev.length + sel.length ≤ A →
      (∀ a ∈ rev, width a.tree ≤ markedWitnessByteRoomCap A wNum) →
      (∀ a ∈ sel, width a.tree ≤ markedWitnessByteRoomCap A wNum) →
      NarrowOddCertificateCommitCm.CollectFits (sourceCollectRoomCap A wNum)
        s.archive (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits) rev sel := by
    intro rev sel
    induction sel generalizing rev with
    | nil => intros; trivial
    | cons a tl ih =>
      intro hLenSum hRevW hSelW
      simp only [List.length_cons] at hLenSum
      have haW := hSelW a List.mem_cons_self
      have hRevList := (listTree_archive_width_le rev hRevW).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show rev.length ≤ A by omega)) 1)
      have hConsW : ∀ x ∈ a :: rev, width x.tree ≤ markedWitnessByteRoomCap A wNum := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hr; exact haW; exact hRevW x hr
      have hNextList := (listTree_archive_width_le (a :: rev) hConsW).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show (a :: rev).length ≤ A by
          simp only [List.length_cons]; omega)) 1)
      have hCtx1 : width (NarrowOddCertificateCommitCm.context s.archive
          (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits) rev) ≤
          sourceCollectRoomCap A wNum := by
        unfold NarrowOddCertificateCommitCm.context sourceCollectRoomCap
        simp only [TreeIO.pair_width]; omega
      have hCtx2 : width (NarrowOddCertificateCommitCm.context s.archive
          (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits) (a :: rev)) ≤
          sourceCollectRoomCap A wNum := by
        unfold NarrowOddCertificateCommitCm.context sourceCollectRoomCap
        simp only [TreeIO.pair_width]; omega
      refine ⟨by unfold sourceCollectRoomCap; omega,
        by unfold sourceCollectRoomCap; omega,
        hCtx1, hCtx2,
        ih (a :: rev) (by simp only [List.length_cons]; omega) hConsW
          (fun x hx => hSelW x (List.mem_cons_of_mem _ hx))⟩
  exact go [] (NarrowOddLiveCommitCm.chosen s hits)
    (by simpa only [List.length_nil, Nat.zero_add] using hChosenLen)
    (by intro a ha; nomatch ha) hChosenW

theorem sourceLap_price_le_envelope (wNum : ℕ) (s : Request) (hits : List Archive)
    {A loSize hiSize : ℕ}
    (hTree : width s.archive.tree ≤ A)
    (hLo : s.lower.size ≤ loSize) (hHi : s.upper.size ≤ hiSize)
    (hHitsLen : hits.length ≤ A)
    (hHitsW : ∀ a ∈ hits, width a.tree ≤ markedWitnessByteRoomCap A wNum) :
    NarrowOddSourceLapCm.price wNum (markedWitnessByteRoomCap A wNum)
      (markedWitnessByteRoomCap A wNum + 1) A
      (sourceScanRoomCap A wNum) (sourceCollectRoomCap A wNum) s hits ≤
    sourceLapEnvelopeRoomCap A loSize hiSize wNum := by
  let bCap := markedWitnessByteRoomCap A wNum
  let OOrd := bCap + 1
  let SOrd := sourceScanRoomCap A wNum
  let BOrd := sourceCollectRoomCap A wNum
  rw [NarrowOddNativeLocalRateCm.source_split]
  have ⟨_, hInpW, _, _, _⟩ := shell_request_basic_bounds s hTree hLo hHi
  have ⟨_, _, _, hParSz, _, _, hAlgW, hAlgLen⟩ := archive_components_le s.archive
  have hWantedLe : NarrowOddLiveCommitCm.wanted s ≤ A :=
    (NarrowOddTrieEnvelopeCm.wanted_bound s).trans (hAlgLen.trans hTree)
  have hFoundLe : NarrowOddLiveCommitCm.found s hits ≤ A := by
    have h1 := after_count_le (NarrowOddLiveCommitCm.start s) hits
    have h0 : (NarrowOddLiveCommitCm.start s).count = 0 := rfl
    change (NarrowOddHitSelectCm.final (NarrowOddLiveCommitCm.start s) hits).count ≤ A
    omega
  have hChosenLen : (NarrowOddLiveCommitCm.chosen s hits).length ≤ A :=
    (NarrowOddNativeLocalRateCm.chosen_le s hits).trans hWantedLe
  have hChosenW : ∀ a ∈ NarrowOddLiveCommitCm.chosen s hits,
      width a.tree ≤ markedWitnessByteRoomCap A wNum :=
    fun a ha => hHitsW a (keepList_mem_sub _ _ a ha)
  have hWW : width (num (NarrowOddLiveCommitCm.wanted s)) ≤ 4 * A + 1 :=
    (Genus.width_num _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 ((BitYSparse.self_size _).trans hWantedLe)) 1)
  have hFW : width (num (NarrowOddLiveCommitCm.found s hits)) ≤ 4 * A + 1 :=
    (Genus.width_num _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 ((BitYSparse.self_size _).trans hFoundLe)) 1)
  have hTrie0 := source_trie_width_le s hTree
  have hStartHdrW : width (NarrowOddLiveCommitCm.header s.archive
      (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.start s)) ≤ sourceHeaderWidthCap A := by
    unfold NarrowOddLiveCommitCm.header NarrowOddHitSelectCm.Context.tree sourceHeaderWidthCap
    have hZeroW : width (num (0 : ℕ)) ≤ 4 * A + 1 := by
      have : width (num (0 : ℕ)) = 1 := rfl; omega
    change width (.pair s.archive.tree (.pair (num (NarrowOddLiveCommitCm.wanted s))
      (.pair (NarrowOddLiveCommitCm.start s).need (num 0)))) ≤ _
    simp only [TreeIO.pair_width]; omega
  have hFinalNeedW : width (NarrowOddHitSelectCm.final (NarrowOddLiveCommitCm.start s) hits).need ≤
      sourceTrieWidthCap A :=
    (NarrowOddTrieEnvelopeCm.final_width _ _).trans hTrie0
  have hFinalHdrW : width (NarrowOddLiveCommitCm.header s.archive
      (NarrowOddLiveCommitCm.wanted s)
      (NarrowOddHitSelectCm.final (NarrowOddLiveCommitCm.start s) hits)) ≤ sourceHeaderWidthCap A := by
    unfold NarrowOddLiveCommitCm.header NarrowOddHitSelectCm.Context.tree sourceHeaderWidthCap
    simp only [TreeIO.pair_width]
    have hCntEq : (NarrowOddHitSelectCm.final (NarrowOddLiveCommitCm.start s) hits).count =
        NarrowOddLiveCommitCm.found s hits := rfl
    rw [hCntEq]
    omega
  have hCtxEmptyW : width (NarrowOddCertificateCommitCm.context s.archive
      (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits) []) ≤ BOrd := by
    have hNilW : width (BitYPrivate.listTree Archive.tree ([] : List Archive)) = 1 := rfl
    dsimp only [BOrd]
    unfold NarrowOddCertificateCommitCm.context sourceCollectRoomCap
    simp only [TreeIO.pair_width]
    rw [hNilW]
    omega
  have hCtxRevW : width (NarrowOddCertificateCommitCm.context s.archive
      (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits)
      (NarrowOddLiveCommitCm.chosen s hits).reverse) ≤ BOrd := by
    have hRevList : width (BitYPrivate.listTree Archive.tree
        (NarrowOddLiveCommitCm.chosen s hits).reverse) ≤
        A * (markedWitnessByteRoomCap A wNum + 1) + 1 := by
      have h1 := listTree_archive_width_le (NarrowOddLiveCommitCm.chosen s hits).reverse
        (fun a ha => hChosenW a (List.mem_reverse.mp ha))
      rw [List.length_reverse] at h1
      exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hChosenLen) 1)
    dsimp only [BOrd]
    unfold NarrowOddCertificateCommitCm.context sourceCollectRoomCap
    simp only [TreeIO.pair_width]
    omega
  have hOutW : width (NarrowOddSourceLapCm.output s hits) ≤ certRecordRoomCap A wNum := by
    unfold NarrowOddSourceLapCm.output NarrowOddCertificateCommitCm.selectedTree
    split
    · have hParW := Genus.width_num s.archive.parent
      have hParSzA := hParSz.trans hTree
      have hSelList := (listTree_archive_width_le (NarrowOddLiveCommitCm.chosen s hits) hChosenW).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hChosenLen) 1)
      have hConsTree : BitYPrivate.listTree Archive.tree
          (s.archive :: NarrowOddLiveCommitCm.chosen s hits) =
          .pair s.archive.tree (BitYPrivate.listTree Archive.tree
            (NarrowOddLiveCommitCm.chosen s hits)) := rfl
      unfold record NarrowOddCertificateCommitCm.certificate certRecordRoomCap
      dsimp only
      rw [hConsTree]
      simp only [TreeIO.pair_width]
      omega
    · rw [TreeIO.nil_width]; unfold certRecordRoomCap; omega
  have hBits := (bitFlagScan_factors_bits_le s.archive.algebraic.factors).trans
    (by omega : 3 * width (BitYPrivate.factorsTree s.archive.algebraic.factors) + 1 ≤ 3 * A + 1)
  have hNeedRoom : NarrowOddSourceNeedCm.room s ≤ shellInputWidthCap A loSize hiSize + (3 * A + 1) + 1 := by
    unfold NarrowOddSourceNeedCm.room; omega
  have hRedLe : BitYFlag.reduceCost (NarrowOddSourceNeedCm.terms s).length A ≤
      BitYFlag.reduceCost A A := by
    have hTL : (NarrowOddSourceNeedCm.terms s).length ≤ A := by
      simpa only [NarrowOddSourceNeedCm.terms, List.length_map] using hAlgLen.trans hTree
    unfold BitYFlag.reduceCost BitYSparseMount.unit; gcongr
  have hFlagSizes : ∀ p ∈ SparseParityRuns.flags id (NarrowOddSourceNeedCm.terms s), p.size ≤ A := by
    intro p hp
    obtain ⟨pe, hpe, rfl⟩ := flags_mem_terms hp
    exact (factorsTree_mem_sizes_le s.archive.algebraic.factors hpe).1.trans (hAlgW.trans hTree)
  have hNeedFee := sourceNeed_fee_le s.lower s.upper
    (SparseParityRuns.flags id (NarrowOddSourceNeedCm.terms s)) hLo hHi hFlagSizes
    ((flags_terms_len_le s).trans (hAlgLen.trans hTree))
  have hInitVisLe : NarrowOddLiveCommitCm.initVisits s A ≤
      (shellInputWidthCap A loSize hiSize + (3 * A + 1) + 1 + 2) ^ sourceNeedExp +
        BitYFlag.reduceCost A A +
        (10 + A * (150 * (loSize + hiSize + 2 * A + 2) + 250)) + 80 := by
    change (NarrowOddSourceNeedCm.room s + 2) ^ sourceNeedExp +
      BitYFlag.reduceCost (NarrowOddSourceNeedCm.terms s).length A +
      NarrowOddSourceNeedCm.fee s.lower s.upper
        (SparseParityRuns.flags id (NarrowOddSourceNeedCm.terms s)) + 30 + 50 ≤ _
    have hPow := Nat.pow_le_pow_left (Nat.add_le_add_right hNeedRoom 2) sourceNeedExp
    omega
  have hFeeInitLe : NarrowOddLiveCommitCm.FeeInit s A ≤
      2 + TreeIO.cubic NarrowOddLiveCommitCm.initProgram
        (40 * shellInputWidthCap A loSize hiSize +
          40 * (sourceHeaderWidthCap A + 2) +
          ((shellInputWidthCap A loSize hiSize + (3 * A + 1) + 1 + 2) ^ sourceNeedExp +
            BitYFlag.reduceCost A A +
            (10 + A * (150 * (loSize + hiSize + 2 * A + 2) + 250)) + 80) + 40) := by
    unfold NarrowOddLiveCommitCm.FeeInit
    have hBit : width (T.bit false) = 1 := rfl
    have hCub : TreeIO.bill NarrowOddLiveCommitCm.initProgram (BandShellRequestsCm.input s)
        (NarrowOddLiveCommitCm.header s.archive (NarrowOddLiveCommitCm.wanted s)
          (NarrowOddLiveCommitCm.start s)) false (NarrowOddLiveCommitCm.initVisits s A) ≤
        TreeIO.cubic NarrowOddLiveCommitCm.initProgram
          (40 * shellInputWidthCap A loSize hiSize +
            40 * (sourceHeaderWidthCap A + 2) +
            ((shellInputWidthCap A loSize hiSize + (3 * A + 1) + 1 + 2) ^ sourceNeedExp +
              BitYFlag.reduceCost A A +
              (10 + A * (150 * (loSize + hiSize + 2 * A + 2) + 250)) + 80) + 40) := by
      apply TreeIO.cubic_bound
      unfold TreeIO.visits; omega
    omega
  have hFeePrepLe : NarrowOddLiveCommitCm.FeePrepare s hits ≤
      2 + TreeIO.cubic NarrowOddLiveCommitCm.prepareProgram
        (40 * sourceHeaderWidthCap A + 40 * (BOrd + 2) + 24 + 40) := by
    unfold NarrowOddLiveCommitCm.FeePrepare
    have hBit : width (T.bit false) = 1 := rfl
    have hCub : TreeIO.bill NarrowOddLiveCommitCm.prepareProgram
        (NarrowOddLiveCommitCm.header s.archive (NarrowOddLiveCommitCm.wanted s)
          (NarrowOddHitSelectCm.final (NarrowOddLiveCommitCm.start s) hits))
        (NarrowOddCertificateCommitCm.context s.archive (NarrowOddLiveCommitCm.wanted s)
          (NarrowOddLiveCommitCm.found s hits) []) false 24 ≤
        TreeIO.cubic NarrowOddLiveCommitCm.prepareProgram
          (40 * sourceHeaderWidthCap A + 40 * (BOrd + 2) + 24 + 40) := by
      apply TreeIO.cubic_bound
      unfold TreeIO.visits; omega
    omega
  have hCommVisLe : NarrowOddCertificateCommitCm.visits s.archive
      (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits)
      (NarrowOddLiveCommitCm.chosen s hits) ≤ 76 * A + 30 * A + 220 := by
    unfold NarrowOddCertificateCommitCm.visits
    have hMin := (min_le_left (NarrowOddLiveCommitCm.wanted s).size
      (NarrowOddLiveCommitCm.found s hits).size).trans
      ((BitYSparse.self_size _).trans hWantedLe)
    omega
  have hWalkCollLe : Walk.price NarrowOddCertificateCommitCm.collectProgram BOrd
      (NarrowOddLiveCommitCm.chosen s hits).length ≤
      Walk.price NarrowOddCertificateCommitCm.collectProgram BOrd A := by
    unfold Walk.price; gcongr
  have hFeeCommLe : NarrowOddCertificateCommitCm.price BOrd s.archive
      (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits)
      (NarrowOddLiveCommitCm.chosen s hits) ≤
      Walk.price NarrowOddCertificateCommitCm.collectProgram BOrd A + 3 +
        TreeIO.cubic NarrowOddCertificateCommitCm.commitProgram
          (40 * BOrd + 40 * (certRecordRoomCap A wNum + 2) +
            (76 * A + 30 * A + 220) + 40) := by
    unfold NarrowOddCertificateCommitCm.price
    have hCub : TreeIO.bill NarrowOddCertificateCommitCm.commitProgram
        (NarrowOddCertificateCommitCm.context s.archive (NarrowOddLiveCommitCm.wanted s)
          (NarrowOddLiveCommitCm.found s hits) (NarrowOddLiveCommitCm.chosen s hits).reverse)
        (NarrowOddCertificateCommitCm.selectedTree s.archive (NarrowOddLiveCommitCm.chosen s hits)
          (NarrowOddLiveCommitCm.wanted s) (NarrowOddLiveCommitCm.found s hits))
        false
        (NarrowOddCertificateCommitCm.visits s.archive (NarrowOddLiveCommitCm.wanted s)
          (NarrowOddLiveCommitCm.found s hits) (NarrowOddLiveCommitCm.chosen s hits)) ≤
        TreeIO.cubic NarrowOddCertificateCommitCm.commitProgram
          (40 * BOrd + 40 * (certRecordRoomCap A wNum + 2) +
            (76 * A + 30 * A + 220) + 40) := by
      apply TreeIO.cubic_bound
      have hEqOut : NarrowOddCertificateCommitCm.selectedTree s.archive
          (NarrowOddLiveCommitCm.chosen s hits) (NarrowOddLiveCommitCm.wanted s)
          (NarrowOddLiveCommitCm.found s hits) = NarrowOddSourceLapCm.output s hits := rfl
      rw [hEqOut]
      unfold TreeIO.visits
      omega
    omega
  have hHitLe : NarrowOddNativeLocalRateCm.hitFee wNum bCap OOrd SOrd hits.length ≤
      NarrowOddNativeLocalRateCm.hitFee wNum bCap OOrd SOrd A := by
    unfold NarrowOddNativeLocalRateCm.hitFee BulkMatchedCollectAllCm.charge
      NarrowAllHitChronologyCm.price Walk.price
    gcongr
  unfold NarrowOddNativeLocalRateCm.localFee sourceLapEnvelopeRoomCap
  dsimp only [bCap, OOrd, SOrd, BOrd] at *
  omega

/-- Bounded refinement of `exists_canon_sourceQueue_trace` using explicit `Rate 0` rooms and
giving `srcWork ≤ srcReqs.length * (sourceLapEnvelopeRoomCap A loSize hiSize wNum + 2) + 1`! -/
theorem exists_canon_sourceQueue_trace_bounded (wNum : ℕ)
    (es : List BulkMarkedRadixCm.Entry) (i : ℕ) (ss : List Request)
    {A loSize hiSize : ℕ}
    (hEsW : ∀ e ∈ es, width e.witness.tree ≤ markedWitnessByteRoomCap A wNum)
    (hSsW : ∀ r ∈ ss, width r.archive.tree ≤ A ∧ r.lower.size ≤ loSize ∧ r.upper.size ≤ hiSize) :
    let bCap := markedWitnessByteRoomCap A wNum
    let hs := Wave3GConcreteGoldenNarrowPlanBridgeCm.canonWitnesses wNum es i ss
    ∃ srcWork : ℕ,
      srcWork ≤ ss.length * (sourceLapEnvelopeRoomCap A loSize hiSize wNum + 2) + 1 ∧
      NarrowOddSourceQueueCm.Trace wNum bCap (bCap + 1) A
        (sourceScanRoomCap A wNum) (sourceCollectRoomCap A wNum) es i ss hs srcWork ∧
      (∀ hits ∈ hs, ∀ a ∈ hits, ∃ e ∈ es, a = e.witness) := by
  intro bCap hs
  obtain ⟨O0, W0, S0, B0, w0, _, hTr0, hFromEs⟩ :=
    Wave3GConcreteGoldenNarrowPlanBridgeCm.exists_canon_sourceQueue_trace wNum bCap es i ss
  change NarrowOddSourceQueueCm.Trace wNum bCap O0 W0 S0 B0 es i ss hs w0 at hTr0
  have hReindex :
      ∀ {i' : ℕ} {ss' : List Request} {hs' : List (List Archive)} {w' : ℕ},
        NarrowOddSourceQueueCm.Trace wNum bCap O0 W0 S0 B0 es i' ss' hs' w' →
        (∀ r ∈ ss', width r.archive.tree ≤ A ∧ r.lower.size ≤ loSize ∧ r.upper.size ≤ hiSize) →
        (∀ hits ∈ hs', ∀ a ∈ hits, ∃ e ∈ es, a = e.witness) →
        ∃ wNew : ℕ,
          NarrowOddSourceQueueCm.Trace wNum bCap (bCap + 1) A
            (sourceScanRoomCap A wNum) (sourceCollectRoomCap A wNum) es i' ss' hs' wNew ∧
          (∀ pair ∈ ss'.zip hs',
            NarrowOddSourceLapCm.price wNum bCap (bCap + 1) A
              (sourceScanRoomCap A wNum) (sourceCollectRoomCap A wNum) pair.1 pair.2 ≤
            sourceLapEnvelopeRoomCap A loSize hiSize wNum) := by
    intro i' ss' hs' w' tr hSW hHW
    induction tr with
    | stop j => exact ⟨1, .stop j, by intro pair hp; nomatch hp⟩
    | @step j s rest hits restHs later exactHits _ tail ih =>
      obtain ⟨hTrS, hLoS, hHiS⟩ := hSW s List.mem_cons_self
      have hHitsLen : hits.length ≤ A :=
        (NarrowOddTicketChargeCm.local_count exactHits).trans
          ((archive_components_le s.archive).2.2.2.2.2.2.2.trans hTrS)
      have hHitsW : ∀ a ∈ hits, width a.tree ≤ bCap := by
        intro a ha
        obtain ⟨e, he, rfl⟩ := hHW hits List.mem_cons_self a ha
        exact hEsW e he
      have hFitsNew : NarrowOddSourceQueueCm.Fits s hits (bCap + 1) A
          (sourceScanRoomCap A wNum) (sourceCollectRoomCap A wNum) := by
        refine ⟨?_, ?_, scanFits_of_rooms s hits hTrS hHitsLen hHitsW,
          collectFits_of_rooms s hits hTrS hHitsLen hHitsW⟩
        · intro a ha
          unfold NarrowAllHitChronologyCm.room
          exact Nat.add_le_add_right (hHitsW a ha) 1
        · intro e he
          obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp he
          exact (factorsTree_mem_sizes_le s.archive.algebraic.factors hpe).1.trans
            ((archive_components_le s.archive).2.2.2.2.2.2.1.trans hTrS)
      obtain ⟨wTail, hTailNew, hTailEnv⟩ := ih
        (fun r hr => hSW r (List.mem_cons_of_mem _ hr))
        (fun h hh => hHW h (List.mem_cons_of_mem _ hh))
      refine ⟨_, .step exactHits hFitsNew hTailNew, ?_⟩
      intro pair hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact sourceLap_price_le_envelope wNum s hits hTrS hLoS hHiS hHitsLen hHitsW
      · exact hTailEnv pair htl
  obtain ⟨srcWork, hTrNew, hEnv⟩ := hReindex hTr0 hSsW hFromEs
  exact ⟨srcWork, NarrowOddTicketChargeCm.queue_bound hTrNew hEnv, hTrNew, hFromEs⟩

/-- Bound `width (record cert) ≤ certRecordRoomCap A wNum` for every `some cert ∈ options ss hs`. -/
theorem cert_record_width_le_of_options {ss : List Request} {hs : List (List Archive)}
    {A wNum : ℕ}
    (hSs : ∀ r ∈ ss, width r.archive.tree ≤ A)
    (hHs : ∀ hits ∈ hs, ∀ a ∈ hits, width a.tree ≤ markedWitnessByteRoomCap A wNum)
    {cert : Certificate} (hMem : some cert ∈ NarrowOddHistoryEvidenceCm.options ss hs) :
    width (record cert) ≤ certRecordRoomCap A wNum := by
  obtain ⟨s, hsMem, hits, hHitsMem, _, rfl⟩ :=
    NarrowOddHistoryEvidenceCm.exact_archive ss hs cert hMem
  have hTrS := hSs s hsMem
  have ⟨_, _, _, hParSz, _, _, _, hAlgLen⟩ := archive_components_le s.archive
  have hWantedLe : NarrowOddLiveCommitCm.wanted s ≤ A :=
    (NarrowOddTrieEnvelopeCm.wanted_bound s).trans (hAlgLen.trans hTrS)
  have hChosenLen : (NarrowOddLiveCommitCm.chosen s hits).length ≤ A :=
    (NarrowOddNativeLocalRateCm.chosen_le s hits).trans hWantedLe
  have hChosenW : ∀ a ∈ NarrowOddLiveCommitCm.chosen s hits,
      width a.tree ≤ markedWitnessByteRoomCap A wNum :=
    fun a ha => hHs hits hHitsMem a (keepList_mem_sub _ _ a ha)
  have hParW := Genus.width_num s.archive.parent
  have hParSzA := hParSz.trans hTrS
  have hSelList := (listTree_archive_width_le (NarrowOddLiveCommitCm.chosen s hits) hChosenW).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hChosenLen) 1)
  have hConsTree : BitYPrivate.listTree Archive.tree
      (s.archive :: NarrowOddLiveCommitCm.chosen s hits) =
      .pair s.archive.tree (BitYPrivate.listTree Archive.tree
        (NarrowOddLiveCommitCm.chosen s hits)) := rfl
  unfold record NarrowOddCertificateCommitCm.certificate certRecordRoomCap
  dsimp only
  rw [hConsTree]
  simp only [TreeIO.pair_width]
  omega

theorem denseByteCap_le_room (cs : List (Option Certificate)) (targets : List ℕ)
    {A wNum : ℕ}
    (hCerts : ∀ cert, some cert ∈ cs → width (record cert) ≤ certRecordRoomCap A wNum) :
    Wave3GConcreteGoldenOddNarrowBandExecCm.denseByteCap cs targets ≤ certRecordRoomCap A wNum := by
  have hb1 : (NarrowOddTargetRowsCm.rows cs).foldr (fun r acc => max acc r.2.length) 0 ≤
      certRecordRoomCap A wNum := by
    apply foldr_max_le _ 0 _ _ (Nat.zero_le _)
    intro r hr
    obtain ⟨cOpt, hcMem, hcEq⟩ := List.mem_filterMap.mp hr
    cases cOpt with
    | none => simp [NarrowOddTargetRowsCm.numbered] at hcEq
    | some cert =>
      simp only [NarrowOddTargetRowsCm.numbered, Option.map_some, Option.some.injEq] at hcEq
      subst hcEq
      exact hCerts cert hcMem
  apply foldr_max_le _ _ _ _ hb1
  intro t ht
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
  cases hFind : NarrowOddTargetLookupCm.first q cs with
  | none =>
    simp only [Option.map_none, Option.getD_none, TreeIO.nil_width]
    unfold certRecordRoomCap; omega
  | some cert =>
    have hInCs : some cert ∈ cs := by
      have h1 := List.mem_of_find?_eq_some hFind
      obtain ⟨o, ho, hid⟩ := List.mem_filterMap.mp h1
      cases o with
      | none => simp at hid
      | some c2 => simp at hid; subst c2; exact ho
    simpa only [Option.map_some, Option.getD_some] using hCerts cert hInCs

theorem denseRowCap_le_room (wTarget : ℕ) (jobs : List NarrowOddTargetRowsCm.Job)
    {A wNum : ℕ}
    (hW : ∀ j ∈ jobs, j.width = wTarget)
    (hCerts : ∀ j ∈ jobs, width (NarrowOddTargetRowsCm.input j) ≤ certRecordRoomCap A wNum) :
    Wave3GConcreteGoldenOddNarrowBandExecCm.denseRowCap jobs ≤ denseRowRoomCap A wNum wTarget := by
  apply foldr_max_le _ 0 _ _ (Nat.zero_le _)
  intro j hj
  have hjW := hW j hj
  have hjC := hCerts j hj
  have hCtxW : width (NarrowOddTargetRowsCm.context j) ≤ 4 * wTarget + 1 := by
    unfold NarrowOddTargetRowsCm.context
    rw [hjW]
    exact (Genus.width_num wTarget).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (BitYSparse.self_size wTarget)) 1)
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold NarrowOddTargetRowsCm.room denseRowRoomCap
    rw [hjW]; omega
  · unfold denseRowRoomCap; omega
  · unfold denseRowRoomCap; omega
  · unfold NarrowOddTargetRowsCm.output
    rw [hjW]
    cases hCert : j.certificate with
    | none => simp [NarrowOddTargetRowsCm.numbered, BitTape.input, BitTape.block]
    | some cert =>
      simp only [NarrowOddTargetRowsCm.numbered, Option.map_some, Option.toList_some,
        BitTape.input, BitTape.block, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        BitTape.length_stage]
      have hEq : (word (record cert)).length = width (NarrowOddTargetRowsCm.input j) := by
        simp [NarrowOddTargetRowsCm.input, NarrowOddTargetRowsCm.raw, hCert]; rfl
      rw [hEq]
      unfold denseRowRoomCap; omega



/-! ### Section 4B. Bounded Deterministic Mounts (`Caps`, `BandWire`, `Width`, `OrdinalPlan`) -/

theorem width_follow_le : ∀ (path : List Bool) (t : T),
    width (RunBandPlanCm.follow path t) ≤ width t
  | [], _ => le_rfl
  | false :: rest, t => (width_follow_le rest t.left).trans (width_left_le t)
  | true :: rest, t => (width_follow_le rest t.right).trans (width_right_le t)

@[expose] def residentProjFeeCap (path : List Bool) (inW outW : ℕ) : ℕ :=
  3 * inW + 4 * outW + 15 +
    TreeIO.cubic (RunBandPlanCm.select path)
      (40 * inW + 40 * (outW + 4) + RunBandPlanCm.selectFee path + 40)

theorem residentProjFeeCap_mono (path : List Bool) {i₁ i₂ o₁ o₂ : ℕ}
    (hi : i₁ ≤ i₂) (ho : o₁ ≤ o₂) :
    residentProjFeeCap path i₁ o₁ ≤ residentProjFeeCap path i₂ o₂ := by
  have hCub := treeIO_cubic_mono (RunBandPlanCm.select path)
    (show 40 * i₁ + 40 * (o₁ + 4) + RunBandPlanCm.selectFee path + 40 ≤
      40 * i₂ + 40 * (o₂ + 4) + RunBandPlanCm.selectFee path + 40 by omega)
  unfold residentProjFeeCap; omega

theorem residentProjFeeCap_rate {X : ℕ → Type} (path : List Bool) {inW outW : Cost X}
    (hIn : Rate 0 inW) (hOut : Rate 0 outW) :
    Rate 0 (fun N x => residentProjFeeCap path (inW N x) (outW N x)) := by
  let c := Rate.c (X := X)
  have hGas := ((((c 40).left hIn).add ((c 40).left (hOut.add (c 4)))).add
    (c (RunBandPlanCm.selectFee path))).add (c 40)
  have hCub : Rate 0 (fun N x => TreeIO.cubic (RunBandPlanCm.select path)
      (40 * inW N x + 40 * (outW N x + 4) + RunBandPlanCm.selectFee path + 40)) :=
    (TreeIO.cubic_rate (RunBandPlanCm.select path) hGas).widen (by linarith)
  exact ((((c 3).left hIn).add ((c 4).left hOut)).add (c 15)).add hCub

theorem residentProj_fee_le (path : List Bool) (x : T) {inW outW : ℕ}
    (hIn : width x ≤ inW) (hOut : width (RunBandPlanCm.follow path x) ≤ outW) :
    ResidentTreeProjectionCm.fee path x ≤ residentProjFeeCap path inW outW := by
  have hCub : TreeIO.bill (RunBandPlanCm.select path) x (RunBandPlanCm.follow path x) false
      (RunBandPlanCm.selectFee path) ≤
      TreeIO.cubic (RunBandPlanCm.select path)
        (40 * inW + 40 * (outW + 4) + RunBandPlanCm.selectFee path + 40) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    have hBit : width (T.bit false) = 1 := rfl
    omega
  unfold ResidentTreeProjectionCm.fee residentProjFeeCap
  dsimp only
  omega

/-- 1. `NarrowHistoryCapsMountCm.block` bounded execution & `Rate 0` cap. -/
def capsMountCap (N headerW : ℕ) : ℕ :=
  residentProjFeeCap [true, true, true, false] headerW (4 * N.size + 1) +
    NarrowCensusCapsWireCm.price N +
    ResidentTreeProjectionCm.fee [false] (NarrowCensusCapsWireCm.output N) +
    ResidentTreeProjectionCm.fee [true] (NarrowCensusCapsWireCm.output N) +
    width (NarrowCensusCapsWireCm.output N) + 15

theorem capsMountCap_mono (N : ℕ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    capsMountCap N h₁ ≤ capsMountCap N h₂ := by
  have h1 := residentProjFeeCap_mono [true, true, true, false] hh (le_refl (4 * N.size + 1))
  unfold capsMountCap; omega

theorem capsMountCap_rate {X : ℕ → Type} {headerW : Cost X} (hHdr : Rate 0 headerW) :
    Rate 0 (fun N x => capsMountCap N (headerW N x)) := by
  let c := Rate.c (X := X)
  have hNW : Rate 0 (fun N (_ : X N) => 4 * N.size + 1) := ((c 4).left Rate.bits).add (c 1)
  have hProjHead := residentProjFeeCap_rate [true, true, true, false] hHdr hNW
  have hSrcSz : Rate 0 (fun N (_ : X N) => (NarrowScheduledCapsCm.sourceCap N).size) :=
    (NarrowScheduledCapsCm.source_rate (X := X)).size
  have hBlkSz : Rate 0 (fun N (_ : X N) => (NarrowScheduledCapsCm.bulkCap N).size) :=
    (NarrowScheduledCapsCm.bulk_rate (X := X)).size
  have hOutW : Rate 0 (fun N (_ : X N) => width (NarrowCensusCapsWireCm.output N)) := by
    apply ((((c 4).left hSrcSz).add ((c 4).left hBlkSz)).add (c 7)).mono
    exact Eventually.of_forall fun N _ => by
      have hs := Genus.width_num (NarrowScheduledCapsCm.sourceCap N)
      have hb := Genus.width_num (NarrowScheduledCapsCm.bulkCap N)
      unfold NarrowCensusCapsWireCm.output NarrowGroupFramesCm.context
      simp only [Option.elim_none, TreeIO.pair_width, TreeIO.nil_width]
      omega
  have hVisN : Rate 0 (fun N (_ : X N) => NarrowCensusCapsWireCm.visits N) :=
    (((Rate.bits (X := X)).add (c 2)).pow censusCapsExp).add (c 2)
  have hGasN := ((((c 40).left hNW).add ((c 40).left (hOutW.add (c 4)))).add hVisN).add (c 40)
  have hPriceN : Rate 0 (fun N (_ : X N) => NarrowCensusCapsWireCm.price N) := by
    apply ((TreeIO.cubic_rate NarrowCensusCapsWireCm.program hGasN).widen (by linarith)).mono
    exact Eventually.of_forall fun N _ => by
      unfold NarrowCensusCapsWireCm.price
      apply TreeIO.cubic_bound
      unfold TreeIO.visits
      have hN := Genus.width_num N
      have hBit : width (T.bit true) = 3 := rfl
      omega
  have hFeeFalse : Rate 0 (fun N (_ : X N) =>
      ResidentTreeProjectionCm.fee [false] (NarrowCensusCapsWireCm.output N)) :=
    (residentProjFeeCap_rate [false] hOutW hOutW).mono (Eventually.of_forall fun N _ =>
      residentProj_fee_le [false] _ le_rfl (width_follow_le [false] _))
  have hFeeTrue : Rate 0 (fun N (_ : X N) =>
      ResidentTreeProjectionCm.fee [true] (NarrowCensusCapsWireCm.output N)) :=
    (residentProjFeeCap_rate [true] hOutW hOutW).mono (Eventually.of_forall fun N _ =>
      residentProj_fee_le [true] _ le_rfl (width_follow_le [true] _))
  exact (((((hProjHead.add hPriceN).add hFeeFalse).add hFeeTrue).add hOutW).add (c 15))

open private firstPort arm select_cap located changeAt first from NarrowHistoryCapsMountCm in
theorem capsMount_exec_bounded (m : Store NarrowHistoryShellMountCm.Tape Cell)
    (N n Q r : ℕ) (seed : T) (pos : 0 < N)
    (read : m NarrowHistoryCapsMountCm.headerAt =
      tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (sourceBlank : m NarrowHistoryCapsMountCm.sourceAt = [])
    (bulkBlank : m NarrowHistoryCapsMountCm.bulkAt = [])
    {headerW : ℕ}
    (hHdrW : width (CompactSourceArchivePlanCm.savedHeader N n Q r seed) ≤ headerW) :
    ∃ work : ℕ, work ≤ capsMountCap N headerW ∧
      NarrowHistoryCapsMountCm.block.Exec m
        (NarrowHistoryCapsMountCm.placed m N true true) work := by
  let : DecidableEq NarrowHistoryCapsMountCm.Full := Classical.decEq _
  let : DecidableEq NarrowHistoryShellMountCm.Tape := Classical.decEq _
  let x := NarrowCensusCapsWireCm.output N
  let empty := RunBandPlanCm.emptyPair
  let ready := NarrowHistoryCapsMountCm.bank m (TreeIO.state (num N) true) empty
  let packed := NarrowHistoryCapsMountCm.bank m (TreeIO.state x true) empty
  let both := NarrowHistoryCapsMountCm.bank (NarrowHistoryCapsMountCm.placed m N true true)
    (TreeIO.state x true) empty
  let after := NarrowHistoryCapsMountCm.bank (NarrowHistoryCapsMountCm.placed m N true true)
    (Pair.setup [] [] [] [.bit true]) empty
  have mount := located m N n Q r seed read
  have flag : arm.Exec (NarrowHistoryCapsMountCm.bank m (TreeIO.state (num N) false) empty) ready 1 := by
    apply Order.Control.exec
    rintro (_ | (p | _))
    · rfl
    · cases p <;> rfl
    · rfl
  have caps := first.subrun (NarrowCensusCapsWireCm.reached pos) (m := ready) (s := packed)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (p | _)) off
      · rfl
      · cases (off.symm.trans (first.forward p (firstPort p) rfl))
      · rfl)
  have sourceRun := select_cap [false] m NarrowHistoryCapsMountCm.sourceAt x sourceBlank
  dsimp only at sourceRun
  have sourceValue : RunBandPlanCm.follow [false] x =
      NarrowGroupFramesCm.context none (NarrowScheduledCapsCm.sourceCap N) := rfl
  rw [sourceValue] at sourceRun
  have sourcePlace : changeAt m NarrowHistoryCapsMountCm.sourceAt
      (tape (RunBandPlanCm.follow [false] x)) =
      NarrowHistoryCapsMountCm.placed m N true false := by
    funext i
    simp [changeAt, NarrowHistoryCapsMountCm.placed, sourceValue, NarrowBandShellsCm.context]
  rw [sourceValue] at sourcePlace
  rw [sourcePlace] at sourceRun
  have different : NarrowHistoryCapsMountCm.bulkAt ≠ NarrowHistoryCapsMountCm.sourceAt := by nofun
  have available : NarrowHistoryCapsMountCm.placed m N true false NarrowHistoryCapsMountCm.bulkAt = [] := by
    simp [NarrowHistoryCapsMountCm.placed, different, bulkBlank]
  have bulkRun := select_cap [true] (NarrowHistoryCapsMountCm.placed m N true false)
    NarrowHistoryCapsMountCm.bulkAt x available
  dsimp only at bulkRun
  have bulkValue : RunBandPlanCm.follow [true] x =
      NarrowGroupFramesCm.context none (NarrowScheduledCapsCm.bulkCap N) := rfl
  rw [bulkValue] at bulkRun
  have full : changeAt (NarrowHistoryCapsMountCm.placed m N true false)
      NarrowHistoryCapsMountCm.bulkAt (tape (RunBandPlanCm.follow [true] x)) =
      NarrowHistoryCapsMountCm.placed m N true true := by
    funext i
    by_cases cutoff : i = NarrowHistoryCapsMountCm.sourceAt
    · subst i; simp [changeAt, NarrowHistoryCapsMountCm.placed, different.symm]
    · simp [changeAt, NarrowHistoryCapsMountCm.placed, cutoff, bulkValue, NarrowBandShellsCm.context]
  rw [bulkValue] at full
  rw [full] at bulkRun
  have clean : (Block.clear (firstPort .x)).Exec both after ((tape x).length + 2) :=
    Block.clear_exec (m := both) (s := after) (a := tape x) _ rfl rfl (by
      rintro (_ | (p | _)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have reset : (Block.clear (firstPort .second)).Exec after
      (Block.fill NarrowHistoryCapsMountCm.Scratch
        (NarrowHistoryCapsMountCm.placed m N true true)) 3 :=
    Block.clear_exec (m := after)
      (s := Block.fill NarrowHistoryCapsMountCm.Scratch
        (NarrowHistoryCapsMountCm.placed m N true true)) (a := [Cell.bit true]) _ rfl rfl (by
      rintro (_ | (p | q)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · cases q <;> rfl)
  have total := ((((mount.seq flag).seq caps).seq sourceRun).seq bulkRun).seq (clean.seq reset)
  have initial : NarrowHistoryCapsMountCm.bank m empty empty =
      Block.fill NarrowHistoryCapsMountCm.Scratch m := by
    funext i; rcases i with (_ | (p | p))
    · rfl
    · cases p <;> rfl
    · cases p <;> rfl
  rw [initial] at total
  have hExec := BitTape.Mod.Mount.hide_exec (P := NarrowHistoryCapsMountCm.inside) total
  refine ⟨_, ?_, hExec⟩
  have hHeadFee : ResidentTreeProjectionCm.fee [true, true, true, false]
      (CompactSourceArchivePlanCm.savedHeader N n Q r seed) ≤
      residentProjFeeCap [true, true, true, false] headerW (4 * N.size + 1) := by
    apply residentProj_fee_le _ _ hHdrW
    rw [NarrowBandContextWireCm.original]
    exact Genus.width_num N
  rw [TreeIO.tape_len]
  unfold capsMountCap
  dsimp only [x]
  omega

/-- 2. `NarrowHistoryBandWireMountCm.block` bounded execution & `Rate 0` cap. -/
@[expose] def bandWireMountCap (bandW : ℕ) : ℕ :=
  10 * bandW +
    TreeIO.cubic NarrowBandContextWireCm.boundProgram
      (40 * bandW + 40 * (bandW + 4) + 40 + 40) +
    (2 * (RelaxedTerminalQueueCm.records 2 [2]).length +
      2 * width (num 2) + (TerminalLedgerCm.address 2 2).length + 40)

theorem bandWireMountCap_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    bandWireMountCap b₁ ≤ bandWireMountCap b₂ := by
  have hCub := treeIO_cubic_mono NarrowBandContextWireCm.boundProgram
    (show 40 * b₁ + 40 * (b₁ + 4) + 40 + 40 ≤ 40 * b₂ + 40 * (b₂ + 4) + 40 + 40 by omega)
  unfold bandWireMountCap; omega

theorem bandWireMountCap_rate {X : ℕ → Type} {bandW : Cost X} (hb : Rate 0 bandW) :
    Rate 0 (fun N x => bandWireMountCap (bandW N x)) := by
  let c := Rate.c (X := X)
  have hGas := ((((c 40).left hb).add ((c 40).left (hb.add (c 4)))).add (c 40)).add (c 40)
  have hCub : Rate 0 (fun N x => TreeIO.cubic NarrowBandContextWireCm.boundProgram
      (40 * bandW N x + 40 * (bandW N x + 4) + 40 + 40)) :=
    (TreeIO.cubic_rate NarrowBandContextWireCm.boundProgram hGas).widen (by linarith)
  exact (((c 10).left hb).add hCub).add
    (c (2 * (RelaxedTerminalQueueCm.records 2 [2]).length +
      2 * width (num 2) + (TerminalLedgerCm.address 2 2).length + 40))

open private inside frame frameAt seedAt putSeed seeded load arm publish pair localAt
  from NarrowHistoryBandWireMountCm in
theorem bandWireMount_exec_bounded (m : Store NarrowHistoryShellMountCm.Tape Cell)
    (w : Window) {bandW : ℕ}
    (read : m NarrowHistoryBandWireMountCm.bandAt = BandTargetWindowFramesCm.suffix w)
    (blank : m NarrowHistoryBandWireMountCm.limitsAt = [])
    (bulkBlank : m NarrowHistoryBandWireMountCm.bulkAt = [])
    (hBandW : width w.tree ≤ bandW) :
    ∃ work : ℕ, work ≤ bandWireMountCap bandW ∧
      NarrowHistoryBandWireMountCm.block.Exec m
        (NarrowHistoryBandWireMountCm.placed m w true) work := by
  let : DecidableEq NarrowHistoryBandWireMountCm.Full := Classical.decEq _
  let : DecidableEq NarrowHistoryShellMountCm.Tape := Classical.decEq _
  let x := w.tree.right
  let filled := NarrowHistoryBandWireMountCm.bank m (TreeIO.state x false) (fun _ => [])
  let armed := NarrowHistoryBandWireMountCm.bank m (TreeIO.state x true) (fun _ => [])
  let printed := NarrowHistoryBandWireMountCm.bank m
    (TreeIO.state (NarrowBandContextWireCm.limits w) false) (fun _ => [])
  let original := NarrowHistoryBandWireMountCm.placed m w false
  let before := Block.fill NarrowHistoryBandWireMountCm.Scratch original
  have copied : load.Exec (Block.fill NarrowHistoryBandWireMountCm.Scratch m)
      filled (3 * (tape x).length + 4) :=
    Block.copy_exec (m := Block.fill NarrowHistoryBandWireMountCm.Scratch m)
      (s := filled) (a := tape x) _ _ _ read rfl rfl (by
        rintro (_ | (p | _)) off
        · rfl
        · cases p <;> first | rfl | exact (off rfl).elim
        · rfl)
  have flag : arm.Exec filled armed 1 := by
    apply Order.Control.exec
    rintro (_ | (p | _))
    · rfl
    · cases p <;> rfl
    · rfl
  have coded := pair.subrun (NarrowBandContextWireCm.bounds w) (m := armed) (s := printed)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (p | _)) off
      · rfl
      · cases (off.symm.trans (pair.forward p (localAt p) rfl))
      · rfl)
  let output := tape (NarrowBandContextWireCm.limits w)
  have writes : before (.inl NarrowHistoryBandWireMountCm.limitsAt) = output := by
    change (if NarrowHistoryBandWireMountCm.limitsAt = NarrowHistoryBandWireMountCm.limitsAt then output else
      if false ∧ NarrowHistoryBandWireMountCm.limitsAt = NarrowHistoryBandWireMountCm.bulkAt then
        CorrectedBandTargetQueueCm.queue [NarrowBandContextWireCm.bulk w]
      else m NarrowHistoryBandWireMountCm.limitsAt) = output
    rw [ite_eq_left rfl]
  have preserves (i : NarrowHistoryBandWireMountCm.Full)
      (off : i ≠ localAt .x) (dst : i ≠ .inl NarrowHistoryBandWireMountCm.limitsAt) :
      printed i = before i := by
    rcases i with (p | (p | p))
    · have h : p ≠ NarrowHistoryBandWireMountCm.limitsAt := fun h => dst (congrArg Sum.inl h)
      change m p = (if p = NarrowHistoryBandWireMountCm.limitsAt then output else
        if false ∧ p = NarrowHistoryBandWireMountCm.bulkAt then _ else m p)
      simp [h]
    · cases p <;> first | rfl | exact (off rfl).elim
    · rfl
  have sent : publish.Exec printed before (4 * output.length + 7) :=
    Block.move_exec (m := printed) (s := before) (a := output) _ _ _ rfl blank rfl writes preserves
  have readRun := ((copied.seq flag).seq coded).seq sent
  let seedData := RelaxedTerminalQueueCm.records 2 [2]
  have identity : putSeed before [] = before := by
    funext i
    by_cases same : i = seedAt
    · subst i; simp [putSeed, before, seedAt, frameAt, Block.fill]
    · simp [putSeed, same]
  have seedRun := seeded before seedData []
  rw [identity, List.append_nil] at seedRun
  let ready := putSeed before seedData
  let full := Block.fill NarrowHistoryBandWireMountCm.Scratch
    (NarrowHistoryBandWireMountCm.placed m w true)
  have unequal : NarrowHistoryBandWireMountCm.bulkAt ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
  have bandDifferent : NarrowHistoryBandWireMountCm.bandAt ≠ NarrowHistoryBandWireMountCm.limitsAt := by nofun
  have bandBulk : NarrowHistoryBandWireMountCm.bandAt ≠ NarrowHistoryBandWireMountCm.bulkAt := by nofun
  have bandsOriginal : original NarrowHistoryBandWireMountCm.bandAt =
      BandTargetWindowFramesCm.suffix w := by
    simp [original, NarrowHistoryBandWireMountCm.placed, bandDifferent, read]
  have bandsAfter : NarrowHistoryBandWireMountCm.placed m w true NarrowHistoryBandWireMountCm.bandAt =
      BandTargetWindowFramesCm.suffix w := by
    simp [NarrowHistoryBandWireMountCm.placed, bandDifferent, bandBulk, read]
  have bulkInitial : original NarrowHistoryBandWireMountCm.bulkAt = [] := by
    simp [original, NarrowHistoryBandWireMountCm.placed, unequal, bulkBlank]
  have bulkOutput : NarrowHistoryBandWireMountCm.placed m w true NarrowHistoryBandWireMountCm.bulkAt =
      CorrectedBandTargetQueueCm.queue [NarrowBandContextWireCm.bulk w] := by
    simp [NarrowHistoryBandWireMountCm.placed, unequal]
  have run := frame.subrun (BandTargetWindowFramesCm.run w 2 [2]) (m := ready) (s := full) (by
    intro i; cases i
    · change seedData = (if seedAt = seedAt then seedData else before seedAt)
      rw [ite_eq_left rfl]
    · change BandTargetWindowFramesCm.suffix w =
        (if (.inl NarrowHistoryBandWireMountCm.bandAt : NarrowHistoryBandWireMountCm.Full) = seedAt
          then seedData else original NarrowHistoryBandWireMountCm.bandAt)
      rw [ite_eq_right (by nofun)]; exact bandsOriginal.symm
    · change [] = (if frameAt .copy = seedAt then seedData else [])
      rw [ite_eq_right (by nofun)]
    · change [] = (if frameAt .reverse = seedAt then seedData else [])
      rw [ite_eq_right (by nofun)]
    · change [] = (if (.inl NarrowHistoryBandWireMountCm.bulkAt : NarrowHistoryBandWireMountCm.Full) = seedAt
        then seedData else original NarrowHistoryBandWireMountCm.bulkAt)
      rw [ite_eq_right (by nofun)]; exact bulkInitial.symm) (by
    intro i; cases i
    · rfl
    · exact bandsAfter.symm
    · rfl
    · rfl
    · exact bulkOutput.symm) (by
    rintro (p | (p | i)) off
    · by_cases hit : p = NarrowHistoryBandWireMountCm.bulkAt
      · subst p; cases (off.symm.trans (frame.forward .output (.inl NarrowHistoryBandWireMountCm.bulkAt) rfl))
      · change (if (.inl p : NarrowHistoryBandWireMountCm.Full) = seedAt then seedData
          else NarrowHistoryBandWireMountCm.placed m w false p) =
          NarrowHistoryBandWireMountCm.placed m w true p
        rw [ite_eq_right (by nofun)]; simp [NarrowHistoryBandWireMountCm.placed, hit]
    · change (if localAt p = seedAt then seedData else []) = []
      rw [ite_eq_right (by nofun)]
    · by_cases atSource : i = .source
      · subst i; cases (off.symm.trans (frame.forward .source seedAt rfl))
      · have other : frameAt i ≠ seedAt := fun eq => atSource (Sum.inr.inj (Sum.inr.inj eq))
        change (if frameAt i = seedAt then seedData else []) = []
        rw [ite_eq_right other])
  have hExec := BitTape.Mod.Mount.hide_exec ((readRun.seq seedRun).seq run)
  refine ⟨_, ?_, hExec⟩
  have hRightW : width w.tree.right ≤ bandW := (width_right_le w.tree).trans hBandW
  have hLimW : width (NarrowBandContextWireCm.limits w) ≤ bandW := by
    have h1 : width w.tree.right ≤ bandW := hRightW
    unfold CompactSourceTemplateCm.Window.tree at h1
    unfold NarrowBandContextWireCm.limits BandLowerDependenciesCm.bounds
    simp only [T.right, TreeIO.pair_width] at h1 ⊢
    omega
  have hCub : TreeIO.bill NarrowBandContextWireCm.boundProgram w.tree.right
      (NarrowBandContextWireCm.limits w) false 40 ≤
      TreeIO.cubic NarrowBandContextWireCm.boundProgram
        (40 * bandW + 40 * (bandW + 4) + 40 + 40) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    have hBit : width (T.bit false) = 1 := rfl
    omega
  have hFrameFee : BandTargetWindowFramesCm.fee w 2 [2] ≤
      3 * bandW + 2 * width (num 2) + (TerminalLedgerCm.address 2 2).length + 15 := by
    unfold BandTargetWindowFramesCm.fee BandTargetWindowFramesCm.stageFee
      BandTargetWindowFramesCm.rowFee BandTargetWindowFramesCm.windows
      BandTargetWindowFramesCm.suffix
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      batch, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Packing.segment, List.length_append, List.length_singleton, TreeIO.tape_len]
    have hAtKeyW : width (BandTargetWindowFramesCm.atKey w 2).tree =
        width (num 2) + width w.tree.right + 1 := by
      change width (.pair (num 2) w.tree.right) = _
      rw [TreeIO.pair_width]
    rw [hAtKeyW]
    omega
  dsimp only [x, output, seedData]
  rw [TreeIO.tape_len, TreeIO.tape_len]
  unfold bandWireMountCap
  omega

end Wave3GConcreteGoldenSingleBandWorkBaseCm

#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.block_exec_unique
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.block_exec_tape_len_le
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.draw_block_exec_tape_len_le
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.shiftBookFee_le_cap
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.shiftBookFeeCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.hit_slot_fee_le_cap
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.commitSlotFeeCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.decodedArchiveRoom_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.decode_ordered_reader_sized
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.capsMountCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.capsMount_exec_bounded
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.bandWireMountCap_rate
#print axioms Wave3GConcreteGoldenSingleBandWorkBaseCm.bandWireMount_exec_bounded
