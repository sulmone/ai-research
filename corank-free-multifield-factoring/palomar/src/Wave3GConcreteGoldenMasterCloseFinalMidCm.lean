/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalMid2Cm
public import ExpandedSignedFieldClockCm
public import Wave3GCRTFieldTotalClock
public import BitTapeOrderSelectedRate
public import BitTapePackBefore
import all BitTapeOrderSelectedRate
import all BitTapePackBefore
public import MultiFieldFoldCm
public import ReachedSignedRationalRowCm
public import ReachedSignedViewRowCm
import all ReachedSignedViewRowCm
public import ResidentFieldRecipeCm
import all ResidentFieldRecipeCm
public import ResidentRecipeLiteralQueueCm
import all ResidentRecipeLiteralQueueCm
public import ResidentAcceptedFamilyCm
import all ResidentAcceptedFamilyCm
public import MixedFamilyReadyCm
import all MixedFamilyReadyCm
import all ReachedSignedRationalRowCm
import all ExpandedLedgerSurveyCm
import all WideActualFreshSetupGeometryCm
import all SignedAtomFieldInputCm
import all SignedOccurrencePointCm
import all ReachedSignedEvaluatorCm

public section

/-! Section 6c (Part 3 of `MasterCloseFinal`):
Stage-4 leaf `Rate` lemmas (`surveyPrice_and_width_rate`, `dimMountPrice_rate`,
`ratArchive_total_and_payload_rate`, `recipeSlots_caps_rate`, `fieldExecSum_and_crt_rate`),
master `exactDriverWorkCap_rate`, and post-Scan2 `wideFirstMixed_and_copy_rate` for
`Wave3GConcreteGoldenMasterCloseFinalCm`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalMidCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width)
open NativeMixedLedger (Family FieldSlot slotID)
open PostPeelSignedArchiveCm (SignedRow)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open PrivateMixedDriverTailCm (Ledger)
open Wave3GConcreteGoldenStage4InstCm
  (concreteRecipeSlots concreteRecipeSlots_ids concreteMergedBook)
open Wave3GConcreteGoldenStage4ExecPackCm (proposalBoundCap proposalBounds_of_cap)
open Wave3GConcreteGoldenMasterCloseWorkCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm
open Wave3GConcreteGoldenMasterCloseFinalMid1Cm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open ReachedSignedRationalRowCm (code)
open private project from ReachedSignedViewRowCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

/-! ### Section 6c.1. `atomTree` Sub-Size Extraction & `concreteRecipeSlots` Field-ID Inventory -/

/-- Any `StampedAtom` with `width (atomTree sa) ≤ atomW` automatically has `sa.field.size ≤ atomW`,
`sa.ordinal.size ≤ atomW`, `sa.atom.parent.size ≤ atomW`, and `BitPublicProductsPrice.small atomW sa.atom`! -/
theorem atomTree_sub_sizes (sa : StampedAtom) (atomW : ℕ)
    (hW : width (atomTree sa) ≤ atomW) :
    sa.field.size ≤ atomW ∧
    sa.ordinal.size ≤ atomW ∧
    sa.atom.parent.size ≤ atomW ∧
    BitPublicProductsPrice.small atomW sa.atom := by
  unfold PhysicalSignedPeelingCm.atomTree BitTape.Private.Log.atomTree
    BitTape.Private.Log.pointTree BitYPrivate.pairTree at hW
  simp only [TreeIO.pair_width] at hW
  have hF := size_le_width_num_local sa.field
  have hO := size_le_width_num_local sa.ordinal
  have hP := size_le_width_num_local sa.atom.parent
  have hX := size_le_width_num_local sa.atom.point.1
  have hY := size_le_width_num_local sa.atom.point.2
  exact ⟨by omega, by omega, by omega, ⟨by omega, by omega⟩⟩

/-- The ready field recipes built from `concreteRecipeSlots F body columns ready` cover
exact field IDs `[0, 1, ..., m + 2] = List.range (m + 3)` without duplicates! -/
theorem concreteRecipeSlots_ready_fields {N m : ℕ}
    (F : Family N (m + 2)) (body : T) (columns : ℕ)
    (ready : BitYFlag.Ready F body columns) :
    ((ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body columns ready)).map
      SelectedSignedFieldPacketCm.Recipe.field) = List.range (m + 3) := by
  have hReady :
      ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body columns ready) =
      ((concreteRecipeSlots F body columns ready).map ResidentRecipeQueueCm.Source.id).map
        (fun id => ResidentFieldRecipeCm.recipe F id) := by
    simp [ResidentRecipeRecoveryMountCm.ready, List.map_map, Function.comp_def]
  rw [hReady, concreteRecipeSlots_ids]
  simp only [List.map_cons, List.map_map, Function.comp_def]
  change 0 :: (List.finRange (m + 2)).map (fun i : Fin (m + 2) => i.val + 1) = List.range (m + 3)
  have hFin : (List.finRange (m + 2)).map (fun i : Fin (m + 2) => i.val + 1) =
      (List.range (m + 2)).map (· + 1) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  rw [hFin, ← List.range_succ_eq_map]

theorem concreteRecipeSlots_ready_nodup_and_lt {N m : ℕ}
    (F : Family N (m + 2)) (body : T) (columns : ℕ)
    (ready : BitYFlag.Ready F body columns) :
    ((ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body columns ready)).map
      SelectedSignedFieldPacketCm.Recipe.field).Nodup ∧
    (∀ q ∈ ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots F body columns ready),
      q.field < m + 3) := by
  have hEq := concreteRecipeSlots_ready_fields F body columns ready
  refine ⟨hEq ▸ List.nodup_range, fun q hq => ?_⟩
  have hMem : q.field ∈ List.range (m + 3) :=
    hEq ▸ List.mem_map_of_mem hq
  exact List.mem_range.mp hMem

/-! ### Section 6c.2. Elementary Word,Mass, & Countdown Helpers -/

theorem coeff_natAbs_le_mass (w : LiteralPublicOrder.Word) :
    ∀ a ∈ w, a.natAbs ≤ BitArchiveProductCost.mass w := by
  induction w with
  | nil => intro _ h; cases h
  | cons x tl ih =>
    intro a ha
    simp only [BitArchiveProductCost.mass]
    rcases List.mem_cons.mp ha with rfl | htl
    · omega
    · have := ih a htl; omega

theorem stream_word_length_le (w : LiteralPublicOrder.Word) (dMax cBitsMax : ℕ)
    (hd : w.length ≤ dMax)
    (hc : ∀ a ∈ w, a.natAbs.size ≤ cBitsMax) :
    (BitTape.Order.Stream.word w).length ≤ dMax * (cBitsMax + 2) := by
  have hAux : ∀ xs : LiteralPublicOrder.Word,
      (∀ a ∈ xs, a.natAbs.size ≤ cBitsMax) →
      (BitTape.Order.Stream.word xs).length ≤ xs.length * (cBitsMax + 2) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a tl ih =>
      have h1 := hxs a List.mem_cons_self
      have h2 := ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
      simp only [BitTape.Order.Stream.word_cons, List.length_append,
        BitTape.Order.Stream.record_length, BitPublicOrderClock.width,
        List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
      omega
  exact (hAux w hc).trans (Nat.mul_le_mul_right _ hd)

theorem stream_words_length_le (ws : List LiteralPublicOrder.Word) (dMax cBitsMax : ℕ)
    (hEach : ∀ w ∈ ws, w.length ≤ dMax ∧ ∀ a ∈ w, a.natAbs.size ≤ cBitsMax) :
    (BitTape.Order.Stream.words ws).length ≤ ws.length * (dMax * (cBitsMax + 2) + 1) := by
  induction ws with
  | nil => simp [BitTape.Order.Stream.words]
  | cons w tl ih =>
    obtain ⟨hd, hc⟩ := hEach w List.mem_cons_self
    have hW := stream_word_length_le w dMax cBitsMax hd hc
    have hTl := ih (fun y hy => hEach y (List.mem_cons_of_mem _ hy))
    simp only [BitTape.Order.Stream.words, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul] at hTl ⊢
    omega

theorem wordBound_coeff_size_le {d B : ℕ} {w : LiteralPublicOrder.Word}
    (h : BitPublicLiftPrice.WordBound d B w) :
    w.length ≤ d ∧ ∀ a ∈ w, a.natAbs.size ≤ B :=
  ⟨h.len, fun a ha => (Nat.size_le_size (coeff_natAbs_le_mass w a ha)).trans h.bits⟩

theorem initial_mass_le (n : ℕ) (a : ℤ) :
    BitArchiveProductCost.mass (LiteralPublicOrder.initial n a) ≤ a.natAbs := by
  have h0 : ∀ m, BitArchiveProductCost.mass (List.replicate m (0 : ℤ)) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, BitArchiveProductCost.mass, ih]
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => simp [LiteralPublicOrder.initial, BitArchiveProductCost.mass, h0]

theorem countdown_borrow_le_length (bs : BitXHeap.Word) :
    BitTape.Countdown.borrow bs ≤ bs.length := by
  induction bs with
  | nil => simp [BitTape.Countdown.borrow]
  | cons b tl ih =>
    cases b <;> simp only [BitTape.Countdown.borrow, List.length_cons] <;> omega

theorem signedWordPairRepeat_cost_le (num den : List Cell) (n : ℕ) :
    SignedWordPairRepeatCm.cost num den n ≤
      n * (4 * num.length + 4 * den.length + 2 * n.size + 19) + 1 := by
  have hStep : ∀ k : ℕ, k ≤ n →
      SignedWordPairRepeatCm.cost num den k ≤
        k * (4 * num.length + 4 * den.length + 2 * n.size + 19) + 1 := by
    intro k
    induction k with
    | zero => intro _; simp [SignedWordPairRepeatCm.cost]
    | succ k ih =>
      intro hk
      have hIH := ih (Nat.le_of_succ_le hk)
      have hBor : BitTape.Countdown.borrow (BitTape.Countdown.code (k + 1)) ≤ n.size := by
        have h1 := countdown_borrow_le_length (BitTape.Countdown.code (k + 1))
        rw [BitTape.Countdown.code_length] at h1
        exact h1.trans (Nat.size_le_size hk)
      simp only [SignedWordPairRepeatCm.cost, SignedWordPairRepeatCm.lapFee,
        SignedWordPairRepeatCm.appendFee, Nat.add_mul, Nat.one_mul] at hIH ⊢
      omega
  exact hStep n le_rfl

/-! ### Section 6c.3. `surveyPrice_and_width_rate` & `dimMountPrice_rate` -/

theorem surveyPrice_and_width_rate {X : ℕ → Type} {b : ℝ} (hb : 0 ≤ b)
    (rs : ∀ N, X N → List ExpandedLedgerSurveyCm.Record)
    (solverLimit wrCap : Cost X)
    (hLen : Rate b (fun N x => (rs N x).length))
    (hEdges : Rate b (fun N x => ((ExpandedLedgerSurveyCm.rows (rs N x)).map List.length).sum))
    (hLim : Rate 0 solverLimit)
    (hWrCap : Rate 0 wrCap)
    (hWr : ∀ᶠ N in atTop, ∀ x : X N,
      ∀ r ∈ rs N x, BitTape.Packing.Survey.wr (ExpandedLedgerSurveyCm.row r) ≤ wrCap N x) :
    Rate 0 (fun N x => MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x))) ∧
    Rate b (fun N x => ExpandedLedgerSurveyCm.price (rs N x) (solverLimit N x)) := by
  let c := Rate.c (X := X)
  let wCap : Cost X := fun N x => (rs N x).length.size + wrCap N x + 1
  have hwCapR : Rate 0 wCap := (hLen.size.add hWrCap).add (c 1)
  have hwLe : ∀ᶠ N in atTop, ∀ x : X N,
      MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x)) ≤ wCap N x := by
    filter_upwards [hWr] with N hN x
    have hLarg : Survey.largest (ExpandedLedgerSurveyCm.rows (rs N x)) ≤ wrCap N x :=
      Survey.largest_le.mpr (fun y hy => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact hN x r hr)
    unfold MaterializedRecordEncoder.width Emit.space
    have hRowsLen : (ExpandedLedgerSurveyCm.rows (rs N x)).length = (rs N x).length :=
      List.length_map _
    rw [hRowsLen]
    dsimp only [wCap]
    omega
  have hwRate : Rate 0 (fun N x => MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x))) :=
    hwCapR.mono hwLe
  let infoCap : Cost X := fun N x =>
    4 * (rs N x).length.size + 4 * (wrCap N x).size + wrCap N x + wCap N x + 20
  have hInfoCapR : Rate 0 infoCap :=
    (((((c 4).left hLen.size).add ((c 4).left hWrCap.size)).add hWrCap).add hwCapR).add (c 20)
  have hInfoLe : ∀ᶠ N in atTop, ∀ x : X N,
      (ExpandedLedgerSurveyCm.info (rs N x)).size ≤ infoCap N x := by
    filter_upwards [hWr, hwLe] with N hN hW x
    have hLarg : Survey.largest (ExpandedLedgerSurveyCm.rows (rs N x)) ≤ wrCap N x :=
      Survey.largest_le.mpr (fun y hy => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact hN x r hr)
    unfold BitTape.Packing.Survey.Before.Info.size ExpandedLedgerSurveyCm.info
      BitTape.Packing.Survey.Before.Info.h BitTape.Packing.Survey.Before.Info.u
      BitTape.Packing.Survey.state
    dsimp only
    simp only [TreeIO.pair_width, TreeIO.nil_width]
    have h1 := BitTape.Genus.width_num (rs N x).length
    have h2 : width (num (Survey.largest (ExpandedLedgerSurveyCm.rows (rs N x)))) ≤
        4 * (wrCap N x).size + 1 :=
      (BitTape.Genus.width_num _).trans (by have := Nat.size_le_size hLarg; omega)
    have h3 : Emit.space (rs N x).length (Survey.largest (ExpandedLedgerSurveyCm.rows (rs N x))) ≤
        wCap N x := by
      have : Emit.space (rs N x).length (Survey.largest (ExpandedLedgerSurveyCm.rows (rs N x))) =
          MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x)) := by
        unfold MaterializedRecordEncoder.width ExpandedLedgerSurveyCm.rows
        rw [List.length_map]
      rw [this]; exact hW x
    dsimp only [infoCap]
    omega
  have hInfoR : Rate 0 (fun N x => (ExpandedLedgerSurveyCm.info (rs N x)).size) :=
    hInfoCapR.mono hInfoLe
  have hBefF : Rate 0 (fun N x => Survey.Before.cost false (ExpandedLedgerSurveyCm.info (rs N x)).size) :=
    Survey.Before.rate false hInfoR
  have hBefT : Rate 0 (fun N x => Survey.Before.cost true (ExpandedLedgerSurveyCm.info (rs N x)).size) :=
    Survey.Before.rate true hInfoR
  have hSurvCap : Rate 0 (fun N x => Survey.cap (solverLimit N x)) := by
    unfold Survey.cap; exact ((c 30).left hLim).add (c 30)
  have hWalk1 : Rate b (fun N x =>
      Walk.price (Survey.solver ExpandedLedgerSurveyCm.program).code
        ((Survey.solver ExpandedLedgerSurveyCm.program).fee (Survey.cap (solverLimit N x)))
        (rs N x).length) :=
    Walk.price_rate _ ((Survey.solver ExpandedLedgerSurveyCm.program).fee_rate hSurvCap) hLen
  have hEmitCap : Rate 0 (fun N x =>
      Emit.cap (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x)))) := by
    unfold Emit.cap
    exact (c 20).left ((hwRate.add (c 1)).pow 2)
  have hRowsLen : Rate b (fun N x => (ExpandedLedgerSurveyCm.rows (rs N x)).length) :=
    hLen.mono (Eventually.of_forall fun N x => by simp [ExpandedLedgerSurveyCm.rows])
  have hWalk2 : Rate b (fun N x =>
      Walk.price Emit.fast.code
        (Emit.fast.fee (Emit.cap (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x)))))
        (ExpandedLedgerSurveyCm.rows (rs N x)).length) :=
    Walk.price_rate _ (Emit.fast.fee_rate hEmitCap) hRowsLen
  have hPairsLenEq : ∀ N (x : X N),
      (Emit.pairs (ExpandedLedgerSurveyCm.rows (rs N x)) 0).length =
        ((ExpandedLedgerSurveyCm.rows (rs N x)).map List.length).sum :=
    fun N x => Wave3GCRTSparseClock.emitted_count _ 0
  have hPairsR : Rate b (fun N x => (Emit.pairs (ExpandedLedgerSurveyCm.rows (rs N x)) 0).length) :=
    hEdges.mono (Eventually.of_forall fun N x => (hPairsLenEq N x).le)
  have hRankR : Rate b (fun N x =>
      Rank.price (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x)))
        (Emit.pairs (ExpandedLedgerSurveyCm.rows (rs N x)) 0).length) :=
    BitTape.Rank.cost_rate hwRate hPairsR
  have hEdgeSortBound : ∀ (w : ℕ) (g : List (ℕ × ℕ)),
      SparseRecordEncoder.sortFee w (SparseRecordEncoder.edgeRows w g) ≤
        w * (3 * (g.length * (2 * w + 3)) + 3) + 1 := by
    intro w g
    have hLow : ∀ k, (BitTape.low k w).length = w := by
      intro k
      have go : ∀ d r, (BitTape.digits k d r).length = r := by
        intro d r; induction r generalizing d with
        | zero => rfl
        | succ r ih => simp [BitTape.digits, ih]
      exact go 0 w
    have hInp : ∀ xs : List BitTape.Row, (∀ r ∈ xs, r.2.length ≤ w) →
        (BitTape.input w xs).length ≤ xs.length * (2 * w + 3) := by
      intro xs hxs
      induction xs with
      | nil => simp [BitTape.input, BitTape.block]
      | cons r tl ih =>
        have h1 := hxs r List.mem_cons_self
        have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        simp only [BitTape.input, BitTape.block, List.flatMap_cons, List.length_append,
          BitTape.length_stage, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
        omega
    have hL := hInp (SparseRecordEncoder.edgeRows w g) (by
      intro r hr; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr; exact (hLow p.2).le)
    rw [SparseRecordEncoder.edgeRows, List.length_map] at hL
    unfold SparseRecordEncoder.sortFee
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left w (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hL) 3)) 1
  have hSortDom : Rate b (fun N x =>
      let w := MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x))
      let n := (Emit.pairs (ExpandedLedgerSurveyCm.rows (rs N x)) 0).length
      w * (3 * (n * (2 * w + 3)) + 3) + 1) :=
    (hwRate.left (((c 3).left (hPairsR.right (((c 2).left hwRate).add (c 3)))).add ((c 3).widen hb))).add
      ((c 1).widen hb)
  have hWithRankLen : ∀ (es : List Rank.Edge), (Rank.withRank es).length = es.length := by
    intro es; simp [Rank.withRank]
  have hMidR : Rate b (fun N x =>
      let w := MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x))
      let f := Rank.withRank (Emit.pairs (ExpandedLedgerSurveyCm.rows (rs N x)) 0)
      f.length * (7 * w + 11) + 3) :=
    ((hPairsR.right (((c 7).left hwRate).add (c 11))).add ((c 3).widen hb)).mono
      (Eventually.of_forall fun N x => by dsimp only; rw [hWithRankLen])
  have hMatR : Rate b (fun N x =>
      MaterializedRecordEncoder.price (ExpandedLedgerSurveyCm.rows (rs N x))) := by
    refine (((((hWalk2.add hRankR).add hSortDom).add hMidR).add hSortDom).add ((c 10).widen hb)).mono
      (Eventually.of_forall fun N x => ?_)
    unfold MaterializedRecordEncoder.price
    dsimp only
    have hS1 := hEdgeSortBound
      (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x)))
      (Rank.withRank (Emit.pairs (ExpandedLedgerSurveyCm.rows (rs N x)) 0))
    have hS2 := hEdgeSortBound
      (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (rs N x)))
      ((Rank.withRank (Emit.pairs (ExpandedLedgerSurveyCm.rows (rs N x)) 0)).map Prod.swap)
    rw [List.length_map, hWithRankLen] at hS2
    rw [hWithRankLen] at hS1
    omega
  have hSurvPrice : Rate b (fun N x => ExpandedLedgerSurveyCm.price (rs N x) (solverLimit N x)) := by
    refine ((((hWalk1.add (hBefF.widen hb)).add (hBefT.widen hb)).add hMatR).add ((c 10).widen hb)).mono
      (Eventually.of_forall fun N x => by unfold ExpandedLedgerSurveyCm.price; omega)
  exact ⟨hwRate, hSurvPrice⟩

theorem dimMountPrice_rate {X : ℕ → Type} {b : ℝ} (hb : 0 ≤ b)
    (rs : ∀ N, X N → List ExpandedLedgerSurveyCm.Record)
    (cols wrCap : Cost X)
    (hLen : Rate b (fun N x => (rs N x).length))
    (hCols : Rate b cols)
    (hWrCap : Rate 0 wrCap)
    (hWr : ∀ᶠ N in atTop, ∀ x : X N,
      ∀ r ∈ rs N x, BitTape.Packing.Survey.wr (ExpandedLedgerSurveyCm.row r) ≤ wrCap N x) :
    Rate b (fun N x => SparseDimensionMountCm.price (ExpandedLedgerSurveyCm.info (rs N x)) (cols N x)) := by
  let c := Rate.c (X := X)
  have hLargLe : ∀ᶠ N in atTop, ∀ x : X N,
      Survey.largest (ExpandedLedgerSurveyCm.rows (rs N x)) ≤ wrCap N x := by
    filter_upwards [hWr] with N hN x
    exact Survey.largest_le.mpr (fun y hy => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact hN x r hr)
  have hHW : Rate 0 (fun N x => width (ExpandedLedgerSurveyCm.info (rs N x)).h) := by
    refine ((((c 4).left hLen.size).add ((c 4).left hWrCap.size)).add (c 10)).mono ?_
    filter_upwards [hLargLe] with N hL x
    unfold ExpandedLedgerSurveyCm.info BitTape.Packing.Survey.Before.Info.h
      BitTape.Packing.Survey.state
    simp only [TreeIO.pair_width, TreeIO.nil_width]
    have h1 := BitTape.Genus.width_num (rs N x).length
    have h2 : width (num (Survey.largest (ExpandedLedgerSurveyCm.rows (rs N x)))) ≤
        4 * (wrCap N x).size + 1 :=
      (BitTape.Genus.width_num _).trans (by have := Nat.size_le_size (hL x); omega)
    omega
  have hURate : Rate 0 (fun N x => (ExpandedLedgerSurveyCm.info (rs N x)).u) := by
    refine ((hLen.size.add hWrCap).add (c 1)).mono ?_
    filter_upwards [hLargLe] with N hL x
    unfold ExpandedLedgerSurveyCm.info BitTape.Packing.Survey.Before.Info.u Emit.space
    dsimp only
    have := hL x
    omega
  have hNumUW : Rate 0 (fun N x => width (num (ExpandedLedgerSurveyCm.info (rs N x)).u)) :=
    (((c 4).left hURate.size).add (c 1)).mono
      (Eventually.of_forall fun N x => BitTape.Genus.width_num _)
  have hTokSize : ∀ t : T, (TreeIO.token t).size = width t := TreeIO.size
  have hRead1 : Rate 0 (fun N x =>
      SparseDimensionMountCm.readerPrice true
        (ExpandedLedgerSurveyCm.info (rs N x)).h
        (ExpandedLedgerSurveyCm.info (rs N x)).i) := by
    unfold SparseDimensionMountCm.readerPrice
    refine pair_cost_rate0_local (TreeNumericPortCm.code true)
      (fun N x => TreeIO.token (ExpandedLedgerSurveyCm.info (rs N x)).h)
      (fun _ _ => 0)
      (fun N x => TreeNumericPortCm.visits (ExpandedLedgerSurveyCm.info (rs N x)).h)
      (fun N x => (ExpandedLedgerSurveyCm.info (rs N x)).i)
      (fun _ _ => 0)
      (hHW.mono (Eventually.of_forall fun N x => by rw [hTokSize]))
      (c 0).size
      (((c 40).left hHW).add (c 30))
      hLen.size
      (c 0).size
  have hRead2 : Rate 0 (fun N x =>
      SparseDimensionMountCm.readerPrice false
        (num (ExpandedLedgerSurveyCm.info (rs N x)).u)
        (ExpandedLedgerSurveyCm.info (rs N x)).u) := by
    unfold SparseDimensionMountCm.readerPrice
    refine pair_cost_rate0_local (TreeNumericPortCm.code false)
      (fun N x => TreeIO.token (num (ExpandedLedgerSurveyCm.info (rs N x)).u))
      (fun _ _ => 0)
      (fun N x => TreeNumericPortCm.visits (num (ExpandedLedgerSurveyCm.info (rs N x)).u))
      (fun N x => (ExpandedLedgerSurveyCm.info (rs N x)).u)
      (fun _ _ => 0)
      (hNumUW.mono (Eventually.of_forall fun N x => by rw [hTokSize]))
      (c 0).size
      (((c 40).left hNumUW).add (c 30))
      hURate.size
      (c 0).size
  have hExpCols : Rate b (fun N x => Expand.price (cols N x).size (cols N x)) := by
    unfold Expand.price
    exact (c 5).left (((hCols.size.widen hb).add hCols).add ((c 1).widen hb))
  have hExpU : Rate 0 (fun N x =>
      Expand.price (ExpandedLedgerSurveyCm.info (rs N x)).u.size
        (ExpandedLedgerSurveyCm.info (rs N x)).u) := by
    unfold Expand.price
    exact (c 5).left ((hURate.size.add hURate).add (c 1))
  refine (((((hRead1.widen hb).add (hRead2.widen hb)).add hExpCols).add (hExpU.widen hb)).add
    ((c 10).widen hb)).mono (Eventually.of_forall fun N x => by
      unfold SparseDimensionMountCm.price; omega)

/-! ### Section 6c.4. `ratArchive_total_and_payload_rate` -/

private def dfltSignedRow : SignedRow := ⟨0, 0, []⟩

theorem ratRow_view_and_tree_le (r : SignedRow) (maxEntries maxExp codeSz : ℕ)
    (hEnt : r.entries.length ≤ maxEntries)
    (hEach : ∀ e ∈ r.entries, e.2.natAbs ≤ maxExp ∧
      ∀ rk, e.1 = .inl rk → (LiteralPublicRational.code rk).size ≤ codeSz) :
    width (ReachedSignedEvaluatorCm.tree (ReachedSignedRationalRowCm.source r)) ≤
      maxEntries * (8 * codeSz + 4 * maxExp.size + 40) + 15 ∧
    (ReachedSignedRationalRowCm.view r).length ≤
      maxEntries * (8 * codeSz + 4 * maxExp.size + 40) + 16 := by
  have hRatSub : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
      (ExpandedSignedSplitCm.rationalPart es).length ≤ es.length ∧
      ∀ p ∈ ExpandedSignedSplitCm.rationalPart es,
        ∃ e ∈ es, e.1 = .inl p.1 ∧ e.2 = p.2 := by
    intro es
    induction es with
    | nil => simp [ExpandedSignedSplitCm.rationalPart]
    | cons e tl ih =>
      rcases e with ⟨(rk | a), c⟩
      · simp only [ExpandedSignedSplitCm.rationalPart, List.filterMap_cons, List.length_cons]
        refine ⟨Nat.succ_le_succ ih.1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨(.inl rk, c), List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨e', he', hk', hc'⟩ := ih.2 p htl
          exact ⟨e', List.mem_cons_of_mem _ he', hk', hc'⟩
      · simp only [ExpandedSignedSplitCm.rationalPart, List.filterMap_cons, List.length_cons]
        refine ⟨ih.1.trans (Nat.le_succ _), fun p hp => ?_⟩
        obtain ⟨e', he', hk', hc'⟩ := ih.2 p hp
        exact ⟨e', List.mem_cons_of_mem _ he', hk', hc'⟩
  obtain ⟨hRL, hRM⟩ := hRatSub r.entries
  have hEntryW : ∀ p ∈ ExpandedSignedSplitCm.rationalPart r.entries,
      width (BitYReconstruct.entryTree p) + 1 ≤ 8 * codeSz + 4 * maxExp.size + 40 := by
    intro p hp
    obtain ⟨e, he, hk, hc⟩ := hRM p hp
    have hCode : (LiteralPublicRational.code p.1).size ≤ codeSz := (hEach e he).2 p.1 hk
    have hExp : p.2.natAbs ≤ maxExp := hc ▸ (hEach e he).1
    unfold BitYReconstruct.entryTree
    simp only [TreeIO.pair_width]
    have h1 : width (num (LiteralPublicRational.code p.1)) ≤ 4 * codeSz + 1 :=
      (BitTape.Genus.width_num _).trans (by have := Nat.size_le_size hCode; omega)
    have h2 : width (BitYReconstruct.keyTree p.1) ≤ 4 * codeSz + 16 := by
      cases hk0 : p.1 with
      | sign =>
        have : width (BitYReconstruct.keyTree .sign) ≤ 16 := by decide
        omega
      | prime pr =>
        unfold BitYReconstruct.keyTree
        rw [TreeIO.pair_width]
        have ht : width (T.tag 1) ≤ 12 := by decide
        have hCodeP : (Nat.pair 1 pr).size ≤ codeSz := by
          simpa [hk0, LiteralPublicRational.code, RetainedColumnCodes.rational] using hCode
        have hpLe : pr.size ≤ codeSz :=
          (Nat.size_le_size (Nat.right_le_pair 1 pr)).trans hCodeP
        have hpW := BitTape.Genus.width_num pr
        omega
      | denominator j =>
        unfold BitYReconstruct.keyTree
        rw [TreeIO.pair_width]
        have ht : width (T.tag 2) ≤ 12 := by decide
        have hCodeJ : (Nat.pair 2 j).size ≤ codeSz := by
          simpa [hk0, LiteralPublicRational.code, RetainedColumnCodes.rational] using hCode
        have hjLe : j.size ≤ codeSz :=
          (Nat.size_le_size (Nat.right_le_pair 2 j)).trans hCodeJ
        have hjW := BitTape.Genus.width_num j
        omega
    have h3 : width (integer p.2) ≤ 4 * maxExp.size + 10 := by
      cases hi : p.2 with
      | ofNat m =>
        unfold integer; rw [TreeIO.pair_width]
        have hb : width (T.bit false) ≤ 3 := by decide
        have hm : m.size ≤ maxExp.size := Nat.size_le_size (by simpa [hi] using hExp)
        have hmW := BitTape.Genus.width_num m
        omega
      | negSucc m =>
        unfold integer; rw [TreeIO.pair_width]
        have hb : width (T.bit true) ≤ 3 := by decide
        have hm : m.size ≤ maxExp.size :=
          (Nat.size_le_size (Nat.le_succ m)).trans (Nat.size_le_size (by simpa [hi] using hExp))
        have hmW := BitTape.Genus.width_num m
        omega
    omega
  have hTreeW : width (ReachedSignedEvaluatorCm.tree (ReachedSignedRationalRowCm.source r)) ≤
      maxEntries * (8 * codeSz + 4 * maxExp.size + 40) + 15 := by
    unfold ReachedSignedRationalRowCm.source ReachedSignedEvaluatorCm.tree
    simp only [TreeIO.pair_width]
    have hb : width (T.bit false) ≤ 3 := by decide
    have hLT : ∀ xs : List (FifthSignedSourceWord.RationalKey × ℤ),
        width (BitYReconstruct.listTree BitYReconstruct.entryTree xs) =
          (xs.map (fun p => width (BitYReconstruct.entryTree p) + 1)).sum + 1 := by
      intro xs; induction xs with
      | nil => simp [BitYReconstruct.listTree, TreeIO.nil_width]
      | cons a tl ih =>
        simp only [BitYReconstruct.listTree, List.foldr_cons, TreeIO.pair_width,
          List.map_cons, List.sum_cons] at ih ⊢
        omega
    rw [hLT]
    have hSum := (sum_list_le_mul_max (fun p => width (BitYReconstruct.entryTree p) + 1)
      (ExpandedSignedSplitCm.rationalPart r.entries) (8 * codeSz + 4 * maxExp.size + 40) hEntryW).trans
      (Nat.mul_le_mul_right _ (hRL.trans hEnt))
    omega
  have hViewL : (ReachedSignedRationalRowCm.view r).length ≤
      maxEntries * (8 * codeSz + 4 * maxExp.size + 40) + 16 := by
    unfold ReachedSignedRationalRowCm.view ReachedSignedEvaluatorCm.fragment
    simp only [List.length_cons, TreeIO.tape_len]
    omega
  exact ⟨hTreeW, hViewL⟩

theorem ratArchive_total_and_payload_rate {X : ℕ → Type} {b : ℝ} (hb : 0 ≤ b)
    (signed : ∀ N, X N → List SignedRow)
    (signedFrameW maxEntries maxExp codeSz : Cost X)
    (hLen : Rate b (fun N x => (signed N x).length))
    (hFrmW : Rate 0 signedFrameW)
    (hMaxEnt : Rate 0 maxEntries)
    (hMaxExp : Rate 0 maxExp)
    (hCodeSz : Rate 0 codeSz)
    (hRows : ∀ᶠ N in atTop, ∀ x : X N, ∀ s ∈ signed N x,
      width (PostPeelSignedArchiveCm.frame s) ≤ signedFrameW N x ∧
      s.entries.length ≤ maxEntries N x ∧
      ∀ e ∈ s.entries, e.2.natAbs ≤ maxExp N x ∧
        ∀ rk, e.1 = .inl rk → (LiteralPublicRational.code rk).size ≤ codeSz N x) :
    Rate b (fun N x => (ReachedSignedRationalArchiveCm.payload (signed N x)).length) ∧
    Rate b (fun N x => ReachedSignedRationalArchiveCm.total (signed N x)) := by
  let c := Rate.c (X := X)
  let viewCap : Cost X := fun N x =>
    maxEntries N x * (8 * codeSz N x + 4 * (maxExp N x).size + 40) + 16
  have hViewCapR : Rate 0 viewCap :=
    (hMaxEnt.left ((((c 8).left hCodeSz).add ((c 4).left hMaxExp.size)).add (c 40))).add (c 16)
  have hPayR : Rate b (fun N x => (ReachedSignedRationalArchiveCm.payload (signed N x)).length) := by
    refine (((c 3).left (hLen.right hViewCapR)).add ((c 2).left hLen)).mono ?_
    filter_upwards [hRows] with N hN x
    unfold ReachedSignedRationalArchiveCm.payload
    rw [Wave3GCRTItineraryVolumeClock.source_length]
    unfold Wave3GCRTItineraryVolumeClock.cells ReachedSignedEvaluatorCm.view
      ReachedSignedRationalArchiveCm.rows
    simp only [List.map_map, List.length_map, Function.comp_def]
    have hSum := sum_list_le_mul_max
      (fun s : SignedRow => (ReachedSignedRationalRowCm.view s).length)
      (signed N x) (viewCap N x)
      (fun s hs => by
        obtain ⟨_, hE, hEach⟩ := hN x s hs
        exact (ratRow_view_and_tree_le s (maxEntries N x) (maxExp N x) (codeSz N x) hE hEach).2)
    change 3 * ((signed N x).map fun s => (ReachedSignedRationalRowCm.view s).length).sum +
      2 * (signed N x).length ≤ _
    omega
  have hOpenR : Rate b (fun N x => ReachedSignedViewArchiveCm.openPrice (signed N x)) := by
    refine (((c 4).left (hLen.right (hFrmW.add (c 1)))).add ((c 10).widen hb)).mono ?_
    filter_upwards [hRows] with N hN x
    unfold ReachedSignedViewArchiveCm.openPrice PostPeelSignedArchiveCm.stream
    have hB := batch_length PostPeelSignedArchiveCm.frame (signed N x)
      (fun s hs => (hN x s hs).1)
    omega
  -- Worst-row `ReachedSignedRationalRowCm.price` via `listArgmax`
  let rStar : ∀ N, X N → SignedRow := fun N x =>
    listArgmax ReachedSignedRationalRowCm.price dfltSignedRow (signed N x)
  have hStarProps : ∀ᶠ N in atTop, ∀ x : X N,
      width (PostPeelSignedArchiveCm.frame (rStar N x)) ≤ max 20 (signedFrameW N x) ∧
      (rStar N x).entries.length ≤ maxEntries N x ∧
      width (ReachedSignedEvaluatorCm.tree (ReachedSignedRationalRowCm.source (rStar N x))) ≤
        viewCap N x ∧
      (ReachedSignedRationalRowCm.view (rStar N x)).length ≤ viewCap N x := by
    filter_upwards [hRows] with N hN x
    rcases listArgmax_mem_or_default ReachedSignedRationalRowCm.price dfltSignedRow (signed N x) with hEq | hMem
    · change listArgmax ReachedSignedRationalRowCm.price dfltSignedRow (signed N x) = dfltSignedRow at hEq
      dsimp only [rStar]; rw [hEq]
      have hF0 : width (PostPeelSignedArchiveCm.frame dfltSignedRow) ≤ 20 := by decide
      have hT0 : width (ReachedSignedEvaluatorCm.tree (ReachedSignedRationalRowCm.source dfltSignedRow)) ≤ 16 := by decide
      have hV0 : (ReachedSignedRationalRowCm.view dfltSignedRow).length ≤ 16 := by decide
      exact ⟨hF0.trans (le_max_left _ _), Nat.zero_le _,
        hT0.trans (by dsimp only [viewCap]; omega),
        hV0.trans (by dsimp only [viewCap]; omega)⟩
    · obtain ⟨hF, hE, hEach⟩ := hN x _ hMem
      obtain ⟨hT, hV⟩ := ratRow_view_and_tree_le (rStar N x) (maxEntries N x) (maxExp N x) (codeSz N x) hE hEach
      exact ⟨hF.trans (le_max_right _ _), hE, hT.trans (by dsimp only [viewCap]; omega), hV⟩
  have hStarFrmR : Rate 0 (fun N x => width (PostPeelSignedArchiveCm.frame (rStar N x))) :=
    ((c 20).add hFrmW).mono (by filter_upwards [hStarProps] with N hN x; have := (hN x).1; omega)
  have hStarTreeR : Rate 0 (fun N x =>
      width (ReachedSignedEvaluatorCm.tree (ReachedSignedRationalRowCm.source (rStar N x)))) :=
    hViewCapR.mono (by filter_upwards [hStarProps] with N hN x; exact (hN x).2.2.1)
  have hStarFeeR : Rate 0 (fun N x => ReachedSignedRationalRowCm.projectFee (rStar N x)) := by
    refine (((c 70).left hMaxEnt).add (c 50)).mono ?_
    filter_upwards [hStarProps] with N hN x
    unfold ReachedSignedRationalRowCm.projectFee ExpandedSignedSplitCm.fee
    have := (hN x).2.1
    omega
  -- `ReachedSignedRationalRowCm.price r` uses private `ReachedSignedRationalRowCm.code`,
  -- which is a fixed `T` independent of `N, x`: bound via `TreeIO.cubic_bound` or direct `ReachedSignedRationalRowCm.price`!
  -- Wait: let's check `ReachedSignedRationalRowCm.price`! Its `code` is `private`, so we bound
  -- `ReachedSignedRationalRowCm.price r` via `open ReachedSignedRationalRowCm (code)`!
  have hStarPriceR : Rate 0 (fun N x => ReachedSignedRationalRowCm.price (rStar N x)) := by
    exact ratRowPrice_star_rate0 rStar hStarFrmR hStarTreeR hStarFeeR hViewCapR
      (by filter_upwards [hStarProps] with N hN x; exact (hN x).2.2.2)
  have hStepsR : Rate b (fun N x => ReachedSignedRationalArchiveCm.steps (signed N x)) := by
    refine ((hLen.right (hStarPriceR.add (c 2))).add ((c 1).widen hb)).mono
      (Eventually.of_forall fun N x => ?_)
    unfold ReachedSignedRationalArchiveCm.steps
    have hSum := sum_list_le_mul_max
      (fun r : SignedRow => ReachedSignedRationalRowCm.price r + 2)
      (signed N x) (ReachedSignedRationalRowCm.price (rStar N x) + 2)
      (fun r hr => Nat.add_le_add_right
        (le_f_listArgmax ReachedSignedRationalRowCm.price dfltSignedRow (signed N x) r hr) 2)
    omega
  have hTotR : Rate b (fun N x => ReachedSignedRationalArchiveCm.total (signed N x)) :=
    (((hOpenR.add hStepsR).add hPayR).add ((c 10).widen hb)).mono
      (Eventually.of_forall fun N x => by unfold ReachedSignedRationalArchiveCm.total; omega)
  exact ⟨hPayR, hTotR⟩
where
  ratRowPrice_star_rate0
      (rStar : ∀ N, X N → SignedRow)
      (hFrm : Rate 0 (fun N x => width (PostPeelSignedArchiveCm.frame (rStar N x))))
      (hTree : Rate 0 (fun N x => width (ReachedSignedEvaluatorCm.tree (ReachedSignedRationalRowCm.source (rStar N x)))))
      (hFee : Rate 0 (fun N x => ReachedSignedRationalRowCm.projectFee (rStar N x)))
      (hVCap : Rate 0 (fun N x => maxEntries N x * (8 * codeSz N x + 4 * (maxExp N x).size + 40) + 16))
      (hVL : ∀ᶠ N in atTop, ∀ x : X N,
        (ReachedSignedRationalRowCm.view (rStar N x)).length ≤
          maxEntries N x * (8 * codeSz N x + 4 * (maxExp N x).size + 40) + 16) :
      Rate 0 (fun N x => ReachedSignedRationalRowCm.price (rStar N x)) := by
    let c := Rate.c (X := X)
    have hBill := treeIO_bill_rate0 code
      (fun N x => PostPeelSignedArchiveCm.frame (rStar N x))
      (fun N x => ReachedSignedEvaluatorCm.tree (ReachedSignedRationalRowCm.source (rStar N x)))
      true
      (fun N x => ReachedSignedRationalRowCm.projectFee (rStar N x))
      hFrm hTree hFee
    refine (((((c 2).left hFrm).add hBill).add ((c 3).left hVCap)).add (c 20)).mono ?_
    filter_upwards [hVL] with N hN x
    unfold ReachedSignedRationalRowCm.price ReachedSignedViewRowCm.readPrice
    have := hN x
    omega

/-! ### Section 6c.5. Split-Budget Recipe Queue (`SlotSplit`, `ReadySplit`, `visitsSplit`) -/

structure SlotSplit {N k : ℕ} (F : Family N k) (j : FieldSlot k) (f : T) (K_route K_prop : ℕ) where
  u : T
  level : Call f.left (BitYFamily.slot j) (num (F.level j)) K_route
  proposal : Call f.right.left (BitYFamily.slot j) u K_route
  correct : BitYProbeCount.RProposal N (F.level j) (F.proposal j) u
  request : ∀ i, Call u.right.right.left (num i.val) (integer ((F.proposal j).base i)) K_prop
  Q : (F.proposal j).Q.size ≤ K_prop
  r : (F.proposal j).r.size ≤ K_prop
  len : (F.proposal j).tape.length ≤ K_prop
  base : ∀ i, ((F.proposal j).base i).natAbs.size ≤ K_prop
  tape : ∀ i, (BitYSetup.Field.Guard.read (F.proposal j).tape i).natAbs.size ≤ K_prop

@[expose] def ReadySplit {N k : ℕ} (F : Family N k) (f : T) (K_route K_prop : ℕ) : Prop :=
  ∀ j, Nonempty (SlotSplit F j f K_route K_prop)

@[expose] def visitsSplit {N k : ℕ} (F : Family N k) (j : FieldSlot k) (K_route K_prop : ℕ) : ℕ :=
  2 * K_route + BitYReconstruct.proposalFee N (F.level j) K_prop + 15 * k.size + 100

open private body from ResidentFieldRecipeCm in
theorem counted_split {N k K_route K_prop : ℕ} {F : Family N k} {j : FieldSlot k} {f : T}
    (big : 1 < N) (s : SlotSplit F j f K_route K_prop) :
    Call ResidentFieldRecipeCm.program (ResidentFieldRecipeCm.input N f j)
      (.pair (ResidentFieldRecipeCm.output F j) (.bit true))
      (visitsSplit F j K_route K_prop) := by
  apply Call.body
  let env := TreeIO.frame body (ResidentFieldRecipeCm.input N f j) .nil
  have cell : Within T.arg env (ResidentFieldRecipeCm.input N f j) 2 := Within.arg
  have tag : Within T.arg.snd.snd env (BitYFamily.slot j) 4 := cell.right.right
  have family : Within T.arg.snd.fst env f 4 := cell.right.left
  have level := s.level.run family.fst tag
  have proposal := s.proposal.run family.snd.fst tag
  have proposed := Within.app Within.lam (cell.left.mk (level.mk proposal))
    ((BitYReconstruct.proposal_run (F.proposal j) (by omega) s.correct s.request s.base s.tape
      s.Q s.r s.len (.pair BitYReconstruct.proposalInit env)).1)
  have numeric := BitYReconstructArchive.slot_run tag
  exact ((numeric.mk proposed).mk Within.literal).mono (by unfold visitsSplit; omega)

open private payload step1Body step1Code pass2Block pass2_exec width_wireInput writes_cells
  from ResidentRecipeLiteralQueueCm in
theorem reached_fast_split {N k K_route K_prop : ℕ} {F : Family N k} {resident : T}
    (pos : 1 < N) (jobs : List (ResidentRecipeQueueCm.Source N k F resident))
    (readySplit : ReadySplit F resident K_route K_prop)
    (M_ctx M_item : ℕ)
    (visitsBound : ∀ s ∈ jobs, visitsSplit F s.id K_route K_prop ≤ M_ctx)
    (msgBound : ∀ s ∈ jobs, width (ResidentRecipeQueueCm.message s) ≤ M_ctx)
    (ctx : width (ResidentRecipeQueueCm.context N resident) ≤ M_ctx)
    (itemWeight : ∀ s ∈ jobs, ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request s) ≤ M_item)
    (itemWire : ∀ s ∈ jobs, (ResidentRecipeQueueCm.wire s).length ≤ M_item) :
    ResidentRecipeLiteralQueueCm.block.Exec
      (Walk.place (batch ResidentRecipeQueueCm.message jobs) (ResidentRecipeQueueCm.context N resident) [])
      (Walk.place (jobs.flatMap ResidentRecipeQueueCm.wire) (ResidentRecipeQueueCm.context N resident) [])
      (ResidentRecipeLiteralQueueCm.fee_fast M_ctx M_item jobs.length) := by
  have step1_call_split : ∀ (s : ResidentRecipeQueueCm.Source N k F resident)
      (sp : SlotSplit F s.id resident K_route K_prop),
      Call step1Code (.pair (ResidentRecipeQueueCm.message s) (ResidentRecipeQueueCm.context N resident))
        (.pair (.pair (Walk.cells (segment (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request s))))
          (ResidentRecipeQueueCm.context N resident)) (.bit false))
        (visitsSplit F s.id K_route K_prop +
          40 * width (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request s)) + 60) := by
    intro s sp
    apply Call.body
    let ρ := TreeIO.frame step1Body (.pair (ResidentRecipeQueueCm.message s) (ResidentRecipeQueueCm.context N resident)) .nil
    have arg : Within T.arg ρ (.pair (ResidentRecipeQueueCm.message s) (ResidentRecipeQueueCm.context N resident)) 2 := .arg
    have inp := arg.right.left.mk (arg.right.right.mk arg.left)
    have read := (counted_split pos sp).run Within.literal inp
    have wireIn : Within payload ρ (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request s))
        (visitsSplit F s.id K_route K_prop + 30) := by
      have h0 := arg.right.left.mk read.left
      have hSh := ReachedResidentRecipeWireCm.shaped F s.id (by omega)
      change Within payload ρ (.pair (num N) (ResidentFieldRecipeCm.output F s.id)) _ at h0
      rw [← hSh] at h0
      exact h0.mono (by omega)
    have ser := Within.app (Within.literal (ρ := ρ) (y := .pair TreeIO.write .nil))
      (wireIn.mk Within.literal)
      (writes_cells (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request s)) [.last] .nil)
    have hSeg : TreeIO.tape (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request s)) ++ [.last] =
        segment (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request s)) := rfl
    rw [hSeg] at ser
    exact ((ser.mk arg.right).mk Within.literal).mono (by omega)
  let m2 := 10 * M_item + 30
  let m1 := M_ctx + 40 * m2 + 60
  have hRounds1 : Walk.Rounds step1Code m1 (batch ResidentRecipeQueueCm.message jobs)
      (ResidentRecipeQueueCm.context N resident)
      (batch ReachedResidentRecipeWireCm.input (jobs.map ResidentRecipeQueueCm.request))
      (ResidentRecipeQueueCm.context N resident) jobs.length := by
    induction jobs with
    | nil => exact .stop _
    | cons j js ih =>
      simp only [batch, List.map_cons, List.flatMap_cons, List.length_cons]
      obtain ⟨sp⟩ := readySplit j.id
      have hjV := visitsBound j List.mem_cons_self
      have hjM := msgBound j List.mem_cons_self
      have hjW := itemWeight j List.mem_cons_self
      have hjIn : width (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request j)) ≤ m2 :=
        (width_wireInput (ResidentRecipeQueueCm.request j)).trans (by omega)
      have hStep1 : Walk.Step step1Code m1 (ResidentRecipeQueueCm.message j)
          (ResidentRecipeQueueCm.context N resident)
          (segment (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request j)))
          (ResidentRecipeQueueCm.context N resident) := by
        refine ⟨visitsSplit F j.id K_route K_prop +
          40 * width (ReachedResidentRecipeWireCm.input (ResidentRecipeQueueCm.request j)) + 60,
          step1_call_split j sp, by omega, by omega, by omega, by omega, ?_⟩
        simp only [Packing.segment, List.length_append, TreeIO.tape_len, List.length_singleton]
        omega
      exact .step hStep1 (ih
        (fun s hs => visitsBound s (List.mem_cons_of_mem _ hs))
        (fun s hs => msgBound s (List.mem_cons_of_mem _ hs))
        (fun s hs => itemWeight s (List.mem_cons_of_mem _ hs))
        (fun s hs => itemWire s (List.mem_cons_of_mem _ hs)))
  have hPass1 := Walk.Rounds.exec hRounds1
  have hPass2 := pass2_exec (ResidentRecipeQueueCm.context N resident)
    (jobs.map ResidentRecipeQueueCm.request) M_item
    (fun q hq => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq; exact itemWeight s hs)
    (fun q hq => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq; exact itemWire s hs)
  have hFlat : (jobs.map ResidentRecipeQueueCm.request).flatMap ReachedResidentRecipeWireCm.wire =
      jobs.flatMap ResidentRecipeQueueCm.wire := by
    simp only [List.flatMap_map]; rfl
  rw [hFlat, List.length_map] at hPass2
  refine (hPass1.seq hPass2).mono ?_
  unfold ResidentRecipeLiteralQueueCm.fee_fast
  dsimp only [m1, m2]
  omega

private structure CoreFieldsSplit {N n : ℕ} (P : NativeInitializedField.Proposal N n)
    (f arg : T) (C K_prop : ℕ) where
  u : T
  level : Call f.left arg (num n) C
  proposal : Call f.right.left arg u C
  represented : BitYProbeCount.RProposal N n P u
  request : ∀ j, Call u.right.right.left (num j.val) (integer (P.base j)) K_prop
  Q : P.Q.size ≤ K_prop
  r : P.r.size ≤ K_prop
  len : P.tape.length ≤ K_prop
  base : ∀ j, (P.base j).natAbs.size ≤ K_prop
  tape : ∀ j, (BitYSetup.Field.Guard.read P.tape j).natAbs.size ≤ K_prop

private def coreFieldsSplit_mono {N n C₁ C₂ K₁ K₂ : ℕ}
    {P : NativeInitializedField.Proposal N n} {f arg : T}
    (s : CoreFieldsSplit P f arg C₁ K₁) (hC : C₁ ≤ C₂) (hK : K₁ ≤ K₂) :
    CoreFieldsSplit P f arg C₂ K₂ :=
  ⟨s.u, s.level.mono hC, s.proposal.mono hC, s.represented,
    fun j => (s.request j).mono hK, s.Q.trans hK, s.r.trans hK, s.len.trans hK,
    fun j => (s.base j).trans hK, fun j => (s.tape j).trans hK⟩

open private weaker from ResidentAcceptedFamilyCm in
private theorem core_split {N n m U V K B : ℕ}
    (P : FieldSlot m → NativeInitializedField.Proposal N n)
    {records : RoughInitializedSetupPacket.Accepted n × List (RoughInitializedSetupPacket.Accepted n)}
    {rows init : T}
    (size : records.2.length = m)
    (archived : RP (BitYSetup.Field.Strong n) (RL (BitYSetup.Field.Strong n)) records rows)
    (address : ∀ i, AcceptedProposalAccessCm.Matches (SharedProbeTablesCm.field records size i) (P i))
    (coeff : ∀ i j, ((SharedProbeTablesCm.field records size i).field j).natAbs.size ≤ B)
    (actualBase : ∀ i, ∃ first base,
      Call init (num (SharedProbeTablesCm.field records size i).Q) first U ∧
      Call first (num (SharedProbeTablesCm.field records size i).r) base V ∧
      ∀ j, Call base (num j.val) (integer ((P i).base j)) K)
    (bounds : ∀ i, ResidentAcceptedFamilyCm.Bounds (P i) K) :
    ∀ i : FieldSlot m, Nonempty (CoreFieldsSplit (P i)
      (ResidentAcceptedFamilyCm.output N n rows init) (BitYFamily.slot i)
      (SharedProbeTablesCm.visit N n m B (BitYProbeCount.access (n + 3) + 20) + 15 +
        AcceptedProposalAccessCm.fee m U V + K) K) := by
  have priced : BitYSetup.PricedRows n n (BitYProbeCount.access (n + 3) + 20) records rows := by
    obtain ⟨t, ts, rfl, hd, tl⟩ := archived
    exact ⟨t, ts, rfl, hd.2, weaker tl⟩
  have tables := SharedProbeTablesCm.install_tables (N := N) size priced coeff
  intro i
  obtain ⟨row, chosen, strong⟩ := AcceptedProposalAccessCm.selector_call (N := N) size archived i
  obtain ⟨first, base, left, right, oracle⟩ := actualBase i
  obtain ⟨proposal, repr, atBase⟩ :=
    AcceptedProposalAccessCm.projected (P i) i chosen strong.1 (address i) left right oracle
  obtain ⟨_, _, _, level, _, _, _, _, _⟩ := tables i
  have limits := bounds i
  exact ⟨⟨_, level.mono (by omega), proposal.mono (by omega), repr, atBase,
    limits.Q, limits.r, limits.length, limits.base, limits.tape⟩⟩

@[expose] def concretePropExplicit
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : FixedCofinalParametersCm.Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : Wave3GConcreteOpeningWiringCm.SetupOpened rh grh column x hA afterA) : ℕ :=
  let N := u * v
  let m := setupOut.groupedPool.aTailGrp.length
  let KMain := proposalBoundCap (setupOut.main.PMain none)
    (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nMain N)
      setupOut.main.leafMain.Q setupOut.main.leafMain.r + 60)
  let KWide := proposalBoundCap (setupOut.wide.PWide none)
    (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N)
      setupOut.wide.leafWide.Q setupOut.wide.leafWide.r + 60)
  let recGrp := fun i : FieldSlot m =>
    SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i
  let KGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    proposalBoundCap (setupOut.groupedProbe.PGrp i)
      (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nGrp N) (recGrp i).Q (recGrp i).r + 60)
  max KMain (max KWide KGrp)

@[expose] def propExplicitCap (N nMax qSzCap tapeLenCap tapeBitsCap : ℕ) : ℕ :=
  let VCap := (N.size + nMax + 2 * qSzCap + 2) ^ baseCallsDeg
  let formBitsCap := (2 * qSzCap + 2 * (nMax + 2) + N.size + 2) ^
    Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4
  max (VCap + 60) (max qSzCap (max tapeLenCap (max formBitsCap tapeBitsCap)))

theorem propExplicitCap_rate0 {X : ℕ → Type}
    {nMax qSzCap tapeLenCap tapeBitsCap : Cost X}
    (hn : Rate 0 nMax) (hq : Rate 0 qSzCap)
    (htl : Rate 0 tapeLenCap) (htb : Rate 0 tapeBitsCap) :
    Rate 0 (fun N x => propExplicitCap N (nMax N x) (qSzCap N x)
      (tapeLenCap N x) (tapeBitsCap N x)) := by
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  have hVCap : Rate 0 (fun N x => (N.size + nMax N x + 2 * qSzCap N x + 2) ^ baseCallsDeg) :=
    (((bits.add hn).add ((c 2).left hq)).add (c 2)).pow baseCallsDeg
  have hFB : Rate 0 (fun N x => (2 * qSzCap N x + 2 * (nMax N x + 2) + N.size + 2) ^
      Classical.choose BitYDigit.widths.width + 2 * qSzCap N x + 4) :=
    (((((((c 2).left hq).add ((c 2).left (hn.add (c 2)))).add bits).add (c 2)).pow _).add
      ((c 2).left hq)).add (c 4)
  exact ((((hVCap.add (c 60)).add hq).add htl).add (hFB.add htb)).mono
    (Eventually.of_forall fun _ _ => by unfold propExplicitCap; dsimp only; omega)

theorem concretePropExplicit_le_cap
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : FixedCofinalParametersCm.Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : Wave3GConcreteOpeningWiringCm.SetupOpened rh grh column x hA afterA)
    (nMax qSzCap tapeLenCap tapeBitsCap : ℕ)
    (hnM : Wave3GConcreteOpeningWiringCm.nMain (u * v) ≤ nMax)
    (hnW : Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) (u * v) ≤ nMax)
    (hnG : Wave3GConcreteOpeningWiringCm.nGrp (u * v) ≤ nMax)
    (hQM : setupOut.main.leafMain.Q.size ≤ qSzCap) (hRM : setupOut.main.leafMain.r.size ≤ qSzCap)
    (hQW : setupOut.wide.leafWide.Q.size ≤ qSzCap) (hRW : setupOut.wide.leafWide.r.size ≤ qSzCap)
    (hQG : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
      (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).Q.size ≤ qSzCap)
    (hRG : ∀ i : FieldSlot setupOut.groupedPool.aTailGrp.length,
      (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).r.size ≤ qSzCap)
    (hPMQ : (setupOut.main.PMain none).Q.size ≤ qSzCap) (hPMR : (setupOut.main.PMain none).r.size ≤ qSzCap)
    (hPWQ : (setupOut.wide.PWide none).Q.size ≤ qSzCap) (hPWR : (setupOut.wide.PWide none).r.size ≤ qSzCap)
    (hPGQ : ∀ i, (setupOut.groupedProbe.PGrp i).Q.size ≤ qSzCap)
    (hPGR : ∀ i, (setupOut.groupedProbe.PGrp i).r.size ≤ qSzCap)
    (hLenM : (setupOut.main.PMain none).tape.length ≤ tapeLenCap)
    (hLenW : (setupOut.wide.PWide none).tape.length ≤ tapeLenCap)
    (hLenG : ∀ i, (setupOut.groupedProbe.PGrp i).tape.length ≤ tapeLenCap)
    (hBitsM : ∀ z ∈ (setupOut.main.PMain none).tape, (z.getD 0).natAbs.size ≤ tapeBitsCap)
    (hBitsW : ∀ z ∈ (setupOut.wide.PWide none).tape, (z.getD 0).natAbs.size ≤ tapeBitsCap)
    (hBitsG : ∀ i, ∀ z ∈ (setupOut.groupedProbe.PGrp i).tape, (z.getD 0).natAbs.size ≤ tapeBitsCap)
    (hBaseM : ∀ j, ((setupOut.main.PMain none).base j).natAbs.size ≤
      (2 * qSzCap + 2 * (nMax + 2) + (u * v).size + 2) ^ Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4)
    (hBaseW : ∀ j, ((setupOut.wide.PWide none).base j).natAbs.size ≤
      (2 * qSzCap + 2 * (nMax + 2) + (u * v).size + 2) ^ Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4)
    (hBaseG : ∀ i j, ((setupOut.groupedProbe.PGrp i).base j).natAbs.size ≤
      (2 * qSzCap + 2 * (nMax + 2) + (u * v).size + 2) ^ Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4) :
    concretePropExplicit setupOut ≤
      propExplicitCap (u * v) nMax qSzCap tapeLenCap tapeBitsCap := by
  let N := u * v
  let m := setupOut.groupedPool.aTailGrp.length
  let VCap := (N.size + nMax + 2 * qSzCap + 2) ^ baseCallsDeg
  let formBitsCap := (2 * qSzCap + 2 * (nMax + 2) + N.size + 2) ^
    Classical.choose BitYDigit.widths.width + 2 * qSzCap + 4
  let KCap := propExplicitCap N nMax qSzCap tapeLenCap tapeBitsCap
  have hFoldr : ∀ (xs : List (Option ℤ)), (∀ z ∈ xs, (z.getD 0).natAbs.size ≤ tapeBitsCap) →
      xs.foldr (fun opt acc => max ((opt.getD 0).natAbs.size) acc) 0 ≤ tapeBitsCap := by
    intro xs hxs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a tl ih =>
      exact max_le (hxs a List.mem_cons_self) (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
  have hPropCap : ∀ {n : ℕ} (P : NativeInitializedField.Proposal N n) (Q r : ℕ),
      n ≤ nMax → Q.size ≤ qSzCap → r.size ≤ qSzCap →
      P.Q.size ≤ qSzCap → P.r.size ≤ qSzCap → P.tape.length ≤ tapeLenCap →
      (∀ z ∈ P.tape, (z.getD 0).natAbs.size ≤ tapeBitsCap) →
      (∀ j, (P.base j).natAbs.size ≤ formBitsCap) →
      proposalBoundCap P (BitYBaseCalls.fee N n Q r + 60) ≤ KCap := by
    intro n P Q r hn hQ hR hPQ hPR hLen hBits hBase
    have hFee : BitYBaseCalls.fee N n Q r ≤ VCap :=
      (baseCalls_fee_le N n Q r).trans (Nat.pow_le_pow_left (by omega) _)
    unfold proposalBoundCap
    dsimp only [KCap, propExplicitCap, VCap, formBitsCap]
    refine max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le ?_ ?_))))
    · exact (Finset.sup_le fun j _ => hBase j).trans (by omega)
    · exact (hFoldr P.tape hBits).trans (by omega)
  have hKMain := hPropCap (setupOut.main.PMain none) setupOut.main.leafMain.Q setupOut.main.leafMain.r
    hnM hQM hRM hPMQ hPMR hLenM hBitsM hBaseM
  have hKWide := hPropCap (setupOut.wide.PWide none) setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
    hnW hQW hRW hPWQ hPWR hLenW hBitsW hBaseW
  have hKGrp : ((Finset.univ : Finset (FieldSlot m)).sup fun i =>
      proposalBoundCap (setupOut.groupedProbe.PGrp i)
        (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nGrp N)
          (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).Q
          (SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i).r + 60)) ≤ KCap :=
    Finset.sup_le fun i _ => hPropCap (setupOut.groupedProbe.PGrp i) _ _
      hnG (hQG i) (hRG i) (hPGQ i) (hPGR i) (hLenG i) (hBitsG i) (hBaseG i)
  unfold concretePropExplicit
  exact max_le hKMain (max_le hKWide hKGrp)

open private lookup from MixedFamilyReadyCm in
theorem concreteColsExplicit_readySplit
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : FixedCofinalParametersCm.Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : Wave3GConcreteOpeningWiringCm.SetupOpened rh grh column x hA afterA)
    (hMatch : Wave3GConcreteGoldenStage4InstCm.SetupProposalsMatched setupOut)
    (MMainSeed MWideSeed MGrpSeed : ℕ)
    {outsMain : List (MainInternalChildLoop.Outcome (u * v)
      (RoughInitializedSetupPacket.Accepted (Wave3GConcreteOpeningWiringCm.nMain (u * v))))}
    {rowsMain : List T}
    {outsWide : List (MainInternalChildLoop.Outcome (u * v)
      (RoughInitializedSetupPacket.Accepted
        (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) (u * v))))}
    {rowsWide : List T}
    {outsGrp : List (MainInternalChildLoop.Outcome (u * v)
      (RoughInitializedSetupPacket.Accepted (Wave3GConcreteOpeningWiringCm.nGrp (u * v))))}
    {rowsGrp : List T}
    (hTypedMain : List.Forall₂ (BitYSetup.Field.OutcomeR (u * v)
      (BitYSetup.Field.Strong (Wave3GConcreteOpeningWiringCm.nMain (u * v)))) outsMain rowsMain)
    (hAccMain : AcceptedFieldArchiveCm.accepted outsMain = [setupOut.main.leafMain])
    (hTypedWide : List.Forall₂ (BitYSetup.Field.OutcomeR (u * v)
      (BitYSetup.Field.Strong
        (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) (u * v)))) outsWide rowsWide)
    (hAccWide : AcceptedFieldArchiveCm.accepted outsWide = [setupOut.wide.leafWide])
    (hTypedGrp : List.Forall₂ (BitYSetup.Field.OutcomeR (u * v)
      (BitYSetup.Field.Strong (Wave3GConcreteOpeningWiringCm.nGrp (u * v)))) outsGrp rowsGrp)
    (hAccGrp : AcceptedFieldArchiveCm.accepted outsGrp =
      setupOut.groupedPool.a0Grp :: setupOut.groupedPool.aTailGrp) :
    ReadySplit (Wave3GConcreteGoldenStage4InstCm.concreteFamilyOfOpened setupOut)
      (Wave3GConcreteGoldenStage4ExecPackCm.concreteBodyOfOpened setupOut
        MMainSeed MWideSeed MGrpSeed outsMain rowsMain outsWide rowsWide outsGrp rowsGrp)
      (concreteColsExplicit setupOut) (concretePropExplicit setupOut) := by
  let N := u * v
  let m := setupOut.groupedPool.aTailGrp.length
  have hRLMain := by
    have h := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_exact hTypedMain le_rfl).2.1
    rw [hAccMain] at h; exact h
  let VMain := BitYBaseCalls.initCost N (Wave3GConcreteOpeningWiringCm.nMain N)
    setupOut.main.leafMain.Q setupOut.main.leafMain.r
  let KMain := proposalBoundCap (setupOut.main.PMain none)
    (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nMain N)
      setupOut.main.leafMain.Q setupOut.main.leafMain.r + 60)
  have hCoreMain0 := core_split (U := 1) (V := VMain) (K := KMain) (B := N.size)
    setupOut.main.PMain (records := (setupOut.main.leafMain, []))
    (rows := Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload outsMain rowsMain)
    (init := WideActualFreshSetupGeometryCm.closure N (Wave3GConcreteOpeningWiringCm.nMain N) MMainSeed)
    rfl hRLMain
    (fun i => by cases i with | none => exact hMatch.main | some idx => exact Fin.elim0 idx)
    (fun i j => by
      cases i with
      | none =>
        change (setupOut.main.leafMain.field j).natAbs.size ≤ N.size
        rw [← setupOut.main.hPMainForm none]
        exact Nat.size_le_size (setupOut.main.hPMainCoeff none j)
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none =>
        obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
          (WideLiteralFreshSeedCm.build N (Wave3GConcreteOpeningWiringCm.nMain N) MMainSeed).1
          setupOut.main.leafMain.Q setupOut.main.leafMain.r
        have hBaseEq : (setupOut.main.PMain none).base =
            BitYSetup.Field.baseForm N (Wave3GConcreteOpeningWiringCm.nMain N)
              setupOut.main.leafMain.Q setupOut.main.leafMain.r := by
          rw [setupOut.main.hPMainBase none, setupOut.main.hleafMainQ, setupOut.main.hleafMainR]
        have hFeeLe := (proposalBounds_of_cap (setupOut.main.PMain none) _ KMain le_rfl).2
        refine ⟨first, final, hC1, hC2, fun j => ?_⟩
        rw [hBaseEq]; exact (hC3 j).mono hFeeLe
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none => exact (proposalBounds_of_cap (setupOut.main.PMain none) _ KMain le_rfl).1
      | some idx => exact Fin.elim0 idx)
  have hRLWide := by
    have h := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_exact hTypedWide le_rfl).2.1
    rw [hAccWide] at h; exact h
  let VWide := BitYBaseCalls.initCost N
    (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N)
    setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
  let KWide := proposalBoundCap (setupOut.wide.PWide none)
    (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N)
      setupOut.wide.leafWide.Q setupOut.wide.leafWide.r + 60)
  have hCoreWide0 := core_split (U := 1) (V := VWide) (K := KWide) (B := N.size)
    setupOut.wide.PWide (records := (setupOut.wide.leafWide, []))
    (rows := Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload outsWide rowsWide)
    (init := WideActualFreshSetupGeometryCm.closure N
      (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N) MWideSeed)
    rfl hRLWide
    (fun i => by cases i with | none => exact hMatch.wide | some idx => exact Fin.elim0 idx)
    (fun i j => by
      cases i with
      | none =>
        change (setupOut.wide.leafWide.field j).natAbs.size ≤ N.size
        rw [← setupOut.wide.hPWideForm none]
        exact Nat.size_le_size (setupOut.wide.hPWideCoeff none j)
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none =>
        obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
          (WideLiteralFreshSeedCm.build N
            (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N) MWideSeed).1
          setupOut.wide.leafWide.Q setupOut.wide.leafWide.r
        have hBaseEq : (setupOut.wide.PWide none).base =
            BitYSetup.Field.baseForm N
              (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N)
              setupOut.wide.leafWide.Q setupOut.wide.leafWide.r := by
          rw [setupOut.wide.hPWideBase none, setupOut.wide.hleafWideQ, setupOut.wide.hleafWideR]
        have hFeeLe := (proposalBounds_of_cap (setupOut.wide.PWide none) _ KWide le_rfl).2
        refine ⟨first, final, hC1, hC2, fun j => ?_⟩
        rw [hBaseEq]; exact (hC3 j).mono hFeeLe
      | some idx => exact Fin.elim0 idx)
    (fun i => by
      cases i with
      | none => exact (proposalBounds_of_cap (setupOut.wide.PWide none) _ KWide le_rfl).1
      | some idx => exact Fin.elim0 idx)
  have hRLGrp := by
    have h := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_exact hTypedGrp le_rfl).2.1
    rw [hAccGrp] at h; exact h
  let recGrp := fun i : FieldSlot m =>
    SharedProbeTablesCm.field (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp) rfl i
  let VGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    BitYBaseCalls.initCost N (Wave3GConcreteOpeningWiringCm.nGrp N) (recGrp i).Q (recGrp i).r
  let KGrp := (Finset.univ : Finset (FieldSlot m)).sup fun i =>
    proposalBoundCap (setupOut.groupedProbe.PGrp i)
      (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nGrp N) (recGrp i).Q (recGrp i).r + 60)
  have hCoreGrp0 := core_split (U := 1) (V := VGrp) (K := KGrp) (B := N.size)
    setupOut.groupedProbe.PGrp
    (records := (setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp))
    (rows := Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload outsGrp rowsGrp)
    (init := WideActualFreshSetupGeometryCm.closure N (Wave3GConcreteOpeningWiringCm.nGrp N) MGrpSeed)
    rfl hRLGrp
    (fun i => (hMatch.grp i).1)
    (fun i j => by
      have hForm : (recGrp i).field = (setupOut.groupedProbe.PGrp i).form :=
        setupOut.groupedProbe.hPGrpForm i
      change ((recGrp i).field j).natAbs.size ≤ N.size
      rw [hForm]; exact Nat.size_le_size (setupOut.groupedProbe.hPGrpCoeff i j))
    (fun i => by
      obtain ⟨_, first, final, hC1, hC2, hC3⟩ := FreshSeedMountCm.callbacks
        (WideLiteralFreshSeedCm.build N (Wave3GConcreteOpeningWiringCm.nGrp N) MGrpSeed).1
        (recGrp i).Q (recGrp i).r
      have hVLe : BitYBaseCalls.initCost N (Wave3GConcreteOpeningWiringCm.nGrp N)
          (recGrp i).Q (recGrp i).r ≤ VGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          BitYBaseCalls.initCost N (Wave3GConcreteOpeningWiringCm.nGrp N) (recGrp s).Q (recGrp s).r)
          (Finset.mem_univ i)
      have hKLe : proposalBoundCap (setupOut.groupedProbe.PGrp i)
          (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nGrp N) (recGrp i).Q (recGrp i).r + 60) ≤ KGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          proposalBoundCap (setupOut.groupedProbe.PGrp s)
            (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nGrp N) (recGrp s).Q (recGrp s).r + 60))
          (Finset.mem_univ i)
      have hFeeLe := (proposalBounds_of_cap (setupOut.groupedProbe.PGrp i) _ KGrp hKLe).2
      refine ⟨first, final, hC1, hC2.mono hVLe, fun j => ?_⟩
      rw [(hMatch.grp i).2]; exact (hC3 j).mono hFeeLe)
    (fun i => by
      have hKLe : proposalBoundCap (setupOut.groupedProbe.PGrp i)
          (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nGrp N) (recGrp i).Q (recGrp i).r + 60) ≤ KGrp :=
        Finset.le_sup (f := fun s : FieldSlot m =>
          proposalBoundCap (setupOut.groupedProbe.PGrp s)
            (BitYBaseCalls.fee N (Wave3GConcreteOpeningWiringCm.nGrp N) (recGrp s).Q (recGrp s).r + 60))
          (Finset.mem_univ i)
      exact (proposalBounds_of_cap (setupOut.groupedProbe.PGrp i) _ KGrp hKLe).1)
  let CMain := SharedProbeTablesCm.visit N (Wave3GConcreteOpeningWiringCm.nMain N) 0 N.size
    (BitYProbeCount.access (Wave3GConcreteOpeningWiringCm.nMain N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee 0 1 VMain + KMain
  let CWide := SharedProbeTablesCm.visit N
    (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N) 0 N.size
    (BitYProbeCount.access
      (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee 0 1 VWide + KWide
  let CGrp := SharedProbeTablesCm.visit N (Wave3GConcreteOpeningWiringCm.nGrp N) m N.size
    (BitYProbeCount.access (Wave3GConcreteOpeningWiringCm.nGrp N + 3) + 20) + 15 +
    AcceptedProposalAccessCm.fee m 1 VGrp + KGrp
  let CAll := max CMain (max CWide CGrp)
  let KAll := concretePropExplicit setupOut
  let aOut := ResidentAcceptedFamilyCm.output N (Wave3GConcreteOpeningWiringCm.nMain N)
    (Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload outsMain rowsMain)
    (WideActualFreshSetupGeometryCm.closure N (Wave3GConcreteOpeningWiringCm.nMain N) MMainSeed)
  let bOut := ResidentAcceptedFamilyCm.output N
    (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N)
    (Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload outsWide rowsWide)
    (WideActualFreshSetupGeometryCm.closure N
      (Wave3GConcreteOpeningWiringCm.nWide (CofinalPrivateSizeRatesCm.B column) N) MWideSeed)
  let cOut := ResidentAcceptedFamilyCm.output N (Wave3GConcreteOpeningWiringCm.nGrp N)
    (Wave3GConcreteGoldenStage4ExecPackCm.projectedPayload outsGrp rowsGrp)
    (WideActualFreshSetupGeometryCm.closure N (Wave3GConcreteOpeningWiringCm.nGrp N) MGrpSeed)
  have hProj : ∀ j : FieldSlot (m + 2),
      Nonempty (CoreFieldsSplit
        ((Wave3GConcreteGoldenStage4InstCm.concreteFamilyOfOpened setupOut).proposal j)
        (MixedFamilyReadyCm.source aOut bOut cOut j)
        (MixedFamilyReadyCm.argument j) CAll KAll) := by
    intro j
    cases j with
    | none =>
      obtain ⟨s⟩ := hCoreMain0 none
      exact ⟨coreFieldsSplit_mono s (le_max_left _ _) (le_max_left _ _)⟩
    | some i =>
      refine Fin.cases ?_ (fun r0 => ?_) i
      · obtain ⟨s⟩ := hCoreWide0 none
        exact ⟨coreFieldsSplit_mono s ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _))⟩
      · refine Fin.cases ?_ (fun r => ?_) r0
        · obtain ⟨s⟩ := hCoreGrp0 none
          exact ⟨coreFieldsSplit_mono s ((le_max_right _ _).trans (le_max_right _ _))
            ((le_max_right _ _).trans (le_max_right _ _))⟩
        · obtain ⟨s⟩ := hCoreGrp0 (some r)
          exact ⟨coreFieldsSplit_mono s ((le_max_right _ _).trans (le_max_right _ _))
            ((le_max_right _ _).trans (le_max_right _ _))⟩
  intro j
  obtain ⟨s⟩ := hProj j
  have hRLe : MixedFamilyRouteCm.routeFee m CAll ≤ concreteColsExplicit setupOut := by
    unfold concreteColsExplicit; dsimp only [N, m, VMain, KMain, VWide, KWide, recGrp, VGrp, KGrp,
      CMain, CWide, CGrp, CAll]
    omega
  have hLvl : Call (MixedFamilyRouteCm.output aOut bOut cOut (concreteMergedBook setupOut)).left
      (BitYFamily.slot j) (num ((Wave3GConcreteGoldenStage4InstCm.concreteFamilyOfOpened setupOut).level j))
      (concreteColsExplicit setupOut) :=
    (lookup aOut bOut cOut T.left j s.level).mono hRLe
  have hProp : Call (MixedFamilyRouteCm.output aOut bOut cOut (concreteMergedBook setupOut)).right.left
      (BitYFamily.slot j) s.u (concreteColsExplicit setupOut) :=
    (lookup aOut bOut cOut (fun y => y.right.left) j s.proposal).mono hRLe
  exact ⟨⟨s.u, hLvl, hProp, s.represented, s.request, s.Q, s.r, s.len, s.base, s.tape⟩⟩

/-! ### Section 6c.6. `recipeSlots_caps_split_rate` -/

theorem recipeSlots_caps_split_rate {X : ℕ → Type} {η : ℝ} (hη : 0 ≤ η)
    (m cols0 K_prop dMax vMax hLeadMax : Cost X)
    (F : ∀ N (x : X N), Family N (m N x + 2))
    (body : ∀ N, X N → T)
    (ready0 : ∀ N (x : X N), BitYFlag.Ready (F N x) (body N x) (cols0 N x))
    (hm : Rate η m)
    (hCols0 : Rate η cols0)
    (hKProp : Rate 0 K_prop)
    (hBodyW : Rate η (fun N x => width (body N x)))
    (hdMax : Rate 0 dMax)
    (hvMax : Rate 0 vMax)
    (hhLead : Rate 0 hLeadMax)
    (hFamCaps : ∀ᶠ N in atTop, ∀ x : X N, ∀ j : FieldSlot (m N x + 2),
      (F N x).level j + 2 ≤ dMax N x ∧
      (BitArchiveProductCost.mass (LiteralPhysicalFieldData.low ((F N x).proposal j))).size ≤ vMax N x ∧
      ((F N x).proposal j).A.natAbs.size ≤ hLeadMax N x) :
    let slots := fun N x => concreteRecipeSlots (F N x) (body N x) (cols0 N x) (ready0 N x)
    let readySlots := fun N x => ResidentRecipeRecoveryMountCm.ready (slots N x)
    Rate η (fun N x =>
      max (width (ResidentRecipeQueueCm.context N (body N x)))
        (max ((slots N x).foldr (fun s acc => max (visitsSplit (F N x) s.id (cols0 N x) (K_prop N x)) acc) 0)
          ((slots N x).foldr (fun s acc => max (width (ResidentRecipeQueueCm.message s)) acc) 0))) ∧
    Rate 0 (fun N x =>
      max ((slots N x).foldr (fun s acc => max (ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request s)) acc) 0)
        ((slots N x).foldr (fun s acc => max (ResidentRecipeQueueCm.wire s).length acc) 0)) ∧
    Rate η (fun N x => (slots N x).length) ∧
    Rate 0 (fun N x =>
      (readySlots N x).foldr (fun q acc => max (PrivateRecipeResetStepsCm.readCost ⟨N, q⟩) acc) 0) ∧
    Rate 0 (fun N x =>
      (readySlots N x).foldr (fun q acc => max q.field.size acc) 0) := by
  intro slots readySlots
  let c := Rate.c (X := X)
  let rBits := Rate.bits (X := X)
  have hm2Sz : Rate 0 (fun N x => (m N x + 2).size) := (hm.add ((c 2).widen hη)).size
  have hm3Sz : Rate 0 (fun N x => (m N x + 3).size) := (hm.add ((c 3).widen hη)).size
  have hSlotsLen : Rate η (fun N x => (slots N x).length) :=
    (hm.add ((c 3).widen hη)).mono (Eventually.of_forall fun N x => by
      dsimp only [slots]; simp [concreteRecipeSlots])
  have hCtxW : Rate η (fun N x => width (ResidentRecipeQueueCm.context N (body N x))) :=
    ((((c 4).left rBits).widen hη).add hBodyW).add ((c 2).widen hη) |>.mono
      (Eventually.of_forall fun N x => by
        unfold ResidentRecipeQueueCm.context; rw [TreeIO.pair_width]
        have := BitTape.Genus.width_num N; omega)
  have hPropFeeR : Rate 0 (fun N x =>
      (N.size + dMax N x + 5 * K_prop N x + 2) ^ BitYReconstruct.proposalPower + 100) :=
    ((((rBits.add hdMax).add ((c 5).left hKProp)).add (c 2)).pow BitYReconstruct.proposalPower).add (c 100)
  have hVisCapR : Rate η (fun N x =>
      2 * cols0 N x + ((N.size + dMax N x + 5 * K_prop N x + 2) ^ BitYReconstruct.proposalPower + 100) +
        15 * (m N x + 2).size + 100) :=
    ((((c 2).left hCols0).add (hPropFeeR.widen hη)).add (((c 15).left hm2Sz).widen hη)).add ((c 100).widen hη)
  have hMsgCapR : Rate 0 (fun N x => 4 * (m N x + 3).size + 16) :=
    ((c 4).left hm3Sz).add (c 16)
  have hFoldLe : ∀ {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ),
      (∀ y ∈ xs, f y ≤ B) → xs.foldr (fun y acc => max (f y) acc) 0 ≤ B := by
    intro α xs f B hB
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a tl ih =>
      exact max_le (hB a List.mem_cons_self) (ih fun y hy => hB y (List.mem_cons_of_mem _ hy))
  have hSlotW : ∀ {k : ℕ} (j : FieldSlot k), width (BitYFamily.slot j) ≤ 4 * (k + 1).size + 16 := by
    intro k j
    cases j with
    | none =>
      unfold BitYFamily.slot
      rw [TreeIO.nil_width]
      omega
    | some idx =>
      unfold BitYFamily.slot
      simp only [TreeIO.pair_width, TreeIO.nil_width]
      have h1 : width (T.bit true) ≤ 3 := by decide
      have h2 := BitTape.Genus.width_num idx.val
      have h3 : idx.val.size ≤ (k + 1).size := Nat.size_le_size (by have := idx.isLt; omega)
      omega
  have hRecCtxR : Rate η (fun N x =>
      max (width (ResidentRecipeQueueCm.context N (body N x)))
        (max ((slots N x).foldr (fun s acc => max (visitsSplit (F N x) s.id (cols0 N x) (K_prop N x)) acc) 0)
          ((slots N x).foldr (fun s acc => max (width (ResidentRecipeQueueCm.message s)) acc) 0))) := by
    refine ((hCtxW.add hVisCapR).add (hMsgCapR.widen hη)).mono ?_
    filter_upwards [hFamCaps] with N hFam x
    have hV : (slots N x).foldr (fun s acc => max (visitsSplit (F N x) s.id (cols0 N x) (K_prop N x)) acc) 0 ≤
        2 * cols0 N x + ((N.size + dMax N x + 5 * K_prop N x + 2) ^ BitYReconstruct.proposalPower + 100) +
          15 * (m N x + 2).size + 100 := by
      refine hFoldLe (slots N x) _ _ (fun s _ => ?_)
      have hL : (F N x).level s.id ≤ dMax N x := by have := (hFam x s.id).1; omega
      unfold visitsSplit BitYReconstruct.proposalFee
      have hP := Nat.pow_le_pow_left (show N.size + (F N x).level s.id + 5 * K_prop N x + 2 ≤
        N.size + dMax N x + 5 * K_prop N x + 2 by omega) BitYReconstruct.proposalPower
      omega
    have hM : (slots N x).foldr (fun s acc => max (width (ResidentRecipeQueueCm.message s)) acc) 0 ≤
        4 * (m N x + 3).size + 16 :=
      hFoldLe (slots N x) _ _ (fun s _ => hSlotW s.id)
    omega
  let itemCap : Cost X := fun N x =>
    4 * N.size + 3 * (m N x + 3).size + dMax N x * (vMax N x + 3) + 2 * hLeadMax N x + 25
  have hItemCapR : Rate 0 itemCap :=
    ((((((c 4).left rBits).add ((c 3).left hm3Sz)).add (hdMax.left (hvMax.add (c 3)))).add
      ((c 2).left hhLead)).add (c 25))
  have hWireAndWeight : ∀ᶠ N in atTop, ∀ x : X N, ∀ j : FieldSlot (m N x + 2),
      let r := ResidentFieldRecipeCm.recipe (F N x) j
      ReachedResidentRecipeWireCm.weight ⟨N, r⟩ ≤ itemCap N x ∧
      (ReachedResidentRecipeWireCm.wire ⟨N, r⟩).length ≤ itemCap N x ∧
      (BitTape.Order.Stream.word r.modulus).length ≤ dMax N x * (vMax N x + 2) ∧
      r.ownLeading.natAbs.size ≤ hLeadMax N x := by
    filter_upwards [hFamCaps, eventually_ge_atTop 2] with N hFam hN2 x j
    intro r
    haveI : NeZero N := ⟨by omega⟩
    obtain ⟨hLev, hMass, hLead⟩ := hFam x j
    have hFidSz : r.field.size ≤ (m N x + 3).size := by
      have hLt : slotID j < m N x + 3 := by
        cases j with
        | none => change 0 < m N x + 3; omega
        | some i => change i.val + 1 < m N x + 3; have := i.isLt; omega
      exact Nat.size_le_size hLt.le
    have hModLen : r.modulus.length ≤ dMax N x := by
      change (LiteralPhysicalFieldData.low ((F N x).proposal j)).length ≤ dMax N x
      rw [LiteralPhysicalFieldData.width]; exact hLev
    have hModCoeff : ∀ a ∈ r.modulus, a.natAbs.size ≤ vMax N x :=
      fun a ha => (Nat.size_le_size (coeff_natAbs_le_mass r.modulus a ha)).trans hMass
    have hModSum : (r.modulus.map (·.natAbs.size)).sum ≤ dMax N x * vMax N x :=
      (sum_list_le_mul_max (fun a : ℤ => a.natAbs.size) r.modulus (vMax N x) hModCoeff).trans
        (Nat.mul_le_mul_right _ hModLen)
    have hRootSz : r.root.val.size ≤ N.size :=
      Nat.size_le_size (ZMod.val_lt r.root).le
    have hWordLen : (BitTape.Order.Stream.word r.modulus).length ≤ dMax N x * (vMax N x + 2) :=
      stream_word_length_le r.modulus (dMax N x) (vMax N x) hModLen hModCoeff
    have hWgt : ReachedResidentRecipeWireCm.weight ⟨N, r⟩ ≤ itemCap N x := by
      unfold ReachedResidentRecipeWireCm.weight
      dsimp only [itemCap]
      have hMul : dMax N x + dMax N x * vMax N x ≤ dMax N x * (vMax N x + 3) := by nlinarith
      have : r.ownLeading.natAbs.size ≤ hLeadMax N x := hLead
      omega
    have hWireL : (ReachedResidentRecipeWireCm.wire ⟨N, r⟩).length ≤ itemCap N x := by
      unfold ReachedResidentRecipeWireCm.wire
      rw [BitTape.Order.Params.piece_length]
      have hK : (bits (Pick.Content.nat.put r.field)).length ≤ 2 * ((m N x + 3).size + 1) := by
        rw [Verify.bits_length]
        have hb := Pick.Content.nat_bound r.field
        change (Pick.Content.nat.put r.field).length ≤ 2 * (r.field.size + 1) at hb
        omega
      have hH : (BitTape.Order.Height.nat N).length = N.size + 1 := BitTape.Order.Height.len N
      have hE : (BitTape.Order.Evaluate.enc r.root).length ≤ N.size + 1 := BitTape.Order.Evaluate.len r.root
      have hT : (BitTape.Order.Add.term r.ownLeading).length ≤ hLeadMax N x + 1 := by
        rw [BitTape.Order.Add.term_length]
        have : r.ownLeading.natAbs.size ≤ hLeadMax N x := hLead
        omega
      dsimp only [itemCap]
      have hMul : dMax N x * (vMax N x + 2) ≤ dMax N x * (vMax N x + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    exact ⟨hWgt, hWireL, hWordLen, hLead⟩
  have hRecItemR : Rate 0 (fun N x =>
      max ((slots N x).foldr (fun s acc => max (ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request s)) acc) 0)
        ((slots N x).foldr (fun s acc => max (ResidentRecipeQueueCm.wire s).length acc) 0)) := by
    refine hItemCapR.mono ?_
    filter_upwards [hWireAndWeight] with N hWW x
    exact max_le
      (hFoldLe (slots N x) _ _ (fun s _ => (hWW x s.id).1))
      (hFoldLe (slots N x) _ _ (fun s _ => (hWW x s.id).2.1))
  have hResetR : Rate 0 (fun N x =>
      (readySlots N x).foldr (fun q acc => max (PrivateRecipeResetStepsCm.readCost ⟨N, q⟩) acc) 0) := by
    refine ((hItemCapR.add ((c 100).left (((hdMax.left (hvMax.add (c 2))).add hhLead).add (c 2)))).add (c 10)).mono ?_
    filter_upwards [hWireAndWeight] with N hWW x
    refine hFoldLe (readySlots N x) _ _ (fun q hq => ?_)
    have hReadyMap : readySlots N x =
        ((slots N x).map ResidentRecipeQueueCm.Source.id).map
          (fun id => ResidentFieldRecipeCm.recipe (F N x) id) := by
      dsimp only [readySlots]; simp [ResidentRecipeRecoveryMountCm.ready, List.map_map, Function.comp_def]
    rw [hReadyMap] at hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    obtain ⟨_, hWL, hWordL, hLeadL⟩ := hWW x j
    unfold PrivateRecipeResetStepsCm.readCost BitTape.Order.Field.initPrice BitPublicOrderClock.width
    dsimp only at hWL hWordL hLeadL ⊢
    omega
  have hFidR : Rate 0 (fun N x =>
      (readySlots N x).foldr (fun q acc => max q.field.size acc) 0) := by
    refine hm3Sz.mono (Eventually.of_forall fun N x => ?_)
    refine hFoldLe (readySlots N x) _ _ (fun q hq => ?_)
    have hLt := (concreteRecipeSlots_ready_nodup_and_lt (F N x) (body N x) (cols0 N x) (ready0 N x)).2 q hq
    exact Nat.size_le_size hLt.le
  exact ⟨hRecCtxR, hRecItemR, hSlotsLen, hResetR, hFidR⟩

/-! ### Section 6c.7. `fieldExecSum_and_crt_rate` -/

private def dfltRecipe (N : ℕ) : SelectedSignedFieldPacketCm.Recipe N :=
  ⟨0, [0, 1], 1, 0, by decide⟩

private def dfltSignedAtom : ExpandedSignedSplitCm.SignedAtom :=
  (⟨0, 0, ⟨0, (0, 0), [], []⟩⟩, 0)

private theorem put_length_le {M : BitTape.Order.Lift.Mem} {s : BitTape.Order.Lift.Slot}
    {v : List Cell} {cap : ℕ}
    (hM : ∀ i, (M i).length ≤ cap) (hv : v.length ≤ cap) :
    ∀ i, (BitTape.Order.Lift.put M s v i).length ≤ cap := by
  intro i; unfold BitTape.Order.Lift.put; split_ifs
  · exact hv
  · exact hM i

private theorem recipe_config_replay_le {N : ℕ} [NeZero N]
    (q : SelectedSignedFieldPacketCm.Recipe N) (dCap vCap hCap : ℕ)
    (hLD : q.modulus.length ≤ dCap)
    (hMV : (BitArchiveProductCost.mass q.modulus).size ≤ vCap)
    (hLead : q.ownLeading.natAbs.size ≤ hCap) :
    let wCap := dCap * (3 * hCap + vCap + 6) + 2
    FieldConfigReplayCm.price q.config (List.finRange 32) ≤
      32 * (3 * (N.size + wCap + hCap + 10) + 5) + 1 := by
  intro wCap
  let slotCap := N.size + wCap + hCap + 10
  have hModW : (BitTape.Order.Stream.word q.modulus).length ≤ wCap := by
    have h0 := stream_word_length_le q.modulus dCap (3 * hCap + vCap + 4) hLD (fun a ha =>
      ((Nat.size_le_size (coeff_natAbs_le_mass _ a ha)).trans hMV).trans (by omega))
    exact h0.trans (Nat.le_add_right _ 2)
  have hInit1W : (BitTape.Order.Stream.word (LiteralPublicOrder.initial q.modulus.length 1)).length ≤ wCap := by
    have h0 := stream_word_length_le (LiteralPublicOrder.initial q.modulus.length 1)
      dCap (3 * hCap + vCap + 4) (by rw [LiteralPublicOrder.initial_length]; exact hLD) (fun a ha => by
        have hM1 := initial_mass_le q.modulus.length 1
        exact ((Nat.size_le_size ((coeff_natAbs_le_mass _ a ha).trans hM1)).trans
          (show (1 : ℕ).size ≤ 2 by decide)).trans (by omega))
    exact h0.trans (Nat.le_add_right _ 2)
  have hInitAW : (BitTape.Order.Stream.word
      (LiteralPublicOrder.initial q.modulus.length q.ownLeading)).length ≤ wCap := by
    have h0 := stream_word_length_le (LiteralPublicOrder.initial q.modulus.length q.ownLeading)
      dCap (3 * hCap + vCap + 4) (by rw [LiteralPublicOrder.initial_length]; exact hLD) (fun a ha => by
        have hMA := initial_mass_le q.modulus.length q.ownLeading
        exact ((Nat.size_le_size ((coeff_natAbs_le_mass _ a ha).trans hMA)).trans hLead).trans (by omega))
    exact h0.trans (Nat.le_add_right _ 2)
  have hHN : (BitTape.Order.Height.nat N).length = N.size + 1 := BitTape.Order.Height.len N
  have hER : (BitTape.Order.Evaluate.enc q.root).length ≤ N.size + 1 := BitTape.Order.Evaluate.len q.root
  have hTA : (BitTape.Order.Add.term q.ownLeading).length = q.ownLeading.natAbs.size + 1 :=
    BitTape.Order.Add.term_length _
  have hTN : (BitTape.Order.Add.term (-1)).length = 2 := by decide
  have hPts : (BitTape.Order.Field.points ([] : List MainInternalRequestLoop.Atom)).length = 0 := rfl
  have hAllSlots : ∀ i, (q.config i).length ≤ slotCap := by
    unfold SelectedSignedFieldPacketCm.Recipe.config BitTape.Order.Field.running
      BitTape.Order.Field.input
    refine put_length_le ?_ (by rw [hTN]; dsimp only [slotCap]; omega)
    refine put_length_le ?_ (by dsimp only [slotCap]; omega)
    refine put_length_le ?_ (by dsimp only [slotCap]; omega)
    refine put_length_le ?_ (by dsimp only [slotCap]; omega)
    refine put_length_le ?_ (by rw [hPts]; exact Nat.zero_le _)
    refine put_length_le ?_ (by rw [hTA]; dsimp only [slotCap]; omega)
    refine put_length_le ?_ (by dsimp only [slotCap]; omega)
    refine put_length_le ?_ (by dsimp only [slotCap]; omega)
    refine put_length_le (fun _ => Nat.zero_le _) (by rw [hHN]; dsimp only [slotCap]; omega)
  have hRep := Wave3GConcreteGoldenDriverWorkCm.fieldConfigReplay_price_le
    q.config (List.finRange 32) slotCap (fun i _ => hAllSlots i)
  rw [List.length_finRange] at hRep
  exact hRep.trans_eq (by dsimp only [slotCap]; ring)

open MultiFieldFoldCm (advanceCost)

private theorem pick_chosen_sublist_local {α : Type} (ys : List α) (ms : List (ℕ × ZMod 2)) :
    (Pick.chosen ys ms).Sublist ys := by
  induction ys generalizing ms with
  | nil => simp [Pick.chosen]
  | cons a ytl ihy =>
    cases ms with
    | nil => simp [Pick.chosen]
    | cons mk mtl =>
      by_cases hm : mk.2 = 1
      · simp only [Pick.chosen, List.zip_cons_cons, List.filterMap_cons, hm, ite_true]
        exact List.Sublist.cons_cons _ (ihy mtl)
      · simp only [Pick.chosen, List.zip_cons_cons, List.filterMap_cons, hm, ite_false]
        exact List.Sublist.cons _ (ihy mtl)

private theorem answer_price_scale_le (N d₁ d₂ r₁ r₂ k : ℕ)
    (hk : 1 ≤ k) (hd : d₁ ≤ d₂) (hr : r₁ ≤ k * r₂) :
    BitTape.Order.Answer.price N d₁ r₁ ≤ k * BitTape.Order.Answer.price N d₂ r₂ := by
  unfold BitTape.Order.Answer.price BitTape.Order.Answer.fee BitTape.Order.Answer.weight
  have hW : 10010000 + 28 * d₁ ≤ 10010000 + 28 * d₂ := Nat.add_le_add_left (Nat.mul_le_mul_left 28 hd) _
  have h1 : (10010000 + 28 * d₁) * r₁ ≤ k * ((10010000 + 28 * d₂) * r₂) :=
    (Nat.mul_le_mul hW hr).trans_eq (by ring)
  have h2 : BitTape.Order.Answer.extra N + 11 ≤ k * (BitTape.Order.Answer.extra N + 11) :=
    Nat.le_mul_of_pos_left _ hk
  have h3 : 2 ≤ k * 2 := Nat.le_mul_of_pos_left _ hk
  calc 2 * ((10010000 + 28 * d₁) * r₁ + BitTape.Order.Answer.extra N + 11) + 0 + 2
      = 2 * ((10010000 + 28 * d₁) * r₁ + (BitTape.Order.Answer.extra N + 11)) + 2 := by ring
    _ ≤ 2 * (k * ((10010000 + 28 * d₂) * r₂) + k * (BitTape.Order.Answer.extra N + 11)) + k * 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add h1 h2)) h3
    _ = k * (2 * ((10010000 + 28 * d₂) * r₂ + BitTape.Order.Answer.extra N + 11) + 0 + 2) := by ring

theorem fieldExecSum_and_crt_rate {X : ℕ → Type} {a b η : ℝ}
    (hb : 0 ≤ b) (hη : 0 ≤ η) (h2b : 2 * b ≤ a) (hbη : b + η ≤ a)
    (m cols0 qQuota cursor dMax vMax hLeadMax twoPowDMax signedFrameW maxEntries maxExp atomW : Cost X)
    (qPos : ∀ N (x : X N), 0 < qQuota N x)
    (F : ∀ N (x : X N), Family N (m N x + 2))
    (body : ∀ N, X N → T)
    (ready0 : ∀ N (x : X N), BitYFlag.Ready (F N x) (body N x) (cols0 N x))
    (l : ∀ N, X N → Ledger N)
    (fair : ∀ N, X N → Stream)
    (hm : Rate η m)
    (hLen : Rate b (fun N x => (l N x).signed.length))
    (hSparseW : Rate 0 (fun N x => MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (l N x).records)))
    (hdMax : Rate 0 dMax)
    (hvMax : Rate 0 vMax)
    (hhLead : Rate 0 hLeadMax)
    (hTwoPow : Rate 0 twoPowDMax)
    (hFrmW : Rate 0 signedFrameW)
    (hMaxEnt : Rate 0 maxEntries)
    (hMaxExp : Rate 0 maxExp)
    (hAtomW : Rate 0 atomW)
    (hFamCaps : ∀ᶠ N in atTop, ∀ x : X N, ∀ j : FieldSlot (m N x + 2),
      2 ≤ (LiteralPhysicalFieldData.low ((F N x).proposal j)).length ∧
      (LiteralPhysicalFieldData.low ((F N x).proposal j)).length ≤ dMax N x ∧
      2 ^ (LiteralPhysicalFieldData.low ((F N x).proposal j)).length ≤ twoPowDMax N x ∧
      (BitArchiveProductCost.mass (LiteralPhysicalFieldData.low ((F N x).proposal j))).size ≤ vMax N x ∧
      ((F N x).proposal j).A.natAbs.size ≤ hLeadMax N x)
    (hRows : ∀ᶠ N in atTop, ∀ x : X N, ∀ s ∈ (l N x).signed,
      width (PostPeelSignedArchiveCm.frame s) ≤ signedFrameW N x ∧
      s.entries.length ≤ maxEntries N x ∧
      ∀ e ∈ s.entries, e.2.natAbs ≤ maxExp N x ∧
        ∀ sa, e.1 = .inr sa → width (atomTree sa) ≤ atomW N x) :
    let readySlots := fun N x =>
      ResidentRecipeRecoveryMountCm.ready (concreteRecipeSlots (F N x) (body N x) (cols0 N x) (ready0 N x))
    Rate a (fun N x =>
      if hQ : qQuota N x ≤ (l N x).count then
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        let ansLen := (Validate.binary (MaterializedRecordEncoder.width
          (ExpandedLedgerSurveyCm.rows (l N x).records)) reply).length
        ((readySlots N x).map fun q =>
          ReachedSignedViewArchiveCm.price q.field (l N x).signed + 1 +
            (4 * (ReachedSignedViewArchiveCm.payload q.field (l N x).signed).length + 7) + 1 +
            (3 * ansLen + 4 + 1 + 7) + 1 +
            SelectedSignedFieldPacketCm.price q (l N x).signed N.size
              (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (l N x).records)) reply).sum
      else 0) ∧
    Rate a (fun N x =>
      if hQ : qQuota N x ≤ (l N x).count then
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        MultiFieldFoldCm.bill N.size (PrivateMixedRecoveryQueueCm.packets (readySlots N x) (l N x).signed reply)
      else 0) ∧
    Rate a (fun N x =>
      if hQ : qQuota N x ≤ (l N x).count then
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        (MultiFieldFoldCm.stream (PrivateMixedRecoveryQueueCm.packets (readySlots N x) (l N x).signed reply)).length
      else 0) := by
  intro readySlots
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  have ha : 0 ≤ a := by linarith
  have hba : b ≤ a := by linarith
  have hm3Sz : Rate 0 (fun N x => (m N x + 3).size) := (hm.add ((c 3).widen hη)).size
  have hQsLen : Rate η (fun N x => (readySlots N x).length) :=
    (hm.add ((c 3).widen hη)).mono (Eventually.of_forall fun N x => by
      dsimp only [readySlots]
      simp [ResidentRecipeRecoveryMountCm.ready, concreteRecipeSlots])
  have hTokSize : ∀ t : T, (TreeIO.token t).size = width t := TreeIO.size
  -- Helper 1: every `SignedAtom` in `(l N x).signed` has `width (atomTree e.1) ≤ atomW`, `|e.2| ≤ maxExp`,
  -- and `width (signedAtomTree e) ≤ atomW + 4 * maxExp.size + 12`
  have hAtomPartSub : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
      (ExpandedSignedSplitCm.atomPart es).length ≤ es.length ∧
      ∀ p ∈ ExpandedSignedSplitCm.atomPart es, ∃ e ∈ es, e.1 = .inr p.1 ∧ e.2 = p.2 := by
    intro es
    induction es with
    | nil => simp [ExpandedSignedSplitCm.atomPart]
    | cons e tl ih =>
      rcases e with ⟨(rk | sa), ce⟩
      · simp only [ExpandedSignedSplitCm.atomPart, List.filterMap_cons, List.length_cons]
        exact ⟨ih.1.trans (Nat.le_succ _), fun p hp =>
          let ⟨e', he', hk', hc'⟩ := ih.2 p hp
          ⟨e', List.mem_cons_of_mem _ he', hk', hc'⟩⟩
      · simp only [ExpandedSignedSplitCm.atomPart, List.filterMap_cons, List.length_cons]
        refine ⟨Nat.succ_le_succ ih.1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨(.inr sa, ce), List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨e', he', hk', hc'⟩ := ih.2 p htl
          exact ⟨e', List.mem_cons_of_mem _ he', hk', hc'⟩
  have hSignedAtomTreeW : ∀ (e : ExpandedSignedSplitCm.SignedAtom) (aW mE : ℕ),
      width (atomTree e.1) ≤ aW → e.2.natAbs ≤ mE →
      width (ExpandedSignedSplitCm.signedAtomTree e) ≤ aW + 4 * mE.size + 12 := by
    intro e aW mE hAW hME
    unfold ExpandedSignedSplitCm.signedAtomTree
    rw [TreeIO.pair_width]
    have hInt : width (integer e.2) ≤ 4 * mE.size + 10 := by
      cases hi : e.2 with
      | ofNat n =>
        unfold integer; rw [TreeIO.pair_width]
        have hb0 : width (T.bit false) ≤ 3 := by decide
        have hn : n.size ≤ mE.size := Nat.size_le_size (by simpa [hi] using hME)
        have hnW := BitTape.Genus.width_num n
        omega
      | negSucc n =>
        unfold integer; rw [TreeIO.pair_width]
        have hb1 : width (T.bit true) ≤ 3 := by decide
        have hn : n.size ≤ mE.size :=
          (Nat.size_le_size (Nat.le_succ n)).trans (Nat.size_le_size (by simpa [hi] using hME))
        have hnW := BitTape.Genus.width_num n
        omega
    omega
  -- Helper 2: opaque `Rate 0` uniform bound on `ReachedSignedViewRowCm.price fid r`
  let viewRowCap : Cost X := fun N x => maxEntries N x * (atomW N x + 4 * (maxExp N x).size + 14) + 1
  have hViewRowCapR : Rate 0 viewRowCap :=
    (hMaxEnt.left ((hAtomW.add ((c 4).left hMaxExp.size)).add (c 14))).add (c 1)
  have hViewRowLen : ∀ᶠ N in atTop, ∀ x : X N, ∀ (fid : ℕ) (r : SignedRow),
      r ∈ (l N x).signed → (ReachedSignedViewRowCm.view fid r).length ≤ viewRowCap N x ∧
      width (BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree (ReachedSignedViewRowCm.atoms fid r)) ≤
        viewRowCap N x := by
    filter_upwards [hRows] with N hR x fid r hr
    obtain ⟨_, hEnt, hEach⟩ := hR x r hr
    obtain ⟨hAP1, hAP2⟩ := hAtomPartSub r.entries
    have hAtLen : (ReachedSignedViewRowCm.atoms fid r).length ≤ maxEntries N x := by
      unfold ReachedSignedViewRowCm.atoms SignedFieldRowSelectCm.fieldAtoms SignedFieldRowSelectCm.matching
      exact (List.length_filter_le _ _).trans (hAP1.trans hEnt)
    have hAtW : ∀ e ∈ ReachedSignedViewRowCm.atoms fid r,
        width (ExpandedSignedSplitCm.signedAtomTree e) ≤ atomW N x + 4 * (maxExp N x).size + 12 := by
      intro e he
      unfold ReachedSignedViewRowCm.atoms SignedFieldRowSelectCm.fieldAtoms SignedFieldRowSelectCm.matching at he
      obtain ⟨e0, he0, hk0, hc0⟩ := hAP2 e (List.mem_of_mem_filter he)
      exact hSignedAtomTreeW e (atomW N x) (maxExp N x)
        ((hEach e0 he0).2 e.1 hk0) (hc0 ▸ (hEach e0 he0).1)
    have hV : (ReachedSignedViewRowCm.view fid r).length ≤ viewRowCap N x := by
      unfold ReachedSignedViewRowCm.view SignedAtomListFramerCm.stream
      exact ((batch_length ExpandedSignedSplitCm.signedAtomTree _ hAtW).trans
        (Nat.mul_le_mul hAtLen (show atomW N x + 4 * (maxExp N x).size + 12 + 1 ≤
          atomW N x + 4 * (maxExp N x).size + 14 by omega))).trans (Nat.le_succ _)
    have hTW : width (BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree
        (ReachedSignedViewRowCm.atoms fid r)) ≤ viewRowCap N x := by
      rw [listTree_width_eq_sum]
      have hS := (sum_list_le_mul_max (fun e => width (ExpandedSignedSplitCm.signedAtomTree e) + 1)
        (ReachedSignedViewRowCm.atoms fid r) (atomW N x + 4 * (maxExp N x).size + 14)
        (fun e he => by have := hAtW e he; omega)).trans (Nat.mul_le_mul_right _ hAtLen)
      dsimp only [viewRowCap]; omega
    exact ⟨hV, hTW⟩
  obtain ⟨vPriceCap, hQRStarPriceR, hvPriceLe⟩ :
      ∃ vPriceCap : Cost X, Rate 0 vPriceCap ∧
        ∀ N (x : X N), ∀ q ∈ readySlots N x, ∀ r ∈ (l N x).signed,
          ReachedSignedViewRowCm.price q.field r ≤ vPriceCap N x := by
    let qrPairs : ∀ N, X N → List (ℕ × SignedRow) := fun N x =>
      ((readySlots N x).map SelectedSignedFieldPacketCm.Recipe.field).flatMap
        (fun fid => (l N x).signed.map (fun r => (fid, r)))
    let qrStar : ∀ N, X N → ℕ × SignedRow := fun N x =>
      listArgmax (fun p : ℕ × SignedRow => ReachedSignedViewRowCm.price p.1 p.2) (0, dfltSignedRow) (qrPairs N x)
    have hQRProps : ∀ᶠ N in atTop, ∀ x : X N,
        (qrStar N x).1.size ≤ (m N x + 3).size ∧
        width (PostPeelSignedArchiveCm.frame (qrStar N x).2) ≤ max 20 (signedFrameW N x) ∧
        (qrStar N x).2.entries.length ≤ maxEntries N x ∧
        width (BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree
          (ReachedSignedViewRowCm.atoms (qrStar N x).1 (qrStar N x).2)) ≤ max 20 (viewRowCap N x) ∧
        (ReachedSignedViewRowCm.view (qrStar N x).1 (qrStar N x).2).length ≤ max 20 (viewRowCap N x) := by
      filter_upwards [hRows, hViewRowLen] with N hR hVL x
      rcases listArgmax_mem_or_default (fun p : ℕ × SignedRow => ReachedSignedViewRowCm.price p.1 p.2)
          (0, dfltSignedRow) (qrPairs N x) with hEq | hMem
      · change qrStar N x = (0, dfltSignedRow) at hEq
        rw [hEq]
        have hF0 : width (PostPeelSignedArchiveCm.frame dfltSignedRow) ≤ 20 := by decide
        have hT0 : width (BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree
            (ReachedSignedViewRowCm.atoms 0 dfltSignedRow)) ≤ 20 := by decide
        have hV0 : (ReachedSignedViewRowCm.view 0 dfltSignedRow).length ≤ 20 := by decide
        exact ⟨Nat.zero_le _, hF0.trans (le_max_left _ _), Nat.zero_le _,
          hT0.trans (le_max_left _ _), hV0.trans (le_max_left _ _)⟩
      · dsimp only [qrPairs] at hMem
        obtain ⟨fid, hFidMem, hRMem⟩ := List.mem_flatMap.mp hMem
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hFidMem
        obtain ⟨r, hr, hPairEq⟩ := List.mem_map.mp hRMem
        have h1 : (qrStar N x).1 = q.field := (Prod.mk.inj hPairEq).1.symm
        have h2 : (qrStar N x).2 = r := (Prod.mk.inj hPairEq).2.symm
        rw [h1, h2]
        have hLt := (concreteRecipeSlots_ready_nodup_and_lt (F N x) (body N x) (cols0 N x) (ready0 N x)).2 q hq
        exact ⟨Nat.size_le_size hLt.le,
          (hR x r hr).1.trans (le_max_right _ _),
          (hR x r hr).2.1,
          (hVL x q.field r hr).2.trans (le_max_right _ _),
          (hVL x q.field r hr).1.trans (le_max_right _ _)⟩
    have hInW : Rate 0 (fun N x =>
        width (SignedFieldRowSelectCm.input (qrStar N x).1 (qrStar N x).2)) := by
      refine ((((c 4).left hm3Sz).add ((c 20).add hFrmW)).add (c 10)).mono ?_
      filter_upwards [hQRProps] with N hP x
      unfold SignedFieldRowSelectCm.input
      rw [TreeIO.pair_width]
      have hN1 : width (num (qrStar N x).1) ≤ 4 * (m N x + 3).size + 1 :=
        (BitTape.Genus.width_num (qrStar N x).1).trans (by have := (hP x).1; omega)
      have hF1 : width ((qrStar N x).2.tree atomTree) ≤ 20 + signedFrameW N x := by
        change width (PostPeelSignedArchiveCm.frame (qrStar N x).2) ≤ _
        have := (hP x).2.1; omega
      omega
    have hOutW : Rate 0 (fun N x =>
        width (BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree
          (ReachedSignedViewRowCm.atoms (qrStar N x).1 (qrStar N x).2))) :=
      ((c 20).add hViewRowCapR).mono (by filter_upwards [hQRProps] with N hP x; have := (hP x).2.2.2.1; omega)
    have hStepsR : Rate 0 (fun N x =>
        ReachedSignedViewRowCm.projectSteps (qrStar N x).1 (qrStar N x).2) := by
      refine (((((c 76).left hm3Sz).add (c 220)).left hMaxEnt).add (c 120)).mono ?_
      filter_upwards [hQRProps] with N hP x
      unfold ReachedSignedViewRowCm.projectSteps SignedFieldRowSelectCm.steps
        ExpandedSignedSplitCm.fee SignedFieldRowSelectCm.filterFee
      have hAP := (hAtomPartSub (qrStar N x).2.entries).1.trans (hP x).2.2.1
      have hE := (hP x).2.2.1
      have hK := (hP x).1
      have hM1 : (76 * (qrStar N x).1.size + 145) * (ExpandedSignedSplitCm.atomPart (qrStar N x).2.entries).length ≤
          (76 * (m N x + 3).size + 145) * maxEntries N x :=
        Nat.mul_le_mul (by omega) hAP
      nlinarith
    have hFilterR := treeIO_bill_rate0 project
      (fun N x => SignedFieldRowSelectCm.input (qrStar N x).1 (qrStar N x).2)
      (fun N x => BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree
        (ReachedSignedViewRowCm.atoms (qrStar N x).1 (qrStar N x).2))
      true
      (fun N x => ReachedSignedViewRowCm.projectSteps (qrStar N x).1 (qrStar N x).2)
      hInW hOutW hStepsR
    have hFramerR : Rate 0 (fun N x =>
        SignedAtomListFramerCm.price (ReachedSignedViewRowCm.atoms (qrStar N x).1 (qrStar N x).2)) := by
      refine (((c 2).left ((c 20).add hViewRowCapR)).add (c 5)).mono ?_
      filter_upwards [hQRProps] with N hP x
      unfold SignedAtomListFramerCm.price
      have hTW := (hP x).2.2.2.1
      rw [listTree_width_eq_sum] at hTW
      have hLe2 : ∀ xs : List ExpandedSignedSplitCm.SignedAtom,
          (xs.map (fun e => width (ExpandedSignedSplitCm.signedAtomTree e) + 2)).sum ≤
            2 * (xs.map (fun e => width (ExpandedSignedSplitCm.signedAtomTree e) + 1)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
      have := hLe2 (ReachedSignedViewRowCm.atoms (qrStar N x).1 (qrStar N x).2)
      omega
    have hStarR : Rate 0 (fun N x => ReachedSignedViewRowCm.price (qrStar N x).1 (qrStar N x).2) := by
      refine ((((((c 2).left ((c 20).add hFrmW)).add ((c 20).left hm3Sz)).add hFilterR).add hFramerR).add
        (((c 4).left ((c 20).add hViewRowCapR)).add (c 40))).mono ?_
      filter_upwards [hQRProps] with N hP x
      unfold ReachedSignedViewRowCm.price ReachedSignedViewRowCm.loadPrice
        ReachedSignedViewRowCm.readPrice ReachedSignedViewRowCm.outputPrice
        ReachedSignedViewRowCm.filterPrice
      have hN1 : width (num (qrStar N x).1) ≤ 4 * (m N x + 3).size + 1 :=
        (BitTape.Genus.width_num (qrStar N x).1).trans (by have := (hP x).1; omega)
      have hF1 := (hP x).2.1
      have hV1 := (hP x).2.2.2.2
      omega
    exact ⟨fun N x => ReachedSignedViewRowCm.price (qrStar N x).1 (qrStar N x).2, hStarR,
      fun N x q hq r hr =>
        le_f_listArgmax (fun p0 : ℕ × SignedRow => ReachedSignedViewRowCm.price p0.1 p0.2)
          (0, dfltSignedRow) (qrPairs N x) (q.field, r)
          (List.mem_flatMap.mpr ⟨q.field, List.mem_map_of_mem hq, List.mem_map_of_mem hr⟩)⟩
  -- Helper 3: opaque `Rate 0` uniform bound on `SignedFieldWordStreamCm.lapFee N.size q.config q.modulus q.ownLeading e`
  let allAtoms : ∀ N, X N → List ExpandedSignedSplitCm.SignedAtom := fun N x =>
    (l N x).signed.flatMap (fun s => ExpandedSignedSplitCm.atomPart s.entries)
  let hComb : Cost X := fun N x => max 2 (max (hLeadMax N x) (atomW N x))
  have hhCombR : Rate 0 hComb := ((c 2).add (hhLead.add hAtomW)).mono (Eventually.of_forall fun _ _ => by dsimp only [hComb]; omega)
  obtain ⟨wLapCap, hQEStarLapR, hwLapLe⟩ :
      ∃ wLapCap : Cost X, Rate 0 wLapCap ∧
        ∀ N (x : X N), ∀ q ∈ readySlots N x, ∀ e ∈ allAtoms N x,
          SignedFieldWordStreamCm.lapFee N.size q.config q.modulus q.ownLeading e ≤ wLapCap N x := by
    let qePairs : ∀ N, X N → List (SelectedSignedFieldPacketCm.Recipe N × ExpandedSignedSplitCm.SignedAtom) :=
      fun N x => (readySlots N x).flatMap (fun q => (allAtoms N x).map (fun e => (q, e)))
    let qeStar : ∀ N, X N → SelectedSignedFieldPacketCm.Recipe N × ExpandedSignedSplitCm.SignedAtom :=
      fun N x => listArgmax
        (fun p : SelectedSignedFieldPacketCm.Recipe N × ExpandedSignedSplitCm.SignedAtom =>
          SignedFieldWordStreamCm.lapFee N.size p.1.config p.1.modulus p.1.ownLeading p.2)
        (dfltRecipe N, dfltSignedAtom) (qePairs N x)
    have hQEProps : ∀ᶠ N in atTop, ∀ x : X N,
        let q := (qeStar N x).1
        let e := (qeStar N x).2
        2 ≤ q.modulus.length ∧
        q.modulus.length ≤ dMax N x + 2 ∧
        (BitArchiveProductCost.mass q.modulus).size ≤ vMax N x + 2 ∧
        q.ownLeading.natAbs.size ≤ hComb N x ∧
        width (atomTree e.1) ≤ max 30 (atomW N x) ∧
        e.2.natAbs ≤ max 1 (maxExp N x) ∧
        BitPublicProductsPrice.small (hComb N x) e.1.atom := by
      filter_upwards [hFamCaps, hRows] with N hFam hR x
      rcases listArgmax_mem_or_default
        (fun p : SelectedSignedFieldPacketCm.Recipe N × ExpandedSignedSplitCm.SignedAtom =>
          SignedFieldWordStreamCm.lapFee N.size p.1.config p.1.modulus p.1.ownLeading p.2)
        (dfltRecipe N, dfltSignedAtom) (qePairs N x) with hEq | hMem
      · change qeStar N x = (dfltRecipe N, dfltSignedAtom) at hEq
        rw [hEq]
        have hD0 : 2 ≤ (dfltRecipe N).modulus.length := by dsimp only [dfltRecipe]; decide
        have hD1 : (dfltRecipe N).modulus.length ≤ 2 := by dsimp only [dfltRecipe]; decide
        have hM0 : (BitArchiveProductCost.mass (dfltRecipe N).modulus).size ≤ 2 := by dsimp only [dfltRecipe]; decide
        have hL0 : (dfltRecipe N).ownLeading.natAbs.size ≤ 2 := by dsimp only [dfltRecipe]; decide
        have hA0 : width (atomTree dfltSignedAtom.1) ≤ 30 := by decide
        have hP1 : dfltSignedAtom.1.atom.point.1.size ≤ 2 := by decide
        have hP2 : dfltSignedAtom.1.atom.point.2.size ≤ 2 := by decide
        exact ⟨hD0, hD1.trans (Nat.le_add_left _ _), hM0.trans (Nat.le_add_left _ _),
          hL0.trans (le_max_left _ _), hA0.trans (le_max_left _ _),
          (Nat.zero_le _).trans (le_max_left _ _),
          ⟨hP1.trans (le_max_left _ _), hP2.trans (le_max_left _ _)⟩⟩
      · dsimp only [qePairs] at hMem
        obtain ⟨q, hq, hEMem⟩ := List.mem_flatMap.mp hMem
        obtain ⟨e, heAll, hPairEq⟩ := List.mem_map.mp hEMem
        have h1 : (qeStar N x).1 = q := (Prod.mk.inj hPairEq).1.symm
        have h2 : (qeStar N x).2 = e := (Prod.mk.inj hPairEq).2.symm
        rw [h1, h2]
        have hReadyMap : readySlots N x =
            ((concreteRecipeSlots (F N x) (body N x) (cols0 N x) (ready0 N x)).map
              ResidentRecipeQueueCm.Source.id).map (fun id => ResidentFieldRecipeCm.recipe (F N x) id) := by
          dsimp only [readySlots]; simp [ResidentRecipeRecoveryMountCm.ready, List.map_map, Function.comp_def]
        rw [hReadyMap] at hq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
        obtain ⟨hL2, hLD, _, hMV, hLead⟩ := hFam x j
        dsimp only [allAtoms] at heAll
        obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp heAll
        obtain ⟨e0, he0, hk0, hc0⟩ := (hAtomPartSub s.entries).2 e hes
        have hAW : width (atomTree e.1) ≤ atomW N x := ((hR x s hs).2.2 e0 he0).2 e.1 hk0
        have hME : e.2.natAbs ≤ maxExp N x := hc0 ▸ ((hR x s hs).2.2 e0 he0).1
        have hSm := (atomTree_sub_sizes e.1 (atomW N x) hAW).2.2.2
        exact ⟨hL2, hLD.trans (Nat.le_add_right _ _), hMV.trans (Nat.le_add_right _ _),
          hLead.trans ((le_max_left _ _).trans (le_max_right _ _)),
          hAW.trans (le_max_right _ _), hME.trans (le_max_right _ _),
          ⟨hSm.1.trans ((le_max_right _ _).trans (le_max_right _ _)),
           hSm.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
    have hSA_W : Rate 0 (fun N x => width (ExpandedSignedSplitCm.signedAtomTree (qeStar N x).2)) := by
      refine ((((c 30).add hAtomW).add ((c 4).left ((c 1).add hMaxExp).size)).add (c 20)).mono ?_
      filter_upwards [hQEProps] with N hP x
      have h1 := hSignedAtomTreeW (qeStar N x).2 (max 30 (atomW N x)) (max 1 (maxExp N x))
        (hP x).2.2.2.2.1 (hP x).2.2.2.2.2.1
      have hSz : (max 1 (maxExp N x)).size ≤ (1 + maxExp N x).size := Nat.size_le_size (by omega)
      omega
    have hTaggedW : Rate 0 (fun N x => width (SignedAtomFieldInputCm.tagged (qeStar N x).2)) := by
      refine ((((c 30).add hAtomW).add ((c 4).left ((c 1).add hMaxExp).size)).add (c 20)).mono ?_
      filter_upwards [hQEProps] with N hP x
      unfold SignedAtomFieldInputCm.tagged SignedAtomMultiplicityCm.output
      simp only [TreeIO.pair_width]
      have h1 := (hP x).2.2.2.2.1
      have h2 : width (num (qeStar N x).2.2.natAbs) ≤ 4 * (1 + maxExp N x).size + 1 :=
        (BitTape.Genus.width_num (qeStar N x).2.2.natAbs).trans
          (by have := Nat.size_le_size ((hP x).2.2.2.2.2.1.trans (show max 1 (maxExp N x) ≤ 1 + maxExp N x by omega)); omega)
      have h3 : width (T.bit (decide ((qeStar N x).2.2 < 0))) ≤ 3 := by
        cases decide ((qeStar N x).2.2 < 0) <;> decide
      omega
    have hOccW : Rate 0 (fun N x =>
        width (SignedFieldOccurrenceExpandCm.tree (SignedAtomFieldInputCm.occurrence (qeStar N x).2))) := by
      refine (((c 30).add hAtomW).add (c 10)).mono ?_
      filter_upwards [hQEProps] with N hP x
      dsimp only [SignedFieldOccurrenceExpandCm.tree, SignedAtomFieldInputCm.occurrence]
      rw [TreeIO.pair_width]
      have h1 := (hP x).2.2.2.2.1
      have h2 : width (T.bit (decide ((qeStar N x).2.2 < 0))) ≤ 3 := by
        cases decide ((qeStar N x).2.2 < 0) <;> decide
      omega
    have hMultVis : Rate 0 (fun N x => SignedAtomMultiplicityCm.visits (qeStar N x).2.2) := by
      refine (((c 15).left ((c 1).add hMaxExp).size).add (c 45)).mono ?_
      filter_upwards [hQEProps] with N hP x
      unfold SignedAtomMultiplicityCm.visits
      have := Nat.size_le_size ((hP x).2.2.2.2.2.1.trans (show max 1 (maxExp N x) ≤ 1 + maxExp N x by omega))
      omega
    have hInBill1 := treeIO_bill_rate0 SignedAtomMultiplicityCm.program
      (fun N x => ExpandedSignedSplitCm.signedAtomTree (qeStar N x).2)
      (fun N x => SignedAtomFieldInputCm.tagged (qeStar N x).2)
      true (fun N x => SignedAtomMultiplicityCm.visits (qeStar N x).2.2)
      hSA_W hTaggedW hMultVis
    have hInPair := pair_cost_rate0_local SignedAtomFieldInputCm.countCode
      (fun N x => TreeIO.token (SignedAtomFieldInputCm.tagged (qeStar N x).2))
      (fun _ _ => 0)
      (fun N x => SignedAtomFieldInputCm.countVisits (qeStar N x).2)
      (fun N x => (qeStar N x).2.2.natAbs)
      (fun _ _ => 0)
      (hTaggedW.mono (Eventually.of_forall fun N x => by rw [hTokSize]))
      (c 0).size
      (((c 40).left hTaggedW).add (c 40))
      (((c 1).add hMaxExp).size.mono (by
        filter_upwards [hQEProps] with N hP x
        exact Nat.size_le_size ((hP x).2.2.2.2.2.1.trans (by omega))))
      (c 0).size
    have hInBill2 := treeIO_bill_rate0 SignedAtomFieldInputCm.occurrenceCode
      (fun N x => SignedAtomFieldInputCm.tagged (qeStar N x).2)
      (fun N x => SignedFieldOccurrenceExpandCm.tree (SignedAtomFieldInputCm.occurrence (qeStar N x).2))
      true (fun _ _ => 10)
      hTaggedW hOccW (c 10)
    have hInputPriceR : Rate 0 (fun N x => SignedAtomFieldInputCm.price (qeStar N x).2) :=
      (((hInBill1.add hInPair).add hInBill2).add (c 10)).mono
        (Eventually.of_forall fun _ _ => by unfold SignedAtomFieldInputCm.price; omega)
    have hPtPair := pair_cost_rate0_local SignedOccurrencePointCm.pointCode
      (fun N x => TreeIO.token (SignedFieldOccurrenceExpandCm.tree (SignedAtomFieldInputCm.occurrence (qeStar N x).2)))
      (fun _ _ => 0)
      (fun N x => SignedOccurrencePointCm.visits (SignedAtomFieldInputCm.occurrence (qeStar N x).2))
      (fun N x => (SignedAtomFieldInputCm.occurrence (qeStar N x).2).1.atom.point.1)
      (fun N x => (SignedAtomFieldInputCm.occurrence (qeStar N x).2).1.atom.point.2)
      (hOccW.mono (Eventually.of_forall fun N x => by rw [hTokSize]))
      (c 0).size
      (((c 40).left hOccW).add (c 40))
      (hhCombR.mono (by filter_upwards [hQEProps] with N hP x; exact (hP x).2.2.2.2.2.2.1))
      (hhCombR.mono (by filter_upwards [hQEProps] with N hP x; exact (hP x).2.2.2.2.2.2.2))
    have hSgPair := pair_cost_rate0_local SignedOccurrencePointCm.signCode
      (fun N x => TreeIO.token (SignedFieldOccurrenceExpandCm.tree (SignedAtomFieldInputCm.occurrence (qeStar N x).2)))
      (fun _ _ => 0)
      (fun N x => SignedOccurrencePointCm.visits (SignedAtomFieldInputCm.occurrence (qeStar N x).2))
      (fun _ _ => 0)
      (fun N x => (SignedAtomFieldInputCm.occurrence (qeStar N x).2).2.toNat)
      (hOccW.mono (Eventually.of_forall fun N x => by rw [hTokSize]))
      (c 0).size
      (((c 40).left hOccW).add (c 40))
      (c 0).size
      ((c 2).mono (Eventually.of_forall fun N x => by
        cases (SignedAtomFieldInputCm.occurrence (qeStar N x).2).2 <;> decide))
    have hPointPriceR : Rate 0 (fun N x =>
        SignedOccurrenceFieldMountCm.pointPrice (SignedAtomFieldInputCm.occurrence (qeStar N x).2)) := by
      refine ((((hPtPair.add hSgPair).add ((c 4).left hhCombR)).add (c 30))).mono ?_
      filter_upwards [hQEProps] with N hP x
      unfold SignedOccurrenceFieldMountCm.pointPrice SignedOccurrencePointCm.pointFee
        SignedOccurrencePointCm.signFee SignedPointStreamCm.measured
      rw [Compact.bin_len, Compact.bin_len]
      have h1 : (SignedAtomFieldInputCm.occurrence (qeStar N x).2).1.atom.point.1.size ≤ hComb N x :=
        (hP x).2.2.2.2.2.2.1
      have h2 : (SignedAtomFieldInputCm.occurrence (qeStar N x).2).1.atom.point.2.size ≤ hComb N x :=
        (hP x).2.2.2.2.2.2.2
      omega
    let wordCap0 : Cost X := fun N x => (dMax N x + 2) * (3 * hComb N x + (vMax N x + 2) + 6) + 2
    have hWordCap0R : Rate 0 wordCap0 :=
      ((hdMax.add (c 2)).left ((((c 3).left hhCombR).add (hvMax.add (c 2))).add (c 6))).add (c 2)
    have hCfgR : Rate 0 (fun N x =>
        FieldConfigReplayCm.price (qeStar N x).1.config (List.finRange 32)) := by
      let cfgSlotCap : Cost X := fun N x => N.size + wordCap0 N x + hComb N x + 10
      have hSlotR : Rate 0 cfgSlotCap := ((bits.add hWordCap0R).add hhCombR).add (c 10)
      refine (((c 32).left (((c 3).left hSlotR).add (c 5))).add (c 1)).mono ?_
      filter_upwards [hQEProps, eventually_ge_atTop 2] with N hP hN2 x
      haveI : NeZero N := ⟨by omega⟩
      exact recipe_config_replay_le (qeStar N x).1 (dMax N x + 2) (vMax N x + 2) (hComb N x)
        (hP x).2.1 (hP x).2.2.1 (hP x).2.2.2.1
    have hAtomPriceR : Rate 0 (fun N x => BitPublicProductsPrice.atomPrice N.size (hComb N x)) := by
      refine ((((((c 3).left (((c 16).left (bits.add (c 1))).left (hhCombR.add (c 2)))).left
        (((c 2).left hhCombR).add (c 3))).add
        (((c 16).left (bits.add (c 1))).left ((hhCombR.add (c 2)).pow 2))).add
        (((c 16).left (bits.add (c 1))).left (hhCombR.add (c 2))))).mono
        (Eventually.of_forall fun _ _ => by unfold BitPublicProductsPrice.atomPrice; linarith)
    let routeDom : Cost X := fun N x =>
      10 * BitPublicProductsPrice.atomPrice N.size (hComb N x) + 6 * wordCap0 N x +
        (1 + maxExp N x) * (8 * wordCap0 N x + 2 * (1 + maxExp N x).size + 19) + 30
    have hRouteDomR : Rate 0 routeDom :=
      ((((c 10).left hAtomPriceR).add ((c 6).left hWordCap0R)).add
        (((c 1).add hMaxExp).left ((((c 8).left hWordCap0R).add
          ((c 2).left ((c 1).add hMaxExp).size)).add (c 19)))).add (c 30)
    have hRouteAndRepR : Rate 0 (fun N x =>
        SignedFieldWordRouteCm.price N.size (qeStar N x).1.modulus (qeStar N x).1.ownLeading
          (SignedAtomFieldInputCm.occurrence (qeStar N x).2) +
        SignedWordPairRepeatCm.cost
          (BitTape.Order.Stream.word (ExpandedSignedFieldPacketCm.numeratorWord (qeStar N x).1.ownLeading
            (SignedAtomFieldInputCm.occurrence (qeStar N x).2)))
          (BitTape.Order.Stream.word (ExpandedSignedFieldPacketCm.denominatorWord (qeStar N x).1.modulus
            (qeStar N x).1.ownLeading (SignedAtomFieldInputCm.occurrence (qeStar N x).2)))
          (qeStar N x).2.2.natAbs) := by
      refine hRouteDomR.mono ?_
      filter_upwards [hQEProps] with N hP x
      obtain ⟨_, hLD, _, hLead, _, hME, hSm⟩ := hP x
      let o := SignedAtomFieldInputCm.occurrence (qeStar N x).2
      have hNumWB := BitPublicProductsPrice.scaled_atom (qeStar N x).1.ownLeading (hComb N x) hLead o.1.atom hSm
      have hNumWL : (BitTape.Order.Stream.word (ExpandedSignedFieldPacketCm.numeratorWord
          (qeStar N x).1.ownLeading o)).length ≤ wordCap0 N x := by
        unfold ExpandedSignedFieldPacketCm.numeratorWord
        have ⟨h1, h2⟩ := wordBound_coeff_size_le hNumWB
        have h0 := stream_word_length_le _ (dMax N x + 2) (3 * hComb N x + (vMax N x + 2) + 4)
          (h1.trans (by omega)) (fun a ha => (h2 a ha).trans (by omega))
        exact h0.trans (Nat.le_add_right _ 2)
      have hDenWL : (BitTape.Order.Stream.word (ExpandedSignedFieldPacketCm.denominatorWord
          (qeStar N x).1.modulus (qeStar N x).1.ownLeading o)).length ≤ wordCap0 N x := by
        unfold ExpandedSignedFieldPacketCm.denominatorWord
        split_ifs
        · have ⟨h1, h2⟩ := wordBound_coeff_size_le
            (BitPublicProductsPrice.atom_word (qeStar N x).1.ownLeading (hComb N x) hLead o.1.atom hSm)
          have h0 := stream_word_length_le _ (dMax N x + 2) (3 * hComb N x + (vMax N x + 2) + 4)
            (h1.trans (by omega)) (fun a ha => (h2 a ha).trans (by omega))
          exact h0.trans (Nat.le_add_right _ 2)
        · have h0 := stream_word_length_le
            (LiteralPublicOrder.initial (qeStar N x).1.modulus.length (qeStar N x).1.ownLeading)
            (dMax N x + 2) (3 * hComb N x + (vMax N x + 2) + 4)
            (by rw [LiteralPublicOrder.initial_length]; exact hLD) (fun a ha => by
              have hMA := initial_mass_le (qeStar N x).1.modulus.length (qeStar N x).1.ownLeading
              exact ((Nat.size_le_size ((coeff_natAbs_le_mass _ a ha).trans hMA)).trans hLead).trans (by omega))
          exact h0.trans (Nat.le_add_right _ 2)
      have hItemLe : BitTape.Order.Field.item N.size (qeStar N x).1.ownLeading o.1.atom ≤
          BitPublicProductsPrice.atomPrice N.size (hComb N x) := by
        unfold BitTape.Order.Field.item BitPublicProductsPrice.atomPrice
        have shape := BitPublicProductsPrice.atom_word (qeStar N x).1.ownLeading (hComb N x) hLead o.1.atom hSm
        have asize : BitPublicOrderClock.width (qeStar N x).1.ownLeading ≤ hComb N x + 1 := Nat.add_le_add_right hLead 1
        have xsize : BitPublicOrderClock.width (o.1.atom.point.1 : ℤ) ≤ hComb N x + 1 := Nat.add_le_add_right hSm.1 1
        have ysize : BitPublicOrderClock.width (o.1.atom.point.2 : ℤ) ≤ hComb N x + 1 := Nat.add_le_add_right hSm.2 1
        have scaling : (BitPublicOrderClock.scaleRun N.size (qeStar N x).1.ownLeading
            (LiteralPhysicalFieldData.atomWord (qeStar N x).1.ownLeading o.1.atom)).2 ≤
            3 * (16 * (N.size + 1) * (hComb N x + 2) * (2 * hComb N x + 3)) :=
          BitPublicOrderClock.scale_bound N.size _ _ (hComb N x + 1) (2 * hComb N x + 2) asize
            (BitPublicOrderClock.fit_mass _ shape.bits)
        have init : BitPublicOrderClock.mulTicks N.size (qeStar N x).1.ownLeading (o.1.atom.point.1 : ℤ) ≤
            16 * (N.size + 1) * (hComb N x + 2) ^ 2 := by
          calc _ = (16 * (N.size + 1)) * ((BitPublicOrderClock.width (qeStar N x).1.ownLeading + 1) *
                  (BitPublicOrderClock.width (o.1.atom.point.1 : ℤ) + 1)) := by
                unfold BitPublicOrderClock.mulTicks; ring
            _ ≤ (16 * (N.size + 1)) * ((hComb N x + 2) * (hComb N x + 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right asize 1) (Nat.add_le_add_right xsize 1))
            _ = _ := by ring
        have signed := Nat.mul_le_mul_left (16 * (N.size + 1)) (Nat.add_le_add_right ysize 1)
        exact Nat.add_le_add (Nat.add_le_add scaling init) signed
      have hRepCost := signedWordPairRepeat_cost_le
        (BitTape.Order.Stream.word (ExpandedSignedFieldPacketCm.numeratorWord (qeStar N x).1.ownLeading o))
        (BitTape.Order.Stream.word (ExpandedSignedFieldPacketCm.denominatorWord
          (qeStar N x).1.modulus (qeStar N x).1.ownLeading o))
        (qeStar N x).2.2.natAbs
      have hELe : (qeStar N x).2.2.natAbs ≤ 1 + maxExp N x := hME.trans (by omega)
      have hESz : (qeStar N x).2.2.natAbs.size ≤ (1 + maxExp N x).size := Nat.size_le_size hELe
      have hRepLe : SignedWordPairRepeatCm.cost
          (BitTape.Order.Stream.word (ExpandedSignedFieldPacketCm.numeratorWord (qeStar N x).1.ownLeading o))
          (BitTape.Order.Stream.word (ExpandedSignedFieldPacketCm.denominatorWord
            (qeStar N x).1.modulus (qeStar N x).1.ownLeading o))
          (qeStar N x).2.2.natAbs ≤
          (1 + maxExp N x) * (8 * wordCap0 N x + 2 * (1 + maxExp N x).size + 19) + 1 :=
        hRepCost.trans (Nat.add_le_add_right (Nat.mul_le_mul hELe (by omega)) 1)
      have hRouteLe : SignedFieldWordRouteCm.price N.size (qeStar N x).1.modulus (qeStar N x).1.ownLeading o ≤
          10 * BitPublicProductsPrice.atomPrice N.size (hComb N x) + 6 * wordCap0 N x + 15 := by
        unfold SignedFieldWordRouteCm.price SignedFieldWordRouteCm.copyFee
        omega
      dsimp only [routeDom]
      exact (Nat.add_le_add hRouteLe hRepLe).trans (by omega)
    have hLapStarR : Rate 0 (fun N x =>
        SignedFieldWordStreamCm.lapFee N.size (qeStar N x).1.config
          (qeStar N x).1.modulus (qeStar N x).1.ownLeading (qeStar N x).2) :=
      (((c 2).left ((((((c 2).left hSA_W).add hCfgR).add hInputPriceR).add hPointPriceR).add
        hRouteAndRepR)).add (c 40)).mono
        (Eventually.of_forall fun _ _ => by
          unfold SignedFieldWordStreamCm.lapFee SignedFieldWordStreamCm.coreFee
            SignedFieldWordStreamCm.frameFee SignedAtomWordPairCm.price
          dsimp only
          omega)
    exact ⟨fun N x => SignedFieldWordStreamCm.lapFee N.size (qeStar N x).1.config
        (qeStar N x).1.modulus (qeStar N x).1.ownLeading (qeStar N x).2,
      hLapStarR,
      fun N x q hq e he =>
        le_f_listArgmax
          (fun p0 : SelectedSignedFieldPacketCm.Recipe N × ExpandedSignedSplitCm.SignedAtom =>
            SignedFieldWordStreamCm.lapFee N.size p0.1.config p0.1.modulus p0.1.ownLeading p0.2)
          (dfltRecipe N, dfltSignedAtom) (qePairs N x) (q, e)
          (List.mem_flatMap.mpr ⟨q, hq, List.mem_map_of_mem he⟩)⟩
  -- Helper 4: per-packet product & opaque `answerCeiling` quadratic coefficients (`Rate 0`) + total occurrence cap (`Rate b`)
  let L_tot : Cost X := fun N x => (l N x).signed.length * maxEntries N x * maxExp N x
  have hLtotR : Rate b L_tot := (hLen.right hMaxEnt).right hMaxExp
  let gStep : Cost X := fun N x => 3 * hComb N x + 2 + 2 * dMax N x * (vMax N x + 2)
  have hgStepR : Rate 0 gStep :=
    (((c 3).left hhCombR).add (c 2)).add (((c 2).left hdMax).left (hvMax.add (c 2)))
  let prodQ : Cost X := fun N x => productQuadCoeff N.size (dMax N x) (vMax N x) (3 * hComb N x + 1) 0
  have hProdQR : Rate 0 prodQ :=
    productQuadCoeff_rate0 bits hdMax hvMax (((c 3).left hhCombR).add (c 1)) (c 0)
  obtain ⟨ansBaseCap, hAnsBaseR, hAnsBaseLe⟩ :
      ∃ ansBaseCap : Cost X, Rate 0 ansBaseCap ∧
        ∀ N (x : X N), ∀ q ∈ readySlots N x,
          BitPublicFieldReserve.answerCeiling N.size N q.modulus (gStep N x) (gStep N x) ≤ ansBaseCap N x := by
    let qAnsStar : ∀ N, X N → SelectedSignedFieldPacketCm.Recipe N := fun N x =>
      listArgmax (fun q : SelectedSignedFieldPacketCm.Recipe N =>
        BitPublicFieldReserve.answerCeiling N.size N q.modulus (gStep N x) (gStep N x))
        (dfltRecipe N) (readySlots N x)
    have hAnsStarProps : ∀ᶠ N in atTop, ∀ x : X N,
        (qAnsStar N x).modulus.length ≤ max 2 (dMax N x) ∧
        (BitArchiveProductCost.mass (qAnsStar N x).modulus).size ≤ max 2 (vMax N x) ∧
        2 ^ (qAnsStar N x).modulus.length ≤ max 4 (twoPowDMax N x) := by
      filter_upwards [hFamCaps] with N hFam x
      rcases listArgmax_mem_or_default
        (fun q : SelectedSignedFieldPacketCm.Recipe N =>
          BitPublicFieldReserve.answerCeiling N.size N q.modulus (gStep N x) (gStep N x))
        (dfltRecipe N) (readySlots N x) with hEq | hMem
      · change qAnsStar N x = dfltRecipe N at hEq
        rw [hEq]
        have h1 : (dfltRecipe N).modulus.length ≤ 2 := by dsimp only [dfltRecipe]; decide
        have h2 : (BitArchiveProductCost.mass (dfltRecipe N).modulus).size ≤ 2 := by dsimp only [dfltRecipe]; decide
        have h3 : 2 ^ (dfltRecipe N).modulus.length ≤ 4 := by dsimp only [dfltRecipe]; decide
        exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩
      · have hReadyMap : readySlots N x =
            ((concreteRecipeSlots (F N x) (body N x) (cols0 N x) (ready0 N x)).map
              ResidentRecipeQueueCm.Source.id).map (fun id => ResidentFieldRecipeCm.recipe (F N x) id) := by
          dsimp only [readySlots]; simp [ResidentRecipeRecoveryMountCm.ready, List.map_map, Function.comp_def]
        have hMem' : qAnsStar N x ∈
            ((concreteRecipeSlots (F N x) (body N x) (cols0 N x) (ready0 N x)).map
              ResidentRecipeQueueCm.Source.id).map (fun id => ResidentFieldRecipeCm.recipe (F N x) id) :=
          hReadyMap ▸ hMem
        obtain ⟨j, _, hqEq⟩ := List.mem_map.mp hMem'
        rw [← hqEq]
        obtain ⟨_, hLD, h2P, hMV, _⟩ := hFam x j
        exact ⟨hLD.trans (le_max_right _ _), hMV.trans (le_max_right _ _), h2P.trans (le_max_right _ _)⟩
    have hRoom : BitYBackend.Room (fun N (_ : X N) => N.size) (fun N x => (qAnsStar N x).modulus) :=
      { addr := bits
        len := ((c 2).add hdMax).mono (by filter_upwards [hAnsStarProps] with N hP x; have := (hP x).1; omega)
        height := ((c 2).add hvMax).mono (by filter_upwards [hAnsStarProps] with N hP x; have := (hP x).2.1; omega) }
    have hSearch : Rate 0 (fun N x => 2 ^ (qAnsStar N x).modulus.length) :=
      ((c 4).add hTwoPow).mono (by filter_upwards [hAnsStarProps] with N hP x; have := (hP x).2.2; omega)
    have hStarR : Rate 0 (fun N x =>
        BitPublicFieldReserve.answerCeiling N.size N (qAnsStar N x).modulus (gStep N x) (gStep N x)) := by
      simpa only [mul_zero] using hRoom.answer hgStepR hgStepR hSearch
    exact ⟨fun N x => BitPublicFieldReserve.answerCeiling N.size N (qAnsStar N x).modulus (gStep N x) (gStep N x),
      hStarR,
      fun N x q hq =>
        le_f_listArgmax (fun q0 : SelectedSignedFieldPacketCm.Recipe N =>
          BitPublicFieldReserve.answerCeiling N.size N q0.modulus (gStep N x) (gStep N x))
          (dfltRecipe N) (readySlots N x) q hq⟩
  let tMax : Cost X := fun N x =>
    ((dMax N x).size + (L_tot N x + 1) * gStep N x + dMax N x * (2 * vMax N x + 6) + 10).size
  have htMaxR : Rate 0 tMax :=
    (((hdMax.size.widen hb).add (((hLtotR.add ((c 1).widen hb)).right hgStepR))).add
      ((hdMax.left (((c 2).left hvMax).add (c 6))).widen hb) |>.add ((c 10).widen hb)).size
  let ansPriceQ : Cost X := fun N x =>
    BitTape.Order.Answer.price N (dMax N x)
      ((tMax N x + 1) * ansBaseCap N x)
  have hAnsPriceQR : Rate 0 ansPriceQ :=
    BitTape.Order.Selected.answer_rate hdMax ((htMaxR.add (c 1)).left hAnsBaseR)
  let strWordUnit : Cost X := fun N x => dMax N x * (gStep N x + 2) + 2
  have hStrWordUnitR : Rate 0 strWordUnit := (hdMax.left (hgStepR.add (c 2))).add (c 2)
  -- Linear (`Rate b`) and Quadratic (`Rate 0`) per-field envelopes
  let C_lin_exec : Cost X := fun N x =>
    let w := MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (l N x).records)
    let openCap := 4 * ((l N x).signed.length * (signedFrameW N x + 1)) + 10
    let payCap := 3 * ((l N x).signed.length * viewRowCap N x) + 2 * (l N x).signed.length
    let viewArchCap := openCap + 1 +
      ((l N x).signed.length * (vPriceCap N x + 2) + 1) + 1 +
      (payCap + 1)
    let ansCap := (l N x).signed.length * (w + 4) + 1
    let selRowsCap := 2 * ((l N x).signed.length * (w + 4)) + 17 * (l N x).signed.length +
      5 * payCap + 10 * ((l N x).signed.length * viewRowCap N x) + 30
    let wordStreamCap := ((l N x).signed.length * maxEntries N x) * (wLapCap N x + 2) + 1
    let stemCap := 2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + 20
    viewArchCap + 5 * payCap + 3 * ansCap + selRowsCap + wordStreamCap + stemCap + 100
  have hClinExecR : Rate b C_lin_exec := by
    have hOpen : Rate b (fun N x => 4 * ((l N x).signed.length * (signedFrameW N x + 1)) + 10) :=
      (((c 4).left (hLen.right (hFrmW.add (c 1)))).add ((c 10).widen hb))
    have hPay : Rate b (fun N x => 3 * ((l N x).signed.length * viewRowCap N x) + 2 * (l N x).signed.length) :=
      (((c 3).left (hLen.right hViewRowCapR)).add ((c 2).left hLen))
    have hVA : Rate b (fun N x =>
        (4 * ((l N x).signed.length * (signedFrameW N x + 1)) + 10) + 1 +
          ((l N x).signed.length * (vPriceCap N x + 2) + 1) + 1 +
          (3 * ((l N x).signed.length * viewRowCap N x) + 2 * (l N x).signed.length + 1)) :=
      (((((hOpen.add ((c 1).widen hb)).add ((hLen.right (hQRStarPriceR.add (c 2))).add ((c 1).widen hb))).add
        ((c 1).widen hb)).add (hPay.add ((c 1).widen hb))))
    have hAns : Rate b (fun N x => (l N x).signed.length *
        (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (l N x).records) + 4) + 1) :=
      (hLen.right (hSparseW.add (c 4))).add ((c 1).widen hb)
    have hSR : Rate b (fun N x =>
        2 * ((l N x).signed.length *
          (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (l N x).records) + 4)) +
        17 * (l N x).signed.length +
        5 * (3 * ((l N x).signed.length * viewRowCap N x) + 2 * (l N x).signed.length) +
        10 * ((l N x).signed.length * viewRowCap N x) + 30) :=
      ((((((c 2).left (hLen.right (hSparseW.add (c 4)))).add ((c 17).left hLen)).add ((c 5).left hPay)).add
        ((c 10).left (hLen.right hViewRowCapR))).add ((c 30).widen hb))
    have hWS : Rate b (fun N x => ((l N x).signed.length * maxEntries N x) * (wLapCap N x + 2) + 1) :=
      ((hLen.right hMaxEnt).right (hQEStarLapR.add (c 2))).add ((c 1).widen hb)
    have hSt : Rate 0 (fun N x => 2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + 20) :=
      (((c 2).left bits).add ((c 2).left (hdMax.left (hvMax.add (c 4))))).add (c 20)
    exact (((((((hVA.add ((c 5).left hPay)).add ((c 3).left hAns)).add hSR).add hWS).add
      (hSt.widen hb)).add ((c 100).widen hb)))
  let C_q_exec : Cost X := fun N x => 36 * prodQ N x + 4 * strWordUnit N x
  have hCqExecR : Rate 0 C_q_exec := ((c 36).left hProdQR).add ((c 4).left hStrWordUnitR)
  let C_lin_crt : Cost X := fun N x =>
    3 * (2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + 30) + advanceCost N + 40
  have hAdvR : Rate 0 (fun N (_ : X N) => advanceCost N) := by
    exact ((((c 6).left (bits.pow 2)).add ((c 32).left bits)).add (c 47)).mono
      (Eventually.of_forall fun N _ => by
        unfold advanceCost
        rw [BitTape.Mod.Update.price_eq]
        omega)
  have hClinCrtR : Rate b C_lin_crt :=
    ((((c 3).left ((((c 2).left bits).add ((c 2).left (hdMax.left (hvMax.add (c 4))))).add (c 30))).add
      hAdvR).add (c 40)).widen hb
  let C_q_crt : Cost X := fun N x => 72 * prodQ N x + 2 * ansPriceQ N x + 10 * strWordUnit N x
  have hCqCrtR : Rate 0 C_q_crt :=
    (((c 72).left hProdQR).add ((c 2).left hAnsPriceQR)).add ((c 10).left hStrWordUnitR)
  -- Master pointwise per-field & sum-of-occurrences bound (under `qQuota ≤ l.count` and `2 ≤ N`)
  let L_of : ∀ N (x : X N), SelectedSignedFieldPacketCm.Recipe N → ℕ := fun N x q =>
    if hQ : qQuota N x ≤ (l N x).count then
      let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
        (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
      (ExpandedSignedFieldPacketCm.occurrences
        (SelectedExpandedFieldCm.selected (l N x).signed q.field reply)).length
    else 0
  have hPointwise : ∀ᶠ N in atTop, ∀ x : X N,
      ((readySlots N x).map (L_of N x)).sum ≤ L_tot N x ∧
      ∀ (hQ : qQuota N x ≤ (l N x).count),
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        let w := MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (l N x).records)
        let ansLen := (Validate.binary w reply).length
        ∀ q ∈ readySlots N x,
          let p := q.packet (l N x).signed reply
          (ReachedSignedViewArchiveCm.price q.field (l N x).signed + 1 +
            (4 * (ReachedSignedViewArchiveCm.payload q.field (l N x).signed).length + 7) + 1 +
            (3 * ansLen + 4 + 1 + 7) + 1 +
            SelectedSignedFieldPacketCm.price q (l N x).signed N.size w reply ≤
              C_lin_exec N x + C_q_exec N x * (L_of N x q + 1) ^ 2) ∧
          (p.cost N.size + advanceCost N + 3 + p.entry.length ≤
              C_lin_crt N x + C_q_crt N x * (L_of N x q + 1) ^ 2) ∧
          (p.entry.length ≤ (2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + 30) +
              3 * strWordUnit N x * (L_of N x q + 1)) := by
    filter_upwards [hFamCaps, hRows, hViewRowLen, eventually_ge_atTop 2] with N hFam hR hVL hN2 x
    haveI : NeZero N := ⟨by omega⟩
    have hSumL : ((readySlots N x).map (L_of N x)).sum ≤ L_tot N x := by
      by_cases hQ : qQuota N x ≤ (l N x).count
      · let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        have hNd := (concreteRecipeSlots_ready_nodup_and_lt (F N x) (body N x) (cols0 N x) (ready0 N x)).1
        have hSumAtoms := sum_selected_atoms_le (readySlots N x) (l N x).signed reply (maxEntries N x)
          hNd (fun s hs => ((hAtomPartSub s.entries).1).trans (hR x s hs).2.1)
        have hEachL : ∀ q ∈ readySlots N x,
            L_of N x q ≤ (SelectedExpandedFieldCm.selected (l N x).signed q.field reply).length * maxExp N x := by
          intro q _
          dsimp only [L_of]; rw [dite_eq_left hQ]
          rw [ExpandedSignedFieldPacketCm.occurrence_count]
          refine sum_list_le_mul_max (fun e : ExpandedSignedSplitCm.SignedAtom => e.2.natAbs) _ (maxExp N x) ?_
          intro e he
          unfold SelectedExpandedFieldCm.selected at he
          obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
          have hsIn : s ∈ (l N x).signed := (pick_chosen_sublist_local (l N x).signed _).subset hs
          unfold SelectedExpandedFieldCm.fieldAtoms at hes
          obtain ⟨e0, he0, _, hc0⟩ := (hAtomPartSub s.entries).2 e (List.mem_of_mem_filter hes)
          exact hc0 ▸ ((hR x s hsIn).2.2 e0 he0).1
        have hMapMul : ((readySlots N x).map (L_of N x)).sum ≤
            ((readySlots N x).map (fun q =>
              (SelectedExpandedFieldCm.selected (l N x).signed q.field reply).length)).sum * maxExp N x := by
          have go : ∀ qs : List (SelectedSignedFieldPacketCm.Recipe N),
              (∀ q ∈ qs, L_of N x q ≤
                (SelectedExpandedFieldCm.selected (l N x).signed q.field reply).length * maxExp N x) →
              (qs.map (L_of N x)).sum ≤
                (qs.map (fun q =>
                  (SelectedExpandedFieldCm.selected (l N x).signed q.field reply).length)).sum * maxExp N x := by
            intro qs hqs
            induction qs with
            | nil => simp
            | cons q qtl ih =>
              simp only [List.map_cons, List.sum_cons, Nat.add_mul]
              exact Nat.add_le_add (hqs q List.mem_cons_self)
                (ih (fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')))
          exact go (readySlots N x) hEachL
        exact hMapMul.trans (Nat.mul_le_mul_right _ hSumAtoms)
      · have hZero : ∀ q ∈ readySlots N x, L_of N x q = 0 := fun q _ => by dsimp only [L_of]; rw [dite_eq_right hQ]
        have : ((readySlots N x).map (L_of N x)).sum = 0 := by
          have go : ∀ qs : List (SelectedSignedFieldPacketCm.Recipe N),
              (∀ q ∈ qs, L_of N x q = 0) → (qs.map (L_of N x)).sum = 0 := by
            intro qs hqs
            induction qs with
            | nil => rfl
            | cons q tl ih =>
              simp [hqs q List.mem_cons_self, ih (fun y hy => hqs y (List.mem_cons_of_mem _ hy))]
          exact go (readySlots N x) hZero
        rw [this]; exact Nat.zero_le _
    refine ⟨hSumL, fun hQ => ?_⟩
    intro reply w ansLen q hq p
    have hL_eq : L_of N x q =
        (ExpandedSignedFieldPacketCm.occurrences
          (SelectedExpandedFieldCm.selected (l N x).signed q.field reply)).length := by
      dsimp only [L_of]; rw [dite_eq_left hQ]
    let xs := SelectedExpandedFieldCm.selected (l N x).signed q.field reply
    let Lq := L_of N x q
    -- Extract recipe properties for `q ∈ readySlots N x`
    have hReadyMap : readySlots N x =
        ((concreteRecipeSlots (F N x) (body N x) (cols0 N x) (ready0 N x)).map
          ResidentRecipeQueueCm.Source.id).map (fun id => ResidentFieldRecipeCm.recipe (F N x) id) := by
      dsimp only [readySlots]; simp [ResidentRecipeRecoveryMountCm.ready, List.map_map, Function.comp_def]
    have hqMap : q ∈ ((concreteRecipeSlots (F N x) (body N x) (cols0 N x) (ready0 N x)).map
        ResidentRecipeQueueCm.Source.id).map (fun id => ResidentFieldRecipeCm.recipe (F N x) id) :=
      hReadyMap ▸ hq
    obtain ⟨jSlot, _, hqEq⟩ := List.mem_map.mp hqMap
    have hMod2 : 2 ≤ q.modulus.length := by rw [← hqEq]; exact (hFam x jSlot).1
    have hModD : q.modulus.length ≤ dMax N x := by rw [← hqEq]; exact (hFam x jSlot).2.1
    have hModV : (BitArchiveProductCost.mass q.modulus).size ≤ vMax N x := by rw [← hqEq]; exact (hFam x jSlot).2.2.2.1
    have hLeadH : q.ownLeading.natAbs.size ≤ hComb N x := by
      rw [← hqEq]
      exact ((hFam x jSlot).2.2.2.2).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hXsAll : ∀ e ∈ xs, e ∈ allAtoms N x ∧ BitPublicProductsPrice.small (hComb N x) e.1.atom := by
      intro e he
      obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
      have hsIn : s ∈ (l N x).signed := (pick_chosen_sublist_local (l N x).signed _).subset hs
      unfold SelectedExpandedFieldCm.fieldAtoms at hes
      have heAP := List.mem_of_mem_filter hes
      obtain ⟨e0, he0, hk0, _⟩ := (hAtomPartSub s.entries).2 e heAP
      have hAW : width (atomTree e.1) ≤ atomW N x := ((hR x s hsIn).2.2 e0 he0).2 e.1 hk0
      have hSm := (atomTree_sub_sizes e.1 (atomW N x) hAW).2.2.2
      exact ⟨List.mem_flatMap.mpr ⟨s, hsIn, heAP⟩,
        ⟨hSm.1.trans ((le_max_right _ _).trans (le_max_right _ _)),
         hSm.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
    have hXsLen : xs.length ≤ (l N x).signed.length * maxEntries N x := by
      dsimp only [xs]
      unfold SelectedExpandedFieldCm.selected
      rw [List.length_flatMap]
      have hChLen : (SelectedRationalRootsCm.chosen (l N x).signed reply).length ≤ (l N x).signed.length :=
        (pick_chosen_sublist_local _ _).length_le
      refine (sum_list_le_mul_max (fun s : SignedRow => (SelectedExpandedFieldCm.fieldAtoms s q.field).length)
        _ (maxEntries N x) (fun s hs => ?_)).trans (Nat.mul_le_mul_right _ hChLen)
      have hsIn := (pick_chosen_sublist_local (l N x).signed _).subset hs
      exact (List.length_filter_le _ _).trans (((hAtomPartSub s.entries).1).trans (hR x s hsIn).2.1)
    -- 1. ViewArchive payload & price
    have hPayLe : (ReachedSignedViewArchiveCm.payload q.field (l N x).signed).length ≤
        3 * ((l N x).signed.length * viewRowCap N x) + 2 * (l N x).signed.length := by
      unfold ReachedSignedViewArchiveCm.payload
      rw [Wave3GCRTItineraryVolumeClock.source_length]
      unfold Wave3GCRTItineraryVolumeClock.cells ReachedSignedViewArchiveCm.rows
      simp only [List.map_map, List.length_map, Function.comp_def]
      have hS := sum_list_le_mul_max (fun r : SignedRow => (ReachedSignedViewRowCm.view q.field r).length)
        (l N x).signed (viewRowCap N x) (fun r hr => (hVL x q.field r hr).1)
      change 3 * ((l N x).signed.map fun r => (ReachedSignedViewRowCm.view q.field r).length).sum +
        2 * (l N x).signed.length ≤ _
      omega
    have hViewArchLe : ReachedSignedViewArchiveCm.price q.field (l N x).signed ≤
        (4 * ((l N x).signed.length * (signedFrameW N x + 1)) + 10) + 1 +
          ((l N x).signed.length * (vPriceCap N x + 2) + 1) + 1 +
          (3 * ((l N x).signed.length * viewRowCap N x) + 2 * (l N x).signed.length + 1) := by
      unfold ReachedSignedViewArchiveCm.price ReachedSignedViewArchiveCm.openPrice
        ReachedSignedViewArchiveCm.walkPrice PostPeelSignedArchiveCm.stream
      have hB := batch_length PostPeelSignedArchiveCm.frame (l N x).signed
        (fun s hs => (hR x s hs).1)
      have hW := sum_list_le_mul_max (fun r : SignedRow => ReachedSignedViewRowCm.price q.field r + 2)
        (l N x).signed (vPriceCap N x + 2)
        (fun r hr => Nat.add_le_add_right (hvPriceLe N x q hq r hr) 2)
      omega
    -- 2. Reply & `SelectedExpandedSignedRowsCm.measured`
    have hReplyLen : (reply.getD []).length ≤ (l N x).signed.length := by
      dsimp only [reply]
      have h1 := Wave3GConcreteGoldenDriverWorkCm.sparseAnswer_length_le (l N x).records
        (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
      simpa only [Ledger.records, Ledger.signed, List.length_map] using h1
    have hAnsLe : ansLen ≤ (l N x).signed.length * (w + 4) + 1 := by
      dsimp only [ansLen]
      unfold Validate.binary
      cases hRepOpt : reply with
      | none => simp
      | some ls =>
        have hLsLen : ls.length ≤ (l N x).signed.length := by simpa [hRepOpt] using hReplyLen
        have hAux : ∀ ys : List (ℕ × ZMod 2),
            (BitTape.output w (Sparse.payloads (fun b0 => [decide (b0 ≠ 0)]) ys)).length = ys.length * (w + 4) := by
          intro ys; induction ys with
          | nil => simp [BitTape.output, BitTape.block, Sparse.payloads]
          | cons _ ytl ihy =>
            simp only [BitTape.output, BitTape.block, Sparse.payloads, List.map_cons, List.flatMap_cons,
              List.length_append, BitTape.length_stage, List.length_cons, List.length_nil,
              Nat.add_mul, Nat.one_mul] at ihy ⊢
            omega
        rw [hAux]
        exact (Nat.mul_le_mul_right (w + 4) hLsLen).trans (Nat.le_succ _)
    have hSelMeasLe : SelectedExpandedSignedRowsCm.measured w (l N x).signed q.field reply ≤
        2 * ((l N x).signed.length * (w + 4)) + 17 * (l N x).signed.length +
          5 * (3 * ((l N x).signed.length * viewRowCap N x) + 2 * (l N x).signed.length) +
          10 * ((l N x).signed.length * viewRowCap N x) + 30 := by
      unfold SelectedExpandedSignedRowsCm.measured SelectedRationalRootsCm.fee
        SelectedRationalRootsCm.records
      rw [Wave3GCRTItineraryVolumeClock.selection_price, Wave3GCRTItineraryVolumeClock.decode_price,
        ← ReachedSignedViewArchiveCm.exact_rows]
      have hVLen : (ReachedSignedViewArchiveCm.rows q.field (l N x).signed).length = (l N x).signed.length := by
        simp [ReachedSignedViewArchiveCm.rows]
      have hChVSub := pick_chosen_sublist_local (ReachedSignedViewArchiveCm.rows q.field (l N x).signed) (reply.getD [])
      have hChVLen : (LedgerSelectedRowsCm.chosen (ReachedSignedViewArchiveCm.rows q.field (l N x).signed) reply).length ≤
          (l N x).signed.length := hChVSub.length_le.trans hVLen.le
      have hChCells : Wave3GCRTItineraryVolumeClock.cells
          (LedgerSelectedRowsCm.chosen (ReachedSignedViewArchiveCm.rows q.field (l N x).signed) reply) ≤
          (l N x).signed.length * viewRowCap N x := by
        unfold Wave3GCRTItineraryVolumeClock.cells
        refine (sum_list_le_mul_max List.length _ (viewRowCap N x) (fun cs hcs => ?_)).trans
          (Nat.mul_le_mul_right _ hChVLen)
        have hInRows := hChVSub.subset hcs
        unfold ReachedSignedViewArchiveCm.rows at hInRows
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hInRows
        exact (hVL x q.field r hr).1
      have hMulW : (reply.getD []).length * (w + 4) ≤ (l N x).signed.length * (w + 4) :=
        Nat.mul_le_mul_right _ hReplyLen
      change _ + _ + (_ + _ + _) ≤ _
      rw [hVLen]
      change 2 * ((reply.getD []).length * (w + 4)) + 2 * (reply.getD []).length + 5 * (l N x).signed.length +
        5 * (ReachedSignedViewArchiveCm.payload q.field (l N x).signed).length +
        6 * Wave3GCRTItineraryVolumeClock.cells
          (LedgerSelectedRowsCm.chosen (ReachedSignedViewArchiveCm.rows q.field (l N x).signed) reply) +
        6 * (LedgerSelectedRowsCm.chosen (ReachedSignedViewArchiveCm.rows q.field (l N x).signed) reply).length + 11 +
        1 + (4 * Wave3GCRTItineraryVolumeClock.cells
          (LedgerSelectedRowsCm.chosen (ReachedSignedViewArchiveCm.rows q.field (l N x).signed) reply) +
          4 * (LedgerSelectedRowsCm.chosen (ReachedSignedViewArchiveCm.rows q.field (l N x).signed) reply).length + 2 +
          1 + 1) ≤ _
      omega
    -- 3. `SignedFieldWordStreamCm.price`
    have hWordStreamLe : SignedFieldWordStreamCm.price N.size q.config q.modulus q.ownLeading xs ≤
        ((l N x).signed.length * maxEntries N x) * (wLapCap N x + 2) + 1 := by
      unfold SignedFieldWordStreamCm.price
      have hS := (sum_list_le_mul_max
        (fun e => SignedFieldWordStreamCm.lapFee N.size q.config q.modulus q.ownLeading e + 2) xs
        (wLapCap N x + 2)
        (fun e he => Nat.add_le_add_right (hwLapLe N x q hq e (hXsAll e he).1) 2)).trans
        (Nat.mul_le_mul_right _ hXsLen)
      omega
    -- 4. Numerator & Denominator word bounds, `productRun` quadratic bounds, stream lengths, and `answerCeiling`
    let den := ExpandedSignedFieldPacketCm.denominatorWords q.modulus q.ownLeading xs
    have hFacLen : p.factors.length = Lq := by
      change ((ExpandedSignedFieldPacketCm.occurrences xs).map _).length = Lq
      rw [List.length_map]
      exact hL_eq.symm
    have hDenLen : den.length = Lq := by
      change ((ExpandedSignedFieldPacketCm.occurrences xs).map _).length = Lq
      rw [List.length_map]
      exact hL_eq.symm
    have hFacWB : ∀ y ∈ p.factors, BitPublicLiftPrice.WordBound p.modulus.length (3 * hComb N x + 1) y := by
      intro y hy
      change y ∈ (ExpandedSignedFieldPacketCm.occurrences xs).map
        (ExpandedSignedFieldPacketCm.numeratorWord q.ownLeading) at hy
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
      obtain ⟨e, he, hoMem⟩ := List.mem_flatMap.mp ho
      have hOE : o.1 = e.1 := by
        unfold ExpandedSignedFieldPacketCm.copies at hoMem
        exact congrArg Prod.fst (List.eq_of_mem_replicate hoMem)
      have hSm : BitPublicProductsPrice.small (hComb N x) o.1.atom := hOE ▸ (hXsAll e he).2
      have hWB0 := BitPublicProductsPrice.scaled_atom q.ownLeading (hComb N x) hLeadH o.1.atom hSm
      exact ⟨hWB0.len.trans hMod2, hWB0.bits⟩
    have hDenWB : ∀ y ∈ den, BitPublicLiftPrice.WordBound p.modulus.length (3 * hComb N x + 1) y := by
      intro y hy
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
      obtain ⟨e, he, hoMem⟩ := List.mem_flatMap.mp ho
      have hOE : o.1 = e.1 := by
        unfold ExpandedSignedFieldPacketCm.copies at hoMem
        exact congrArg Prod.fst (List.eq_of_mem_replicate hoMem)
      have hSm : BitPublicProductsPrice.small (hComb N x) o.1.atom := hOE ▸ (hXsAll e he).2
      unfold ExpandedSignedFieldPacketCm.denominatorWord
      split_ifs
      · have hWB0 := BitPublicProductsPrice.atom_word q.ownLeading (hComb N x) hLeadH o.1.atom hSm
        exact ⟨hWB0.len.trans hMod2, hWB0.bits.trans (by omega)⟩
      · refine ⟨by rw [LiteralPublicOrder.initial_length]; exact le_rfl, ?_⟩
        exact (Nat.size_le_size (initial_mass_le _ _)).trans (hLeadH.trans (by omega))
    have hStartMass : BitArchiveProductCost.mass p.initial ≤ 2 ^ 0 := by
      simpa only [MultiFieldFoldCm.Packet.initial, pow_zero, Int.natAbs_one] using
        initial_mass_le p.modulus.length 1
    have hProdFacQ : (BitPublicOrderClock.productRun N.size p.modulus p.factors p.initial).2 ≤
        (Lq + 1) ^ 2 * prodQ N x := by
      have h1 := productRun_quad_le N.size p.modulus p.positive p.factors p.initial
        (dMax N x) (vMax N x) (3 * hComb N x + 1) 0 hModD hModV
        (LiteralPublicOrder.initial_length _ _) hStartMass
        (fun y hy => ⟨(hFacWB y hy).len,
          ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hFacWB y hy).bits)).le⟩)
      simpa only [hFacLen] using h1
    have hProdDenQ : (BitPublicOrderClock.productRun N.size p.modulus den p.initial).2 ≤
        (Lq + 1) ^ 2 * prodQ N x := by
      have h1 := productRun_quad_le N.size p.modulus p.positive den p.initial
        (dMax N x) (vMax N x) (3 * hComb N x + 1) 0 hModD hModV
        (LiteralPublicOrder.initial_length _ _) hStartMass
        (fun y hy => ⟨(hDenWB y hy).len,
          ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (hDenWB y hy).bits)).le⟩)
      simpa only [hDenLen] using h1
    have hPWLe : ∀ cnt : ℕ, BitPublicProductsPrice.productWidth p.modulus cnt (hComb N x) ≤
        (cnt + 1) * gStep N x := by
      intro cnt
      unfold BitPublicProductsPrice.productWidth
      have h1Mass : (1 + BitArchiveProductCost.mass p.modulus).size ≤ vMax N x + 1 := by
        have h0 : BitArchiveProductCost.mass p.modulus < 2 ^ vMax N x :=
          (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hModV)
        have hPos2 : 1 ≤ 2 ^ vMax N x := Nat.one_le_pow _ _ (by decide)
        exact Nat.size_le.mpr (by rw [pow_succ']; omega)
      have hIn : 3 * hComb N x + 1 + 2 * p.modulus.length * (1 + BitArchiveProductCost.mass p.modulus).size ≤
          gStep N x := by
        have hM : 2 * p.modulus.length * (1 + BitArchiveProductCost.mass p.modulus).size ≤
            2 * dMax N x * (vMax N x + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hModD : p.modulus.length ≤ dMax N x))
            (by omega : (1 + BitArchiveProductCost.mass p.modulus).size ≤ vMax N x + 2)
        dsimp only [gStep]
        omega
      calc cnt * (3 * hComb N x + 1 + 2 * p.modulus.length * (1 + BitArchiveProductCost.mass p.modulus).size) + 1
          ≤ cnt * gStep N x + gStep N x := Nat.add_le_add (Nat.mul_le_mul_left _ hIn) (by dsimp only [gStep]; omega)
        _ = (cnt + 1) * gStep N x := by ring
    have hProdWB : BitPublicLiftPrice.WordBound p.modulus.length ((Lq + 1) * gStep N x) p.product := by
      have hRect := (BitPublicProductsPrice.rectangular N.size p.modulus p.positive (hComb N x) p.factors hFacWB).1
      rw [BitPublicOrderClock.product_value] at hRect
      exact ⟨hRect.len, hRect.bits.trans (hFacLen ▸ hPWLe Lq)⟩
    have hDenProdWB : BitPublicLiftPrice.WordBound p.modulus.length ((Lq + 1) * gStep N x) p.denominator := by
      have hRect := (BitPublicProductsPrice.rectangular N.size p.modulus p.positive (hComb N x) den hDenWB).1
      rw [BitPublicOrderClock.product_value] at hRect
      exact ⟨hRect.len, hRect.bits.trans (hDenLen ▸ hPWLe Lq)⟩
    have hWordsFacLen : (BitTape.Order.Stream.words p.factors).length ≤ Lq * strWordUnit N x := by
      refine (stream_words_length_le p.factors (dMax N x) (gStep N x) (fun y hy => ?_)).trans ?_
      · have ⟨h1, h2⟩ := wordBound_coeff_size_le (hFacWB y hy)
        exact ⟨h1.trans hModD, fun c0 hc0 => (h2 c0 hc0).trans (by dsimp only [gStep]; omega)⟩
      · rw [hFacLen]; exact Nat.mul_le_mul_left _ (by dsimp only [strWordUnit]; omega)
    have hWordsDenLen : (BitTape.Order.Stream.words den).length ≤ Lq * strWordUnit N x := by
      refine (stream_words_length_le den (dMax N x) (gStep N x) (fun y hy => ?_)).trans ?_
      · have ⟨h1, h2⟩ := wordBound_coeff_size_le (hDenWB y hy)
        exact ⟨h1.trans hModD, fun c0 hc0 => (h2 c0 hc0).trans (by dsimp only [gStep]; omega)⟩
      · rw [hDenLen]; exact Nat.mul_le_mul_left _ (by dsimp only [strWordUnit]; omega)
    have hWordDenProdLen : (BitTape.Order.Stream.word p.denominator).length ≤ (Lq + 1) * strWordUnit N x := by
      have ⟨h1, h2⟩ := wordBound_coeff_size_le hDenProdWB
      refine (stream_word_length_le p.denominator (dMax N x) ((Lq + 1) * gStep N x) (h1.trans hModD) h2).trans ?_
      calc dMax N x * ((Lq + 1) * gStep N x + 2)
          ≤ dMax N x * ((Lq + 1) * gStep N x + (Lq + 1) * 2) + (Lq + 1) * 2 :=
            (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left 2 (Nat.succ_pos Lq)) _)).trans
              (Nat.le_add_right _ _)
        _ = (Lq + 1) * strWordUnit N x := by dsimp only [strWordUnit]; ring
    have hWordInitLen : (BitTape.Order.Stream.word p.initial).length ≤ dMax N x * (vMax N x + 4) :=
      stream_word_length_le p.initial (dMax N x) (vMax N x + 2)
        ((LiteralPublicOrder.initial_length _ _).trans_le hModD)
        (fun c0 hc0 => ((Nat.size_le_size ((coeff_natAbs_le_mass _ c0 hc0).trans
          (initial_mass_le _ 1))).trans (show (1 : ℕ).size ≤ 2 by decide)).trans (by omega))
    have hWordModLen : (BitTape.Order.Stream.word p.modulus).length ≤ dMax N x * (vMax N x + 4) :=
      stream_word_length_le p.modulus (dMax N x) (vMax N x + 2) hModD
        (fun c0 hc0 => ((Nat.size_le_size (coeff_natAbs_le_mass _ c0 hc0)).trans hModV).trans (by omega))
    have hStemLen : (SignedFieldPacketWriterCm.stem p).length ≤
        2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + 20 := by
      unfold SignedFieldPacketWriterCm.stem
      simp only [List.length_append, List.length_reverse, List.length_singleton]
      have hH : (BitTape.Order.Height.nat N).length = N.size + 1 := BitTape.Order.Height.len N
      have hE : (BitTape.Order.Evaluate.enc p.root).length ≤ N.size + 1 := BitTape.Order.Evaluate.len p.root
      omega
    have hPrefixLen : p.prefix.length ≤
        2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + (Lq + 1) * strWordUnit N x + 20 := by
      unfold MultiFieldFoldCm.Packet.prefix
      rw [BitTape.Order.Params.piece_length]
      have hH : (BitTape.Order.Height.nat N).length = N.size + 1 := BitTape.Order.Height.len N
      have hE : (BitTape.Order.Evaluate.enc p.root).length ≤ N.size + 1 := BitTape.Order.Evaluate.len p.root
      omega
    have hSq1 : Lq + 1 ≤ (Lq + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_self (Lq + 1)
    have hSW0_lin : Lq * strWordUnit N x ≤ (Lq + 1) * strWordUnit N x :=
      Nat.mul_le_mul_right _ (Nat.le_succ Lq)
    have hSW1_sq : (Lq + 1) * strWordUnit N x ≤ (Lq + 1) ^ 2 * strWordUnit N x :=
      Nat.mul_le_mul_right _ hSq1
    have hSW0_sq : Lq * strWordUnit N x ≤ (Lq + 1) ^ 2 * strWordUnit N x :=
      hSW0_lin.trans hSW1_sq
    have hEntryLen : p.entry.length ≤
        (2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + 30) + 3 * strWordUnit N x * (Lq + 1) := by
      unfold MultiFieldFoldCm.Packet.entry CoefficientPrefixCm.encode
      simp only [List.length_append, List.length_reverse, List.length_singleton]
      have hSW3 : 3 * strWordUnit N x * (Lq + 1) = 3 * ((Lq + 1) * strWordUnit N x) := by ring
      rw [hSW3]; omega
    have hWriterLe : SignedFieldPacketWriterCm.price N.size p den ≤
        (2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + 40) +
        (36 * prodQ N x + 4 * strWordUnit N x) * (Lq + 1) ^ 2 := by
      unfold SignedFieldPacketWriterCm.price
      have hWDist : (36 * prodQ N x + 4 * strWordUnit N x) * (Lq + 1) ^ 2 =
          36 * ((Lq + 1) ^ 2 * prodQ N x) + 4 * ((Lq + 1) ^ 2 * strWordUnit N x) := by ring
      rw [hWDist]; omega
    -- 5. `Answer.price` quadratic bound via `answer_ceiling` + `answerCeiling_scale_sq`
    have hAnsPriceLe : BitTape.Order.Answer.price N p.modulus.length
        (BitPublicModularClock.answerRun N.size p.modulus p.product p.denominator p.root).2 ≤
        (Lq + 1) ^ 2 * ansPriceQ N x := by
      have hAC1 := BitPublicFieldReserve.answer_ceiling N.size p.modulus p.product p.denominator p.root
        ((Lq + 1) * gStep N x) ((Lq + 1) * gStep N x) p.positive hProdWB.len hDenProdWB.len
        hProdWB.bits hDenProdWB.bits
      have hLqLeTot : Lq ≤ L_tot N x :=
        (List.single_le_sum (fun _ _ => Nat.zero_le _) Lq (List.mem_map_of_mem hq)).trans hSumL
      have hHtSz : (BitPublicFieldReserve.heightLimit p.modulus ((Lq + 1) * gStep N x)).size ≤ tMax N x := by
        apply Nat.size_le_size
        unfold BitPublicFieldReserve.heightLimit
        have h1Mass : (1 + BitArchiveProductCost.mass p.modulus).size ≤ vMax N x + 1 := by
          have h0 : BitArchiveProductCost.mass p.modulus < 2 ^ vMax N x :=
            (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hModV)
          have hPos2 : 1 ≤ 2 ^ vMax N x := Nat.one_le_pow _ _ (by decide)
          exact Nat.size_le.mpr (by rw [pow_succ']; omega)
        have h2Mass : (1 + (1 + BitArchiveProductCost.mass p.modulus)).size ≤ vMax N x + 2 := by
          have h0 : BitArchiveProductCost.mass p.modulus < 2 ^ vMax N x :=
            (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hModV)
          have hPos2 : 1 ≤ 2 ^ vMax N x := Nat.one_le_pow _ _ (by decide)
          exact Nat.size_le.mpr (by rw [pow_succ', pow_succ']; omega)
        have hDSz : p.modulus.length.size ≤ (dMax N x).size := Nat.size_le_size hModD
        have hM1 := Nat.mul_le_mul_right (gStep N x) (Nat.add_le_add_right hLqLeTot 1)
        have hM2 : p.modulus.length * ((1 + BitArchiveProductCost.mass p.modulus).size +
            (1 + (1 + BitArchiveProductCost.mass p.modulus)).size) ≤
            dMax N x * (2 * vMax N x + 6) :=
          Nat.mul_le_mul hModD (by omega)
        omega
      have hAC2 := answerCeiling_scale_sq N.size N p.modulus (Lq + 1) (gStep N x) (tMax N x)
        (Nat.succ_pos Lq) hHtSz
      have hAC3 : BitPublicFieldReserve.answerCeiling N.size N p.modulus (gStep N x) (gStep N x) ≤
          ansBaseCap N x :=
        hAnsBaseLe N x q hq
      have hRunLe : (BitPublicModularClock.answerRun N.size p.modulus p.product p.denominator p.root).2 ≤
          (Lq + 1) ^ 2 * ((tMax N x + 1) * ansBaseCap N x) := by
        calc _ ≤ _ := hAC1
          _ ≤ (Lq + 1) ^ 2 * (tMax N x + 1) *
              BitPublicFieldReserve.answerCeiling N.size N p.modulus (gStep N x) (gStep N x) := hAC2
          _ ≤ (Lq + 1) ^ 2 * (tMax N x + 1) * ansBaseCap N x :=
            Nat.mul_le_mul_left _ hAC3
          _ = _ := by ring
      exact answer_price_scale_le N p.modulus.length (dMax N x) _ _ ((Lq + 1) ^ 2)
        (Nat.one_le_pow 2 (Lq + 1) (Nat.succ_pos Lq)) hModD hRunLe
    refine ⟨?_, ?_, hEntryLen⟩
    · unfold SelectedSignedFieldPacketCm.price
      dsimp only [C_lin_exec, C_q_exec, w, xs, den, p, Lq] at hAnsLe hSelMeasLe hWordStreamLe hWriterLe ⊢
      omega
    · unfold MultiFieldFoldCm.Packet.cost
      have hSW3_sq : 3 * strWordUnit N x * (Lq + 1) ≤ 3 * ((Lq + 1) ^ 2 * strWordUnit N x) :=
        (show 3 * strWordUnit N x * (Lq + 1) = 3 * ((Lq + 1) * strWordUnit N x) by ring) ▸
          Nat.mul_le_mul_left 3 hSW1_sq
      have hCDist : C_q_crt N x * (Lq + 1) ^ 2 =
          72 * ((Lq + 1) ^ 2 * prodQ N x) + 2 * ((Lq + 1) ^ 2 * ansPriceQ N x) +
          10 * ((Lq + 1) ^ 2 * strWordUnit N x) := by
        dsimp only [C_q_crt]; ring
      dsimp only [C_lin_crt, Lq] at hPrefixLen hWordsFacLen hProdFacQ hAnsPriceLe hEntryLen hSW0_sq hSW1_sq hSW3_sq hCDist ⊢
      rw [hCDist]
      omega
  -- Assemble the 3 `Rate a` conclusions via `sum_field_quad_plus_lin_rate`!
  have hExecSumR : Rate a (fun N x =>
      if hQ : qQuota N x ≤ (l N x).count then
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        let ansLen := (Validate.binary (MaterializedRecordEncoder.width
          (ExpandedLedgerSurveyCm.rows (l N x).records)) reply).length
        ((readySlots N x).map fun q =>
          ReachedSignedViewArchiveCm.price q.field (l N x).signed + 1 +
            (4 * (ReachedSignedViewArchiveCm.payload q.field (l N x).signed).length + 7) + 1 +
            (3 * ansLen + 4 + 1 + 7) + 1 +
            SelectedSignedFieldPacketCm.price q (l N x).signed N.size
              (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (l N x).records)) reply).sum
      else 0) := by
    let fExec : ∀ N (x : X N), SelectedSignedFieldPacketCm.Recipe N → ℕ := fun N x q =>
      if hQ : qQuota N x ≤ (l N x).count then
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        let ansLen := (Validate.binary (MaterializedRecordEncoder.width
          (ExpandedLedgerSurveyCm.rows (l N x).records)) reply).length
        ReachedSignedViewArchiveCm.price q.field (l N x).signed + 1 +
          (4 * (ReachedSignedViewArchiveCm.payload q.field (l N x).signed).length + 7) + 1 +
          (3 * ansLen + 4 + 1 + 7) + 1 +
          SelectedSignedFieldPacketCm.price q (l N x).signed N.size
            (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows (l N x).records)) reply
      else 0
    have hR0 := sum_field_quad_plus_lin_rate hb hη h2b hbη readySlots fExec L_of
      C_lin_exec C_q_exec L_tot hQsLen hClinExecR hCqExecR hLtotR (by
        filter_upwards [hPointwise] with N hPW x
        refine ⟨fun q hq => ?_, (hPW x).1⟩
        dsimp only [fExec]
        split_ifs with hQ
        · exact ((hPW x).2 hQ q hq).1
        · exact Nat.zero_le _)
    refine hR0.mono (Eventually.of_forall fun N x => ?_)
    split_ifs with hQ
    · dsimp only
      refine le_of_eq (congrArg List.sum (List.map_congr_left fun q _ => ?_))
      dsimp only [fExec]
      simp only [hQ, ↓reduceDIte]
    · exact Nat.zero_le _
  have hCrtBillR : Rate a (fun N x =>
      if hQ : qQuota N x ≤ (l N x).count then
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        MultiFieldFoldCm.bill N.size (PrivateMixedRecoveryQueueCm.packets (readySlots N x) (l N x).signed reply)
      else 0) := by
    let fCrt : ∀ N (x : X N), SelectedSignedFieldPacketCm.Recipe N → ℕ := fun N x q =>
      if hQ : qQuota N x ≤ (l N x).count then
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        let p := q.packet (l N x).signed reply
        p.cost N.size + advanceCost N + 3 + p.entry.length
      else 0
    have hR0 := sum_field_quad_plus_lin_rate hb hη h2b hbη readySlots fCrt L_of
      C_lin_crt C_q_crt L_tot hQsLen hClinCrtR hCqCrtR hLtotR (by
        filter_upwards [hPointwise] with N hPW x
        refine ⟨fun q hq => ?_, (hPW x).1⟩
        dsimp only [fCrt]
        split_ifs with hQ
        · exact ((hPW x).2 hQ q hq).2.1
        · exact Nat.zero_le _)
    refine (hR0.add ((c 1).widen ha)).mono (Eventually.of_forall fun N x => ?_)
    split_ifs with hQ
    · dsimp only
      unfold MultiFieldFoldCm.bill MultiFieldFoldCm.stream PrivateMixedRecoveryQueueCm.packets
      rw [List.length_flatMap]
      simp only [List.map_map, List.map_reverse, List.sum_reverse, Function.comp_def]
      have hSumAdd : ∀ {α : Type} (ys : List α) (g₁ g₂ : α → ℕ),
          (ys.map g₁).sum + (ys.map g₂).sum = (ys.map (fun y => g₁ y + g₂ y)).sum := by
        intro α ys g₁ g₂; induction ys with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
      rw [hSumAdd]
      refine Nat.add_le_add_right (le_of_eq (congrArg List.sum (List.map_congr_left fun q _ => ?_))) 1
      dsimp only [fCrt]
      simp only [hQ, ↓reduceDIte]
    · exact Nat.zero_le _
  have hCrtStreamR : Rate a (fun N x =>
      if hQ : qQuota N x ≤ (l N x).count then
        let reply := DescendantExpandedSparseCm.sparseAnswer (l N x).records
          (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x)
        (MultiFieldFoldCm.stream (PrivateMixedRecoveryQueueCm.packets (readySlots N x) (l N x).signed reply)).length
      else 0) := by
    let hdrCap : Cost X := fun N x =>
      2 * N.size + 2 * (dMax N x * (vMax N x + 4)) + 30 + 3 * strWordUnit N x
    have hHdrR : Rate 0 hdrCap :=
      ((((((c 2).left bits).add ((c 2).left (hdMax.left (hvMax.add (c 4))))).add (c 30)).add
        ((c 3).left hStrWordUnitR)))
    have hDom : Rate a (fun N x =>
        (readySlots N x).length * hdrCap N x + 3 * strWordUnit N x * L_tot N x) :=
      ((hQsLen.right hHdrR).widen (by linarith)).add
        ((((c 3).left hStrWordUnitR).left hLtotR).widen hba)
    refine hDom.mono ?_
    filter_upwards [hPointwise] with N hPW x
    split_ifs with hQ
    · dsimp only
      unfold MultiFieldFoldCm.stream PrivateMixedRecoveryQueueCm.packets
      rw [List.length_flatMap]
      simp only [List.map_map, List.map_reverse, List.sum_reverse, Function.comp_def]
      have hLinSum : ∀ qs : List (SelectedSignedFieldPacketCm.Recipe N),
          (∀ q ∈ qs, (q.packet (l N x).signed
              (DescendantExpandedSparseCm.sparseAnswer (l N x).records
                (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x))).entry.length ≤
            hdrCap N x + 3 * strWordUnit N x * L_of N x q) →
          (qs.map (fun q => (q.packet (l N x).signed
              (DescendantExpandedSparseCm.sparseAnswer (l N x).records
                (Nat.lt_of_lt_of_le (qPos N x) hQ) (l N x).countFits (fair N x) (cursor N x))).entry.length)).sum ≤
            qs.length * hdrCap N x + 3 * strWordUnit N x * (qs.map (L_of N x)).sum := by
        intro qs hqs
        induction qs with
        | nil => simp
        | cons q tl ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, List.map_cons, List.sum_cons]
          exact (Nat.add_le_add (hqs q List.mem_cons_self)
            (ih (fun y hy => hqs y (List.mem_cons_of_mem _ hy)))).trans_eq (by ring)
      have h1 := hLinSum (readySlots N x) (fun q hq =>
        (((hPW x).2 hQ q hq).2.2).trans_eq (by dsimp only [hdrCap]; ring))
      exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hPW x).1) _)
    · exact Nat.zero_le _
  exact ⟨hExecSumR, hCrtBillR, hCrtStreamR⟩

/-! ### Section 6c.8. `DriverWorkFitInRowSplit`, `exactDriverWorkBoundsSplit`, & `exactDriverWorkFitInRowSplit` -/

structure DriverWorkFitInRowSplit {N k : ℕ} (C K_prop : ℕ) [NeZero N] (big : 1 < N)
    (F : Family N k) (f : T) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A qQuota solverLimit : ℕ) (qPos : 0 < qQuota) (fair : Stream) (cursor : ℕ)
    (first later : List PrivateCompletionMaskCm.Certificate) (eraseCost : ℕ)
    (D : Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds) : Prop where
  ledgersFit : LedgersFitInRow l.resident l.context l.windows.low l.windows.high
    l.report l.original l.retained D.ledgers
  firstCertsLen : (PrivateCompletionDictionaryCm.frames first).length ≤ D.firstCertsLen
  laterCertsLen : (PrivateCompletionDictionaryCm.frames later).length ≤ D.laterCertsLen
  eraseCostLe : eraseCost ≤ D.eraseCost
  erasureMaxLen : ∀ i, (l.resident.erasure i).length ≤ D.erasureMaxLen
  inputMaxLen : ∀ i, (l.input i).length ≤ D.inputMaxLen
  qQuotaLe : qQuota ≤ D.qQuota
  solverLimitLe : solverLimit ≤ D.solverLimit
  sparseCount : l.count = D.sparseCount
  sparseRowsLen : (ExpandedLedgerSurveyCm.rows l.records).length = D.sparseRowsLen
  sparseEdges : ((ExpandedLedgerSurveyCm.rows l.records).map List.length).sum = D.sparseEdges
  sparseCols : (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows l.records)).length = D.sparseCols
  sparseW : MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records) = D.sparseW
  surveyPrice : ExpandedLedgerSurveyCm.price l.records solverLimit ≤ D.surveyPrice
  dimMountPrice : SparseDimensionMountCm.price (ExpandedLedgerSurveyCm.info l.records)
    (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows l.records)).length ≤ D.dimMountPrice
  kSize : k.size ≤ D.kSize
  columns : C = D.columns
  fWidth : width f = D.fWidth
  ratCaps : p = D.ratCaps
  ratViewTotal : ReachedSignedRationalArchiveCm.total l.signed ≤ D.ratViewTotal
  ratViewLen : (ReachedSignedRationalArchiveCm.payload l.signed).length ≤ D.ratViewLen
  scratchLen : c.index.length + c.limit.length + c.clock.length ≤ D.scratchLen
  scalarLimit : l.windows.limit = D.scalarLimit
  recipeVisits : ∀ s ∈ slots, visitsSplit F s.id C K_prop ≤ D.recipeCtxM
  recipeMsg : ∀ s ∈ slots, width (ResidentRecipeQueueCm.message s) ≤ D.recipeCtxM
  recipeCtx : width (ResidentRecipeQueueCm.context N f) ≤ D.recipeCtxM
  recipeItemW : ∀ s ∈ slots, ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request s) ≤ D.recipeItemM
  recipeItemWire : ∀ s ∈ slots, (ResidentRecipeQueueCm.wire s).length ≤ D.recipeItemM
  slotCount : slots.length = D.slotCount
  resetReadMax : ∀ q ∈ ResidentRecipeRecoveryMountCm.ready slots,
    PrivateRecipeResetStepsCm.readCost ⟨N, q⟩ ≤ D.resetReadMax
  fieldIdSzMax : ∀ q ∈ ResidentRecipeRecoveryMountCm.ready slots, q.field.size ≤ D.fieldIdSzMax
  fieldExecSum : ∀ (hQ : qQuota ≤ l.count),
    let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ansLen := (Validate.binary (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records)) reply).length
    ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
      ReachedSignedViewArchiveCm.price q.field l.signed + 1 +
        (4 * (ReachedSignedViewArchiveCm.payload q.field l.signed).length + 7) + 1 +
        (3 * ansLen + 4 + 1 + 7) + 1 +
        SelectedSignedFieldPacketCm.price q l.signed A
          (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records)) reply).sum ≤
      D.fieldExecSum
  crtBillCap : ∀ (hQ : qQuota ≤ l.count),
    let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
    MultiFieldFoldCm.bill A ps ≤ D.crtBillCap
  crtStreamLen : ∀ (hQ : qQuota ≤ l.count),
    let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
    (MultiFieldFoldCm.stream ps).length ≤ D.crtStreamLen

@[expose] def exactDriverWorkBoundsSplit {N k : ℕ} (C K_prop : ℕ) [NeZero N] (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A qQuota solverLimit : ℕ) (qPos : 0 < qQuota) (fair : Stream) (cursor : ℕ)
    (first later : List PrivateCompletionMaskCm.Certificate) (eraseCost : ℕ)
    (erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap : ℕ) :
    Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds :=
  { exactDriverWorkBounds C F f l p c slots A qQuota solverLimit qPos fair cursor
      first later eraseCost erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap with
    recipeCtxM := max (width (ResidentRecipeQueueCm.context N f))
      (max (slots.foldr (fun s acc => max (visitsSplit F s.id C K_prop) acc) 0)
        (slots.foldr (fun s acc => max (width (ResidentRecipeQueueCm.message s)) acc) 0)) }

theorem exactDriverWorkFitInRowSplit {N k : ℕ} (C K_prop : ℕ) [NeZero N] (big : 1 < N)
    (F : Family N k) (f : T) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A qQuota solverLimit : ℕ) (qPos : 0 < qQuota) (fair : Stream) (cursor : ℕ)
    (first later : List PrivateCompletionMaskCm.Certificate) (eraseCost : ℕ)
    (erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap : ℕ)
    (hErMax : ∀ i, (l.resident.erasure i).length ≤ erasureMaxCap)
    (hInMax : ∀ i, (l.input i).length ≤ inputMaxCap)
    (hMounted : ∀ r ∈ l.retained, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ (m : MainExpandedFlagsCm.Mounted l.resident.probes.mixed a),
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsCap ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagCap)
    (hNarrow : ∀ r ∈ l.retained, ∀ a ∈ ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries,
      ∀ (n : MixedExpandedFlagsCm.Narrow l.resident.probes a), n.flags.length ≤ maxFlagCap) :
    DriverWorkFitInRowSplit C K_prop big F f l p c slots A qQuota solverLimit
      qPos fair cursor first later eraseCost
      (exactDriverWorkBoundsSplit C K_prop F f l p c slots A qQuota solverLimit qPos fair cursor
        first later eraseCost erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap) := by
  have hFoldr : ∀ {α : Type} (xs : List α) (g : α → ℕ),
      ∀ x ∈ xs, g x ≤ xs.foldr (fun y acc => max (g y) acc) 0 := by
    intro α xs g
    induction xs with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_max_left _ _
      · exact (ih x htl).trans (le_max_right _ _)
  dsimp only [exactDriverWorkBoundsSplit, exactDriverWorkBounds]
  exact {
    ledgersFit := exactLedgersFitInRow l.resident l.context l.windows.low l.windows.high
      l.report l.original l.retained mixedStepsCap maxFlagCap hMounted hNarrow
    firstCertsLen := le_rfl
    laterCertsLen := le_rfl
    eraseCostLe := le_rfl
    erasureMaxLen := hErMax
    inputMaxLen := hInMax
    qQuotaLe := le_rfl
    solverLimitLe := le_rfl
    sparseCount := rfl
    sparseRowsLen := rfl
    sparseEdges := rfl
    sparseCols := rfl
    sparseW := rfl
    surveyPrice := le_rfl
    dimMountPrice := le_rfl
    kSize := le_rfl
    columns := rfl
    fWidth := rfl
    ratCaps := rfl
    ratViewTotal := le_rfl
    ratViewLen := le_rfl
    scratchLen := le_rfl
    scalarLimit := rfl
    recipeVisits := fun s hs =>
      (hFoldr slots (fun u => visitsSplit F u.id C K_prop) s hs).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    recipeMsg := fun s hs =>
      (hFoldr slots (fun u => width (ResidentRecipeQueueCm.message u)) s hs).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    recipeCtx := le_max_left _ _
    recipeItemW := fun s hs =>
      (hFoldr slots (fun u => ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request u)) s hs).trans
        (le_max_left _ _)
    recipeItemWire := fun s hs =>
      (hFoldr slots (fun u => (ResidentRecipeQueueCm.wire u).length) s hs).trans
        (le_max_right _ _)
    slotCount := rfl
    resetReadMax := fun q hq =>
      hFoldr (ResidentRecipeRecoveryMountCm.ready slots)
        (fun u => PrivateRecipeResetStepsCm.readCost ⟨N, u⟩) q hq
    fieldIdSzMax := fun q hq =>
      hFoldr (ResidentRecipeRecoveryMountCm.ready slots) (fun u => u.field.size) q hq
    fieldExecSum := fun hQ => by simp only [hQ, ↓reduceDIte]; exact le_rfl
    crtBillCap := fun hQ => by simp only [hQ, ↓reduceDIte]; exact le_rfl
    crtStreamLen := fun hQ => by simp only [hQ, ↓reduceDIte]; exact le_rfl }

end Wave3GConcreteGoldenMasterCloseFinalMidCm
