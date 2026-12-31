/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1BaseCm
public import PrivateThenSetupCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all AddressPoolCm
import all CofinalWinningDriverCm
import all Wave3GConcreteGoldenStage1BaseCm
import all SharedSlotTapeCm
import all FreshAddressTapeCm
import all FreshProbeTapeCm
import all CompletedPrivateQuotaGateCm
import all RetimedMainNoiseInstallCm
import all NumericPrivateOversampleEntryCm
import all CompactSourceTemplateCm
import all LedgerSelectedRowsCm
import all TerminalExitCm
import all PrivateRadixCompletionCm
import all ExactAuxJobCodecCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteGoldenStage1Cm

open Filter Real IntegerInputScales BitTape BitXCode BitYCost BitYBackend
open BitTape.TreeIO (tape state width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitYSetup.Field (InitR Strong OutcomeR baseForm allBits)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open NativeProbeRejectionTable (Bad)
open KalaiCompositeRow (Classes classEquiv)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass suffix_mass)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (prob prob_prod prob_equiv indicator)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off drawSub)
open Wave3GConcreteOpeningWiringCm (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups
  probeFuel rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe
  tailMainProbe tailGroupedPool tailGroupedProbe tailWidePool tailWideProbe
  pfxScreens pfxOfTail badMainProbe badGroupedProbe badWideProbe
  eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe
  setupBad setupCoinsCap SetupScales setup_scales_eventual
  MainStageOpened GroupedPoolOpened GroupedProbeOpened WideStageOpened SetupOpened
  groupedAcceptedFields wideAcceptedField)
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open private stopped from GroupedAuxAfterMainCm
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart privateStart firstRest groupedRest preludeRest)
open private flag stop from AddressPoolCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 178000

attribute [local irreducible] AddressPoolCm.layout CofinalSplitPrivateColumnPlanCm.literal
  WideActualFreshSetupGeometryCm.closure SharedSlotTapeCm.program FreshAddressTapeCm.program
  BitYBaseCalls.initBody

/-! ### Part 4: Pool Trace Builders (GroupedAux & Wide), Port-Wiring Lemmas, and Unified Stage-1 Opening -/

/-! #### 4.1 GroupedAux Pool Trace (`Rate (15 / 8)` work, `Rate (13 / 100)` cells width) -/

private theorem addressPool_stop_room_bound {N n : ℕ} (u : T) (count : ℕ) (o : Outcome N (ℕ × ℕ)) :
    ∀ i : FreshAuxPoolCm.Slot,
      (AddressPoolCm.bank (fun _ => []) (AddressPoolCm.prepared n u o).1 count [] i).length ≤
        width (AddressPoolCm.prepared n u o).1 + count + 1 := by
  intro i
  rcases i with (p | (_ | b))
  · simp [AddressPoolCm.bank]
  · simp [AddressPoolCm.bank, Arena.tally]; omega
  · cases b
    · simp only [AddressPoolCm.bank, TreeIO.tape_len]; omega
    · simp [AddressPoolCm.bank]

private theorem liveSharedPool_idle_room_bound {N n Q r : ℕ} (u : T) (replies : List T) :
    ∀ i : FreshAuxPoolCm.Slot,
      (LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
          (LiveSharedPoolCm.archiveRows replies []) i).length ≤
        width (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) +
        (LiveSharedPoolCm.archiveRows replies []).length + 1 := by
  intro i
  rcases i with (p | (_ | b))
  · cases p <;> simp [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored]
  · simp [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored, Arena.tally]
  · cases b
    · simp only [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored, TreeIO.tape_len]; omega
    · simp only [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored]; omega

private theorem archiveRows_length_bound (replies : List T) (R : ℕ)
    (hR : ∀ y ∈ replies, width y ≤ R) :
    (LiveSharedPoolCm.archiveRows replies []).length ≤ replies.length * (R + 2) := by
  simp only [LiveSharedPoolCm.archiveRows, List.append_nil]
  have h1 : ∀ ls : List T, (∀ y ∈ ls, width y ≤ R) →
      (ls.flatMap LiveSharedPoolCm.entry).length ≤ ls.length * (R + 2) := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons y ys ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hy : (LiveSharedPoolCm.entry y).length ≤ R + 2 := by
        simp only [LiveSharedPoolCm.entry, TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width]
        have := hls y List.mem_cons_self; omega
      have hys := ih (fun z hz => hls z (List.mem_cons_of_mem _ hz))
      omega
  have := h1 replies.reverse (fun y hy => hR y (List.mem_reverse.mp hy))
  simpa only [List.length_reverse] using this

theorem cells_width_bound (rows : List T) (R : ℕ) (hR : ∀ y ∈ rows, width y ≤ R) :
    width (AcceptedFieldArchiveCm.cells rows) ≤ rows.length * (R + 3) + 1 := by
  induction rows with
  | nil =>
    simp only [AcceptedFieldArchiveCm.cells, FieldArchiveDecodeCm.listTree, List.map_nil,
      List.foldr_nil, TreeIO.nil_width, List.length_nil, Nat.zero_mul, Nat.zero_add, le_rfl]
  | cons y ys ih =>
    change width (.pair (.pair y .nil) (AcceptedFieldArchiveCm.cells ys)) ≤ _
    rw [TreeIO.pair_width, TreeIO.pair_width, TreeIO.nil_width, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hy := hR y List.mem_cons_self
    have hys := ih (fun z hz => hR z (List.mem_cons_of_mem _ hz))
    omega

/-- Explicit upper bound on one `AddressPoolCm.block` round (live OR stopped) in a grouped
auxiliary draw, uniform over all `Q, r ≤ N` and all address outcomes `o`. -/
def groupedStepCap (N M n count : ℕ) (u : T) : ℕ :=
  let hHdr := tape (ScanReader.buffer (FreshAddressTapeCm.header N M) [])
  let cfg := tape (AddressPoolCm.seed N n u)
  let R := NarrowGroupedArchiveRateCm.physicalRoom N n
  let aCap := 8 * N.size + 60
  let pCap := width (AddressPoolCm.seed N n u) + 8 * N.size + 60
  let eL := (TreeIO.each AddressPoolCm.layout).choose
  let prepCap := FreshAddressTapeCm.cap N M + 2 + 1 + (2 * aCap + 2) + 1 + 1 + 1 +
    (aCap + width (AddressPoolCm.seed N n u) + pCap + 93) ^ eL + 10
  let slotFee := SharedSlotTapeCm.price N n N N 1 (BitYBaseCalls.initCost N n N N)
    (BitYBaseCalls.fee N n N N + 60) R u
  let lapCap := LiveSharedPoolCm.lapLimit (SharedSlotTapeCm.header N n N N u) R
    (SharedRootDrawCm.slotBits N n) slotFee
  let poolCap := count * lapCap + 10
  let paidCap := FreshAddressTapeCm.price N M + 1 + prepCap + 1 + (3 + 1 + poolCap + 2)
  let roomCap := pCap + count * (R + 2) + count + 20
  GroupedAuxPoolCm.loadFee hHdr cfg count + 1 + paidCap + 1 +
    FreshAuxPoolCm.saveFee (List.replicate (count * (R + 2)) Cell.mark) roomCap + 20

private theorem preparePrice_mono_bound {N n M : ℕ} (u : T) (o : Outcome N (ℕ × ℕ))
    (used : List Bool) (hUsed : used.length ≤ FreshAddressTapeCm.cap N M)
    (hQ : ∀ Q r, o = .row (Q, r) → Q ≤ N ∧ r ≤ N) :
    let aCap := 8 * N.size + 60
    let pCap := width (AddressPoolCm.seed N n u) + 8 * N.size + 60
    let eL := (TreeIO.each AddressPoolCm.layout).choose
    AddressPoolCm.preparePrice (FreshAddressTapeCm.answer o) (AddressPoolCm.seed N n u)
      (AddressPoolCm.prepared n u o).1 (AddressPoolCm.prepared n u o).2 used ≤
      FreshAddressTapeCm.cap N M + 2 + 1 + (2 * aCap + 2) + 1 + 1 + 1 +
        (aCap + width (AddressPoolCm.seed N n u) + pCap + 93) ^ eL + 10 ∧
    width (AddressPoolCm.prepared n u o).1 ≤ pCap := by
  intro aCap pCap eL
  have hAns : width (FreshAddressTapeCm.answer o) ≤ aCap := by
    cases o with
    | failed =>
      have h0 : width (BitYAffine.done BitYSetup.Field.Guard.failed []) ≤ 60 := by decide
      exact h0.trans (by omega)
    | factor d safe =>
      have hd : d.size ≤ N.size := Nat.size_le_size safe.2.1.le
      have hw := Genus.width_num d
      have htag : width (T.tag 2) ≤ 20 := by decide
      have hbits : width (T.bits []) = 1 := rfl
      simp only [FreshAddressTapeCm.answer, BitYAffine.encode, BitYAffine.done,
        BitYSetup.Field.Guard.factor, TreeIO.pair_width, TreeIO.nil_width]
      omega
    | row qr =>
      obtain ⟨Q, r⟩ := qr
      obtain ⟨hQL, hRL⟩ := hQ Q r rfl
      have h1 : width (num Q) ≤ 4 * N.size + 1 :=
        (Genus.width_num Q).trans (by have := Nat.size_le_size hQL; omega)
      have h2 : width (num r) ≤ 4 * N.size + 1 :=
        (Genus.width_num r).trans (by have := Nat.size_le_size hRL; omega)
      have htag : width (T.tag 1) ≤ 20 := by decide
      have hbits : width (T.bits []) = 1 := rfl
      simp only [FreshAddressTapeCm.answer, BitYAffine.encode, BitYAffine.done,
        BitYSetup.Field.Guard.pass, TreeIO.pair_width, TreeIO.nil_width]
      omega
  have hPrepW : width (AddressPoolCm.prepared n u o).1 ≤ pCap := by
    cases o with
    | failed =>
      exact hAns.trans (by dsimp only [aCap, pCap]; omega)
    | factor d safe =>
      exact hAns.trans (by dsimp only [aCap, pCap]; omega)
    | row qr =>
      obtain ⟨Q, r⟩ := qr
      obtain ⟨hQL, hRL⟩ := hQ Q r rfl
      have h1 : width (num Q) ≤ 4 * N.size + 1 :=
        (Genus.width_num Q).trans (by have := Nat.size_le_size hQL; omega)
      have h2 : width (num r) ≤ 4 * N.size + 1 :=
        (Genus.width_num r).trans (by have := Nat.size_le_size hRL; omega)
      have htag : width (T.tag 1) ≤ 20 := by decide
      have hbits : width (T.bits []) = 1 := rfl
      have hHdrEq : width (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) =
          width (T.bits []) + width (AddressPoolCm.seed N n u) +
          width (BitYSetup.Field.headValue Q r) + 2 := by
        unfold ScanReader.buffer SharedSlotTapeCm.header AddressPoolCm.seed
        simp only [List.reverse_nil, TreeIO.pair_width]
        omega
      have hHeadW : width (BitYSetup.Field.headValue Q r) ≤ 8 * N.size + 30 := by
        unfold BitYSetup.Field.headValue BitYSetup.Field.Guard.pass
        simp only [TreeIO.pair_width, TreeIO.nil_width]
        omega
      change width (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) ≤ pCap
      rw [hHdrEq]
      dsimp only [pCap]
      omega
  have hBill : TreeIO.bill AddressPoolCm.layout
      (.pair (FreshAddressTapeCm.answer o) (AddressPoolCm.seed N n u))
      (AddressPoolCm.prepared n u o).1 (AddressPoolCm.prepared n u o).2 90 ≤
      (aCap + width (AddressPoolCm.seed N n u) + pCap + 93) ^ eL := by
    have hSpec := (TreeIO.each AddressPoolCm.layout).choose_spec
      (.pair (FreshAddressTapeCm.answer o) (AddressPoolCm.seed N n u))
      (AddressPoolCm.prepared n u o).1 (AddressPoolCm.prepared n u o).2 90
    refine (Nat.le_add_right _ 2).trans (hSpec.trans (Nat.pow_le_pow_left ?_ eL))
    rw [TreeIO.pair_width]
    omega
  have hBits : (BitTape.bits used.reverse).length = used.length := by simp [BitTape.bits]
  refine ⟨?_, hPrepW⟩
  unfold AddressPoolCm.preparePrice
  rw [hBits, TreeIO.tape_len]
  omega

/-- Build a single `NarrowGroupedStripChronologyCm.Receipt` for any `g : Option ...`
produced by `(GroupedAuxFairCm.group N M n count).read bits = some (g, tail)`,
with explicit row count, row width, and price bounds. -/
theorem grouped_one_receipt {N M n count : ℕ} [NeZero N] {built : T}
    (hBuilt : BitYBaseCalls.Coefficients N n built) (hM : M ≤ N)
    {bits tail : List Bool}
    {g : Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)}
    (hRead : (GroupedAuxFairCm.group N M n count).read bits = some (g, tail)) :
    let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
    let hHdr := tape (ScanReader.buffer (FreshAddressTapeCm.header N M) [])
    let cfg := tape (AddressPoolCm.seed N n u)
    ∃ rec : NarrowGroupedStripChronologyCm.Receipt N M n count hHdr cfg,
      rec.outcomes = Wave3GConcreteOpeningWiringCm.groupOutcomes N n g ∧
      bits = rec.coins ++ tail ∧
      rec.rows.length ≤ count ∧
      (∀ y ∈ rec.rows, width y ≤ NarrowGroupedArchiveRateCm.physicalRoom N n) ∧
      NarrowGroupedStripChronologyCm.price rec ≤
        groupedStepCap N M n count u +
        LiveSharedPoolCm.price N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) 1
          (BitYBaseCalls.initCost N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2))
          (BitYBaseCalls.fee N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) + 60)
          (NarrowGroupedArchiveRateCm.physicalRoom N n) count u := by
  intro u hHdr cfg
  cases g with
  | none =>
    -- Address draw returned `.failed` or `.factor d safe`
    rw [GroupedAuxFairCm.group, Reader.execute_bind] at hRead
    cases hAddr : (FreshAddressTapeCm.reader N M).read bits with
    | none => simp [hAddr] at hRead
    | some pair =>
      obtain ⟨o, rest⟩ := pair
      rw [hAddr] at hRead
      have hNoRow : (AddressPoolCm.prepared n u o).2 = false ∧ rest = tail := by
        cases o with
        | failed =>
          simp only [Reader.read, Option.some.injEq, Prod.mk.injEq, true_and] at hRead
          exact ⟨rfl, hRead⟩
        | factor d safe =>
          simp only [Reader.read, Option.some.injEq, Prod.mk.injEq, true_and] at hRead
          exact ⟨rfl, hRead⟩
        | row a =>
          simp only [Reader.execute_bind] at hRead
          cases hP : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.words N n) count).read rest with
          | none => simp [hP] at hRead
          | some p2 => rw [hP] at hRead; simp [Reader.read] at hRead
      obtain ⟨hFalse, rfl⟩ := hNoRow
      obtain ⟨used, hSplit, hShort, hStop⟩ := AddressPoolCm.stop_exec n count u hAddr hFalse
      rw [← GroupedAuxPoolCm.addressed] at hStop
      have hPrep := preparePrice_mono_bound (N := N) (n := n) (M := M) u o used hShort
        (fun Q r hEq => by subst hEq; simp [AddressPoolCm.prepared] at hFalse)
      rw [hFalse] at hPrep
      let out := AddressPoolCm.bank (fun _ => []) (AddressPoolCm.prepared n u o).1 count []
      let room := width (AddressPoolCm.prepared n u o).1 + count + 1
      let receipt : NarrowGroupedStripChronologyCm.Receipt N M n count hHdr cfg :=
        ⟨[], [], .empty rfl, .nil, out, used, _, hStop, rfl, room,
          addressPool_stop_room_bound u count o⟩
      refine ⟨receipt, rfl, hSplit, Nat.zero_le _, by simp [receipt], ?_⟩
      unfold NarrowGroupedStripChronologyCm.price groupedStepCap FreshAuxPoolCm.saveFee
      dsimp only [receipt, out, room, hHdr, cfg]
      simp only [FreshAuxPoolCm.archive, AddressPoolCm.bank, List.length_nil, List.length_replicate]
      omega
  | some p =>
    obtain ⟨⟨Q, r⟩, xs⟩ := p
    obtain ⟨rest, hAddr, hDraws⟩ := GroupedAuxReachedLawCm.raw_row hRead
    have hQR := WideSetupArchiveWidthRateCm.accepted_addresses hM hAddr
    have hPool := GroupedAuxReachedLawCm.pool Q r count hDraws
    obtain ⟨hInit, middle, base, hQcall, hRcall, hBcall⟩ := FreshSeedMountCm.callbacks hBuilt Q r
    have hFit0 := WideSetupReplyBoundCm.replyFits hQcall hRcall hBcall
    have hRoomMono := NarrowGroupedArchiveRateCm.room_mono (n := n) hQR.1 hQR.2
    have hFit : SharedSlotTapeCm.ReplyFits N n Q r 1 (BitYBaseCalls.initCost N n Q r)
        (BitYBaseCalls.fee N n Q r + 60) u (NarrowGroupedArchiveRateCm.physicalRoom N n) :=
      fun w hw actual ran => (hFit0 w hw actual ran).trans hRoomMono
    obtain ⟨addrCoins, hSpA, hAddrShort, hMounted⟩ := AddressPoolCm.mounted_address n count u hAddr
    obtain ⟨poolCoins, replies, hSpP, hRel, hWidths, hFieldRun⟩ :=
      NarrowGroupArchiveWidthCm.pool_exec hInit hQcall hRcall hBcall hFit [] hPool
    have hExec : AddressPoolCm.block.Exec
        (GroupedAuxPoolCm.activated hHdr cfg count)
        (LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
          (LiveSharedPoolCm.archiveRows replies []))
        (addrCoins ++ poolCoins)
        (FreshAddressTapeCm.price N M + 1 +
          AddressPoolCm.preparePrice (FreshAddressTapeCm.answer (Outcome.row (Q, r) : Outcome N (ℕ × ℕ)))
            (AddressPoolCm.seed N n u) (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) true addrCoins + 1 +
          (3 + 1 + LiveSharedPoolCm.price N n Q r 1 (BitYBaseCalls.initCost N n Q r)
            (BitYBaseCalls.fee N n Q r + 60) (NarrowGroupedArchiveRateCm.physicalRoom N n) count u + 2)) := by
      let mid := AddressPoolCm.bank (Pair.setup [] [] [] (Compact.bin 1))
        (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) count []
      let blank := LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) count []
      have wipe := Block.clear_exec (.inl .second : LiveSharedPoolCm.Tape) (m := mid) (s := blank)
        (a := Compact.bin 1) rfl rfl (by
          rintro (port | (_ | b)) other
          · cases port <;> first | rfl | exact (other rfl).elim
          · rfl
          · cases b <;> rfl)
      have ahead := wipe.draw.seq hFieldRun
      rw [List.nil_append] at ahead
      have next := Draw.Block.choose_yes (D := stop) (cond := flag) rfl ahead
      rw [GroupedAuxPoolCm.addressed]
      exact hMounted.seq next
    have hSplit : bits = (addrCoins ++ poolCoins) ++ tail := by
      rw [hSpA, hSpP, List.append_assoc]
    have hPrep := preparePrice_mono_bound (N := N) (n := n) (M := M) u (.row (Q, r)) addrCoins hAddrShort
      (fun Q' r' hEq => by cases hEq; exact hQR)
    have hLenEq : replies.length = count :=
      hRel.length_eq.symm.trans (SharedRootDrawCm.pool_consumed hPool).2
    have hW : ∀ y ∈ replies, width y ≤ NarrowGroupedArchiveRateCm.physicalRoom N n := by
      intro y hy
      have hw := hWidths y hy
      simp only [LiveSharedPoolCm.entry, TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width] at hw
      omega
    have hArchLen := (archiveRows_length_bound replies _ hW).trans (by rw [hLenEq])
    let out := LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
      (LiveSharedPoolCm.archiveRows replies [])
    let room := width (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) +
      (LiveSharedPoolCm.archiveRows replies []).length + 1
    let receipt : NarrowGroupedStripChronologyCm.Receipt N M n count hHdr cfg :=
      ⟨xs.map (SharedRootDrawCm.result (N := N) (baseForm N n) Q r), replies, .live hRead,
        hRel, out, addrCoins ++ poolCoins, _, hExec, rfl, room,
        liveSharedPool_idle_room_bound u replies⟩
    refine ⟨receipt, rfl, hSplit, hLenEq.le, hW, ?_⟩
    unfold NarrowGroupedStripChronologyCm.price groupedStepCap FreshAuxPoolCm.saveFee
    dsimp only [receipt, out, room, Option.elim, hHdr, cfg]
    simp only [FreshAuxPoolCm.archive, LiveSharedPoolCm.idle, LiveSharedPoolCm.stored, List.length_replicate]
    change _ ≤ _
    have hPrep1 : AddressPoolCm.preparePrice (FreshAddressTapeCm.answer (Outcome.row (Q, r) : Outcome N (ℕ × ℕ)))
        (AddressPoolCm.seed N n u) (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) true addrCoins ≤ _ :=
      hPrep.1
    have hPrep2 : width (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) ≤ _ := hPrep.2
    omega

private theorem step_sum_le {α : Type} (stepCap : ℕ) (f : α → ℕ)
    (p0 s' : ℕ) (g0 : α) (gs' : List α) (k : ℕ)
    (h0 : p0 ≤ stepCap + f g0)
    (hs : s' ≤ k * (stepCap + (gs'.map f).foldr max 0)) :
    p0 + s' ≤ (k + 1) * (stepCap + ((g0 :: gs').map f).foldr max 0) := by
  simp only [List.map_cons, List.foldr_cons, Nat.succ_mul]
  have hL : f g0 ≤ max (f g0) ((gs'.map f).foldr max 0) := le_max_left _ _
  have hR : (gs'.map f).foldr max 0 ≤ max (f g0) ((gs'.map f).foldr max 0) := le_max_right _ _
  have hMul := Nat.mul_le_mul_left k (Nat.add_le_add_left hR stepCap)
  omega

section GroupedPoolReceiptsSection

attribute [local irreducible] groupedStepCap LiveSharedPoolCm.price

/-- Induction over `grps` consecutive grouped draws, assembling a list of `Receipt`s with
exact concatenated coins, exact `groupOutcomes`, and explicit work & width bounds. -/
theorem grouped_pool_receipts {N M n count grps : ℕ} [NeZero N] {built : T}
    (hBuilt : BitYBaseCalls.Coefficients N n built) (hM : M ≤ N)
    {bits tail : List Bool}
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    (hPool : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) grps).read bits =
      some (gs, tail)) :
    let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
    let hHdr := tape (ScanReader.buffer (FreshAddressTapeCm.header N M) [])
    let cfg := tape (AddressPoolCm.seed N n u)
    ∃ (xs : List (NarrowGroupedStripChronologyCm.Receipt N M n count hHdr cfg)),
      xs.length = grps ∧
      xs.flatMap NarrowGroupedStripChronologyCm.Receipt.outcomes =
        gs.flatMap (Wave3GConcreteOpeningWiringCm.groupOutcomes N n) ∧
      bits = xs.flatMap NarrowGroupedStripChronologyCm.Receipt.coins ++ tail ∧
      (xs.flatMap NarrowGroupedStripChronologyCm.Receipt.rows).length ≤ grps * count ∧
      (∀ y ∈ xs.flatMap NarrowGroupedStripChronologyCm.Receipt.rows,
        width y ≤ NarrowGroupedArchiveRateCm.physicalRoom N n) ∧
      (xs.map NarrowGroupedStripChronologyCm.price).sum ≤
        grps * (groupedStepCap N M n count u +
          (gs.map fun g => LiveSharedPoolCm.price N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) 1
            (BitYBaseCalls.initCost N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2))
            (BitYBaseCalls.fee N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) + 60)
            (NarrowGroupedArchiveRateCm.physicalRoom N n) count u).foldr max 0) := by
  intro u hHdr cfg
  induction grps generalizing bits gs with
  | zero =>
    have hEq : ([], bits) = (gs, tail) := Option.some.inj hPool
    cases hEq
    exact ⟨[], rfl, rfl, rfl, Nat.zero_le _, by simp, by simp⟩
  | succ k ih =>
    rw [FreshAuxPaidPoolCm.pool, Reader.execute_bind] at hPool
    cases h1 : (GroupedAuxFairCm.group N M n count).read bits with
    | none => simp [h1] at hPool
    | some p1 =>
      obtain ⟨g0, mid⟩ := p1
      rw [h1] at hPool
      simp only [Reader.execute_bind] at hPool
      cases h2 : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) k).read mid with
      | none => simp [h2] at hPool
      | some p2 =>
        obtain ⟨gs', rem⟩ := p2
        rw [h2] at hPool
        simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hPool
        obtain ⟨rfl, rfl⟩ := hPool
        obtain ⟨rec0, hOut0, hSp0, hLen0, hW0, hPr0⟩ := grouped_one_receipt hBuilt hM h1
        obtain ⟨xs', hL', hOut', hSp', hRL', hW', hPr'⟩ := ih h2
        refine ⟨rec0 :: xs', by simp [hL'], ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, hOut0, hOut']
        · rw [List.flatMap_cons, List.append_assoc, ← hSp', ← hSp0]
        · simp only [List.flatMap_cons, List.length_append, Nat.succ_mul]
          omega
        · intro y hy
          rcases List.mem_append.mp (by simpa only [List.flatMap_cons] using hy) with hy0 | hy'
          · exact hW0 y hy0
          · exact hW' y hy'
        · simp only [List.map_cons, List.sum_cons]
          exact step_sum_le (groupedStepCap N M n count u)
            (fun g => LiveSharedPoolCm.price N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) 1
              (BitYBaseCalls.initCost N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2))
              (BitYBaseCalls.fee N n (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) + 60)
              (NarrowGroupedArchiveRateCm.physicalRoom N n) count u)
            (NarrowGroupedStripChronologyCm.price rec0)
            (xs'.map NarrowGroupedStripChronologyCm.price).sum g0 gs' k hPr0 hPr'

end GroupedPoolReceiptsSection

/-! #### 4.2 Uniform `Rate 0` bound on `LiveSharedPoolCm.price` and `groupedStepCap` -/

theorem freshAddress_cap_and_price_rate {X : ℕ → Type}
    (M : Cost X) (hMle : ∀ᶠ N : ℕ in atTop, ∀ x : X N, M N x ≤ N) :
    Rate 0 (fun N x => FreshAddressTapeCm.cap N (M N x)) ∧
    Rate 0 (fun N x => FreshAddressTapeCm.price N (M N x)) := by
  have nBits : Rate (X := X) 0 (fun N _ => N.size) := Rate.bits
  have hBits : Rate 0 (fun N x => (M N x).size) :=
    nBits.mono (hMle.mono fun N h x => Nat.size_le_size (h x))
  have hdrW : Rate 0 (fun N x => width (FreshAddressTapeCm.header N (M N x))) :=
    width_pair_rate0 (width_num_rate0 nBits)
      (width_pair_rate0 (width_num_rate0 hBits)
        (width_pair_rate0 (width_num_rate0 (nBits.pow 3).size) (width_num_rate0 (nBits.pow 2).size)))
  have visRate : Rate 0 (fun N x => FreshAddressTapeCm.visit N (M N x)) := by
    unfold FreshAddressTapeCm.visit BitYAffine.cost BitYAffine.price
    have qRate := (Rate.c BitYAffine.C).left ((hBits.add (Rate.c 1)).pow 8)
    exact ((((((nBits.add hBits).add (nBits.pow 3)).add (nBits.pow 2)).add qRate).add
      (Rate.c 2)).pow BitYAffine.exponent).add (Rate.c 130)
  have capRate : Rate 0 (fun N x => FreshAddressTapeCm.cap N (M N x)) := by
    apply ((nBits.pow 4).add (nBits.pow 3)).mono
    exact hMle.mono fun N h x => PhysicalRationalBits.bitCap_bound (h x)
  have repRate : Rate 0 (fun N x => FreshAddressTapeCm.replyWidth N (M N x)) := by
    unfold FreshAddressTapeCm.replyWidth
    exact ((((Rate.c 4).left capRate).add ((Rate.c 8).left hBits)).add ((Rate.c 4).left nBits)).add (Rate.c 50)
  exact ⟨capRate, BitTape.Private.Observe.rate FreshAddressTapeCm.program hdrW visRate capRate repRate⟩

theorem liveSharedPool_price_rate {X : ℕ → Type}
    (n Q r W fields : Cost X) (u : ∀ N, X N → T)
    (hN : Rate 0 n)
    (hQle : ∀ᶠ N : ℕ in atTop, ∀ x : X N, Q N x ≤ N)
    (hrle : ∀ᶠ N : ℕ in atTop, ∀ x : X N, r N x ≤ N)
    (hW : Rate 0 W) (hU : Rate 0 (fun N x => width (u N x)))
    (hFields : Rate (13 / 100) fields) :
    Rate (13 / 100) (fun N x =>
      LiveSharedPoolCm.price N (n N x) (Q N x) (r N x) 1
        (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
        (BitYBaseCalls.fee N (n N x) (Q N x) (r N x) + 60) (W N x) (fields N x) (u N x)) := by
  have nBits : Rate (X := X) 0 (fun N _ => N.size) := Rate.bits
  have hQ : Rate 0 (fun N x => (Q N x).size) :=
    nBits.mono (hQle.mono fun N h x => Nat.size_le_size (h x))
  have hR : Rate 0 (fun N x => (r N x).size) :=
    nBits.mono (hrle.mono fun N h x => Nat.size_le_size (h x))
  have hNoiseBits : Rate (X := X) 0 (fun N _ => (SharedRootDrawCm.noise N).size) := by
    apply (nBits.add (Rate.c 1)).mono
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hpos _
    have one : (1 : ℝ) ≤ N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr hpos)
    have ceil : ⌈Real.sqrt (N.size : ℝ)⌉₊ ≤ N.size := Nat.ceil_le.mpr
      (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ one (by decide : (2 : ℕ) ≠ 0)⟩)
    simpa only [SharedRootDrawCm.noise, AuxiliaryPrintedScales.noise, Nat.size_pow] using
      Nat.add_le_add_right ceil 1
  have headValW : Rate 0 (fun N x => width (BitYSetup.Field.headValue (Q N x) (r N x))) := by
    unfold BitYSetup.Field.headValue BitYSetup.Field.Guard.pass
    exact width_pair_rate0 (Rate.c (width (.tag 1)))
      (width_pair_rate0 (width_pair_rate0 (width_num_rate0 hQ) (width_num_rate0 hR)) (Rate.c (width .nil)))
  have hdrW : Rate 0 (fun N x => width (SharedSlotTapeCm.header N (n N x) (Q N x) (r N x) (u N x))) := by
    unfold SharedSlotTapeCm.header BitYGaussian.settings
    have settingsW := width_pair_rate0 (width_pair_rate0 (width_num_rate0 hNoiseBits) (width_num_rate0 nBits.size))
      (width_num_rate0 (nBits.pow 24).size)
    exact width_pair_rate0 settingsW
      (width_pair_rate0 (width_num_rate0 (hN.add (Rate.c 2)).size)
        (width_pair_rate0 (width_num_rate0 nBits)
          (width_pair_rate0 (width_num_rate0 hN.size) (width_pair_rate0 hU headValW))))
  have vecFee : Rate 0 (fun N x =>
      BitYGaussian.vectorFee (SharedRootDrawCm.noise N) N.size (n N x + 2)) := by
    unfold BitYGaussian.vectorFee BitYGaussian.each BitYGaussian.scalarFee BitYGaussian.per BitYGaussian.trialFee
    have tFee := ((hNoiseBits.add nBits).add (Rate.c 2)).pow (BitYSeed.exp BitYGaussian.uniform)
    have kRate := nBits.pow 24
    have sFee := (kRate.left ((tFee.add ((Rate.c 15).left kRate.size)).add (Rate.c 90))).add (Rate.c 15)
    exact ((hN.add (Rate.c 2)).left ((sFee.add ((Rate.c 15).left (hN.add (Rate.c 2)).size)).add (Rate.c 105))).add (Rate.c 15)
  have chargeRate : Rate 0 (fun N x =>
      BitYSetup.Field.charge N (n N x) (Q N x) (r N x) 1
        (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
        (BitYBaseCalls.fee N (n N x) (Q N x) (r N x) + 60)
        (allBits N (n N x) (Q N x) (r N x) (SharedRootDrawCm.noise N))) := by
    obtain ⟨p1, hp1⟩ := BitYSetup.Field.uniform
    obtain ⟨p2, hp2⟩ := BitYBaseCalls.total p1
    have baseW : Rate 0 (fun N x => N.size + n N x + N.size + (SharedRootDrawCm.noise N).size) :=
      ((nBits.add hN).add nBits).add hNoiseBits
    apply ((baseW.add (Rate.c 2)).pow p2).mono
    filter_upwards [hQle, hrle] with N hQ' hR'
    intro x
    let rec1 : BitYSetup.Field.Record :=
      ⟨N, n N x, N, SharedRootDrawCm.noise N, Q N x, r N x, 1,
        BitYBaseCalls.initCost N (n N x) (Q N x) (r N x),
        BitYBaseCalls.fee N (n N x) (Q N x) (r N x) + 60, hQ' x, hR' x⟩
    have c1 : BitYSetup.Field.fee rec1 ≤ (BitYSetup.Field.size rec1 + 2) ^ p1 :=
      (Nat.le_add_right _ _).trans (hp1 rec1)
    exact c1.trans (hp2 rec1)
  have visRate : Rate 0 (fun N x =>
      SharedSlotTapeCm.visit N (n N x) (Q N x) (r N x) 1
        (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
        (BitYBaseCalls.fee N (n N x) (Q N x) (r N x) + 60)) :=
    (vecFee.add chargeRate).add (Rate.c 100)
  have slotBitsRate : Rate 0 (fun N x => SharedRootDrawCm.slotBits N (n N x)) := by
    unfold SharedRootDrawCm.slotBits BitYGaussian.cap RoughDyadicCoefficientCursor.rankWidth
      DyadicCoefficientDraw.bits FiniteGaussianCost.radius
    have rBits' : Rate (X := X) 0 (fun N _ => (2 * (SharedRootDrawCm.noise N * N.size ^ 10)).size) := by
      apply ((hNoiseBits.add (nBits.pow 10).size).add (Rate.c 2)).mono
      exact Eventually.of_forall fun N _ => by
        have h1 := BitYArithmetic.size_mul 2 (SharedRootDrawCm.noise N * N.size ^ 10)
        have h2 := BitYArithmetic.size_mul (SharedRootDrawCm.noise N) (N.size ^ 10)
        have h3 : (2 : ℕ).size = 2 := by decide
        omega
    exact (hN.add (Rate.c 2)).left ((nBits.pow 24).left (rBits'.add ((Rate.c 16).left (nBits.pow 12))))
  have slotPrice := BitTape.Private.Observe.rate SharedSlotTapeCm.program hdrW visRate slotBitsRate hW
  have bufW : Rate 0 (fun N x =>
      (tape (ScanReader.buffer (SharedSlotTapeCm.header N (n N x) (Q N x) (r N x) (u N x)) [])).length) := by
    simp only [TreeIO.tape_len, ScanReader.buffer, List.reverse_nil, TreeIO.pair_width]
    exact ((Rate.c (width (.bits []))).add hdrW).add (Rate.c 1)
  have hLap : Rate 0 (fun N x =>
      LiveSharedPoolCm.lapLimit (SharedSlotTapeCm.header N (n N x) (Q N x) (r N x) (u N x))
        (W N x) (SharedRootDrawCm.slotBits N (n N x))
        (SharedSlotTapeCm.price N (n N x) (Q N x) (r N x) 1
          (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
          (BitYBaseCalls.fee N (n N x) (Q N x) (r N x) + 60) (W N x) (u N x))) := by
    unfold LiveSharedPoolCm.lapLimit SharedSlotTapeCm.price
    exact (((((Rate.c 3).left bufW).add ((Rate.c 2).left hW)).add slotBitsRate).add slotPrice).add (Rate.c 30)
  unfold LiveSharedPoolCm.price
  exact (hFields.right hLap).add ((Rate.c 1).widen (by norm_num))

theorem groupedStepCap_rate {X : ℕ → Type}
    (M n fields : Cost X)
    (hMle : ∀ᶠ N : ℕ in atTop, ∀ x : X N, M N x ≤ N)
    (hN : Rate 0 n) (hFields : Rate (13 / 100) fields) :
    Rate (13 / 100) (fun N x =>
      groupedStepCap N (M N x) (n N x) (fields N x)
        (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x))) := by
  have hMbits : Rate 0 (fun N x => (M N x).size) :=
    Rate.bits.mono (hMle.mono fun N h x => Nat.size_le_size (h x))
  have hSeedW : Rate 0 (fun N x => width (AddressPoolCm.seed N (n N x)
      (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x)))) := by
    have hP := WideActualFreshSetupGeometryCm.rate hN hMbits
    exact hP.mono (Eventually.of_forall fun N x => by
      have h1 : AddressPoolCm.seed N (n N x)
          (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x)) =
          (FreshSetupPacketCm.payload N (n N x) (M N x) 1
            (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x))).right.left := rfl
      rw [h1]
      exact (width_left_le _).trans (width_right_le _))
  have hU : Rate 0 (fun N x => width (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x))) :=
    hSeedW.mono (Eventually.of_forall fun N x => by
      have h2 : WideActualFreshSetupGeometryCm.closure N (n N x) (M N x) =
          (AddressPoolCm.seed N (n N x)
            (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x))).right.right.right.right := rfl
      rw [h2]
      exact (width_right_le _).trans ((width_right_le _).trans ((width_right_le _).trans
        (width_right_le _))))
  have hHdrW : Rate 0 (fun N x => (tape (ScanReader.buffer (FreshAddressTapeCm.header N (M N x)) [])).length) := by
    have hP := WideActualFreshSetupGeometryCm.rate hN hMbits
    exact hP.mono (Eventually.of_forall fun N x => by
      rw [TreeIO.tape_len]
      have h1 : ScanReader.buffer (FreshAddressTapeCm.header N (M N x)) [] =
          (FreshSetupPacketCm.payload N (n N x) (M N x) 1
            (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x))).left := rfl
      rw [h1]
      exact width_left_le _)
  have hSlen : Rate 0 (fun N x => (tape (AddressPoolCm.seed N (n N x)
      (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x)))).length) := by
    simpa only [TreeIO.tape_len] using hSeedW
  have ⟨hAddrCap, hAddrPrice⟩ := freshAddress_cap_and_price_rate M hMle
  have hRoomR : Rate 0 (fun N x => NarrowGroupedArchiveRateCm.physicalRoom N (n N x)) :=
    NarrowGroupedArchiveRateCm.room_rate _ hN
  have hPoolN : Rate (13 / 100) (fun N x =>
      LiveSharedPoolCm.price N (n N x) N N 1
        (BitYBaseCalls.initCost N (n N x) N N)
        (BitYBaseCalls.fee N (n N x) N N + 60)
        (NarrowGroupedArchiveRateCm.physicalRoom N (n N x)) (fields N x)
        (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x))) :=
    liveSharedPool_price_rate n (fun N _ => N) (fun N _ => N) _ fields _
      hN (Eventually.of_forall fun _ _ => le_rfl) (Eventually.of_forall fun _ _ => le_rfl)
      hRoomR hU hFields
  have haCap : Rate (X := X) 0 (fun N _ => 8 * N.size + 60) :=
    ((Rate.c 8).left Rate.bits).add (Rate.c 60)
  have hpCap : Rate 0 (fun N x =>
      width (AddressPoolCm.seed N (n N x)
        (WideActualFreshSetupGeometryCm.closure N (n N x) (M N x))) + 8 * N.size + 60) :=
    (hSeedW.add ((Rate.c 8).left Rate.bits)).add (Rate.c 60)
  have hPrep := (((((hAddrCap.add (Rate.c 3)).add (((Rate.c 2).left haCap).add (Rate.c 2))).add (Rate.c 3)).add
    ((((haCap.add hSeedW).add hpCap).add (Rate.c 93)).pow (TreeIO.each AddressPoolCm.layout).choose)).add (Rate.c 10))
  have hRoom := (((hpCap.widen (by norm_num)).add (hFields.right (hRoomR.add (Rate.c 2)))).add
    hFields).add ((Rate.c 20).widen (by norm_num))
  have hLoad := (((((((Rate.c 3).left hHdrW).add (Rate.c 5)).add
    (((Rate.c 3).left hSlen).add (Rate.c 4))).add (Rate.c 1)).widen (by norm_num)).add
    (((Rate.c 3).left hFields).add ((Rate.c 4).widen (by norm_num)))).add ((Rate.c 3).widen (by norm_num))
  have hSave := ((((Rate.c 2).left (hFields.right (hRoomR.add (Rate.c 2)))).add
    ((Rate.c 3).widen (by norm_num))).add (hRoom.add ((Rate.c 1).widen (by norm_num)))).add
    ((Rate.c 2).widen (by norm_num))
  have hPaid := (((((hAddrPrice.add (Rate.c 1)).add hPrep).add (Rate.c 1)).widen (by norm_num)).add
    (((Rate.c 4).widen (by norm_num)).add ((hPoolN.add ((Rate.c 10).widen (by norm_num))).add
      ((Rate.c 2).widen (by norm_num)))))
  apply (((hLoad.add ((Rate.c 1).widen (by norm_num))).add hPaid).add
    (((Rate.c 1).widen (by norm_num)).add (hSave.add ((Rate.c 20).widen (by norm_num))))).mono
  exact Eventually.of_forall fun N x => by
    unfold groupedStepCap GroupedAuxPoolCm.loadFee FreshAuxPoolCm.loadFee FreshAuxPoolCm.saveFee
    simp only [List.length_replicate, LiveSharedPoolCm.price]
    omega

/-! #### 4.3 Port-Wiring and `h : History`-Independence Lemmas -/

section Stage1Wiring

open private publicOrPrivate from CofinalWinningDriverCm

theorem afterPriv_eq_bank (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell) :
    overlay privateLink (firstStart start) outPriv =
      PrivateThenSetupCm.bank outPriv (fun _ => []) := by
  funext i
  rcases i with (p | s)
  · exact overlay_at privateLink _ _ (i := p) rfl
  · rw [overlay_off privateLink _ _ rfl]
    change firstStart start (.inr s) = []
    change searchStart start (CofinalWinningDriverCm.mainPort (.inl (.inl (.inl (.inl (.inl (.inr s))))))) = []
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    have off : ¬ ∃ p, CofinalWinningDriverCm.mainCompact p =
        .inl (.inl (.inl (.inl (.inl (.inr s))))) := by rintro ⟨_, h⟩; cases h
    rw [dite_eq_right off]
    rfl

theorem setupLink_get_afterPriv_general (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    (q : ProbePlanNumbersCm.Query) (padding : ℕ)
    (hComp : ∀ c, outPriv (PlannedPrivateEntryCm.compactPort c) =
      ScheduledNativeClockCm.source q.N (PlannedCompactSetupCm.index q padding) c) :
    setupLink.get (overlay privateLink (firstStart start) outPriv) =
      ScheduledCompactSetupCm.begin q padding := by
  rw [afterPriv_eq_bank]
  funext i
  change PrivateThenSetupCm.bank outPriv (fun _ => []) (PrivateThenSetupCm.setupPort i) = _
  rcases i with (((c | f) | m) | (s | e))
  · exact hComp c
  · rcases f with (_ | (_ | p)) <;> first | rfl | (cases p <;> rfl)
  · cases m <;> rfl
  · cases s; rfl
  · cases e <;> rfl

theorem setupLink_get_afterPriv
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : Parameters) (margin : ℚ) (padding k : ℕ)
    (hk : k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding)
    (pos : 0 < u * v) (seed : KalaiClassLaw.Reduced (u * v))
    (h : CofinalPrivateHistoryPlanCm.History) :
    let start := CofinalOversampleProductionObservedCm.source privateRates k pos
    let outPriv := CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos seed h
    setupLink.get (overlay privateLink (firstStart start) outPriv) =
      ScheduledCompactSetupCm.begin (splitQuery column privateRates margin (u * v) pos) padding := by
  intro start outPriv
  apply setupLink_get_afterPriv_general start outPriv
  intro c
  have hComp := Wave3GConcretePrivateSourceCm.privateOut_compact column privateRates margin k pos seed h c
  have hQidx : PlannedCompactSetupCm.index (splitQuery column privateRates margin (u * v) pos) padding = k := by
    rw [hk]
    exact congrArg (fun t => EnumeratedScheduleCm.index t padding)
      (CofinalSplitPrivateColumnPlanCm.mounted_plan column privateRates margin (u * v) pos)
  have hQN : (splitQuery column privateRates margin (u * v) pos).N = u * v := rfl
  dsimp only [outPriv]
  rw [hComp, hQidx, hQN]
  unfold CofinalOversampleProductionObservedCm.source CofinalHistoryWinningLandingCm.source
    CofinalClockedBoundedCm.input ScheduledNativeClockCm.source
  rw [ScheduledNativeClockCm.generator_index]
  rfl

theorem afterFirst_eq_bank (start : Store Compact.Stack Cell)
    (outFirst : Store PrivateThenSetupCm.Tape Cell) :
    overlay front (groupedStart start) outFirst =
      GroupedAuxAfterMainCm.bank outFirst := by
  funext i
  rcases i with ((m | a) | e)
  · exact overlay_at front _ _ (i := m) rfl
  · have off : front.fromSlot (.inl (.inr a)) = none := by
      apply injection_off; rintro j h; cases h
    rw [overlay_off front _ _ off]
    change searchStart start (CofinalWinningDriverCm.mainPort (.inl (.inl (.inl (.inl (.inr a)))))) = []
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    have noC : ¬ ∃ p, CofinalWinningDriverCm.mainCompact p =
        .inl (.inl (.inl (.inl (.inr a)))) := by rintro ⟨_, h⟩; cases h
    rw [dite_eq_right noC]; rfl
  · have off : front.fromSlot (.inr e) = none := by
      apply injection_off; rintro j h; cases h
    rw [overlay_off front _ _ off]
    change searchStart start (CofinalWinningDriverCm.mainPort (.inl (.inl (.inl (.inr e))))) = []
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    have noC : ¬ ∃ p, CofinalWinningDriverCm.mainCompact p =
        .inl (.inl (.inl (.inr e))) := by rintro ⟨_, h⟩; cases h
    rw [dite_eq_right noC]; rfl

theorem afterGrouped_eq_bank (start : Store Compact.Stack Cell)
    (outGrouped : Store GroupedAuxAfterMainCm.Tape Cell) :
    overlay oldLink (preludeStart start) outGrouped =
      CofinalGroupedAndWideCm.bank outGrouped := by
  funext i
  rcases i with (b | w)
  · exact overlay_at oldLink _ _ (i := b) rfl
  · have off : oldLink.fromSlot (.inr w) = none := by
      apply injection_off; rintro j h; cases h
    rw [overlay_off oldLink _ _ off]
    change searchStart start (CofinalWinningDriverCm.mainPort (.inl (.inl (.inr w)))) = []
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    have noC : ¬ ∃ p, CofinalWinningDriverCm.mainCompact p =
        .inl (.inl (.inr w)) := by rintro ⟨_, h⟩; cases h
    rw [dite_eq_right noC]; rfl

theorem beforeMain_eq_residentBank (start : Store Compact.Stack Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell) :
    overlay link (mainStart start) outPrelude =
      CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [] := by
  funext i
  rcases i with ((c | q) | (b | p))
  · exact overlay_at link _ _ (i := c) rfl
  · have off : link.fromSlot (.inl (.inr q)) = none := by
      apply injection_off; rintro j h; cases h
    rw [overlay_off link _ _ off]
    change searchStart start (CofinalWinningDriverCm.mainPort (.inl (.inr q))) =
      CofinalMainSignedContextCm.blankQueue [] q
    have noC : ¬ ∃ r, CofinalWinningDriverCm.mainCompact r = .inl (.inr q) := by rintro ⟨_, h⟩; cases h
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    rw [dite_eq_right noC]
    rcases q with (r | u)
    · cases r <;> rfl
    · cases u; rfl
  · have off : link.fromSlot (.inr (.inl b)) = none := by
      apply injection_off; rintro j h; cases h
    rw [overlay_off link _ _ off]
    have noC : ¬ ∃ r, CofinalWinningDriverCm.mainCompact r = .inr (.inl b) := by rintro ⟨_, h⟩; cases h
    cases b with
    | key =>
      change searchStart start (CofinalWinningDriverCm.mainPort (.inr (.inl .key))) = []
      unfold CofinalWinningDriverCm.mainPort publicOrPrivate
      rw [dite_eq_right noC]; rfl
    | bounds =>
      change searchStart start (CofinalWinningDriverCm.mainPort (.inr (.inl .bounds))) = []
      unfold CofinalWinningDriverCm.mainPort publicOrPrivate
      rw [dite_eq_right noC]; rfl
  · have off : link.fromSlot (.inr (.inr p)) = none := by
      apply injection_off; rintro j h; cases h
    rw [overlay_off link _ _ off]
    change searchStart start (CofinalWinningDriverCm.mainPort (.inr (.inr p))) = Pair.setup [] [] [] [] p
    have noC : ¬ ∃ r, CofinalWinningDriverCm.mainCompact r = .inr (.inr p) := by rintro ⟨_, h⟩; cases h
    unfold CofinalWinningDriverCm.mainPort publicOrPrivate
    rw [dite_eq_right noC]
    cases p <;> rfl

theorem compact_bin_nonempty {n : ℕ} (pos : 0 < n) : Compact.bin n ≠ [] := by
  intro h
  have h1 := BitTape.Compact.bin_len n
  rw [h, List.length_nil] at h1
  have h2 : 0 < n.size := Nat.size_pos.mpr pos
  omega

theorem tape_nonempty (t : T) : tape t ≠ [] := by
  intro h
  have h1 := TreeIO.tape_len t
  rw [h, List.length_nil] at h1
  cases t with
  | nil => simp [TreeIO.nil_width] at h1
  | pair a b => rw [TreeIO.pair_width] at h1; omega

theorem splitGrouped_same_start (savedTree : T) (p : CofinalAuxInputCm.Plan) (j f : ℕ)
    (m : Store PrivateThenSetupCm.Tape Cell)
    (read : m FreshAuxAfterMainCm.saved = tape savedTree)
    (hx : m (FreshAuxAfterMainCm.original .x) = Compact.bin p.N)
    (hj : m (FreshAuxAfterMainCm.original .j) = Compact.bin j)
    (hf : m (FreshAuxAfterMainCm.original .f) = Compact.bin f) :
    aux.get (GroupedAuxAfterMainCm.bank m) = splitGroupedStart savedTree p j f := by
  funext i
  change GroupedAuxAfterMainCm.bank m (GroupedAuxAfterMainCm.entryPort i) = _
  rcases i with ((((p' | q') | (r' | s')) | (((c | f') | m') | e')) | (cnt | scr))
  · cases p'
    · exact read
    all_goals rfl
  · cases q' <;> rfl
  · cases r' <;> rfl
  · cases s' <;> rfl
  · cases c
    · exact hx
    · exact hj
    · exact hf
    · rfl
    · rfl
    · rfl
  · rcases f' with (_ | (_ | p'')) <;> first | rfl | (cases p'' <;> rfl)
  · cases m' <;> rfl
  · cases e' <;> rfl
  · rfl
  · cases scr <;> rfl

theorem privateOut_ledger_eq
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (pos : 0 < u * v) (seed : KalaiClassLaw.Reduced (u * v))
    (h : CofinalPrivateHistoryPlanCm.History) :
    CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos seed h
        (CofinalMainSignedMountCm.capPrivate (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream
        (h.rows.take (PrivateOversamplePortsCm.ceiling (privateQuery privateRates (u * v) pos)))).reverse := by
  unfold CofinalOversampleProductionObservedCm.privateOut NumericPrivateOversamplePaidHistoryCm.result
    NumericPrivateOversampleEntryCm.output NumericPrivateOversampleEntryCm.archiveBank
    CofinalMainSignedMountCm.capPrivate
  cases h.last <;> rfl

/-- Nonemptiness of `column.descending` from `room.valid` and `room.encoded`. -/
theorem descending_nonempty {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (descEq : column.descending = room.parameters.descending) :
    ∃ head rest, column.descending = head :: rest := by
  rw [descEq]
  have hChainNe : room.chain ≠ [] := by
    intro hNil
    have hv := room.valid
    rw [hNil, List.map_nil] at hv
    unfold CoppersmithUnaryPeeling.PeelingChainValidAt at hv
    have hLow : (room.narrow : ℝ) < 103 / 100 := by
      linarith [room.wider, room.commonCap]
    linarith [hv]
  have hLen := room.encoded.length_eq
  rw [List.length_reverse] at hLen
  cases hd : room.parameters.descending with
  | nil =>
    rw [hd, List.length_nil] at hLen
    exact (hChainNe (List.eq_nil_of_length_eq_zero hLen)).elim
  | cons head rest => exact ⟨head, rest, rfl⟩

end Stage1Wiring

/-! #### 4.35 Determinism of `Draw.Block.Exec` and Canonical Main Execution -/

private def iterDrawStep {I Γ Q : Type} (P : Draw.Rule I Γ Q) (w : Stream) :
    ℕ → (Q × Store I Γ × ℕ) → (Q × Store I Γ × ℕ)
  | 0, st => st
  | t + 1, (q, m, k) =>
    let res := Draw.step P q m (w k)
    iterDrawStep P w t (res.1, res.2.1, k + res.2.2.length)

private theorem iterDrawStep_add {I Γ Q : Type} (P : Draw.Rule I Γ Q) (w : Stream)
    (a b : ℕ) (st : Q × Store I Γ × ℕ) :
    iterDrawStep P w (a + b) st = iterDrawStep P w b (iterDrawStep P w a st) := by
  induction a generalizing st with
  | zero => simp [iterDrawStep]
  | succ a ih =>
    rw [Nat.succ_add]
    rcases st with ⟨q, m, k⟩
    simp only [iterDrawStep]
    exact ih _

private theorem iterDrawStep_stopped {I Γ Q : Type} {P : Draw.Rule I Γ Q} {done : Q}
    (hStop : Draw.Stopped P done) (w : Stream) (t : ℕ) (s : Store I Γ) (k : ℕ) :
    iterDrawStep P w t (done, s, k) = (done, s, k) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [iterDrawStep, Draw.step, hStop (peek s), Draw.idle, Draw.pureStep,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
    have hUpd : BitTape.update (fun _ => Cmd.stay) s = s := by
      funext i; simp [BitTape.update, Cmd.act]
    rw [hUpd]
    exact ih

private theorem covers_getElem {w : Stream} {k : ℕ} {bs : List Bool}
    (h : Draw.Covers w k bs) :
    ∀ i (hi : i < bs.length), w (k + i) = bs[i]'hi := by
  induction bs generalizing k with
  | nil => intro i hi; cases hi
  | cons b bs ih =>
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero, List.getElem_cons_zero] using h.1
    | succ i =>
      have hi' : i < bs.length := by simpa only [List.length_cons] using Nat.lt_of_succ_lt_succ hi
      have := ih h.2 i hi'
      simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem_cons_succ] using this

private theorem runs_iterDrawStep {I Γ Q : Type} {P : Draw.Rule I Γ Q}
    {q r : Q} {m s : Store I Γ} {bs : List Bool} {n : ℕ}
    (hRun : Draw.Runs P q m r s bs n) (w : Stream) (k : ℕ)
    (hCov : Draw.Covers w k bs) :
    ∃ t, iterDrawStep P w t (q, m, k) = (r, s, k + bs.length) := by
  induction hRun generalizing k with
  | refl q m => exact ⟨0, by simp [iterDrawStep]⟩
  | @single q m r s bs b hEq =>
    refine ⟨1, ?_⟩
    simp only [iterDrawStep]
    have hStepEq : Draw.step P q m (w k) = (r, s, bs) := by
      rw [← hEq]
      unfold Draw.step
      by_cases hReq : (P q (peek m)).1 = true
      · have hBs : bs = [b] := by
          have := congrArg (fun x => x.2.2) hEq
          simpa only [Draw.step, hReq, ↓reduceIte] using this.symm
        have hBk : w k = b := by
          have := covers_getElem hCov 0 (by rw [hBs]; simp)
          simpa only [Nat.add_zero, hBs, List.getElem_cons_zero] using this
        rw [hBk]
      · simp only [hReq, Bool.false_eq_true, ↓reduceIte]
    rw [hStepEq]
  | @trans q m r s t u a b bs cs x y ihx ihy =>
    obtain ⟨hCov1, hCov2⟩ := Draw.covers_append.mp hCov
    obtain ⟨t1, ht1⟩ := ihx k hCov1
    obtain ⟨t2, ht2⟩ := ihy (k + bs.length) hCov2
    refine ⟨t1 + t2, ?_⟩
    rw [iterDrawStep_add, ht1, ht2, List.length_append, Nat.add_assoc]
  | mono _ _ ih => exact ih k hCov

private theorem covers_eq_of_length_eq {w : Stream} {k : ℕ} {bs cs : List Bool}
    (h1 : Draw.Covers w k bs) (h2 : Draw.Covers w k cs) (hlen : bs.length = cs.length) :
    bs = cs := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  rw [← covers_getElem h1 i hi1, ← covers_getElem h2 i hi2]

/-- Determinism of `Draw.Block.Exec` on a common fair stream `w`. -/
theorem draw_exec_unique {I : Type} {P : Draw.Block I} {m s1 s2 : Store I Cell}
    {c1 c2 : List Bool} {w1 w2 : ℕ} {w : Stream}
    (h1 : P.Exec m s1 c1 w1) (h2 : P.Exec m s2 c2 w2)
    (hc1 : Draw.Covers w 0 c1) (hc2 : Draw.Covers w 0 c2) :
    s1 = s2 ∧ c1 = c2 := by
  obtain ⟨t1, ht1⟩ := runs_iterDrawStep h1 w 0 hc1
  obtain ⟨t2, ht2⟩ := runs_iterDrawStep h2 w 0 hc2
  let t := max t1 t2
  have hL : iterDrawStep P.rule w t (P.start, Block.fill P.Aux m, 0) =
      (P.done, Block.fill P.Aux s1, c1.length) := by
    have hsplit : t = t1 + (t - t1) := (Nat.add_sub_of_le (le_max_left t1 t2)).symm
    rw [hsplit, iterDrawStep_add, ht1, Nat.zero_add, iterDrawStep_stopped P.stopped]
  have hR : iterDrawStep P.rule w t (P.start, Block.fill P.Aux m, 0) =
      (P.done, Block.fill P.Aux s2, c2.length) := by
    have hsplit : t = t2 + (t - t2) := (Nat.add_sub_of_le (le_max_right t1 t2)).symm
    rw [hsplit, iterDrawStep_add, ht2, Nat.zero_add, iterDrawStep_stopped P.stopped]
  have hEq := hL.symm.trans hR
  have hFillEq : Block.fill P.Aux s1 = Block.fill P.Aux s2 := congrArg (fun x => x.2.1) hEq
  have hLenEq : c1.length = c2.length := congrArg (fun x => x.2.2) hEq
  have hStoreEq : s1 = s2 := by
    funext i
    have := congrFun hFillEq (.inl i)
    exact this
  exact ⟨hStoreEq, covers_eq_of_length_eq hc1 hc2 hLenEq⟩


end Wave3GConcreteGoldenStage1Cm
