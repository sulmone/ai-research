/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampledWideFirstCoreCm
public import CofinalOversampleProductionObservedCm
public import CofinalWideFirstCompletionCutCm
public import CofinalRealizedNativeCRTReceiptCm
public import CompactCandidateGuardBillCm
public import Wave3GActualStoreCm
public import Wave3GConcretePublicBudgetRoomCm
public import Wave3GConcretePrivateSourceCm
public import Wave3GGoldenWholeRunCm
public import ReachedNarrowDriverCm
public import BitTapeDrawSweep
public import BitTapeSweep
public import Batteries.Tactic.OpenPrivate
import all BitTapeDrawSweep
import all BitTapeSweep
import all CompactCandidateGuardCm
import all CofinalNativeCoreCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all CofinalClockedGuardCm
import all CofinalOversampledWideFirstCoreCm
import all CompactCandidateBitsCm
import all CompactCheckedEpilogueCm
import all CompactFinalCheckCm
import all CofinalWinningDriverCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteRunsFromLandingCm

open BitTape
open ExpandedRadixRecoveryCm (overlay)
open CofinalWinningDriverCm (Tape Aux keepPublic canContinue)
open CofinalNativePrivateLandingCm (Cut)
open CofinalWideFirstCompletionCutCm (Continued)
open CofinalPublicWinningTailCm (Landing Full)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open private main remember from CompactCandidateGuardCm
open private idle from CofinalNativeCoreCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 178000

/-! ### 1. Forward `Cut` continuation lemmas -/

theorem continue_final {I : Type} (P : Draw.Block I) (out : Store I Cell) :
    Continued (Cut.final P out) (Block.fill P.Aux out) [] 0 :=
  Draw.Runs.refl _ _

theorem continue_sub {I J : Type} [Fintype I] {P : Draw.Block I} {c : Cut P}
    {outP : Store (I ⊕ P.Aux) Cell} {coins : List Bool} {work : ℕ}
    (wire : Link I J) (start : Store J Cell) (ran : Continued c outP coins work) :
    ∃ outSub, Continued (c.sub wire start) outSub coins work ∧
      (fun j => outSub (Sum.inl j)) = overlay wire start (fun i => outP (Sum.inl i)) := by
  let base := Block.fill (wire.drawSub P).Aux start
  refine ⟨(wire.extend P.Aux).ports.put base outP,
    Draw.Runs.wire ran (wire.extend P.Aux).ports base, ?_⟩
  funext j
  change (wire.extend P.Aux).ports.put base outP (Sum.inl j) =
    overlay wire start (fun i => outP (Sum.inl i)) j
  cases h : wire.fromSlot j with
  | none =>
    simp [Ports.put, Link.ports, Link.extend, overlay, h, base, Block.fill]
  | some i =>
    simp [Ports.put, Link.ports, Link.extend, overlay, h]

theorem continue_left {I : Type} {P D : Draw.Block I} {c : Cut P}
    {outP : Store (I ⊕ P.Aux) Cell} {endD : Store I Cell}
    {c1 c2 : List Bool} {w1 w2 : ℕ}
    (ran : Continued c outP c1 w1) (next : D.Exec (fun i => outP (Sum.inl i)) endD c2 w2) :
    ∃ outSeq, Continued (c.left D) outSeq (c1 ++ c2) (w1 + 1 + w2) ∧
      (fun i => outSeq (Sum.inl i)) = endD := by
  let l : Ports (I ⊕ P.Aux) (I ⊕ (P.Aux ⊕ D.Aux)) := Block.left
  let r : Ports (I ⊕ D.Aux) (I ⊕ (P.Aux ⊕ D.Aux)) := Block.right
  have hfront := Draw.Runs.wire ran l (fun _ => [])
  have hback := Draw.Runs.wire next r (l.put (fun _ => []) outP)
  have hmid : r.put (l.put (fun _ => []) outP) (Block.fill D.Aux (fun i => outP (Sum.inl i))) =
      l.put (fun _ => []) outP := by
    funext x
    rcases x with (i | (a | b)) <;> rfl
  rw [hmid] at hback
  exact ⟨_, hfront.follow (Draw.wire_stopped l P.stopped) hback, rfl⟩

private theorem lift_chain_right {I Q R : Type} [DecidableEq Q]
    (P : Draw.Rule I Cell Q) (last : Q) (D : Draw.Rule I Cell R) (first : R)
    {a b : R} {m s : Store I Cell} {u : List Bool} {n : ℕ}
    (ran : Draw.Runs D a m b s u n) :
    Draw.Runs (Draw.chain P last D first) (Sum.inr a) m (Sum.inr b) s u n := by
  induction ran with
  | refl => exact .refl _ _
  | @single q0 m0 r0 t0 bits coin hstep =>
    exact .single coin (by
      change (let o := Draw.step D q0 m0 coin; (Sum.inr o.1, o.2.1, o.2.2)) = _
      rw [hstep])
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | mono _ hle ih => exact ih.mono hle

theorem continue_right {I : Type} {D : Draw.Block I} (P : Draw.Block I) {c : Cut D}
    {outD : Store (I ⊕ D.Aux) Cell} {coins : List Bool} {work : ℕ}
    (ran : Continued c outD coins work) :
    ∃ outSeq, Continued (c.right P) outSeq coins work ∧
      (fun i => outSeq (Sum.inl i)) = (fun i => outD (Sum.inl i)) := by
  let l : Ports (I ⊕ P.Aux) (I ⊕ (P.Aux ⊕ D.Aux)) := Block.left
  let r : Ports (I ⊕ D.Aux) (I ⊕ (P.Aux ⊕ D.Aux)) := Block.right
  refine ⟨r.put (fun _ => []) outD, ?_, rfl⟩
  exact lift_chain_right (Draw.wire l P.rule) P.done (Draw.wire r D.rule) D.start
    (Draw.Runs.wire ran r (fun _ => []))

theorem continue_hide {I A : Type} [Fintype A] {P : Draw.Block (I ⊕ A)} {c : Cut P}
    {outP : Store ((I ⊕ A) ⊕ P.Aux) Cell} {coins : List Bool} {work : ℕ}
    (ran : Continued c outP coins work) :
    ∃ outH, Continued c.hide outH coins work ∧
      (fun i => outH (Sum.inl i)) = (fun i => outP (Sum.inl (Sum.inl i))) :=
  ⟨BitTape.Private.hidePorts.put (fun _ => []) outP,
    Draw.Runs.wire ran BitTape.Private.hidePorts (fun _ => []), rfl⟩

/-! ### 2. Tape-width bounds and `landingBill` -/

def startMaxLen (s : Store Compact.Stack Cell) : ℕ :=
  (s .x).length + (s .j).length + (s .f).length + (s .clock).length + (s .d).length +
    (s .flag).length

def privMaxLen (outPriv : Store PlannedPrivateEntryCm.Tape Cell) : ℕ :=
  Finset.univ.sup (fun i => (outPriv i).length)

def landingBill (N sMax pMax wStages : ℕ) : ℕ :=
  2 * wStages + sMax + pMax + 20 * (N.size + 1) ^ 2 + 20 * N.size + 200

theorem link_get_len {I J : Type} (l : Link I J) (m : Store J Cell) (B : ℕ)
    (hm : ∀ j, (m j).length ≤ B) (i : I) : (l.get m i).length ≤ B := by
  cases h : l.toSlot i with
  | none => simp [Link.get, h]
  | some j => simpa [Link.get, h] using hm j

theorem start_tapes_le (start : Store Compact.Stack Cell) :
    (∀ i, (searchStart start i).length ≤ startMaxLen start) ∧
    (∀ i, (mainStart start i).length ≤ startMaxLen start) ∧
    (∀ i, (preludeStart start i).length ≤ startMaxLen start) ∧
    (∀ i, (groupedStart start i).length ≤ startMaxLen start) ∧
    (∀ i, (firstStart start i).length ≤ startMaxLen start) := by
  have hfill : ∀ i, (searchStart start i).length ≤ startMaxLen start := by
    rintro (p | _)
    · cases p <;> simp [searchStart, Block.fill, startMaxLen] <;> omega
    · simp [searchStart, Block.fill]
  have hmain := link_get_len CofinalWinningDriverCm.main (searchStart start)
    (startMaxLen start) hfill
  have hpre := link_get_len link (mainStart start) (startMaxLen start) hmain
  have hgrp := link_get_len oldLink (preludeStart start) (startMaxLen start) hpre
  have hfst := link_get_len front (groupedStart start) (startMaxLen start) hgrp
  exact ⟨hfill, hmain, hpre, hgrp, hfst⟩

theorem overlay_len_le {I J : Type} (l : Link I J) (s : Store J Cell) (t : Store I Cell) (B : ℕ)
    (hs : ∀ j, (s j).length ≤ B) (ht : ∀ i, (t i).length ≤ B) :
    ∀ j, (overlay l s t j).length ≤ B := by
  intro j
  unfold overlay
  split
  · exact ht _
  · exact hs _

theorem exec_len_le {I : Type} {P : Draw.Block I} {s1 s2 : Store I Cell} {coins : List Bool}
    {w B : ℕ} (ran : P.Exec s1 s2 coins w) (h : ∀ i, (s1 i).length ≤ B) :
    ∀ i, (s2 i).length ≤ B + w := by
  intro i
  have hw := ran.width i
  have hi := h i
  omega

/-! ### 3. `landing_runs_of_stages` -/

private theorem answer_preserves (N : ℕ) (answer : Option ℕ)
    (safe : ∀ d, answer = some d → BitXHeap.Safe N d) :
    CompactFinalCheckCm.answer N
      ((Compact.output N answer .d).map CompactCandidateBitsCm.digit) = answer := by
  cases answer with
  | none =>
    have h1 : (Compact.output N none .d).map CompactCandidateBitsCm.digit = [] := rfl
    rw [h1]
    cases h : CompactFinalCheckCm.answer N [] with
    | none => rfl
    | some d =>
      have hsafe := CompactFinalCheckCm.safe N [] h
      simp [CompactFinalCheckCm.answer, Verify.finishValue, BitXHeap.Output.blank,
        BitXHeap.Output.finish] at h
      obtain ⟨_, rfl⟩ := h
      have hval : ∀ k, BitXHeap.value (List.replicate k false) = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, BitXHeap.value, ih]
      have h0 : BitXHeap.value (List.replicate N.size false) = 0 := hval N.size
      have hlt := hsafe.1
      omega
  | some d =>
    have h1 : (Compact.output N (some d) .d).map CompactCandidateBitsCm.digit =
        BitXHeap.encode N.size d := by
      change ((BitXHeap.encode N.size d).map Cell.bit).map CompactCandidateBitsCm.digit = _
      rw [List.map_map]
      have digit : CompactCandidateBitsCm.digit ∘ Cell.bit = id := by
        funext b
        cases b <;> rfl
      rw [digit, List.map_id]
    rw [h1]
    exact CompactFinalCheckCm.preserves_factor (safe d rfl)

theorem landing_runs_of_stages
    (narrow trim : Draw.Block Tape)
    (start : Store Compact.Stack Cell)
    (outPriv : Store PlannedPrivateEntryCm.Tape Cell)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mEnd : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cRest : List Bool}
    {wFirst wGrouped wPrelude wMain wRest N : ℕ}
    {answer : Option ℕ}
    (hsrc_x : start .x = Compact.bin N)
    (safe : ∀ d, answer = some d → BitXHeap.Safe N d)
    (hFirst : firstRest.Exec (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hRest : (CofinalOversampledWideFirstCoreCm.rest narrow trim).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mEnd cRest wRest)
    (hPub : ∀ i, mEnd (Sum.inl i) = Compact.output N answer i) :
    let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
    let land := CofinalOversampledWideFirstCoreCm.landing narrow trim start outPriv
    ∃ (state : Store (Full C) Cell) (sw : ℕ),
      sw ≤ landingBill N (startMaxLen start) (privMaxLen outPriv)
        (wFirst + wGrouped + wPrelude + wMain + wRest) ∧
      (∀ i, state (Sum.inl i) = Compact.output N answer i) ∧
      Draw.Runs C.raw.rule land.pc land.store C.raw.done state
        (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ cRest) sw := by
  intro C land
  let B0 := startMaxLen start + privMaxLen outPriv
  have hPriv : ∀ i, (outPriv i).length ≤ B0 := fun i =>
    (Finset.le_sup (f := fun i => (outPriv i).length) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  obtain ⟨hS_search, hS_main, hS_pre, hS_grp, hS_fst⟩ := start_tapes_le start
  have lFirst := exec_len_le hFirst (overlay_len_le _ _ _ B0
    (fun j => (hS_fst j).trans (Nat.le_add_right _ _)) hPriv)
  have lGrouped := exec_len_le hGrouped (overlay_len_le _ _ _ (B0 + wFirst)
    (fun j => (hS_grp j).trans (by omega)) lFirst)
  have lPrelude := exec_len_le hPrelude (overlay_len_le _ _ _ (B0 + wFirst + wGrouped)
    (fun j => (hS_pre j).trans (by omega)) lGrouped)
  have lMain := exec_len_le hMain (overlay_len_le _ _ _ (B0 + wFirst + wGrouped + wPrelude)
    (fun j => (hS_main j).trans (by omega)) lPrelude)
  have lEnd := exec_len_le hRest (overlay_len_le _ _ _ (B0 + wFirst + wGrouped + wPrelude + wMain)
    (fun j => (hS_search j).trans (by omega)) lMain)
  let sweepRoom := B0 + (wFirst + wGrouped + wPrelude + wMain + wRest)
  have hmEnd : ∀ i, (mEnd i).length ≤ sweepRoom := fun i => (lEnd i).trans (by dsimp [sweepRoom]; omega)
  -- Step through `CofinalOversampleNativeOpeningCm.cut ScheduledPrivateOversampleEntryCm.block`
  have h0 : Continued (Cut.final ScheduledPrivateOversampleEntryCm.block outPriv)
      (Block.fill ScheduledPrivateOversampleEntryCm.block.Aux outPriv) [] 0 :=
    continue_final _ _
  obtain ⟨o1, r1, p1⟩ := continue_sub privateLink (firstStart start) h0
  have hFirst' : firstRest.Exec (fun i => o1 (Sum.inl i)) outFirst cFirst wFirst := by
    rw [p1]
    exact hFirst
  obtain ⟨o2, r2, p2⟩ := continue_left r1 hFirst'
  rw [List.nil_append] at r2
  obtain ⟨o3, r3, p3⟩ := continue_sub front (groupedStart start) r2
  have hGrouped' : groupedRest.Exec (fun i => o3 (Sum.inl i)) outGrouped cGrouped wGrouped := by
    simpa [p3, p2] using hGrouped
  obtain ⟨o4, r4, p4⟩ := continue_left r3 hGrouped'
  obtain ⟨o5, r5, p5⟩ := continue_sub oldLink (preludeStart start) r4
  have hPrelude' : preludeRest.Exec (fun i => o5 (Sum.inl i)) outPrelude cPrelude wPrelude := by
    simpa [p5, p4] using hPrelude
  obtain ⟨o6, r6, p6⟩ := continue_left r5 hPrelude'
  obtain ⟨o7, r7, p7⟩ := continue_sub link (mainStart start) r6
  have hMain' : mainRest.Exec (fun i => o7 (Sum.inl i)) outMain cMain wMain := by
    simpa [p7, p6] using hMain
  obtain ⟨o8, r8, p8⟩ := continue_left r7 hMain'
  obtain ⟨o9, r9, p9⟩ := continue_sub CofinalWinningDriverCm.main (searchStart start) r8
  have hRest' : (CofinalOversampledWideFirstCoreCm.rest narrow trim).Exec
      (fun i => o9 (Sum.inl i)) mEnd cRest wRest := by
    simpa [p9, p8] using hRest
  obtain ⟨o10, r10, p10⟩ := continue_left r9 hRest'
  -- Sweep non-public tapes
  have hretain : Sweep.retain keepPublic mEnd = Block.fill Aux (Compact.output N answer) := by
    funext i
    rcases i with p | p
    · exact hPub p
    · rfl
  have hSweep : (Sweep.program keepPublic).draw.Exec (fun i => o10 (Sum.inl i))
      (Block.fill Aux (Compact.output N answer)) [] (sweepRoom + 1) := by
    rw [p10, ← hretain]
    exact (Sweep.exec keepPublic mEnd sweepRoom (fun i _ => hmEnd i)).draw
  obtain ⟨o11, r11, p11⟩ := continue_left r10 hSweep
  rw [List.append_nil] at r11
  obtain ⟨o12, r12, p12⟩ := continue_hide r11
  -- Guard epilogue
  obtain ⟨o13, r13, p13⟩ := continue_sub main (CompactCandidateGuardCm.bank start (start .x)) r12
  obtain ⟨o14, r14, p14⟩ := continue_right remember.draw r13
  have hp14 : (fun i => o14 (Sum.inl i)) =
      CompactCandidateGuardCm.bank (Compact.output N answer) (Compact.bin N) := by
    rw [p14, p13]
    funext j
    rcases j with p | ⟨⟩
    · have hslot : main.toSlot p = some (Sum.inl p) := rfl
      rw [ExpandedRadixRecoveryCm.overlay_at main _ _ hslot, congrFun p12 p, congrFun p11 (Sum.inl p)]
      rfl
    · have hoff : main.fromSlot (Sum.inr ()) = none :=
        ExpandedRadixRecoveryCm.injection_off _ _ (fun p h => by cases h)
      rw [ExpandedRadixRecoveryCm.overlay_off main _ _ hoff]
      simpa [CompactCandidateGuardCm.bank] using hsrc_x
  have hRestore : CompactCandidateGuardCm.restore.draw.Exec (fun i => o14 (Sum.inl i))
      (Block.fill Unit (Compact.output N answer)) []
      ((Compact.output N answer .x).length + 2 + 1 + (4 * (Compact.bin N).length + 7)) := by
    rw [hp14]
    have hbank : CompactCandidateGuardCm.bank
        (CompactCandidateGuardCm.modulus (Compact.output N answer) (Compact.bin N)) [] =
        Block.fill Unit (Compact.output N answer) := by
      funext j
      rcases j with p | ⟨⟩
      · cases p <;> rfl
      · rfl
    rw [← hbank]
    exact (CompactCandidateGuardCm.restored (Compact.output N answer) (Compact.bin N)).draw
  obtain ⟨o15, r15, p15⟩ := continue_left r14 hRestore
  rw [List.append_nil] at r15
  obtain ⟨o16, r16, p16⟩ := continue_hide r15
  let digits := (Compact.output N answer .d).map CompactCandidateBitsCm.digit
  have hp16 : (fun i => o16 (Sum.inl i)) = Compact.output N answer := by
    funext i
    rw [congrFun p16 i, congrFun p15 (Sum.inl i)]
    rfl
  have hBits : CompactCandidateBitsCm.block.draw.Exec (fun i => o16 (Sum.inl i))
      (Compact.setup (Compact.bin N) [] [] [] (bits digits) (Compact.output N answer .flag)) []
      (2 * (Compact.output N answer .d).length + 2) := by
    rw [hp16]
    have hsame : CompactCandidateBitsCm.result (Compact.output N answer) =
        Compact.setup (Compact.bin N) [] [] [] (bits digits) (Compact.output N answer .flag) := by
      funext p
      cases p <;> rfl
    rw [← hsame]
    exact (CompactCandidateBitsCm.reached (Compact.output N answer)).draw
  obtain ⟨o17, r17, p17⟩ := continue_left r16 hBits
  rw [List.append_nil] at r17
  have hCheck : CompactFinalCheckCm.block.draw.Exec (fun i => o17 (Sum.inl i))
      (Compact.output N answer) []
      (CompactFinalCheckBillCm.bill N.size 0 0 0 (Compact.output N answer .flag).length digits.length) := by
    rw [p17]
    have hchk := (CompactFinalCheckBillCm.reached N [] [] [] (Compact.output N answer .flag) digits).draw
    dsimp only [List.length_nil] at hchk
    rwa [answer_preserves N answer safe] at hchk
  obtain ⟨o18, r18, p18⟩ := continue_left r17 hCheck
  rw [List.append_nil] at r18
  refine ⟨o18, _, ?_, fun i => congrFun p18 i, r18⟩
  have hfb := CompactFinalCheckBillCm.bill_bound N.size 0 0 0
    (Compact.output N answer .flag).length digits.length
  have hxlen : (Compact.output N answer .x).length = N.size := Compact.bin_len N
  have hbinlen : (Compact.bin N).length = N.size := Compact.bin_len N
  have hdlen : (Compact.output N answer .d).length ≤ N.size := by
    cases answer with
    | none => simp [Compact.output, Compact.setup, Arena.payload]
    | some d =>
      simp [Compact.output, Compact.setup, Arena.payload, BitXHeap.encode_length]
  have hdiglen : digits.length ≤ N.size := by
    simpa [digits] using hdlen
  have hflaglen : (Compact.output N answer .flag).length = 1 := by
    cases answer <;> rfl
  dsimp only [landingBill, sweepRoom, B0]
  omega

/-! ### 4. Direct `Member` and early-factor contradiction without `privateRun` -/

theorem member_of_landing_runs
    {u v kFam : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : FixedCofinalParametersCm.Parameters)
    (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (start : KalaiCompositeRow.Classes u v)
    {ends : Fin (Wave3GPrivateTenCenteredVisit.raw (u * v)
      (CofinalPrivateSizeRatesCm.B privateRates) (CofinalPrivateSizeRatesCm.ζ privateRates)) →
      KalaiCompositeRow.Classes u v}
    (t : Wave3GCRTEndpointCertificate.Fibre start ends)
    (a : List Bool) (h : CofinalPrivateHistoryPlanCm.History)
    (after suffixBits tail : List Bool)
    (state : Store (Full checked) Cell) (sw : ℕ)
    (address : ℕ → ℕ)
    (reference ledger : PrivateMixedDriverTailCm.Ledger (u * v))
    (F : NativeMixedLedger.Family (u * v) kFam)
    (body : BitXCode.T) (caps : PrivateMixedRationalTailCm.Caps)
    (budget q : ℕ) (positive : 0 < q)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body))
    (commonFair fair : Stream) (commonCursor cursor : ℕ)
    (hcomp : (CofinalIdealPrivatePrefixCm.screens rh cg
      (KalaiCompositeRow.classEquiv.symm start)
      (fun i => KalaiCompositeRow.classEquiv.symm (t i).val)
      CofinalPrivateHistoryPlanCm.empty).read a = some (.complete h, after))
    (hcut : after = suffixBits ++ tail)
    (hfits : sw ≤ CofinalScheduleBudgetSplitCm.publicBudget k (u * v))
    (original : ReachedNarrowCRTSelectionCm.Aligned start t address ledger)
    (common : ReachedNarrowCRTPublicCm.Common reference ledger)
    (publicCoins : Draw.Covers fair cursor
      (DescendantExpandedSparseCm.sparseCoins reference.records reference.count commonFair commonCursor))
    (hran :
      let land := CofinalOversampledWideFirstCoreCm.landing CofinalOddNarrowRunCm.block
        CofinalOversampleMainTrimCm.block (source privateRates k pos)
        (privateOut column privateRates margin k pos (KalaiCompositeRow.classEquiv.symm start) h)
      Draw.Runs checked.raw.rule land.pc land.store checked.raw.done state suffixBits sw)
    (hstate : ∀ i, state (Sum.inl i) = Compact.output (u * v)
      (PrivateMixedDriverTailCm.chosen ledger caps budget q positive
        ((PrivateChronological.canonPair start).a : RamifiedTranslation.A u v)
        slots fair cursor).answer i) :
    let land := CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (source privateRates k pos)
      (privateOut column privateRates margin k pos (KalaiCompositeRow.classEquiv.symm start) h)
    Nonempty (CofinalRealizedNativeCRTReceiptCm.Member checked land
      (CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) after start t address reference
      F body caps budget q positive slots commonFair commonCursor
      (Wave3GActualStoreCm.actualStore column privateRates margin k pos rh cg
        start (fun i => (t i).val) a)) := by
  intro land
  have hact := Wave3GActualStoreCm.actualStore_of_runs column privateRates margin k pos rh cg
    start (fun i => (t i).val) a h after suffixBits tail state sw hcomp hcut hfits hran
  refine ⟨{
    ledger := ledger
    original := original
    common := common
    fair := fair
    cursor := cursor
    publicCoins := publicCoins
    state := state
    used := suffixBits
    tail := tail
    work := sw
    consumed := hcut
    fits := hfits
    ran := hran
    observed := fun i => by rw [hact]
    written := fun i => by rw [hact]; exact hstate i
  }⟩

theorem landing_early_factor_contradicts_nativeFault
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : FixedCofinalParametersCm.Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) (CofinalPrivateSizeRatesCm.B privateRates)
        (CofinalPrivateSizeRatesCm.ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History)
    (afterA suffixBits tail : List Bool)
    (state : Store (Full checked) Cell) (sw : ℕ)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
          some (.complete hA, afterA))
    (hcut : afterA = suffixBits ++ tail)
    (hfits : sw ≤ CofinalScheduleBudgetSplitCm.publicBudget k (u * v))
    (hran :
      let land := CofinalOversampledWideFirstCoreCm.landing CofinalOddNarrowRunCm.block
        CofinalOversampleMainTrimCm.block (source privateRates k pos)
        (privateOut column privateRates margin k pos (KalaiCompositeRow.classEquiv.symm x.1) hA)
      Draw.Runs checked.raw.rule land.pc land.store checked.raw.done state suffixBits sw)
    (hflag : state (Sum.inl Compact.Stack.flag) = [Cell.bit true]) : False := by
  have hunpack := Wave3GConcretePublicBudgetRoomCm.nativeFault_unpack odd pos s x hfault
  exact hunpack.2.1 ⟨hA, afterA, suffixBits, tail, state, sw, hcomp, hcut, hfits, hflag, hran⟩

end Wave3GConcreteRunsFromLandingCm

#print axioms Wave3GConcreteRunsFromLandingCm.continue_final
#print axioms Wave3GConcreteRunsFromLandingCm.continue_sub
#print axioms Wave3GConcreteRunsFromLandingCm.continue_left
#print axioms Wave3GConcreteRunsFromLandingCm.continue_right
#print axioms Wave3GConcreteRunsFromLandingCm.continue_hide
#print axioms Wave3GConcreteRunsFromLandingCm.landing_runs_of_stages
#print axioms Wave3GConcreteRunsFromLandingCm.member_of_landing_runs
#print axioms Wave3GConcreteRunsFromLandingCm.landing_early_factor_contradicts_nativeFault
