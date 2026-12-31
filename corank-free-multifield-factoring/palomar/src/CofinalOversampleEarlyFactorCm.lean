/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampledWideFirstCoreCm
public import CofinalWideFirstEarlyFactorCm
public import ScheduledPrivateOversampleEntryCm
public import NumericPrivateEarlyFactorCm
public import CofinalPrivateEarlyPreludeCm
public import Batteries.Tactic.OpenPrivate
public import PrivateThenSetupCm
import all PrivateThenSetupCm
public import GroupedAuxAfterMainCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
import all CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
import all CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm
public import CompactCheckedEpilogueCm
import all CompactCheckedEpilogueCm
import all CofinalNativePrivateLandingCm
import all PrivateEarlyDispatchCm
import all CofinalWideSetupCm
import all CofinalGroupedAuxCm
import all CofinalMainResidentFeedCm
import all CofinalMainSignedContextCm
import all RelaxedTerminalReaderCm
import all CofinalClockedGuardCm
import all NumericPrivateOversampleEntryCm
import all CofinalNarrowWideStageCm
import all CompactFactorReturnCm
import all TenScreenScheduledSlotCm

public section

/-! Lift an early private factor from `ScheduledPrivateOversampleEntryCm.block`
through the oversampled native opening and `CofinalOversampledWideFirstCoreCm`.
The tick count is identical to `CofinalWideFirstEarlyFactorCm.winningWork`. -/
noncomputable section
namespace CofinalOversampleEarlyFactorCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open PrivateArrayQuotaMountCm (Query)
open NumericPrivateEarlyFactorCm (state model)
open ExpandedRadixRecoveryCm (drawSub overlay overlay_at)
open CofinalWinningDriverCm (Tape Aux Main mainPort mainCompact inputPort)
open CofinalMainSignedSchedulerCm (preludePort beforeMain)
open CofinalPrivateEarlyPreludeCm (preludeBank privateBank compactAt grouped_not_admitted)
open CofinalWideFirstEarlyFactorCm (preludeInput candidateWork winningWork)
open PrivateThenSetupCm (privateLink)
open private idle from PrivateThenSetupCm
open GroupedAuxAfterMainCm (front aux)
open private stopped from GroupedAuxAfterMainCm
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (firstRest groupedRest preludeRest mainRest)
open private publicOrPrivate from CofinalWinningDriverCm
open private decoded_output from CompactCheckedEpilogueCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8800000
set_option synthInstance.maxSize 175000

@[expose] def firstBlock : Draw.Block PrivateThenSetupCm.Tape :=
  (privateLink.drawSub ScheduledPrivateOversampleEntryCm.block).seq firstRest

private def groupedBlock : Draw.Block GroupedAuxAfterMainCm.Tape :=
  (front.drawSub firstBlock).seq groupedRest

def preludeBlock : Draw.Block CofinalGroupedAndWideCm.Tape :=
  (oldLink.drawSub groupedBlock).seq preludeRest

private theorem main_other (p : Main) (off : ¬ ∃ port, mainCompact port = p) :
    mainPort p = .inr (.inl p) := by
  unfold mainPort publicOrPrivate
  rw [dif_neg off]

private theorem prelude_input (start : Store Compact.Stack Cell) (p : CofinalGroupedAndWideCm.Tape) :
    preludeInput start p = Block.fill Aux start (mainPort (preludePort p)) := by
  rcases p with ((((((privatePort | port) | extra) | setup) | fresh) | grouped) | widePort)
  · rw [main_other _ (by rintro ⟨i, h⟩; cases h)]; rfl
  · change start port = Block.fill Aux start (mainPort (mainCompact port)); rw [inputPort]; rfl
  · rw [main_other _ (by rintro ⟨i, h⟩; cases h)]; rfl
  · rw [main_other _ (by rintro ⟨i, h⟩; cases h)]; rfl
  · rw [main_other _ (by rintro ⟨i, h⟩; cases h)]; rfl
  · rw [main_other _ (by rintro ⟨i, h⟩; cases h)]; rfl
  · rw [main_other _ (by rintro ⟨i, h⟩; cases h)]; rfl

theorem private_stop (q : Query) (knobs probe rest : T) (I : Reduced q.N) (d : ℕ)
    (safe : BitXHeap.Safe q.N d) (kept : List TenScreenPrivateParityCm.Row) (j f : ℕ)
    {coins : List Bool} {work : ℕ}
    (entered : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (Compact.source q.N j f))
      (state q knobs probe rest I d kept (Compact.source q.N j f)) coins work) :
    let finished := privateBank (state q knobs probe rest I d kept (Compact.output q.N (some d)))
    firstBlock.Exec (privateBank (OriginalScheduledPrivateCm.blank (Compact.source q.N j f)))
      finished coins (work + 1 + (ScheduledPrivateDivisorReturnCm.price q.N (Compact.bin j) (Compact.bin f)
        [] (model q I) d + 2 + 2)) ∧
    ∀ i, finished (FreshAuxAfterMainCm.original i) = Compact.output q.N (some d) i := by
  intro finished
  let current := privateBank (state q knobs probe rest I d kept (Compact.source q.N j f))
  have loaded := privateLink.drawRun entered
    (m := privateBank (OriginalScheduledPrivateCm.blank (Compact.source q.N j f))) (s := current)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) off <;> first | rfl | cases off)
  have actual := NumericPrivateEarlyFactorCm.publish idle q knobs probe rest I d safe kept
    (Compact.bin j) (Compact.bin f) []
  have published := privateLink.drawRun actual (m := current) (s := finished)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) off <;> first | rfl | cases off)
  have rejected : PrivateThenSetupCm.ready (peek current) = false := by
    change (!PrivateEarlyDispatchCm.found (peek (state q knobs probe rest I d kept (Compact.source q.N j f))) &&
      NumericPrivateEntryCm.completed (peek (state q knobs probe rest I d kept (Compact.source q.N j f)))) = false
    rw [NumericPrivateEarlyFactorCm.selected]
    rfl
  have bypass := Draw.Block.choose_no (P := PrivateThenSetupCm.opening RetimedMainPlannedSetupCm.block)
    (cond := PrivateThenSetupCm.ready) rejected published
  exact ⟨by simpa only [firstBlock, firstRest, PrivateThenSetupCm.failed, List.append_nil] using
    loaded.seq bypass, fun _ => rfl⟩

section Wide
open private stopped from CofinalGroupedAndWideCm

private theorem prelude_rest_stop (pOut : Store CofinalGroupedAndWideCm.Tape Cell)
    (halted : CofinalGroupedAndWideCm.admitted (peek pOut) = false) :
    preludeRest.Exec pOut pOut [] (1 + 2) := by
  have pStay : stopped.Exec pOut pOut [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no (P := wide.drawSub CofinalWideSetupCm.block)
    (cond := CofinalGroupedAndWideCm.admitted) halted pStay

end Wide

section MainIdle
open private idle from CofinalMainSignedSchedulerCm

private theorem main_rest_stop (mainStop : Store CofinalMainSignedSchedulerCm.Tape Cell)
    (main_gate : CofinalMainSignedSchedulerCm.admitted (peek mainStop) = false) :
    mainRest.Exec mainStop mainStop [] (1 + 2) := by
  have noop : idle.Exec mainStop mainStop [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  exact Draw.Block.choose_no (P := CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block)
    (cond := CofinalMainSignedSchedulerCm.admitted) main_gate noop

end MainIdle

theorem prelude_stop {N d : ℕ} {initial final : Store PrivateThenSetupCm.Tape Cell}
    {coins : List Bool} {work : ℕ}
    (first : firstBlock.Exec initial final coins work)
    (canonical : ∀ i, final (FreshAuxAfterMainCm.original i) = Compact.output N (some d) i) :
    preludeBlock.Exec (preludeBank initial) (preludeBank final)
      coins ((work + 1 + (1 + 2)) + 1 + (1 + 2)) ∧
    CofinalGroupedAndWideCm.admitted (peek (preludeBank final)) = false ∧
    ∀ i, preludeBank final (compactAt i) = Compact.output N (some d) i := by
  have launched := front.drawRun first (m := GroupedAuxAfterMainCm.bank initial)
    (s := GroupedAuxAfterMainCm.bank final) (fun _ => rfl) (fun _ => rfl) (by
      rintro ((i | _) | _) off
      · cases off.symm.trans (front.forward i (GroupedAuxAfterMainCm.mainPort i) rfl)
      · rfl
      · rfl)
  let gOut := GroupedAuxAfterMainCm.bank final
  have gStay : stopped.Exec gOut gOut [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have gSel := Draw.Block.choose_no (P := aux.drawSub CofinalGroupedAuxCm.block)
    (cond := GroupedAuxAfterMainCm.admitted) (grouped_not_admitted canonical) gStay
  have groupedRun : groupedBlock.Exec (GroupedAuxAfterMainCm.bank initial) gOut coins (work + 1 + (1 + 2)) := by
    simpa only [groupedBlock, groupedRest, List.append_nil] using launched.seq gSel
  have mounted := oldLink.drawRun groupedRun (m := preludeBank initial) (s := preludeBank final)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) off
      · cases off.symm.trans (oldLink.forward i (.inl i) rfl)
      · rfl)
  let pOut := preludeBank final
  have halted : CofinalGroupedAndWideCm.admitted (peek pOut) = false := grouped_not_admitted canonical
  have pSel := prelude_rest_stop pOut halted
  exact ⟨by simpa only [preludeBlock, List.append_nil] using mounted.seq pSel,
    halted, canonical⟩

theorem shortcut (narrow trim : Draw.Block Tape) {start : Store Compact.Stack Cell}
    {final : Store CofinalGroupedAndWideCm.Tape Cell} {N d : ℕ} {coins : List Bool} {work : ℕ}
    (opening : preludeBlock.Exec (preludeInput start) final coins work)
    (stoppedGate : CofinalGroupedAndWideCm.admitted (peek final) = false)
    (factor : ∀ i, final (compactAt i) = Compact.output N (some d) i) :
    (CofinalOversampledWideFirstCoreCm.candidate narrow trim).Exec start
      (Compact.output N (some d)) coins (candidateWork work) := by
  let initial := Block.fill Aux start
  let mainStart : Store Main Cell := fun i => initial (mainPort i)
  let mainStop := beforeMain mainStart final
  have reached := drawSub link preludePort (fun _ => rfl) (m := mainStart) opening (prelude_input start)
  have prelude_ports (i : CofinalGroupedAndWideCm.Tape) : mainStop (preludePort i) = final i :=
    overlay_at link mainStart final (i := i) rfl
  have main_gate : CofinalMainSignedSchedulerCm.admitted (peek mainStop) = false := by
    unfold CofinalMainSignedSchedulerCm.admitted
    have view : (fun p => peek mainStop (preludePort p)) = peek final := by
      funext p
      exact congrArg List.head? (prelude_ports p)
    rw [view]
    exact stoppedGate
  have selected := main_rest_stop mainStop main_gate
  have scheduler : ((link.drawSub preludeBlock).seq mainRest).Exec mainStart mainStop coins (work + 1 + (1 + 2)) := by
    simpa only [beforeMain, mainStop, List.append_nil] using reached.seq selected
  let output := overlay CofinalWinningDriverCm.main initial mainStop
  have ports (i : Main) : output (mainPort i) = mainStop i :=
    overlay_at CofinalWinningDriverCm.main initial mainStop (i := i) rfl
  have native : CofinalOversampleNativeOpeningCm.scheduled.Exec initial output coins (work + 1 + (1 + 2)) := by
    simpa only [CofinalOversampleNativeOpeningCm.scheduled, CofinalOversampleNativeOpeningCm.opening,
      preludeBlock, groupedBlock, firstBlock, output] using
      drawSub CofinalWinningDriverCm.main mainPort (fun _ => rfl) (m := initial) scheduler (fun _ => rfl)
  have native_gate : CofinalWinningDriverCm.canContinue (peek output) = false := by
    unfold CofinalWinningDriverCm.canContinue
    have view : (fun p => peek output (mainPort p)) = peek mainStop := by
      funext p
      exact congrArg List.head? (ports p)
    rw [view]
    exact main_gate
  have public_result (i : Compact.Stack) : output (.inl i) = Compact.output N (some d) i := by
    rw [← inputPort i, ports]
    exact (prelude_ports (compactAt i)).trans (factor i)
  simpa only [candidateWork] using
    CofinalOversampledWideFirstCoreCm.shortcut narrow trim (start := start) native native_gate public_result

theorem checked_factor (narrow trim : Draw.Block Tape) (N d j cutoff : ℕ) (safe : BitXHeap.Safe N d)
    {final : Store CofinalGroupedAndWideCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (opening : preludeBlock.Exec (preludeInput (Compact.source N j cutoff)) final coins work)
    (stoppedGate : CofinalGroupedAndWideCm.admitted (peek final) = false)
    (factor : ∀ i, final (compactAt i) = Compact.output N (some d) i) :
    (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw.Exec (Compact.source N j cutoff)
      (Compact.output N (some d)) coins (winningWork N d work) := by
  have cand := shortcut narrow trim opening stoppedGate factor
  have guarded := CompactCandidateGuardBillCm.winner (N := N) (d := d)
    (initial := Compact.source N j cutoff) (candidate := Compact.output N (some d)) rfl cand rfl safe
  change (CofinalClockedGuardCm.raw (CofinalOversampledWideFirstCoreCm.candidate narrow trim)).Exec
    (Compact.source N j cutoff) (Compact.output N (some d)) coins (winningWork N d work)
  simpa only [winningWork, CofinalClockedGuardCm.raw, CofinalGuardedCandidateCm.beforeCheck,
    CompactCandidateGuardCm.block] using guarded

theorem checked_value (narrow trim : Draw.Block Tape) (N d : ℕ) (safe : BitXHeap.Safe N d) :
    (CofinalOversampledWideFirstCoreCm.checked narrow trim).value
      (Block.fill (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw.Aux (Compact.output N (some d))) =
      some d := by
  change CompactCheckedEpilogueCm.decoded (P := (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw)
    (Block.fill (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw.Aux (Compact.output N (some d))) = some d
  exact decoded_output (P := (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw) N (some d) _
    (fun _ => rfl) (by rintro e equal; cases equal; exact safe)

theorem replay (narrow trim : Draw.Block Tape) {f : ℕ → ℕ → ℕ} (clock : ClockCm f) (N k d : ℕ)
    (safe : BitXHeap.Safe N d) {final : Store CofinalGroupedAndWideCm.Tape Cell}
    {bits used tail : List Bool} {work : ℕ}
    (suffix : bits = used ++ tail)
    (opening : preludeBlock.Exec (preludeInput (CofinalClockedBoundedCm.input clock N k)) final used work)
    (stoppedGate : CofinalGroupedAndWideCm.admitted (peek final) = false)
    (factor : ∀ i, final (compactAt i) = Compact.output N (some d) i)
    (budget : winningWork N d work ≤ f k N) :
    CofinalClockedTransportCm.Replay clock (CofinalOversampledWideFirstCoreCm.checked narrow trim) N k bits := by
  have won := checked_factor narrow trim N d (clock.index k N) (f k N) safe opening stoppedGate factor
  exact ⟨Block.fill (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw.Aux (Compact.output N (some d)),
    used, tail, winningWork N d work, suffix, budget,
    by simp only [checked_value narrow trim N d safe, Option.isSome_some], won⟩

end CofinalOversampleEarlyFactorCm

#print axioms CofinalOversampleEarlyFactorCm.private_stop
#print axioms CofinalOversampleEarlyFactorCm.prelude_stop
#print axioms CofinalOversampleEarlyFactorCm.replay
