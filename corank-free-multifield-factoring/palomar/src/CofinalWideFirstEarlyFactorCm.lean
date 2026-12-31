/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateEarlyPreludeCm
public import CofinalNativeCoreCm
public import CofinalWideFirstCoreCm
public import CompactCandidateGuardBillCm
public import CompactCheckedEpilogueCm
public import CofinalClockedTransportCm
public import Batteries.Tactic.OpenPrivate
import all CompactCheckedEpilogueCm
import all CofinalMainSignedSchedulerCm
import all CofinalWinningDriverCm
import all PrivateThenSetupCm
import all RelaxedTerminalReaderCm
import all CofinalClockedGuardCm
import all CofinalNarrowWideStageCm
import all CompactFactorReturnCm
import all TerminalExitCm

@[expose] public section

/-! Lift an early private factor into the single native core. Its Main and
recovery gates stay idle and the ordinary checked suffix validates the factor. -/
noncomputable section
namespace CofinalWideFirstEarlyFactorCm

open BitTape
open ExpandedRadixRecoveryCm (drawSub overlay overlay_at)
open CofinalWinningDriverCm (Tape Aux Main mainPort mainCompact inputPort)
open CofinalMainSignedSchedulerCm (preludePort beforeMain)
open CofinalPrivateEarlyPreludeCm (preludeBank privateBank compactAt)
open CofinalMainSignedSchedulerCm (link)
open private idle from CofinalMainSignedSchedulerCm
open private publicOrPrivate from CofinalWinningDriverCm
open private decoded_output from CompactCheckedEpilogueCm

set_option maxRecDepth 40000
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 170000

def preludeInput (start : Store Compact.Stack Cell) : Store CofinalGroupedAndWideCm.Tape Cell :=
  preludeBank (privateBank (OriginalScheduledPrivateCm.blank start))

private theorem main_other (p : Main) (off : ¬ ∃ port, mainCompact port = p) :
    mainPort p = .inr (.inl p) := by
  unfold mainPort publicOrPrivate
  rw [dif_neg off]

private theorem prelude_input (start : Store Compact.Stack Cell) (p : CofinalGroupedAndWideCm.Tape) :
    preludeInput start p = Block.fill Aux start (mainPort (preludePort p)) := by
  rcases p with ((((((privatePort | port) | extra) | setup) | fresh) | grouped) | wide)
  · rw [main_other _ (by rintro ⟨i,h⟩; cases h)]
    rfl
  · change start port = Block.fill Aux start (mainPort (mainCompact port))
    rw [inputPort]
    rfl
  · rw [main_other _ (by rintro ⟨i,h⟩; cases h)]
    rfl
  · rw [main_other _ (by rintro ⟨i,h⟩; cases h)]
    rfl
  · rw [main_other _ (by rintro ⟨i,h⟩; cases h)]
    rfl
  · rw [main_other _ (by rintro ⟨i,h⟩; cases h)]
    rfl
  · rw [main_other _ (by rintro ⟨i,h⟩; cases h)]
    rfl

def candidateWork (prelude : ℕ) : ℕ :=
  2 * ((prelude + 1 + (1 + 2)) + 1 + (1 + 2)) + 2

theorem shortcut (narrow : Draw.Block Tape) {start : Store Compact.Stack Cell} {final : Store CofinalGroupedAndWideCm.Tape Cell}
    {N d : ℕ} {coins : List Bool} {work : ℕ}
    (opening : (CofinalGroupedAndWideCm.block RetimedMainPlannedSetupCm.block).Exec
      (preludeInput start) final coins work)
    (stopped : CofinalGroupedAndWideCm.admitted (peek final) = false)
    (factor : ∀ i, final (compactAt i) = Compact.output N (some d) i) :
    (CofinalWideFirstCoreCm.candidate narrow).Exec start (Compact.output N (some d)) coins (candidateWork work) := by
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
    exact stopped
  have noop : idle.Exec mainStop mainStop [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have selected := Draw.Block.choose_no (P := CofinalMainResidentFeedCm.block.draw.seq CofinalMainSignedContextCm.block)
    (cond := CofinalMainSignedSchedulerCm.admitted) main_gate noop
  have scheduler : (CofinalMainSignedSchedulerCm.block RetimedMainPlannedSetupCm.block
      CofinalMainResidentFeedCm.block).Exec mainStart mainStop coins (work + 1 + (1 + 2)) := by
    simpa only [CofinalMainSignedSchedulerCm.block,beforeMain,mainStop,List.append_nil] using reached.seq selected
  let output := overlay CofinalWinningDriverCm.main initial mainStop
  have ports (i : Main) : output (mainPort i) = mainStop i :=
    overlay_at CofinalWinningDriverCm.main initial mainStop (i := i) rfl
  have native : CofinalNativeCoreCm.opening.Exec initial output coins (work + 1 + (1 + 2)) := by
    simpa only [CofinalNativeCoreCm.opening,CofinalWinningDriverCm.opening,output] using
      drawSub CofinalWinningDriverCm.main mainPort (fun _ => rfl) (m := initial) scheduler (fun _ => rfl)
  have native_gate : CofinalWinningDriverCm.canContinue (peek output) = false := by
    unfold CofinalWinningDriverCm.canContinue
    have view : (fun p => peek output (mainPort p)) = peek mainStop := by
      funext p
      exact congrArg List.head? (ports p)
    rw [view]
    exact main_gate
  have public_result (i : Compact.Stack) : output (.inl i) = Compact.output N (some d) i := by
    rw [← inputPort i,ports]
    exact (prelude_ports (compactAt i)).trans (factor i)
  simpa only [candidateWork] using
    CofinalWideFirstCoreCm.shortcut narrow (start := start) native native_gate public_result

def winningWork (N d prelude : ℕ) : ℕ :=
  CompactCandidateGuardBillCm.bill N (Compact.output N (some d)) (candidateWork prelude)

theorem winning_work_bound (N d prelude : ℕ) :
    winningWork N d prelude ≤ 2 * prelude + 12 * (N.size + 1)^2 + 15 * N.size + 59 := by
  have verify := CompactFinalCheckBillCm.bill_bound N.size 0 0 0 1 N.size
  unfold winningWork
  rw [CompactCandidateGuardBillCm.bill_unfold]
  simp only [candidateWork,Compact.output,Compact.setup,Compact.bin_len,Arena.payload,Verify.bits_length,
    BitXHeap.encode_length,List.length_nil,List.length_cons,Nat.zero_add]
  omega

theorem checked_factor (narrow : Draw.Block Tape) (N d j cutoff : ℕ) (safe : BitXHeap.Safe N d)
    {final : Store CofinalGroupedAndWideCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (opening : (CofinalGroupedAndWideCm.block RetimedMainPlannedSetupCm.block).Exec
      (preludeInput (Compact.source N j cutoff)) final coins work)
    (stopped : CofinalGroupedAndWideCm.admitted (peek final) = false)
    (factor : ∀ i, final (compactAt i) = Compact.output N (some d) i) :
    (CofinalWideFirstCoreCm.checked narrow).raw.Exec (Compact.source N j cutoff) (Compact.output N (some d))
      coins (winningWork N d work) := by
  have candidate := shortcut narrow opening stopped factor
  have guarded := CompactCandidateGuardBillCm.winner (N := N) (d := d)
    (initial := Compact.source N j cutoff) (candidate := Compact.output N (some d)) rfl candidate rfl safe
  change (CofinalClockedGuardCm.raw (CofinalWideFirstCoreCm.candidate narrow)).Exec
    (Compact.source N j cutoff) (Compact.output N (some d)) coins (winningWork N d work)
  simpa only [winningWork,CofinalClockedGuardCm.raw,CofinalGuardedCandidateCm.beforeCheck,
    CompactCandidateGuardCm.block] using guarded

theorem checked_value (narrow : Draw.Block Tape) (N d : ℕ) (safe : BitXHeap.Safe N d) :
    (CofinalWideFirstCoreCm.checked narrow).value
      (Block.fill (CofinalWideFirstCoreCm.checked narrow).raw.Aux (Compact.output N (some d))) = some d := by
  change CompactCheckedEpilogueCm.decoded (P := (CofinalWideFirstCoreCm.checked narrow).raw)
    (Block.fill (CofinalWideFirstCoreCm.checked narrow).raw.Aux (Compact.output N (some d))) = some d
  exact decoded_output (P := (CofinalWideFirstCoreCm.checked narrow).raw) N (some d) _ (fun _ => rfl) (by
    rintro e equal
    cases equal
    exact safe)

theorem replay (narrow : Draw.Block Tape) {f : ℕ → ℕ → ℕ} (clock : ClockCm f) (N k d : ℕ) (safe : BitXHeap.Safe N d)
    {final : Store CofinalGroupedAndWideCm.Tape Cell} {bits used tail : List Bool} {work : ℕ}
    (suffix : bits = used ++ tail)
    (opening : (CofinalGroupedAndWideCm.block RetimedMainPlannedSetupCm.block).Exec
      (preludeInput (CofinalClockedBoundedCm.input clock N k)) final used work)
    (stopped : CofinalGroupedAndWideCm.admitted (peek final) = false)
    (factor : ∀ i, final (compactAt i) = Compact.output N (some d) i)
    (budget : winningWork N d work ≤ f k N) :
    CofinalClockedTransportCm.Replay clock (CofinalWideFirstCoreCm.checked narrow) N k bits := by
  have won := checked_factor narrow N d (clock.index k N) (f k N) safe opening stopped factor
  exact ⟨Block.fill (CofinalWideFirstCoreCm.checked narrow).raw.Aux (Compact.output N (some d)),used,tail,
    winningWork N d work,suffix,budget,by simp only [checked_value narrow N d safe,Option.isSome_some],won⟩

end CofinalWideFirstEarlyFactorCm

#print axioms CofinalWideFirstEarlyFactorCm.shortcut
#print axioms CofinalWideFirstEarlyFactorCm.checked_factor
#print axioms CofinalWideFirstEarlyFactorCm.replay
#print axioms CofinalWideFirstEarlyFactorCm.winning_work_bound
