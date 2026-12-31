/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideProbeArchiveRetainedCm
public import FreshAuxProbeMountCm
public import Batteries.Tactic.OpenPrivate
import all FreshAuxProbeMountCm
import all FreshSetupPhaseCm

@[expose] public section

/-! The actual auxiliary probe mount copies the accepted singleton into
its dedicated saved port and wraps the retained seed into the standard
saved-header layout before building the compact probe book. -/
noncomputable section
namespace WideProbeSavedRowCm

open BitTape BitXCode
open FreshAuxProbeMountCm (pool)
open private clearSource poolPort_inj from FreshAuxProbeMountCm
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off)
open private keepArchive probeLink from FreshSetupPhaseCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 5700000

def input (header retained setup flags : List Cell) (seed : T) (fuel : ℕ) :=
  FreshSetupPhaseCm.bank (AddressPoolCm.bank (Pair.setup header [] [] flags) seed 0 retained) setup fuel []

def output (retained : List Cell) (seed : T) (reply : Store Pair.Port Cell) :=
  FreshSetupPhaseCm.bank (AddressPoolCm.bank reply (FreshAuxProbeMountCm.wrapSeedValue seed) 0 []) [] 0 retained

theorem output_saved (retained : List Cell) (seed : T) (reply : Store Pair.Port Cell) :
    output retained seed reply (.inr none) = retained := by rfl

theorem output_header (retained : List Cell) (seed : T) (reply : Store Pair.Port Cell) :
    output retained seed reply (.inl (.inr (some false))) =
      TreeIO.tape (FreshAuxProbeMountCm.wrapSeedValue seed) := by rfl

theorem probe (header retained setup flags : List Cell) (seed : T) (fuel : ℕ)
    {reply : Store Pair.Port Cell} {bits : List Bool} {work : ℕ}
    (ran : CompactProbeArchiveCm.block.Exec
      (ProbeArchiveRunCm.bank (ProbeBookEntryCm.bank (Pair.setup [] [] [] flags) retained setup) fuel)
      (ProbeArchiveRunCm.bank (ProbeBookEntryCm.bank reply [] []) 0) bits work) :
    FreshAuxProbeMountCm.probe.Exec (input header retained setup flags seed fuel) (output retained seed reply) bits
      (((header.length + 2 + 1 + (3 * retained.length + 4)) + 1 + FreshAuxProbeMountCm.wrapFee seed) + 1 + work) := by
  let blank := input [] retained setup flags seed fuel
  let kept := FreshSetupPhaseCm.bank (AddressPoolCm.bank (Pair.setup [] [] [] flags) seed 0 retained) setup fuel retained
  let wrapped := FreshSetupPhaseCm.bank
    (AddressPoolCm.bank (Pair.setup [] [] [] flags) (FreshAuxProbeMountCm.wrapSeedValue seed) 0 retained) setup fuel retained
  have a : clearSource.Exec (input header retained setup flags seed fuel) blank (header.length + 2) := by
    apply Block.clear_exec (a := header) _ rfl rfl
    rintro ((i | (_ | b)) | (_ | c)) off
    · cases i <;> first | rfl | exact (off rfl).elim
    · rfl
    · cases b <;> rfl
    · rfl
    · cases c <;> rfl
  have copy : keepArchive.Exec blank kept (3 * retained.length + 4) := by
    apply Block.copy_exec (m := blank) (s := kept) (a := retained) (.inl (.inr (some true))) (.inr none) (by decide) rfl rfl rfl
    rintro (_ | (_ | b)) off
    · rfl
    · exact (off rfl).elim
    · cases b <;> rfl
  have hWrap0 := FreshAuxProbeMountCm.wrapSeed_exec kept seed rfl
  have hWrapEq : (fun i => if i = FreshAuxProbeMountCm.seed then
      TreeIO.tape (FreshAuxProbeMountCm.wrapSeedValue seed) else kept i) = wrapped := by
    funext i
    rcases i with ((p | (_ | b)) | (_ | c))
    · simp only [FreshAuxProbeMountCm.seed]; rfl
    · simp only [FreshAuxProbeMountCm.seed]; rfl
    · cases b
      · exact ite_eq_left rfl
      · simp only [FreshAuxProbeMountCm.seed]; rfl
    · simp only [FreshAuxProbeMountCm.seed, reduceCtorEq, ite_false]; rfl
    · cases c <;> (simp only [FreshAuxProbeMountCm.seed, reduceCtorEq, ite_false]; rfl)
  rw [hWrapEq] at hWrap0
  have mounted := probeLink.drawRun ran (m := wrapped) (s := output retained seed reply)
    (by rintro ((i | b) | x); rfl; cases b <;> rfl; cases x; rfl)
    (by rintro ((i | b) | x); rfl; cases b <;> rfl; cases x; rfl)
    (by
      rintro ((i | (_ | b)) | (_ | extra)) off
      · cases off
      · rfl
      · cases b <;> first | rfl | cases off
      · rfl
      · cases extra <;> cases off)
  simpa only [FreshAuxProbeMountCm.probe, List.nil_append] using ((a.seq copy).seq hWrap0).draw.seq mounted

def initial (header setup flags : List Cell) (seed : T) (fuel : ℕ) :=
  FreshSetupPhaseCm.bank (AddressPoolCm.bank (Pair.setup header [] [] flags) seed 1 []) setup fuel []

private theorem outside {i : FreshAuxProbeMountCm.Base}
    (off : ∀ p, FreshAuxProbeMountCm.poolPort p ≠ .inl i) : pool.fromSlot (.inl i) = none :=
  injection_off FreshAuxProbeMountCm.poolPort poolPort_inj off

theorem fieldState (header setup flags retained : List Cell) (seed : T) (fuel : ℕ) :
    (fun i => FreshAuxProbeMountCm.fieldState (initial header setup flags seed fuel) header (TreeIO.tape seed) retained (.inl i)) =
      input header retained setup flags seed fuel := by
  funext i
  let start := FreshAuxProbeMountCm.start (initial header setup flags seed fuel)
  let ended := FreshAuxPoolCm.idle header (TreeIO.tape seed) 0 retained
  change overlay pool start ended (.inl i) = _
  rcases i with ((port | counter) | extra)
  · cases port
    · exact overlay_at pool start ended (i := .inr (.inl false)) rfl
    · exact overlay_off pool start ended (outside (by rintro (_ | (b | b)) h; cases h; cases b <;> cases h; cases b <;> cases h))
    · exact overlay_off pool start ended (outside (by rintro (_ | (b | b)) h; cases h; cases b <;> cases h; cases b <;> cases h))
    · exact overlay_off pool start ended (outside (by rintro (_ | (b | b)) h; cases h; cases b <;> cases h; cases b <;> cases h))
  · rcases counter with (_ | b)
    · exact overlay_at pool start ended (i := .inr (.inr false)) rfl
    · cases b
      · exact overlay_at pool start ended (i := .inr (.inl true)) rfl
      · exact overlay_at pool start ended (i := .inr (.inr true)) rfl
  · exact (overlay_off pool start ended (outside (i := .inr extra)
      (by rintro (_ | (b | b)) h; cases h; cases b <;> cases h; cases b <;> cases h))).trans
      (by rcases extra with _ | _ | _ <;> rfl)

theorem continued (header retained setup flags : List Cell) (seed : T) (fuel : ℕ)
    {fair : Stream} {first rest : List Bool} {opening work : ℕ} {reply : Store Pair.Port Cell}
    (trace : FreshAuxPoolCm.Trace header (TreeIO.tape seed) 1 [] retained fair first opening)
    (nonempty : retained ≠ [])
    (ran : CompactProbeArchiveCm.block.Exec
      (ProbeArchiveRunCm.bank (ProbeBookEntryCm.bank (Pair.setup [] [] [] flags) retained setup) fuel)
      (ProbeArchiveRunCm.bank (ProbeBookEntryCm.bank reply [] []) 0) rest work)
    (tail : Draw.Covers (Fair.drop first.length fair) 0 rest) :
    ∃ out bill, FreshAuxProbeMountCm.block.Exec
      (FreshAuxProbeMountCm.start (initial header setup flags seed fuel)) out (first ++ rest) bill ∧
      Draw.Covers fair 0 (first ++ rest) ∧ out (.inl (.inr none)) = retained := by
  have live := probe header retained setup flags seed fuel ran
  rw [← fieldState header setup flags retained seed fuel] at live
  obtain ⟨used, covers, preserved⟩ := FreshAuxProbeMountCm.continued
    (initial header setup flags seed fuel) rfl rfl rfl rfl trace nonempty live tail
  exact ⟨_, _, used, covers, (preserved (.inr none)).trans (output_saved retained seed reply)⟩

end WideProbeSavedRowCm

#print axioms WideProbeSavedRowCm.probe
#print axioms WideProbeSavedRowCm.continued
