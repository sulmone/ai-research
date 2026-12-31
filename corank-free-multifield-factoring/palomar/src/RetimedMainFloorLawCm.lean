module

public import RetimedMainFloorOrdinaryCm

@[expose] public section

/-! Match the ordinary last-frame reader to the analytic parameter list,
and postpone the algebraic restoration until after the exact retry loop. -/
noncomputable section
namespace RetimedMainFloorLawCm

open BitTape
open BitTape.Private.Entry (Setting)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open AuxiliaryExecutedFrame (restore)
open RetimedMainCallbackCm (Plan)
open RetimedMainFloorOverrideCm (delta search_eq rational_eq)
open RetimedMainFloorOrdinaryCm (reader restored completed completed_eq quota)
open FairCursorLaw (mapped)
open SmallFactorStreamedTrials (read_map transform)

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 2800000

variable {k N q : ℕ}

theorem analytic_reader (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (pos : 0<N) :
    reader c a s h j =
      Wave3GTerminalTrial.trial a.rh a.grh q (AuxiliaryPrintedScales.height delta N)
        (AuxiliaryPrintedScales.alphabet delta ((c.floor:ℝ)+1/100) N) a.s.Q a.s.r
        (AuxiliaryPrintedScales.alphabet delta 1000 N) (LatePrivateCutoffs.units c.floor N)
        s (MainParentChildIncidences.tapeForm a.s.Q a.s.r a.s.f a.s.xs) a.bad 0
        (fun _ => .done .failed) := by
  change Wave3GTerminalTrial.trial a.rh a.grh q (AuxiliaryPrintedScales.height delta N)
      (RetimedMainFloorOverrideCm.search N c.floor) a.s.Q a.s.r
      (RetimedMainFloorOverrideCm.rational N) (2 ^ c.schedule.terminal)
      s (MainParentChildIncidences.tapeForm a.s.Q a.s.r a.s.f a.s.xs) a.bad 0
      (fun _ => .done .failed) = _
  rw [search_eq pos, rational_eq pos, c.floor_eq]

/-- Restoring the entered algebraic prime leaves the exact retry
counters and fair residual stream at the coordinates of the analytic run. -/
theorem restored_after_retries (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) :
    (completed c a s h j).read =
      transform ((mapped (ReachedFloorCounterDraft.drive (reader c a s h j)
        (quota c.floor N) (quota c.floor N) (quota c.floor N)) Prod.snd).read)
        (restore (.internal q s)) := by
  rw [completed_eq, restored, read_map, Trial.Auxiliary.restore_run]
  rw [read_map, ←BitPrivateFrameInput.drive_eq]
  rfl

end RetimedMainFloorLawCm

#print axioms RetimedMainFloorLawCm.analytic_reader
#print axioms RetimedMainFloorLawCm.restored_after_retries
