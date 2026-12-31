/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateHistoryReceiptCm
public import CofinalClockedBoundedCm

@[expose] public section

/-! Finish the history-aware Boolean plan with the real raw observer.
The landing uses both the chronological rows and the last screen status. -/
noncomputable section
namespace CofinalHistoryWinningLandingCm

open BitTape BitXCode
open FairStoppedSuffix (Reader)
open KalaiClassLaw (Reduced)
open AdaptiveClassDraw (Plan)
open PrivateArrayQuotaMountCm (Query raw)
open ScheduledPrivateTraceCm (Visit)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalPrivateHistoryReceiptCm (Reached)

set_option maxRecDepth 39000
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 160000

variable {f : ℕ→ℕ→ℕ} (clock : ClockCm f)

def source (q : Query) (k : ℕ) := CofinalClockedBoundedCm.input clock q.N k

def result (q : Query) (k : ℕ) (knobs probe rest : T) (I : Reduced q.N) (history : History) :=
  CofinalPrivateHistoryTraceCm.result q knobs probe rest (source clock q k) I history

end CofinalHistoryWinningLandingCm
