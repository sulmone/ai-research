/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExactAuxJobListCm
public import ScaleAndMountBandPlanCm
public import Batteries.Tactic.OpenPrivate
import all ScaleAndMountBandPlanCm

public section

/-! Mount the exact κ band frames on the existing numerical job queue. -/
noncomputable section
namespace ExactAuxPlanMountCm

open BitTape BitXCode
open TreeIO (tape state)
open RunBandPlanCm
open private scaleLink arm from ScaleAndMountBandPlanCm
open scoped Classical

set_option maxRecDepth 29000
set_option maxHeartbeats 4300000

def block := (arm.seq (scaleLink.subcall (TreeIO.body ExactAuxJobListCm.program))).seq
  (RunBandPlanCm.format [true])

@[expose] def fee (p : CofinalAuxInputCm.Plan) :=
  1 + 1 + TreeIO.bill ExactAuxJobListCm.program (ExactAuxJobListCm.input p.numeric p.bands)
    (ExactAuxJobListCm.output p.numeric p.bands) false (ExactAuxJobListCm.visits p.numeric p.bands) + 1 +
    RunBandPlanCm.fee [true] (ExactAuxJobListCm.output p.numeric p.bands) (ExactAuxJobListCm.jobs p.numeric p.bands)

theorem reached (p : CofinalAuxInputCm.Plan) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (prior history provenance : List Cell) :
    block.Exec
      (bank (CorrectedRuntimeBandQueueCm.input c s is [] prior history provenance)
        emptyPair (tape (CofinalAuxInputCm.output p).left))
      (bank (CorrectedRuntimeBandQueueCm.input c s is (ExactAuxJobListCm.jobs p.numeric p.bands)
        prior history provenance) emptyPair (tape (ExactAuxJobListCm.output p.numeric p.bands))) (fee p) := by
  let runtime := CorrectedRuntimeBandQueueCm.input c s is [] prior history provenance
  let decoded := tape (CofinalAuxInputCm.output p).left
  let marked := bank runtime (Pair.setup [] [] [] [.bit true]) decoded
  have armed : arm.Exec (bank runtime emptyPair decoded) marked 1 := by
    apply Order.Control.exec
    rintro (_ | (i | u))
    · rfl
    · cases i <;> rfl
    · cases u; rfl
  have jobs := scaleLink.subrun (ExactAuxJobListCm.reached p)
    (m := marked) (s := bank runtime emptyPair (tape (ExactAuxJobListCm.output p.numeric p.bands)))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_ | (i | u)) different
      · rfl
      · cases i <;> first | rfl | cases different
      · cases u; cases different)
  have queued := RunBandPlanCm.ready [true] p.N (ExactAuxJobListCm.encoded p.numeric p.bands)
    (ExactAuxJobListCm.jobs p.numeric p.bands) rfl c s is prior history provenance
  exact (armed.seq jobs).seq queued

end ExactAuxPlanMountCm

#print axioms ExactAuxPlanMountCm.reached
