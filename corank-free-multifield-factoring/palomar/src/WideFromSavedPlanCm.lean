/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryFromPlanCm
public import CofinalWideNumericCm
public import Batteries.Tactic.OpenPrivate
import all AuxiliaryFromPlanCm

public section

/-! Open the wide setup numerals from the saved plan and publish the
separate field geometry and fixed probe header on the actual ports. -/
noncomputable section
namespace WideFromSavedPlanCm

open BitTape TreeIO
open ProbePlanNumbersCm (Query)
open AuxiliaryFromPlanCm (Port Tape bank decodeWith)
open AuxiliaryFromPlanCm (empty)
open private geometry probe from AuxiliaryFromPlanCm

set_option maxRecDepth 27500
set_option maxHeartbeats 3700000

def block := ((decodeWith CofinalWideNumericCm.program).seq
    (geometry.subcall (ResidentTreeProjectionCm.block [false]))).seq
  (probe.subcall (ResidentTreeProjectionCm.block [true]))

@[expose] def start (q : Query) := bank (tape (CofinalWideNumericCm.input q)) [] [] [] [] empty

@[expose] def finished (q : Query) :=
  let out := CofinalWideNumericCm.output q
  bank (tape (CofinalWideNumericCm.input q)) (tape out) (tape out.left) [] (tape out.right) empty

theorem reached (q : Query) : ∃ work, block.Exec (start q) (finished q) work := by
  let x := tape (CofinalWideNumericCm.input q)
  let y := CofinalWideNumericCm.output q
  let decoded := bank x (tape y) [] [] [] empty
  let withGeo := bank x (tape y) (tape y.left) [] [] empty
  obtain ⟨_, read⟩ := AuxiliaryFromPlanCm.decoded_with _ _ _ (CofinalWideNumericCm.reached q)
  have geo := geometry.subrun (ResidentTreeProjectionCm.run [false] y)
    (m:=decoded) (s:=withGeo)
    (by rintro (_|i); rfl; cases i <;> rfl)
    (by rintro (_|i); rfl; cases i <;> rfl)
    (by
      rintro (i|_) off
      · cases i <;> try rfl
        have hit := geometry.forward ResidentTreeProjectionCm.result (.inl .geometry) rfl
        rw [hit] at off
        cases off
      · rfl)
  have packed := probe.subrun (ResidentTreeProjectionCm.run [true] y)
    (m:=withGeo) (s:=finished q)
    (by rintro (_|i); rfl; cases i <;> rfl)
    (by rintro (_|i); rfl; cases i <;> rfl)
    (by
      rintro (i|_) off
      · cases i <;> try rfl
        have hit := probe.forward ResidentTreeProjectionCm.result (.inl .probe) rfl
        rw [hit] at off
        cases off
      · rfl)
  exact ⟨_, (read.seq geo).seq packed⟩

end WideFromSavedPlanCm

#print axioms WideFromSavedPlanCm.reached
