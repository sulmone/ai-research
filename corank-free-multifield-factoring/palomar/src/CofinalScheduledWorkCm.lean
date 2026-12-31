/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScheduledNativeClockCm
public import BitYBackendRate
import all BitYBackendRate

@[expose] public section

/-! Pay the scratch sweep and checked output guard above a reached
native work envelope at the same scheduled cutoff. -/
noncomputable section
namespace CofinalScheduledWorkCm

open BitTape BitYBackend Filter IntegerInputScales
open ScheduledNativeClockCm (gen cutoff packedIndex)

set_option maxRecDepth 29500
set_option maxHeartbeats 4900000

private theorem fuel_rate {X : ℕ→Type} (k : ℕ) :
    Rate (X:=X) (BitYCutoffCm.coefficient (gen k) : ℝ) (fun N _=>cutoff k N) := by
  have positive := BitYCutoffCm.coefficient_positive (gen k)
  refine ⟨positive.le,fun slack pos=>?_⟩
  have limit := BitYCutoffCm.f_limit (gen k)
  filter_upwards [BitYCutoff.upper (BitYCutoffCm.f_pos (gen k)) limit (lt_add_of_pos_right _ pos)] with N h
  exact fun _=>h

private theorem index_bits {X : ℕ→Type} (k : ℕ) :
    Rate (X:=X) 0 (fun N _=>(packedIndex k N).size) := by
  have fee := (Rate.c (X:=X) (2*k.size+2)).add (fuel_rate (X:=X) k).size
  apply fee.mono
  exact Eventually.of_forall fun N _=>by
    rw [packedIndex,BitYBatch.size_pack]
    omega

def guardBound {X : ℕ→Type} (k : ℕ) (body : Cost X) : Cost X :=
  fun N x=>26*body N x+
    (12*(N.size+1)^2+8*N.size+(packedIndex k N).size+(cutoff k N).size+66)

theorem guard_rate {X : ℕ→Type} (k : ℕ) {a : ℝ} {body : Cost X} (native : Rate a body) :
    Rate a (guardBound k body) := by
  have quadratic := (Rate.c (X:=X) 12).left ((Rate.bits.add (Rate.c 1)).pow 2)
  have linear := (Rate.c (X:=X) 8).left Rate.bits
  have data := (((quadratic.add linear).add (index_bits k)).add (fuel_rate (X:=X) k).size).add (Rate.c 66)
  exact ((Rate.c 26).left native).add (data.widen native.sign)

theorem guard_fits {X : ℕ→Type} (k : ℕ) {a : ℝ} {body : Cost X} (native : Rate a body)
    (room : a < (BitYCutoffCm.coefficient (gen k) : ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ x : X N,guardBound k body N x≤cutoff k N := by
  let slack := ((BitYCutoffCm.coefficient (gen k) : ℝ)-a)/2
  have positive := half_pos (sub_pos.mpr room)
  have inside : a+slack < (BitYCutoffCm.coefficient (gen k) : ℝ) := by
    dsimp only [slack]
    linarith only [room]
  filter_upwards [(guard_rate k native).bound slack positive,
    BitYCutoff.lower (BitYCutoffCm.f_pos (gen k)) (BitYCutoffCm.f_limit (gen k)) inside] with N price available
  intro x
  exact_mod_cast (price x).trans available

end CofinalScheduledWorkCm

#print axioms CofinalScheduledWorkCm.guard_rate
#print axioms CofinalScheduledWorkCm.guard_fits
