/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteTapeOpeningCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm

@[expose] public section

/-! Concrete port-alignment helpers for Stage 1 opening (`PrivateThenSetupCm.ready`
and `PrivateThenSetupCm.setup_input`). -/
noncomputable section
namespace Wave3GConcreteG1OpeningCm

open BitTape

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- A private store with no early factor and completed numeric entry is `ready`
inside `PrivateThenSetupCm.bank`. -/
theorem bank_ready {p : Store PrivateThenSetupCm.Private Cell}
    (hFound : PrivateEarlyDispatchCm.found (peek p) = false)
    (hDone : NumericPrivateEntryCm.completed (peek p) = true) :
    PrivateThenSetupCm.ready
      (peek (PrivateThenSetupCm.bank p (fun _ => []))) = true := by
  change !PrivateEarlyDispatchCm.found (peek p) && NumericPrivateEntryCm.completed (peek p) = true
  simp [hFound, hDone]

/-- On a private store carrying the compact input, the setup port of
`PrivateThenSetupCm.bank` equals `PlannedCompactSetupCm.begin`. -/
theorem setup_begin_eq_bank {q : ProbePlanNumbersCm.Query} {padding : ℕ}
    {p : Store PrivateThenSetupCm.Private Cell}
    (hOrig : ∀ i, p (PlannedPrivateEntryCm.compactPort i) =
      BoundedBatchCm.input q.N (PlannedCompactSetupCm.index q padding) i) :
    (fun i => PrivateThenSetupCm.bank p (fun _ => [])
        (PrivateThenSetupCm.setupPort i)) =
      PlannedCompactSetupCm.begin q padding := by
  funext i
  exact (PrivateThenSetupCm.setup_input q padding p hOrig i).symm

end Wave3GConcreteG1OpeningCm

#print axioms Wave3GConcreteG1OpeningCm.bank_ready
#print axioms Wave3GConcreteG1OpeningCm.setup_begin_eq_bank
