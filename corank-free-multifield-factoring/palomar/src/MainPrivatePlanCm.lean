/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateThenSetupCm
public import RetimedMainNumeralsCm
import all PrivateThenSetupCm
import all PrivateEarlyDispatchCm

public section

/-! Open one Main field with the exact degree and base used by descent. -/
noncomputable section
namespace MainPrivatePlanCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query)
open FreshSetupBootCm (Knobs)

@[expose] def mainKnobs : Knobs :=
  ⟨409, 500, 0, 1, by decide, by decide, by decide, by decide⟩

@[expose] def query (q : Query) (later : T) :=
  PrivateThenSetupCm.withPrivate q mainKnobs q.bNum q.bDen q.bPos q.bFits later

@[expose] def index (q : Query) (later : T) (padding : ℕ) :=
  PlannedCompactSetupCm.index (query q later) padding

theorem geometry (q : Query) (later : T) :
    let m := ProbePlanNumbersCm.geometry (query q later)
    Stage3NumericMountCm.degree m = RetimedMainNumeralsCm.fieldDegree q.N ∧
    Stage3NumericMountCm.height m = RetimedMainNumeralsCm.fieldHeight q.N ∧
    Stage3NumericMountCm.fields m = 1 ∧
    ProbePlanNumbersCm.cutoff (query q later) = LatePrivateCutoffs.units (PrivateArrayQuotaMountCm.B q) q.N := by
  intro m
  refine ⟨rfl, rfl, ?_, ScheduledThresholdCm.cutoff_eq q.N q.bNum q.bDen q.bPos⟩
  change ScheduledThresholdCm.cutoff q.N 0 1 = 1
  unfold ScheduledThresholdCm.cutoff ScheduledThresholdCm.exponent
  simp

theorem continued (q : Query) (later : T) (padding : ℕ)
    {p : Store PrivateThenSetupCm.Private Cell} {s : Store PrivateThenSetupCm.Setup Cell}
    {w : Stream} {before after : List Bool} {warm opening : ℕ}
    (collect : PlannedPrivateEntryCm.block.Exec
      (PlannedPrivateEntryCm.start q mainKnobs.tail (PrivateThenSetupCm.probeCutoff q.bNum q.bDen)
        later padding) p before warm)
    (ordinary : PrivateEarlyDispatchCm.found (peek p) = false)
    (complete : NumericPrivateEntryCm.completed (peek p) = true)
    (common : ∀ i, p (PlannedPrivateEntryCm.compactPort i) = BoundedBatchCm.input q.N (index q later padding) i)
    (field : PlannedCompactSetupCm.block.Exec (PlannedCompactSetupCm.begin (query q later) padding) s after opening)
    (first : Draw.Covers w 0 before) (second : Draw.Covers (Fair.drop before.length w) 0 after) :
    ∃ out, PrivateThenSetupCm.mainBlock.Exec (PrivateThenSetupCm.input q.N (index q later padding)) out
      (before ++ after) (warm + 1 + (opening + 2)) ∧ Draw.Covers w 0 (before ++ after) ∧
      ∀ i, out (PrivateThenSetupCm.setupPort i) = s i := by
  exact ⟨_, PrivateThenSetupCm.continued PlannedCompactSetupCm.block q mainKnobs
    q.bNum q.bDen q.bPos q.bFits later padding collect ordinary complete common field first second⟩

end MainPrivatePlanCm

#print axioms MainPrivatePlanCm.geometry
#print axioms MainPrivatePlanCm.continued
