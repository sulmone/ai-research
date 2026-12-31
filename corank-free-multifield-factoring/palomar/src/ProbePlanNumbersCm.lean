/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EnumeratedFreshNumericCm
public import ProbePreparationPortsCm
public import FixedCompactProbeBudgetCm

public section

/-! Read the probe cutoff coefficient from the saved plan and compute
the probe header numbers and the prefetch clock for this modulus. -/
noncomputable section
namespace ProbePlanNumbersCm

open BitTape BitXCode BitYCost BitYFeasible
open FreshSetupBootCm (Knobs)

structure Query where
  N : ℕ
  positive : 0 < N
  knobs : Knobs
  a : ℕ
  b : ℕ
  denominator : 0 < b
  bounded : a ≤ 3*b
  tail : T

@[expose] def geometry (q : Query) := q.knobs.query q.N q.positive
@[expose] def degree (q : Query) := Stage3NumericMountCm.degree (geometry q) - 2

@[expose] def rest (q : Query) := T.pair (.pair (num q.a) (num q.b)) q.tail

@[expose] def saved (q : Query) :=
  EnumeratedScheduleCm.packet q.N (EnumeratedFreshNumericCm.plan q.knobs (rest q))

@[expose] def input (q : Query) := T.pair (Stage3NumericMountCm.plan (geometry q)) (saved q)

@[expose] def room (q : Query) := q.N.size + (degree q).size + q.a.size + q.b.size

@[expose] def cutoff (q : Query) := ScheduledThresholdCm.cutoff q.N q.a q.b
@[expose] def probeWidth (_ : Query) := 1

@[expose] def output (q : Query) :=
  ProbePreparationPortsCm.packet q.N (degree q) (probeWidth q) (FixedCompactProbeBudgetCm.fuel q.N)

theorem fast : Fast input room output := by
  have raw : Fast input room input := Fast.input
  have N : Num input room Query.N :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), raw.left.left⟩
  have n : Num input room degree :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), raw.left.right.left⟩
  have clock := ScheduledThresholdCm.fast N (.const 5) (.const 8) Query.positive (fun _ => by decide) (fun _ => by decide)
  exact N.fast.pair (n.fast.pair ((Fast.const (num 1)).pair clock.fast))

@[expose] def code := T.pair (.mk (BitYSeed.body fast) (.literal (.bit true))) .nil

theorem exec (q : Query) :
    (TreeIO.body code).Exec (TreeIO.state (input q) true) (TreeIO.state (output q) true)
      (TreeIO.bill code (input q) (output q) true ((room q + 2) ^ BitYSeed.exp fast + 2)) :=
  TreeIO.one (Call.body ((BitYSeed.priced fast q _).mk Within.literal))

end ProbePlanNumbersCm

#print axioms ProbePlanNumbersCm.exec
