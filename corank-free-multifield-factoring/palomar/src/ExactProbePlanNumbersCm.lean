/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ProbePlanNumbersCm
public import ExactAuxDegreeMountCm
public import ProbePreparationPortsCm
public import FixedCompactProbeBudgetCm

public section

/-! Read the probe cutoff coefficient from the saved plan and compute
the probe header numbers and the prefetch clock for this modulus. -/
noncomputable section
namespace ExactProbePlanNumbersCm

open BitTape BitXCode BitYCost BitYFeasible
open FreshSetupBootCm (Knobs)

open ProbePlanNumbersCm (Query geometry saved cutoff)

@[expose] def degree (q : Query) := Wave3GExactAuxDegree.degree q.N - 2

@[expose] def input (q : Query) := T.pair (ExactAuxDegreeMountCm.packet (geometry q)) (saved q)

@[expose] def room (q : Query) := q.N.size + (degree q).size + q.a.size + q.b.size

@[expose] def cutoff (q : Query) := ScheduledThresholdCm.cutoff q.N q.a q.b

@[expose] def output (q : Query) :=
  ProbePreparationPortsCm.packet q.N (degree q) (cutoff q) (FixedCompactProbeBudgetCm.fuel q.N)

theorem fast : Fast input room output := by
  have raw : Fast input room input := Fast.input
  have N : Num input room Query.N :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), raw.left.left⟩
  have n : Num input room degree :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), raw.left.right.left⟩
  have a : Num input room Query.a :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), raw.right.right.right.left.left⟩
  have b : Num input room Query.b :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), raw.right.right.right.left.right⟩
  have A := ScheduledThresholdCm.fast N a b Query.positive Query.denominator Query.bounded
  have clock := ScheduledThresholdCm.fast N (.const 5) (.const 8) Query.positive (fun _ => by decide) (fun _ => by decide)
  exact N.fast.pair (n.fast.pair (A.fast.pair clock.fast))

@[expose] def code := T.pair (.mk (BitYSeed.body fast) (.literal (.bit true))) .nil

theorem exec (q : Query) :
    (TreeIO.body code).Exec (TreeIO.state (input q) true) (TreeIO.state (output q) true)
      (TreeIO.bill code (input q) (output q) true ((room q + 2) ^ BitYSeed.exp fast + 2)) :=
  TreeIO.one (Call.body ((BitYSeed.priced fast q _).mk Within.literal))

end ExactProbePlanNumbersCm

#print axioms ExactProbePlanNumbersCm.exec
