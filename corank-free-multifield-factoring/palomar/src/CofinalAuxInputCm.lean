/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainPrivatePlanCm
public import ExactAuxDegreeMountCm
public import ExactAuxBandFramesCm

public section

/-! Read auxiliary and band settings from the saved cofinal plan,
including split plans whose column cutoff and private rates differ. -/
noncomputable section
namespace CofinalAuxInputCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open ScaleBandJobCm (Coefficient Spec)

set_option maxRecDepth 31000
set_option maxHeartbeats 5100000

structure Plan where
  privateQuery : PrivateArrayQuotaMountCm.Query
  mainWidth : T
  auxiliaryCount : Coefficient
  algebraic : Coefficient
  bands : List Spec

@[expose] def Plan.auxiliary (p : Plan) : T :=
  .pair p.auxiliaryCount.tree (.pair p.algebraic.tree (ScaleBandPlanCm.specs p.bands))

@[expose] def Plan.tail (p : Plan) : T := .pair p.mainWidth p.auxiliary

@[expose] def Plan.main (p : Plan) := MainPrivatePlanCm.query p.privateQuery p.tail
@[expose] def Plan.N (p : Plan) := p.privateQuery.N

@[expose] def input (p : Plan) := ProbePlanNumbersCm.saved p.main

@[expose] def Plan.numeric (p : Plan) : Stage3NumericMountCm.Query :=
  ⟨p.N, 0, 1, p.auxiliaryCount.numerator, p.auxiliaryCount.denominator, p.privateQuery.positive,
    by decide, by decide, p.auxiliaryCount.positive, p.auxiliaryCount.bounded⟩

@[expose] def output (p : Plan) : T :=
  .pair (.pair (ExactAuxDegreeMountCm.packet p.numeric) (ScaleBandPlanCm.specs p.bands))
    (ProbePreparationPortsCm.packet p.N (Wave3GExactAuxDegree.degree p.N - 2)
      1 (FixedCompactProbeBudgetCm.fuel p.N))

@[expose] def width (p : Plan) := TreeIO.width (input p)

structure SplitPlan where
  N : ℕ
  positive : 0 < N
  knobsTail : T
  columnPair : T
  privateRates : T
  mainWidth : T
  auxiliaryCount : Coefficient
  algebraic : Coefficient
  bands : List Spec

@[expose] def SplitPlan.auxiliary (p : SplitPlan) : T :=
  .pair p.auxiliaryCount.tree (.pair p.algebraic.tree (ScaleBandPlanCm.specs p.bands))

@[expose] def SplitPlan.input (p : SplitPlan) : T :=
  .pair (num p.N) (.pair p.knobsTail (.pair p.columnPair
    (.pair p.privateRates (.pair p.mainWidth p.auxiliary))))

@[expose] def SplitPlan.numeric (p : SplitPlan) : Stage3NumericMountCm.Query :=
  ⟨p.N, 0, 1, p.auxiliaryCount.numerator, p.auxiliaryCount.denominator, p.positive,
    by decide, by decide, p.auxiliaryCount.positive, p.auxiliaryCount.bounded⟩

@[expose] def SplitPlan.output (p : SplitPlan) : T :=
  .pair (.pair (ExactAuxDegreeMountCm.packet p.numeric) (ScaleBandPlanCm.specs p.bands))
    (ProbePreparationPortsCm.packet p.N (Wave3GExactAuxDegree.degree p.N - 2)
      1 (FixedCompactProbeBudgetCm.fuel p.N))

@[expose] def SplitPlan.width (p : SplitPlan) := TreeIO.width p.input

@[expose] def Plan.toSplit (p : Plan) : SplitPlan :=
  ⟨p.N, p.privateQuery.positive, MainPrivatePlanCm.mainKnobs.tail,
    .pair (num p.privateQuery.bNum) (num p.privateQuery.bDen),
    PrivatePlanInputCm.rates p.privateQuery,
    p.mainWidth, p.auxiliaryCount, p.algebraic, p.bands⟩

theorem fast : Fast SplitPlan.input SplitPlan.width SplitPlan.output := by
  have original : Fast SplitPlan.input SplitPlan.width SplitPlan.input := Fast.input
  have fits : Small SplitPlan.width (fun p => TreeIO.width p.input) := Small.scale
  have Ncode : Num SplitPlan.input SplitPlan.width SplitPlan.N := by_width original.left (fitL fits)
  have aux : Fast SplitPlan.input SplitPlan.width SplitPlan.auxiliary :=
    original.right.right.right.right.right
  have fit : Small SplitPlan.width (fun p => TreeIO.width p.auxiliary) :=
    fitR (fitR (fitR (fitR (fitR fits))))
  have countA : Num SplitPlan.input SplitPlan.width (fun p => p.auxiliaryCount.numerator) :=
    by_width aux.left.left (fitL (fitL fit))
  have countB : Num SplitPlan.input SplitPlan.width (fun p => p.auxiliaryCount.denominator) :=
    by_width aux.left.right (fitR (fitL fit))
  let positive := fun (p : SplitPlan) => p.positive
  have count := ScheduledThresholdCm.fast Ncode countA countB positive
    (fun p => p.auxiliaryCount.positive) (fun p => p.auxiliaryCount.bounded)
  have clock := ScheduledThresholdCm.fast Ncode (.const 5) (.const 8) positive
    (fun _ => by decide) (fun _ => by decide)
  have full := ExactAuxDegreeMountCm.degree_fast Ncode
  have d := full.sub (.const 2)
  have h := BitYSeed.heights Ncode full (ExactAuxDegreeMountCm.degree_small Ncode)
  exact ((Ncode.fast.pair (d.fast.pair (h.fast.pair count.fast))).pair aux.right.right).pair
    (Ncode.fast.pair (d.fast.pair ((Fast.const (num 1)).pair clock.fast)))

@[expose] def program := T.pair (.mk (BitYSeed.body fast) (.literal (.bit true))) .nil

@[expose] def exp : ℕ := BitYSeed.exp fast

theorem runSplit (p : SplitPlan) :
    (TreeIO.body program).Exec (TreeIO.state p.input true) (TreeIO.state p.output true)
      (TreeIO.bill program p.input p.output true ((p.width + 2)^BitYSeed.exp fast + 2)) :=
  TreeIO.one (Call.body ((BitYSeed.priced fast p _).mk Within.literal))

theorem run (p : Plan) :
    (TreeIO.body program).Exec (TreeIO.state (input p) true) (TreeIO.state (output p) true)
      (TreeIO.bill program (input p) (output p) true ((width p + 2)^BitYSeed.exp fast + 2)) :=
  runSplit p.toSplit

end CofinalAuxInputCm

#print axioms CofinalAuxInputCm.runSplit
#print axioms CofinalAuxInputCm.run
