/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage3NumericMountCm
public import Wave3GExactAuxDegree

public section

/-! Mount the exact algebraic degree by a finite search with natural
arithmetic. -/
noncomputable section
namespace ExactAuxDegreeMountCm

open BitTape BitXCode BitYCost BitYFeasible BitYSeek
open BitSeedSelection.IntegerSchedule (firstTrue)
open Wave3GExactAuxDegree (degree enough)

set_option maxRecDepth 28000
set_option maxHeartbeats 5600000

variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem degree_fast (N : Num e w n) : Num e w (fun s => degree (n s)) := by
  let score := fun s j => if enough (n s) j then 1 else 0
  have test : scores e w score := by
    intro U r env mid base arg
    have size := (N.bind r base).size
    have a := size.power 2
    have b := ((((Num.const 2).mul arg).add (.const 3)).power 3).mul size.size
    have numerator := (((Num.const 1076).mul a).sub ((Num.const 81).mul (b.power 2))).power 2
    have denominator := (Num.const 13).mul (((Num.const 128).mul a).power 2)
    apply (numerator.branch denominator (.const 1) (.const 0)).eq
    intro u
    simp only [score, enough, decide_eq_true_eq]
  have first : Num e w (fun s => score s 0) := test id Fast.input (.const 0)
  have count := (search N.size test).add (.const 1)
  have gate := first.branch (.const 0) count (.const 0)
  apply (((Num.const 2).mul gate).add (.const 3)).eq
  intro s
  simp only [degree, firstTrue, score]
  cases enough (n s) 0 <;> simp

theorem degree_small (N : Num e w n) : Small w (fun s => degree (n s)) := by
  refine (((Small.const 2).mul (N.width.add (.const 1))).add (.const 3)).mono ?_
  intro s
  unfold degree firstTrue
  split
  · omega
  · rw [← realize _ (0,(n s).size)]
    have h := (small (fun j => if enough (n s) j then 1 else 0) (n s).size (n s).size.size).1
    omega

open Stage3NumericMountCm (Query input width fields)

@[expose] def height (q : Query) := BitSeedSelection.IntegerSchedule.height q.N (degree q.N)

@[expose] def packet (q : Query) :=
  T.pair (num q.N) (.pair (num (degree q.N - 2)) (.pair (num (height q)) (num (fields q))))

theorem exact (q : Query) :
    degree q.N = ActualFieldDegree.degree Coppersmith.kappa_u q.N ∧
    height q = AuxiliaryPrintedScales.height Coppersmith.kappa_u q.N := by
  have deg := Wave3GExactAuxDegree.exact q.N q.positive
  refine ⟨deg, ?_⟩
  have positive : 0 < degree q.N := by unfold degree; omega
  rw [height, BitSeedSelection.IntegerSchedule.height_exact q.N _ q.positive positive, deg]
  rfl

theorem fast : Fast input width packet := by
  have a : Fast input width input := Fast.input
  have n : Num input width Query.N :=
    ⟨Small.scale.mono (fun q => by unfold width; omega), a.left⟩
  have c : Num input width Query.countNumerator :=
    ⟨Small.scale.mono (fun q => by unfold width; omega), a.right.right.right.left⟩
  have d : Num input width Query.countDenominator :=
    ⟨Small.scale.mono (fun q => by unfold width; omega), a.right.right.right.right⟩
  have deg := degree_fast n
  have h := BitYSeed.heights n deg (degree_small n)
  have count := ScheduledThresholdCm.fast n c d Query.positive Query.countDenominatorPos Query.countBound
  exact n.fast.pair ((deg.sub (.const 2)).fast.pair (h.fast.pair count.fast))

@[expose] def code := T.pair (.mk (BitYSeed.body fast) (.literal (.bit true))) .nil

theorem exec (q : Query) :
    (TreeIO.body code).Exec (TreeIO.state (input q) true) (TreeIO.state (packet q) true)
      (TreeIO.bill code (input q) (packet q) true ((width q+2)^BitYSeed.exp fast+2)) :=
  TreeIO.one (Call.body ((BitYSeed.priced fast q _).mk Within.literal))

end ExactAuxDegreeMountCm

#print axioms ExactAuxDegreeMountCm.exec
#print axioms ExactAuxDegreeMountCm.exact
