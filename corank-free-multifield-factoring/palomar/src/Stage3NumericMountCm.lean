module

public import ScheduledThresholdCm
public import FreshSeedMountCm

public section

/-! Compile the fresh Stage 3 degree, address height and field count
from rational schedule parameters and the original binary input. -/
noncomputable section
namespace Stage3NumericMountCm

open BitTape BitXCode BitYCost BitYFeasible

structure Query where
  N : ℕ
  degreeNumerator : ℕ
  degreeDenominator : ℕ
  countNumerator : ℕ
  countDenominator : ℕ
  positive : 0 < N
  degreeDenominatorPos : 0 < degreeDenominator
  degreeBound : degreeNumerator ≤ 2 * degreeDenominator
  countDenominatorPos : 0 < countDenominator
  countBound : countNumerator ≤ 3 * countDenominator

@[expose] def input (q : Query) :=
  T.pair (num q.N) (.pair (num q.degreeNumerator) (.pair (num q.degreeDenominator)
    (.pair (num q.countNumerator) (num q.countDenominator))))

@[expose] def width (q : Query) :=
  q.N.size + q.degreeNumerator.size + q.degreeDenominator.size + q.countNumerator.size + q.countDenominator.size

@[expose] def degree (q : Query) := ScheduledThresholdCm.degree q.N q.degreeNumerator q.degreeDenominator

@[expose] def height (q : Query) := ScheduledThresholdCm.height q.N q.degreeNumerator q.degreeDenominator

@[expose] def fields (q : Query) := ScheduledThresholdCm.cutoff q.N q.countNumerator q.countDenominator

@[expose] def plan (q : Query) := T.pair (num q.N) (.pair (num (degree q - 2)) (.pair (num (height q)) (num (fields q))))

theorem exact_geometry (q : Query) :
    degree q = ActualFieldDegree.degree ((q.degreeNumerator : ℝ) / q.degreeDenominator) q.N ∧
    height q = AuxiliaryPrintedScales.height ((q.degreeNumerator : ℝ) / q.degreeDenominator) q.N :=
  ⟨ScheduledThresholdCm.degree_eq q.N _ _ q.degreeDenominatorPos q.degreeBound q.positive,
    ScheduledThresholdCm.height_eq q.N _ _ q.degreeDenominatorPos q.degreeBound q.positive⟩

theorem fast : Fast input width plan := by
  have source : Fast input width input := Fast.input
  have N : Num input width Query.N :=
    ⟨Small.scale.mono (fun q => by unfold width; omega), source.left⟩
  have a : Num input width Query.degreeNumerator :=
    ⟨Small.scale.mono (fun q => by unfold width; omega), source.right.left⟩
  have b : Num input width Query.degreeDenominator :=
    ⟨Small.scale.mono (fun q => by unfold width; omega), source.right.right.left⟩
  have c : Num input width Query.countNumerator :=
    ⟨Small.scale.mono (fun q => by unfold width; omega), source.right.right.right.left⟩
  have d : Num input width Query.countDenominator :=
    ⟨Small.scale.mono (fun q => by unfold width; omega), source.right.right.right.right⟩
  have deg := (ScheduledThresholdCm.degree_fast N a b).sub (.const 2)
  have h := ScheduledThresholdCm.height_fast N a b
  have f := ScheduledThresholdCm.fast N c d Query.positive Query.countDenominatorPos Query.countBound
  exact N.fast.pair (deg.fast.pair (h.fast.pair f.fast))

private theorem code_exists : ∃ code : T, ∃ exponent : ℕ, ∀ q,
    Call code (input q) (.pair (plan q) (.bit true)) ((width q + 2) ^ exponent) := by
  obtain ⟨body, fee, ⟨power, measured⟩, evaluated⟩ := fast
  have small : BitYFeasible.Small width fee := ⟨power, measured⟩
  obtain ⟨exponent, bound⟩ := small.add (.const 2)
  refine ⟨.pair (.mk body (.literal (.bit true))) .nil, exponent, fun q => ?_⟩
  exact Call.body (((evaluated q _).mk Within.literal).mono (bound q))

def code := Classical.choose code_exists

def block := TreeIO.body code

def power := (Classical.choose_spec code_exists).choose

theorem exec (q : Query) :
    block.Exec (TreeIO.state (input q) true) (TreeIO.state (plan q) true)
      (TreeIO.bill code (input q) (plan q) true ((width q + 2) ^ power)) :=
  TreeIO.one ((Classical.choose_spec code_exists).choose_spec q)

end Stage3NumericMountCm

#print axioms Stage3NumericMountCm.exec
#print axioms Stage3NumericMountCm.exact_geometry
