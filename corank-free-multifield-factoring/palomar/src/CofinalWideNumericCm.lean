/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ProbePlanNumbersCm
public import SetupFromGeometryCm
public import RetimedWideGeometryCm

public section

/-! Compute the single wide-field opening from the same saved base
as Main. Its exact degree is 3B/2, and its probe cutoff is the common base. -/
noncomputable section
namespace CofinalWideNumericCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open ProbePlanNumbersCm (Query)

set_option maxRecDepth 29500
set_option maxHeartbeats 4200000

@[expose] def input (q : Query) := ProbePlanNumbersCm.saved q
@[expose] def room (q : Query) := TreeIO.width (input q)
@[expose] def degree (q : Query) := ScheduledThresholdCm.degree q.N (3*q.a) (2*q.b)
@[expose] def height (q : Query) := ScheduledThresholdCm.height q.N (3*q.a) (2*q.b)
@[expose] def level (q : Query) := degree q-2
@[expose] def base (q : Query) := ProbePlanNumbersCm.cutoff q
@[expose] def probeWidth (_ : Query) := 1
@[expose] def fuel (q : Query) := FixedCompactProbeBudgetCm.fuel q.N

@[expose] def output (q : Query) :=
  T.pair (SetupFromGeometryCm.packet q.N (level q) (height q) 1)
    (ProbePreparationPortsCm.packet q.N (level q) (probeWidth q) (fuel q))

private theorem fast : Fast input room output := by
  have r : Fast input room input := Fast.input
  have fit : Small room (fun q => TreeIO.width (input q)) := Small.scale
  have n : Num input room Query.N := by_width r.left (fitL fit)
  have a : Num input room Query.a :=
    by_width r.right.right.left.left (fitL (fitL (fitR (fitR fit))))
  have b : Num input room Query.b :=
    by_width r.right.right.left.right (fitR (fitL (fitR (fitR fit))))
  let degreeA := (Num.const 3).mul a
  let degreeB := (Num.const 2).mul b
  have d := (ScheduledThresholdCm.degree_fast n degreeA degreeB).sub (.const 2)
  have h := ScheduledThresholdCm.height_fast n degreeA degreeB
  have clock := ScheduledThresholdCm.fast n (.const 5) (.const 8) Query.positive
    (fun _ => by decide) (fun _ => by decide)
  exact (n.fast.pair (d.fast.pair (h.fast.pair (.const (num 1))))).pair
    (n.fast.pair (d.fast.pair ((Fast.const (num 1)).pair clock.fast)))

def program : T := T.pair (.mk (BitYSeed.body fast) (.literal (.bit true))) .nil
def work (q : Query) := TreeIO.bill program (input q) (output q) true ((room q+2)^BitYSeed.exp fast+2)

theorem reached (q : Query) : (TreeIO.body program).Exec
    (TreeIO.state (input q) true) (TreeIO.state (output q) true) (work q) := by
  exact TreeIO.one (Call.body ((BitYSeed.priced fast q _).mk Within.literal))

theorem geometry (q : Query) (bound : 3*q.a ≤ 4*q.b) :
    let B := (ScheduledThresholdCm.coefficient q.a q.b : ℝ)
    degree q = ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate B) q.N ∧
      height q = AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate B) q.N ∧
      base q = LatePrivateCutoffs.units (ScheduledThresholdCm.coefficient q.a q.b) q.N := by
  have pos : 0 < 2*q.b := by positivity [q.denominator]
  have den : (q.b:ℝ) ≠ 0 := (Nat.cast_pos.mpr q.denominator).ne'
  have rate : ((3*q.a:ℕ):ℝ)/((2*q.b:ℕ):ℝ) =
      RetimedWideGeometryCm.degreeRate (ScheduledThresholdCm.coefficient q.a q.b : ℝ) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,RetimedWideGeometryCm.degreeRate,
      ScheduledThresholdCm.coefficient,Rat.cast_div,Rat.cast_natCast]
    field_simp [den]
  intro B
  refine ⟨?_,?_,ScheduledThresholdCm.cutoff_eq q.N q.a q.b q.denominator⟩
  · rw [degree,ScheduledThresholdCm.degree_eq _ _ _ pos (by omega) q.positive,rate]
  · rw [height,ScheduledThresholdCm.height_eq _ _ _ pos (by omega) q.positive,rate]

end CofinalWideNumericCm

#print axioms CofinalWideNumericCm.reached
#print axioms CofinalWideNumericCm.geometry
