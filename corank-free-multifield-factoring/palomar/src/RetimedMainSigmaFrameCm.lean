module

public import RetimedMainSigmaNumbersCm
public import ScheduledThresholdCm
public import Batteries.Tactic.OpenPrivate
public import BitSeedSelection
import all BitSeedSelection
import all RetimedMainSigmaNumbersCm
import all CompactSourceTemplateCm

public section

/-! Compute the binary Main width frame at the actual input N and a
fixed rational floor knob. Its cofinal encoding contains no N-dependent
exponent. -/
noncomputable section
namespace RetimedMainSigmaFrameCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open BitSeedSelection.IntegerSchedule (mainTop)
open RetimedMainSigmaNumbersCm (Frame printed)
open RetimedMainNumeralsCm (floorBits)
open ScheduledThresholdCm (coefficient exponent)
open private mainTime_eq from BitSeedSelection

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 2800000

structure Knobs where
  N : ℕ
  a : ℕ
  b : ℕ
  positive : 0 < N
  denominator : 0 < b

@[expose] def input (q : Knobs) := T.pair (num q.N) (.pair (num q.a) (num q.b))

@[expose] def room (q : Knobs) := q.N.size+q.a.size+q.b.size

@[expose] def frame (q : Knobs) : Frame := ⟨q.N,mainTop q.N,exponent q.N q.a q.b⟩

theorem frame_eq (q : Knobs) :
    frame q = printed q.N (coefficient q.a q.b) := by
  unfold frame printed floorBits
  rw [mainTime_eq q.positive, ScheduledThresholdCm.exponent_eq _ _ _ q.denominator]

private theorem fast : Fast input room (fun q => RetimedMainSigmaNumbersCm.input (frame q)) := by
  have read : Fast input room input := Fast.input
  have N : Num input room Knobs.N :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), read.left⟩
  have a : Num input room Knobs.a :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), read.right.left⟩
  have b : Num input room Knobs.b :=
    ⟨Small.scale.mono (fun q => by unfold room; omega), read.right.right⟩
  have degree := ScheduledThresholdCm.degree_fast N (.const 83) (.const 100)
  have correction := (((Num.const 359).mul degree).add (.const 414)).div (.const 415)
  have top := ((N.size.sub (.const 5)).div ((Num.const 2).mul correction)).sub (.const 1)
  have time := BitYParameters.time_fast N Knobs.positive
  have den := (Num.const 83).mul b
  have dividend := ((Num.const 100).mul a).mul time
  have floor := ((dividend.add den).sub (.const 1)).div den
  exact N.fast.pair (top.fast.pair floor.fast)

def program : T := .pair ((BitYSeed.body fast).mk (.literal (.bit true))) .nil
def cost (q : Knobs) := (room q+2)^BitYSeed.exp fast+2

theorem counted (q : Knobs) :
    Call program (input q) (.pair (RetimedMainSigmaNumbersCm.input (frame q)) (.bit true)) (cost q) :=
  Call.body ((BitYSeed.priced fast q _).mk Within.literal)

theorem exact (q : Knobs) :
    Call program (input q) (.pair (RetimedMainSigmaNumbersCm.input
      (printed q.N (coefficient q.a q.b))) (.bit true)) (cost q) := by
  rw [←frame_eq]
  exact counted q

end RetimedMainSigmaFrameCm

#print axioms RetimedMainSigmaFrameCm.exact
