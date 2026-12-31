/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedLevelTapeNumbersCm
public import MainActualLevelTapeCm
public import Batteries.Tactic.OpenPrivate
import all MainMarkedLevelTapeNumbersCm
import all MainActualLevelTapeCm
public import MainLevelTapeNumbersCm
import all MainLevelTapeNumbersCm

public section

/-! The corrected marked reserve enters the same physical frame
serializer and recursive level selector. -/
noncomputable section
namespace MainMarkedLevelTapeCm

open BitXCode BitYCost BitYFeasible
open BitYSeed (Bounded)
open MainLevelTapeNumbersCm (Input input room config B cap)
open MainMarkedLevelTapeNumbersCm (indexFast next_eq level_bound)
open MainRetimedMarkedReserveCm (plan level)
open RetimedMainCallbackCm (Plan)
open RetimedMainTableCm (levelTree level_repr)
open RoutedSourceTransaction (algebraicCap candidateCap)
open private argN argJ timeFast floorFast thresholdFast floor_bound from MainLevelTapeNumbersCm
open private nextFast from MainMarkedLevelTapeNumbersCm
open private rootIndex notBit rationalFast inverses ordinaryInverse from MainActualLevelTapeCm

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5300000

private theorem flag_eq (s : Input) : BitPrivateNumberSchedule.high s.N (level s.N (B s) s.j) =
    !(decide (level s.N (B s) s.j ≤ NativeLateMainSchedule.threshold s.N)) := by
  let e := level s.N (B s) s.j
  have semantic : BitPrivateNumberSchedule.high s.N e=true ↔ NativeLateMainSchedule.threshold s.N<e :=
    BitPrivateNumberSchedule.high_iff s.live e
  change BitPrivateNumberSchedule.high s.N e = !(decide (e≤NativeLateMainSchedule.threshold s.N))
  by_cases low : e≤NativeLateMainSchedule.threshold s.N
  · have no : BitPrivateNumberSchedule.high s.N e≠true := fun h => (not_lt_of_ge low) (semantic.mp h)
    simp [low,no]
  · simp [low,semantic.mpr (lt_of_not_ge low)]

private theorem rawFast : Fast input room (fun s => levelTree (plan s.N (B s)) s.j) := by
  have ex := indexFast
  have cut := (nextFast id Fast.input Input.j _ argJ ex (fun _ => rfl)).eq (fun s => next_eq s s.j)
  have small : Small room (fun s => cap s.N) :=
    argN.width.add ((Small.const 100).mul (timeFast.small.add (.const 1)))
  have height := (ScheduledThresholdCm.height_fast argN (.const 409) (.const 500)).eq
    (fun s => RetimedMainNumeralsCm.height_eq s.live)
  have wid := ((((Bounded.const 5001).mul ex).add ((Bounded.const 5099).mul floorFast)).add
    (.const 9999)).div (.const 10000)
  have hi : Fast input room (fun s => T.bit (BitPrivateNumberSchedule.high s.N (level s.N (B s) s.j))) := by
    simpa only [flag_eq] using notBit (ex.num.le_test thresholdFast)
  have rawHi := inverses (3341/10000) 3341 10000 (by decide) (by decide) (by norm_num [ScheduledThresholdCm.coefficient])
  have algHi := inverses (3335/10000) 3335 10000 (by decide) (by decide) (by norm_num [ScheduledThresholdCm.coefficient])
  have rawInv := ex.num.branch thresholdFast ordinaryInverse rawHi
  have algInv := ex.num.branch thresholdFast ordinaryInverse algHi
  have two := (Num.const 2).pow argN.size argN.width
  have repeats : Num input room (fun s => FifthPrintedRawQuota.repeats s.N) :=
    (((Num.const 64).mul two).mul (argN.size.add (.const 1))).size
  have candidates := (Num.const 128).mul repeats
  have raw := ((Num.const 4096).mul (candidates.add repeats)).mul rawInv
  have alg := ((Num.const 4096).mul algInv).mul repeats
  have frame : BitYNumber.FrameData input room (fun s => ((plan s.N (B s)).level s.j).frame) := by
    refine ⟨height,wid.power.eq (fun s => ?_),rationalFast,?_,rootIndex,
      ⟨cut,small.mono (fun s => level_bound s (s.j+1))⟩,hi,argN.size.add (.const 1),
      raw.eq (fun s => ?_),alg.eq (fun s => ?_),?_⟩
    · rw [MainRetimedCutRecurrenceCm.floor_eq]
      rfl
    · change Bounded input room (fun s => Wave3GPrivateTenMainInputs.base s.N (B s))
      simpa only [MainRetimedCutRecurrenceCm.floor_eq] using floorFast
    · change FifthPrintedStoppedSource.rawFromInverse
        (if level s.N (B s) s.j ≤ NativeLateMainSchedule.threshold s.N then
          LatePrivateCutoffs.units (B s-1/100000) s.N else LatePrivateCutoffs.units (3341/10000) s.N) s.N = _
      unfold Plan.level plan MainTenQuotaNumeralsCm.numbered MainTenQuotaNumeralsCm.ordinary MainTenQuotaNumeralsCm.fast
      dsimp only
      rw [flag_eq]
      split <;> simp [*]
    · change algebraicCap s.N (if level s.N (B s) s.j ≤ NativeLateMainSchedule.threshold s.N then
          LatePrivateCutoffs.units (B s-1/100000) s.N else LatePrivateCutoffs.units (3335/10000) s.N) = _
      unfold Plan.level plan MainTenQuotaNumeralsCm.numbered MainTenQuotaNumeralsCm.ordinary MainTenQuotaNumeralsCm.fast
      dsimp only
      rw [flag_eq]
      split <;> simp [*]
    · apply candidates.eq
      intro s
      change candidateCap s.N = _
      unfold Plan.level plan MainTenQuotaNumeralsCm.numbered MainTenQuotaNumeralsCm.ordinary MainTenQuotaNumeralsCm.fast
      dsimp only
      split <;> rfl
  exact ex.num.fast.pair (frame.fast.pair (Fast.const .nil))

def program : T := .pair (BitYSeed.body rawFast) .nil
def fee (s : Input) := (room s+2)^BitYSeed.exp rawFast
def selector (header : T) : T := .pair (.app (.literal program) (.mk .outer .arg)) header

theorem computed (s : Input) : Call program (input s) (levelTree (plan s.N (B s)) s.j) (fee s) :=
  Call.body (BitYSeed.priced rawFast s _)

theorem read_level (s : Input) : Call (selector (config s)) (num s.j) (levelTree (plan s.N (B s)) s.j) (fee s+10) := by
  apply Call.body
  exact ((computed s).run Within.literal (Within.outer.mk Within.arg)).mono (by omega)

def tableFee (s : Input) := (s.N.size+s.a.size+s.b.size+(s.N.size.size+6).size+2)^BitYSeed.exp rawFast+10

theorem table (s : Input) : RetimedMainWalkCm.Table (plan s.N (B s)) (selector (config s)) (tableFee s+cap s.N) := by
  constructor
  · intro j top
    let updated : Input := {s with j:=j,indexLe:=by omega}
    have size := Nat.size_le_size (show j ≤ s.N.size.size+6 by omega)
    have priced : fee updated+10 ≤ tableFee s := by
      unfold fee tableFee room updated
      dsimp only
      exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _
    exact ⟨_,(read_level updated).mono (priced.trans (Nat.le_add_right _ _)),level_repr _ _⟩
  · intro j _
    have floor := floor_bound s
    have baseFit : MainRetimedCutRecurrenceCm.base s.N (B s) ≤ cap s.N := by unfold cap; omega
    refine ⟨(level_bound s j).trans (Nat.le_add_left _ _),?_,(level_bound s (j+1)).trans (Nat.le_add_left _ _)⟩
    exact (MainRetimedCutRecurrenceCm.floor_eq s.N (B s) ▸ baseFit).trans (Nat.le_add_left _ _)

end MainMarkedLevelTapeCm

#print axioms MainMarkedLevelTapeCm.table
