/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ConfigurablePrivateScreensCm
public import BitYScreenThreshold
public import BitTapeTreeStep
public import Batteries.Tactic.OpenPrivate
import all BitYScreenThreshold
import all BitTapeTreeStep
public import BitSeedSelection
import all BitSeedSelection

public section

/-! Compute the exact centred ten-window records with binary arithmetic.
The class norm scale and executable top bits are the ones used by the
analytic ten-window supply, and the factor windows are dyadic intervals. -/
noncomputable section
namespace TenScreenNumericCm

open BitTape
open BitXCode (T num)
open BitYCost (Call Within)
open BitYFeasible (Fast Num Small)
open BitYSeed (Bounded Fraction)
open BitSeedSelection.IntegerSchedule (mainBase mainTop)
open FifthOwnRationalPopulation (normTargetBits)
open ConfigurablePrivateScreensCm (Window windowsTree)
open private mainLevel_eq from BitSeedSelection

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

@[expose] def bitCut (N : ℕ) (j : Fin 10) : ℕ := (j.val + 1)^2 * 8975 * mainTop N / 1150000

@[expose] def mass (j : Fin 10) : ℚ := ((j.val : ℚ) + 1)^2 / 385

@[expose] def quota (N : ℕ) (j : Fin 10) : ℕ :=
  ⌈(1 + 1 / (N.size.size : ℚ)) * mass j * (normTargetBits N : ℚ) / bitCut N j⌉₊

@[expose] def centre (N : ℕ) (j : Fin 10) : ℕ :=
  ⌊mass j * (normTargetBits N : ℚ) / quota N j⌋₊

@[expose] def radius (N : ℕ) (j : Fin 10) : ℕ := bitCut N j / (N.size.size)^2

@[expose] def bottom (N : ℕ) (j : Fin 10) : ℕ := centre N j - radius N j

@[expose] def top (N : ℕ) (j : Fin 10) : ℕ := centre N j + radius N j

@[expose] def window (N : ℕ) (j : Fin 10) : Window :=
  ⟨2 ^ min (mainBase N) (bitCut N j), 2 ^ bitCut N j,
    2 ^ (bottom N j - 1), 2 ^ top N j, quota N j⟩

theorem topBits_eq {N : ℕ} (positive : 0 < N) : mainTop N = FifthWindowCase.topBits N :=
  mainLevel_eq positive 0

theorem base_le_target (N : ℕ) (j : Fin 10) : (window N j).base ≤ (window N j).target :=
  Nat.pow_le_pow_right (by decide) (min_le_right _ _)

abbrev Weight : ℕ → ℕ := Nat.size

private theorem inputNat : Num num Weight id :=
  ⟨Small.scale, Fast.input⟩

private theorem bitCutFast (j : Fin 10) : Bounded num Weight (fun N => bitCut N j) :=
  ((Bounded.const ((j.val + 1)^2 * 8975)).mul (BitYSeed.top inputNat)).div (.const 1150000)

private theorem massFast (j : Fin 10) : Fraction num Weight (fun _ => mass j) :=
  .const _ (by unfold mass; positivity)

private theorem quotaFast (j : Fin 10) : Bounded num Weight (fun N => quota N j) := by
  let one : Fraction num Weight (fun _ => 1) := .const _ (by norm_num)
  have epsilon := BitYScreen.fracDiv one ⟨inputNat.size.size, inputNat.size.width⟩
  exact (BitYScreen.fracDiv
    (((one.add epsilon).mul (massFast j)).mul (.nat (BitYScreen.targetBits inputNat))) (bitCutFast j)).ceil

private theorem centreFast (j : Fin 10) : Bounded num Weight (fun N => centre N j) :=
  BitYScreen.fracFloor (BitYScreen.fracDiv
    ((massFast j).mul (.nat (BitYScreen.targetBits inputNat))) (quotaFast j))

private theorem radiusFast (j : Fin 10) : Bounded num Weight (fun N => radius N j) := by
  let size : Num num Weight (fun N => N.size.size) := inputNat.size.size
  simpa only [radius, pow_two] using (bitCutFast j).div (size.mul size)

private theorem baseFast (j : Fin 10) : Num num Weight (fun N => (window N j).base) := by
  have base := (BitYSeed.baseCost inputNat).power
  have target := (bitCutFast j).power
  refine (base.branch target base target).eq fun N => ?_
  change (if (2 : ℕ) ^ mainBase N ≤ 2 ^ bitCut N j then 2 ^ mainBase N else 2 ^ bitCut N j) =
    2 ^ min (mainBase N) (bitCut N j)
  by_cases test : mainBase N ≤ bitCut N j
  · have powered : (2 : ℕ) ^ mainBase N ≤ 2 ^ bitCut N j :=
      Nat.pow_le_pow_right (by decide) test
    rw [min_eq_left test, ite_eq_left powered]
  · have strict := Nat.lt_of_not_ge test
    have powered : (2 : ℕ) ^ bitCut N j < 2 ^ mainBase N :=
      Nat.pow_lt_pow_right (by decide) strict
    rw [min_eq_right strict.le, ite_eq_right (not_le_of_gt powered)]

private theorem windowFast (j : Fin 10) : Fast num Weight (fun N => (window N j).tree) := by
  have lower := (((centreFast j).sub (radiusFast j).num).sub (.const 1)).power
  have upper := ((centreFast j).add (radiusFast j)).power
  exact (baseFast j).fast.pair ((bitCutFast j).power.fast.pair
    (lower.fast.pair (upper.fast.pair (quotaFast j).num.fast)))

private theorem listFast (js : List (Fin 10)) :
    Fast num Weight (fun N => windowsTree (js.map (window N))) := by
  induction js with
  | nil => exact .const .nil
  | cons j js ih => exact (windowFast j).pair ih

@[expose] def schedule (N : ℕ) : T := windowsTree (List.ofFn (window N))

private theorem scheduleFast : Fast num Weight schedule := by
  have eq (N : ℕ) : (List.ofFn (fun j : Fin 10 => j)).map (window N) = List.ofFn (window N) := by
    rw [List.map_ofFn]
    rfl
  have canonical : (fun N => windowsTree ((List.ofFn id).map (window N))) = schedule :=
    funext fun N => congrArg windowsTree (eq N)
  rw [← canonical]
  exact listFast (List.ofFn id)

private def body : T := (BitYSeed.body scheduleFast).mk (.literal (.bit true))

def code : T := .pair body .nil

def valuePrice (N : ℕ) : ℕ := (N.size + 2) ^ BitYSeed.exp scheduleFast + 2

theorem call (N : ℕ) : Call code (num N) (.pair (schedule N) (.bit true)) (valuePrice N) := by
  apply Call.body
  exact (BitYSeed.priced scheduleFast N (.pair body .nil)).mk
    (Within.literal (y := .bit true))

def block : Block Pair.Port := TreeIO.body code

def price (N : ℕ) : ℕ := TreeIO.bill code (num N) (schedule N) true (valuePrice N)

/-- A binary modulus produces the ten centred window records on tape.
No numerical window table is supplied to the physical program. -/
theorem run (N : ℕ) :
    block.Exec (TreeIO.state (num N) true) (TreeIO.state (schedule N) true) (price N) :=
  TreeIO.one (call N)

end TenScreenNumericCm

#print axioms TenScreenNumericCm.run
