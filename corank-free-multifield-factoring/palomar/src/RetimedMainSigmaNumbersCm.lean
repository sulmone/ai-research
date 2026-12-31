module

public import RetimedMainNumeralsCm
public import MainSettledProbeCountCm
public import BitYFeasibleNat
public import TenScreenNumericCm
import all BitYFeasibleNat

public section

/-! Build the exact Main coefficient width from its two binary frame
exponents, with a fixed natural-arithmetic evaluator. -/
noncomputable section
namespace RetimedMainSigmaNumbersCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open BitTape.TreeIO (state)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

structure Frame where
  N : ℕ
  top : ℕ
  floor : ℕ

def input (r : Frame) : T := .pair (num r.N) (.pair (num r.top) (num r.floor))

def room (r : Frame) := r.N.size+r.top+r.floor

def sigma (r : Frame) : ℕ :=
  (2 ^ FifthWindowCase.boxBits r.top r.floor)^2 * r.N.size^10

@[expose] def printed (N : ℕ) (B : ℚ) : Frame :=
  ⟨N, BitSeedSelection.IntegerSchedule.mainTop N, RetimedMainNumeralsCm.floorBits N B⟩

theorem sigma_exact {N : ℕ} (pos : 0<N) (B : ℚ) :
    sigma (printed N B) = Wave3GPrivateTenMainInputs.sigma N B := by
  unfold sigma printed Wave3GPrivateTenMainInputs.sigma Wave3GPrivateTenMainInputs.width
  rw [TenScreenNumericCm.topBits_eq pos, RetimedMainNumeralsCm.base_eq pos]
  rfl

private theorem source : Fast input room input := Fast.input

private theorem bits : Num input room Frame.N :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), source.left⟩
private theorem top : Num input room Frame.top :=
  Num.of_small (Small.scale.mono (fun r => by unfold room; omega)) source.right.left
private theorem floor : Num input room Frame.floor :=
  Num.of_small (Small.scale.mono (fun r => by unfold room; omega)) source.right.right

private theorem box : Num input room (fun r => FifthWindowCase.boxBits r.top r.floor) := by
  exact (((((Num.const 5001).mul top).add ((Num.const 5099).mul floor)).add (.const 9999)).div (.const 10000))

private theorem boxRoom : Small room (fun r => FifthWindowCase.boxBits r.top r.floor) := by
  have t : Small room Frame.top := Small.scale.mono (fun r => by unfold room; omega)
  have b : Small room Frame.floor := Small.scale.mono (fun r => by unfold room; omega)
  exact (((((Small.const 5001).mul t).add ((Small.const 5099).mul b)).add (.const 9999))).mono
    (fun r => Nat.div_le_self _ _)

private theorem fast : Fast input room (fun r => num (sigma r)) :=
  ((((Num.const 2).pow box boxRoom).power 2).mul (bits.size.power 10)).fast

def program : T := .pair ((BitYSeed.body fast).mk (.literal (.bit true))) .nil
def block := TreeIO.body program

def visits (r : Frame) := (room r+2)^BitYSeed.exp fast+2

theorem counted (r : Frame) : Call program (input r) (.pair (num (sigma r)) (.bit true)) (visits r) :=
  Call.body ((BitYSeed.priced fast r _).mk Within.literal)

theorem run (r : Frame) :
    block.Exec (state (input r) true) (state (num (sigma r)) true)
      (TreeIO.bill program (input r) (num (sigma r)) true (visits r)) :=
  TreeIO.one (counted r)

end RetimedMainSigmaNumbersCm

#print axioms RetimedMainSigmaNumbersCm.run
#print axioms RetimedMainSigmaNumbersCm.sigma_exact
