module

public import RetimedMainCallbackCm
public import BitSeedSelection
import all BitSeedSelection

@[expose] public section

/-! Exact integer numerals for the retimed Main field and root table. -/
noncomputable section
namespace RetimedMainNumeralsCm

open RetimedMainCallbackCm (Plan routes)
open BitSeedSelection.IntegerSchedule (degree height mainTime mainLevel)
open private mainTime_eq mainLevel_eq from BitSeedSelection

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 2400000

def fieldDegree (N : ℕ) : ℕ := degree 409 500 N

def fieldHeight (N : ℕ) : ℕ := height N (fieldDegree N)

def floorBits (N : ℕ) (B : ℚ) : ℕ := ⌈B * mainTime N / (83/100)⌉₊

theorem degree_eq {N : ℕ} (pos : 0 < N) :
    fieldDegree N = Wave3GPrivateTenMainInputs.degree N := by
  unfold fieldDegree Wave3GPrivateTenMainInputs.degree Wave3GPrivateTenMainInputs.δ
  simpa only [TenScreenSchedule.delta_10, Nat.cast_ofNat] using
    (BitSeedSelection.IntegerSchedule.degree_exact 409 500 N (by decide) (by decide) pos)

theorem height_eq {N : ℕ} (pos : 0 < N) :
    fieldHeight N = Wave3GPrivateTenMainInputs.fieldHeight N := by
  unfold fieldHeight Wave3GPrivateTenMainInputs.fieldHeight AuxiliaryPrintedScales.height
  rw [degree_eq pos]
  have dp : 0 < Wave3GPrivateTenMainInputs.degree N :=
    (show 0 < 3 by decide).trans_le (ActualFieldDegree.rounding _).2.1
  exact BitSeedSelection.IntegerSchedule.height_exact N _ pos dp

theorem base_eq {N : ℕ} (pos : 0 < N) (B : ℚ) :
    floorBits N B = Wave3GPrivateTenMainInputs.base N B := by
  rw [floorBits, Wave3GPrivateTenMainInputs.base, LatePrivateCutoffs.units,
    Nat.size_pow, Nat.add_sub_cancel, mainTime_eq pos]

def root (N : ℕ) (B : ℚ) (i : Fin 10) (u : RetimedMainCallbackCm.Limits) :
    BitPrivateTopInput.Params :=
  let e := mainLevel N (routes i)
  ⟨fieldHeight N, 2 ^ FifthWindowCase.boxBits e (floorBits N B),
    BitPrivateNumberSchedule.rational N, 2 ^ floorBits N B, 2 ^ mainLevel N (routes i+1),
    u.raw, u.alg, u.cand⟩

theorem root_eq {N : ℕ} (pos : 0 < N) (c : Plan N) (i : Fin 10) :
    root N c.floor i (c.root i) = c.top i := by
  unfold root Plan.top Wave3GPrivateTenMainInputs.width
  simp only [height_eq pos, mainLevel_eq pos, base_eq pos, BitPrivateNumberSchedule.rational_eq pos,
    FifthIncomingNormalization.y]

end RetimedMainNumeralsCm

#print axioms RetimedMainNumeralsCm.degree_eq
#print axioms RetimedMainNumeralsCm.root_eq
