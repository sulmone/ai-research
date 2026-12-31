/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTerminalRoom

@[expose] public section

noncomputable section
namespace Wave3GMainWidenedRoom

open TenScreenSchedule Wave3GMainTerminalRoom

def searchWidth (B : ℝ) : ℝ := B+1/100

def loss (B R : ℝ) : ℝ :=
  1/(3*delta_10*R)+(1/delta_10+delta_10*searchWidth B+mainNoiseRate)/(3*B)

/-- Wider search and the same algebraic cutoff pay both the
reached population through .97 and the stronger signed-phase reserve. -/
theorem reserve {B R : ℝ} (blo : A_10≤B) (rlo : 1000≤R) :
    loss B R < 949/1000 ∧
    loss B R + 1/1000 < B ∧
    3/1000 < 2*searchWidth B - 97/100 - loss B R ∧
    (1+B)/10 < 15*(1/delta_10+delta_10*searchWidth B+mainNoiseRate)-33/delta_10 := by
  have dpos : 0<delta_10 := by norm_num [delta_10]
  have Apos : 0<A_10 := by norm_num [A_10]
  have bp : 0<B := Apos.trans_le blo
  have rp : 0<R := by linarith only [rlo]
  let c := 1/delta_10+delta_10/100+mainNoiseRate
  have cp : 0<c := by norm_num [c,delta_10,mainNoiseRate]
  have r := one_div_le_one_div_of_le (by positivity : 0<3*delta_10*1000)
    (mul_le_mul_of_nonneg_left rlo (by positivity : 0≤3*delta_10))
  have a := div_le_div_of_nonneg_left cp.le (by positivity : 0<3*A_10)
    (mul_le_mul_of_nonneg_left blo (by norm_num : (0:ℝ)≤3))
  have s : loss B R = 1/(3*delta_10*R)+c/(3*B)+delta_10/3 := by
    unfold loss searchWidth c
    field_simp [dpos.ne',bp.ne',rp.ne']
    ring
  have cap : loss B R < 9487/10000 := by
    rw [s]
    norm_num [c,delta_10,mainNoiseRate,A_10] at r a ⊢
    linarith only [r,a]
  unfold searchWidth
  norm_num [delta_10,mainNoiseRate,A_10] at blo ⊢
  constructor
  · linarith only [cap]
  refine ⟨?_,?_,?_⟩
  · linarith only [cap,blo]
  · linarith only [cap,blo]
  · linarith only [blo]

end Wave3GMainWidenedRoom

#print axioms Wave3GMainWidenedRoom.reserve
