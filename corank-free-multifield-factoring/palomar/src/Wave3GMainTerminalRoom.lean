/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RelaxedAuxiliaryTree
public import TenScreenSchedule

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalRoom

open RelaxedAuxiliaryTree TenScreenSchedule

/-- A terminal draw with the auxiliary noise size has numerical room
at the Main degree. The stock Main floor lies inside its tag window. -/
theorem room {B R : ℝ} (blo : 19/20≤B) (bhi : B≤24/25) (rlo : 3≤R) :
    auxTerminalLoss B R delta_10 < 17/20 ∧
    auxTerminalLoss B R delta_10 + 1/20 < B ∧
    9614997/10000000 < (97/100:ℝ) ∧ B < 97/100 ∧ 97/100 < 2*B ∧
    1/(3*delta_10*R) < 2*B-97/100-1/20 := by
  have dpos : 0<delta_10 := by norm_num [delta_10]
  have bp : 0<B := by linarith only [blo]
  have rp : 0<R := by linarith only [rlo]
  have ra : 1/(3*delta_10*R) ≤ 1/(3*delta_10*3) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left rlo (by positivity))
  have al : 1/(3*delta_10*B) ≤ 1/(3*delta_10*(19/20)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left blo (by positivity))
  have loss : auxTerminalLoss B R delta_10 =
      1/(3*delta_10*R) + 1/(3*delta_10*B) + delta_10/3 := by
    unfold auxTerminalLoss
    field_simp [dpos.ne',bp.ne',rp.ne']
    ring
  rw [loss]
  norm_num [delta_10] at ra al ⊢
  refine ⟨?_,?_,by linarith only [bhi],by linarith only [blo],?_⟩
  · linarith only [ra,al]
  · linarith only [ra,al,blo]
  · linarith only [ra,blo]

/-- Logarithmic noise contribution of the actual retimed Main box. -/
def mainNoiseRate : ℝ := (5001/5000)*(25/46)/(8975/11500)

def mainTerminalLoss (B R : ℝ) : ℝ :=
  1/(3*delta_10*R) + (1/delta_10+delta_10*B+mainNoiseRate)/(3*B)

/-- The actual resident Main noise must be included in its size.
At rational allowance 100 there is still terminal exponent room. -/
theorem resident_room {B R : ℝ} (blo : A_10≤B) (rlo : 100≤R) :
    mainTerminalLoss B R < 1899/2000 ∧
    mainTerminalLoss B R + 1/1000 < B ∧
    (1+B)/20 < 15*(1/delta_10+delta_10*B+mainNoiseRate)-33/delta_10 := by
  have dpos : 0<delta_10 := by norm_num [delta_10]
  have a0 : 0<A_10 := by norm_num [A_10]
  have bp : 0<B := a0.trans_le blo
  have A0 : 0<1/delta_10+mainNoiseRate := by norm_num [delta_10,mainNoiseRate]
  have ra : 1/(3*delta_10*R) ≤ 1/(3*delta_10*100) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left rlo (by positivity))
  have al : (1/delta_10+mainNoiseRate)/(3*B) ≤ (1/delta_10+mainNoiseRate)/(3*A_10) :=
    div_le_div_of_nonneg_left A0.le (by positivity)
      (mul_le_mul_of_nonneg_left blo (by norm_num))
  have splitLoss : (1/delta_10+delta_10*B+mainNoiseRate)/(3*B) =
      (1/delta_10+mainNoiseRate)/(3*B)+delta_10/3 := by
    field_simp [dpos.ne',bp.ne']
    ring
  rw [mainTerminalLoss,splitLoss]
  norm_num [A_10,delta_10,mainNoiseRate] at ra al blo ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [ra,al]
  · linarith only [ra,al,blo]
  · linarith only [blo]

end Wave3GMainTerminalRoom

#print axioms Wave3GMainTerminalRoom.room

#print axioms Wave3GMainTerminalRoom.resident_room
