/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealWinningFloorCm

@[expose] public section

/-! A priced absolute failure with a larger exponent buys a relative
debit on the admitted finite experiment. -/
noncomputable section
namespace CofinalRelativeLossCm

open Filter Real IntegerInputScales
open PrivateVirtualUniform (prob prob_mono)

set_option maxRecDepth 26000
set_option maxHeartbeats 4100000

theorem compare (price factor loss tail : ℝ) (factorPos : 0<factor) (gap : loss<tail) :
    ∀ᶠ N : ℕ in atTop,price*exp (-tail*H N) ≤ factor*exp (-loss*H N) := by
  let ratio := max 1 (price/factor)
  have ratioPos : 0<ratio := zero_lt_one.trans_le (le_max_left _ _)
  have gapPos : 0<tail-loss := sub_pos.mpr gap
  filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log ratio/(tail-loss))]
    with N large
  have threshold : log ratio≤(tail-loss)*H N :=
    ((div_le_iff₀ gapPos).mp large).trans_eq (mul_comm _ _)
  have charge : price/factor≤exp ((tail-loss)*H N) :=
    (le_max_right _ _).trans ((log_le_iff_le_exp ratioPos).mp threshold)
  have scaled := mul_le_mul_of_nonneg_right ((div_le_iff₀ factorPos).mp charge)
    (Real.exp_pos (-tail*H N)).le
  refine scaled.trans_eq ?_
  calc
    _ = factor*(exp ((tail-loss)*H N)*exp (-tail*H N)) := by ring
    _ = factor*exp (-loss*H N) := by
      rw [←Real.exp_add,show (tail-loss)*H N+(-tail*H N)=-loss*H N by ring]

theorem restricted (price share weight loss tail : ℝ) (sharePos : 0<share) (wt : 0<weight)
    (gap : loss<tail) :
    ∀ᶠ N : ℕ in atTop,∀ (X : Type*) [Fintype X] (admit fail : X→Prop),
      weight*exp (-loss*H N) ≤ prob admit →
      prob fail ≤ price*exp (-tail*H N) →
        prob (fun x=>admit x ∧ fail x) ≤ share*prob admit := by
  filter_upwards [compare price (share*weight) loss tail (mul_pos sharePos wt) gap] with N small
  intro X finite admit fail floor priced
  have included := prob_mono (p:=fun x=>admit x ∧ fail x) (q:=fail) (fun _ h=>h.2)
  rw [mul_assoc] at small
  exact ((included.trans priced).trans small).trans (mul_le_mul_of_nonneg_left floor sharePos.le)

end CofinalRelativeLossCm

#print axioms CofinalRelativeLossCm.restricted
