/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedSmoothPriceCm
public import MainTenCounterBudgetCm
public import Batteries.Tactic.OpenPrivate
import all MainTenCounterBudgetCm

@[expose] public section

/-! The literal fast and ordinary Main quotas pay their different
marked smooth-reference losses with the same rational carrier reserve. -/
noncomputable section
namespace MainMarkedCounterBudgetCm

open Filter Real IntegerInputScales
open LatePrivateCutoffs (units)
open MainMarkedSmoothPriceCm (loss)
open private buys from MainTenCounterBudgetCm

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3700000

def alg (B : ℚ) (fast : Bool) := if fast then (3335/10000:ℚ) else B-1/100000
def raw (B : ℚ) (fast : Bool) := if fast then (3341/10000:ℚ) else B-1/100000

theorem capacities {B : ℚ} (lower : (9508/10000:ℝ)≤B) {Cᵣ Cₐ : ℝ} (rat : 0<Cᵣ) (algPos : 0<Cₐ) :
    ∀ᶠ N : ℕ in atTop, ∀ fast : Bool,
      let rd := Cᵣ*exp (-((6/10000:ℝ)*H N))
      let ad := Cₐ*exp (-(loss fast*H N))
      1≤(units (alg B fast) N:ℝ)*ad ∧ 8≤(units (raw B fast) N:ℝ)*rd*ad := by
  have bpos : (0:ℝ)<(B-1/100000:ℚ) := by push_cast; linarith only [lower]
  have aGap : (941/1000:ℝ)<(B-1/100000:ℚ) := by push_cast; linarith only [lower]
  have rGap : (9416/10000:ℝ)<(B-1/100000:ℚ) := by push_cast; linarith only [lower]
  filter_upwards [MainTenCounterBudgetCm.capacities rat algPos,
    buys bpos aGap algPos (K:=1) (by norm_num),
    buys bpos rGap (mul_pos rat algPos) (K:=8) (by norm_num)] with N fast ordinaryA ordinaryR
  intro high rd ad
  cases high
  · constructor
    · simpa only [alg,loss,ite_eq_right (by decide : false≠true),ad,mul_assoc] using ordinaryA
    · change (8:ℝ)≤(units (B-1/100000) N:ℝ)*(Cᵣ*exp (-((6/10000:ℝ)*H N)))*
        (Cₐ*exp (-((941/1000:ℝ)*H N)))
      calc
        _ ≤ (units (B-1/100000) N:ℝ)*(Cᵣ*Cₐ)*exp (-((9416/10000:ℝ)*H N)) := ordinaryR
        _ = _ := by
          rw [show -((9416/10000:ℝ)*H N)=-((6/10000:ℝ)*H N)+-((941/1000:ℝ)*H N) by ring,exp_add]
          ring
  · exact fast

end MainMarkedCounterBudgetCm

#print axioms MainMarkedCounterBudgetCm.capacities
