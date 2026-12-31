/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalActualMainRootDebitCm
public import MainTenRootCountPriceCm

@[expose] public section

/-! The native gate's clean set is the ordinary set less the reached
child mask. Its counters use the original measured carrier and centre. -/
noncomputable section
namespace CofinalMainReachedCountsCm

open Filter Finset Real IntegerInputScales
open BitYSource.Rank (Request)
open MainTenSourceGateCm (rational ordinary)
open MainTenSourceCleanCm (clean)
open CofinalActualMainRootDebitCm (Counts)
open OriginalMainScalarObservation (scalarConstant)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7100000

def lost {N : ℕ} (r : Request N) (bad : ∀ q : ℕ,ZMod q→Prop) :=
  ordinary r \ clean r bad

theorem count_balance {N : ℕ} (r : Request N) (bad : ∀ q : ℕ,ZMod q→Prop) :
    ((lost r bad).card:ℝ)+((clean r bad).card:ℝ)=((ordinary r).card:ℝ) := by
  exact_mod_cast card_sdiff_add_card_eq_card (MainTenSourceCleanCm.subset r bad)

theorem prices {Cᵣ Cₐ : ℝ} (rat : 0<Cᵣ) (alg : 0<Cₐ) :
    ∀ᶠ N : ℕ in atTop,∀ (r : Request N) (bad : ∀ q : ℕ,ZMod q→Prop) (μ : ℝ),
      let rd := Cᵣ*exp (-((6/10000:ℝ)*H N))
      let ad := Cₐ*exp (-((333/1000:ℝ)*H N))
      0<μ → |((ordinary r).card:ℝ)-μ|≤μ/2 → ((lost r bad).card:ℝ)≤μ/4 →
      ((r.s.V:ℝ)^2/r.params.p)*rd/2≤((rational r).card:ℝ) →
      ((rational r).card:ℝ)*ad≤μ →
      Counts r bad μ rd ad := by
  filter_upwards [MainTenCounterBudgetCm.capacities rat alg] with N capacities
  intro r bad μ rd ad positive typical debit carrier centre
  obtain ⟨budgetA,budgetRaw⟩ := capacities
  obtain ⟨lower,upper⟩ := abs_le.mp typical
  have balance := count_balance r bad
  exact ⟨positive,mul_pos alg (exp_pos _),budgetA,budgetRaw,
    by linarith only [debit,balance,lower],by linarith only [upper],carrier,centre⟩

end CofinalMainReachedCountsCm

#print axioms CofinalMainReachedCountsCm.count_balance
#print axioms CofinalMainReachedCountsCm.prices
