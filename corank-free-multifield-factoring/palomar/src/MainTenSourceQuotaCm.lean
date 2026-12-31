/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceCleanCm

@[expose] public section

/-! The separate measured rank, rational and candidate counters on the
actual Main source after the retained child mask is applied. -/
noncomputable section
namespace MainTenSourceQuotaCm

open Finset FifthIncoming
open BitYSource.Rank (Request)
open MainTenSourceGateCm (rational ordinary)
open MainTenSourceCleanCm (clean)
open MainHybridTrialLawCm (domain)
open MainHybridFrameDebitCm (Prices)
open LatePrivateCutoffs (units)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

theorem prices {N : ℕ} (r : Request N) (s : ZMod r.s.q)
    (own : r.s.q=r.params.p)
    (slope : s=(r.s.r:ZMod r.s.q)*(r.s.Q:ZMod r.s.q)⁻¹)
    (pp : r.params.p.Prime) (hQ : r.s.Q∈fieldPrimes r.s.M) (hr : r.s.r∈offsets r.s.M)
    (pQ : r.params.p<r.s.Q) (bad : ∀ q : ℕ,ZMod q→Prop) {μ rd ad : ℝ}
    (positive : 0<μ) (ap : 0<ad)
    (alg : 1≤(units (3335/10000) N:ℝ)*ad)
    (raw : 8≤(units (3341/10000) N:ℝ)*rd*ad)
    (retained : μ/4≤((clean r bad).card:ℝ))
    (ordinaryCap : ((ordinary r).card:ℝ)≤3*μ/2)
    (carrier : ((r.s.V:ℝ)^2/r.params.p)*rd/2≤((rational r).card:ℝ))
    (mean : ((rational r).card:ℝ)*ad≤μ) :
    (rational r).Nonempty ∧ Prices (units (3335/10000) N) (units (3341/10000) N)
      (domain r s) (rational r) (ordinary r) (clean r bad) := by
  have kMore : 0<(clean r bad).card := Nat.cast_pos.mp ((div_pos positive (by norm_num)).trans_le retained)
  have sub : clean r bad⊆rational r := (MainTenSourceCleanCm.subset r bad).trans (filter_subset _ _)
  have rNonempty := (card_pos.mp kMore).mono sub
  have rank := MainTenSourceRankCm.reached r s own slope pp hQ hr pQ rNonempty
  have volume : 0≤(r.s.V:ℝ)^2/r.params.p := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have paid := MainTenCounterBudgetCm.prices N positive volume ap alg raw retained ordinaryCap carrier mean rank.2
  exact ⟨rNonempty,⟨paid.padded,paid.rational,paid.algebraic⟩⟩

end MainTenSourceQuotaCm

#print axioms MainTenSourceQuotaCm.prices
