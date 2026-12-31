/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandScreenCm
public import AuxiliaryExecutedGatePrice
import all AuxiliaryExecutedGatePrice

@[expose] public section

/-! Retain the strong confidence factor for an ordinary narrow
report on the exact stopped reader used by the physical screen. -/
noncomputable section
namespace NarrowReportMissCm

open BitTape Filter Real Finset
open FairStoppedSuffix.Reader
open FifthPrintedGateWiring (Report accepts paid misses)
open ReachedProductMeanDraft (avg)
open scoped Classical Topology

set_option maxRecDepth 31000
set_option maxHeartbeats 5000000

def reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N y a : ℕ) :=
  ReachedFloorTrialDraft.rational rh grh N y a

def missed (y a : ℕ) (r : Report) : ℝ := if accepts y a r.factors then 0 else 1

theorem read_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N base y a : ℕ) :
    (reader rh grh N y a).read=BitYSource.read rh grh false N base y a := by
  symm
  exact BitPrivateReportInput.rational_eq rh grh BitCantorBudgetedTrial.execute
    (BitCantorBudgetedTrial.exact_trial rh grh) N y a

theorem uniform (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) :
    ∀ᶠ y : ℕ in atTop, ∀ N a : ℕ, 0<a → a≤N^3 → SmoothIntervals.smooth y a →
      (reader rh grh N y a).mean (missed y a)≤(6*(N.size:ℝ))/(2:ℝ)^(128*N.size) := by
  filter_upwards [AuxiliaryExecutedGatePrice.raw rh lpp] with y confidence
  intro N a pos fit sm
  let G := AuxiliaryExecutedGatePrice.Coins N y
  let outcomes := AuxiliaryExecutedGatePrice.report N y a
  let bad := misses N y a outcomes
  let denom := Fintype.card G
  have dp : 0<(denom:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α:=G))
  have positive : 0<(2:ℝ)^(128*N.size) := pow_pos (by norm_num) _
  have exp := (Nat.mul_le_mul_left (2^(128*N.size))
    (FifthPrintedGateWiring.missesFromTrees N y (MainExecutedRationalGate.report N y a) sm)).trans
    (confidence N a pos fit)
  have rate : ((2:ℝ)^(128*N.size))*bad.card ≤ (2*(a.size:ℝ))*denom := by
    exact_mod_cast exp
  have bits : a.size≤3*N.size := by
    apply Nat.size_le.mpr
    have upper := Nat.pow_lt_pow_left (Nat.lt_size_self N) (by decide : (3:ℕ)≠0)
    rw [←pow_mul,Nat.mul_comm N.size 3] at upper
    exact fit.trans_lt upper
  have nbits : (a.size:ℝ)≤3*N.size := by exact_mod_cast bits
  have sum : (∑ g : G,missed y a (outcomes g))=(bad.card:ℝ) := by
    have term (g : G) :
        missed y a (outcomes g)=(if ¬paid N y a (outcomes g) then (1:ℝ) else 0) := by
      by_cases checked : accepts y a (outcomes g).factors <;>
        simp [missed,paid,outcomes,AuxiliaryExecutedGatePrice.noGlobal,checked]
    simp only [term,←sum_filter,sum_const,nsmul_eq_mul,mul_one,bad,misses]
    apply congrArg (fun s : Finset G=>(s.card:ℝ))
    ext g
    simp
  rw [reader,ReachedFloorTrialDraft.rational_mean]
  change (∑ g : G,missed y a (outcomes g))/(denom:ℝ)≤_
  rw [sum,div_le_div_iff₀ dp positive]
  rw [mul_comm (bad.card:ℝ)]
  exact rate.trans (mul_le_mul_of_nonneg_right (by linarith only [nbits]) dp.le)

end NarrowReportMissCm

#print axioms NarrowReportMissCm.uniform
