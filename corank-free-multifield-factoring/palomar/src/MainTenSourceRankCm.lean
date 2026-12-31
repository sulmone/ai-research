/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridTrialLawCm
public import MainRoutedRaw
public import Batteries.Tactic.OpenPrivate
import all MainRoutedRaw

@[expose] public section

/-! The padded congruence rank bound for the actual unmarked Main request. -/
namespace MainTenSourceRankCm

open Finset FifthIncoming
open FifthOwnRationalPopulation (points)
open FifthOwnRawSearch (rankSpace)
open FifthChildRationalPopulation (rawBox)
open private pointsSubset rawBoxBound from MainRoutedRaw

set_option autoImplicit false

theorem strip {y M V p Q r : ℕ} (pp : p.Prime) (hQ : Q ∈ fieldPrimes M)
    (hr : r ∈ offsets M) (pQ : p < Q) (nonempty : (points y M V p Q r).Nonempty) :
    let domain := rawBox p M V Q r ((r : ZMod p) * (Q : ZMod p)⁻¹)
    points y M V p Q r ⊆ domain ∧ (rankSpace domain.card : ℝ) ≤ 4 * ((V : ℝ)^2 / p) + 2 := by
  intro domain
  have sub : points y M V p Q r ⊆ domain := pointsSubset pp hQ hr pQ
  have pos : 0 < domain.card := (card_pos.mpr nonempty).trans_le (card_le_card sub)
  have v : domain.card ≤ 2 * (V^2 / p) + 1 := rawBoxBound pp hQ hr pQ nonempty
  have cardinal : (domain.card : ℝ) ≤ 2 * (((V^2 / p : ℕ) : ℝ)) + 1 := by exact_mod_cast v
  have fl : (((V^2 / p : ℕ) : ℝ)) ≤ (V : ℝ)^2 / p := by
    rw [←Nat.cast_pow]
    exact Nat.cast_div_le
  have pad : (rankSpace domain.card : ℝ) ≤ 2 * domain.card := by
    exact_mod_cast (FifthChildRationalPopulation.rankSpaceBounds pos).2
  exact ⟨sub, by linarith only [cardinal, fl, pad]⟩

theorem reached {N : ℕ} (request : BitYSource.Rank.Request N) (s : ZMod request.s.q)
    (own : request.s.q = request.params.p)
    (slope : s = (request.s.r : ZMod request.s.q) * (request.s.Q : ZMod request.s.q)⁻¹)
    (pp : request.params.p.Prime)
    (hQ : request.s.Q ∈ fieldPrimes request.s.M) (hr : request.s.r ∈ offsets request.s.M)
    (pQ : request.params.p < request.s.Q)
    (nonempty : (points request.params.y request.s.M request.s.V request.params.p request.s.Q request.s.r).Nonempty) :
    points request.params.y request.s.M request.s.V request.params.p request.s.Q request.s.r ⊆
      MainHybridTrialLawCm.domain request s ∧
    (rankSpace (MainHybridTrialLawCm.domain request s).card : ℝ) ≤
      4 * ((request.s.V : ℝ)^2 / request.params.p) + 2 := by
  have d : MainHybridTrialLawCm.domain request s =
      rawBox request.params.p request.s.M request.s.V request.s.Q request.s.r
        ((request.s.r : ZMod request.params.p) * (request.s.Q : ZMod request.params.p)⁻¹) := by
    rw [slope]
    unfold MainHybridTrialLawCm.domain
    rw [own]
  rw [d]
  exact strip pp hQ hr pQ nonempty

end MainTenSourceRankCm

#print axioms MainTenSourceRankCm.reached
