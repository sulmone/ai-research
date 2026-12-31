/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWidePrepareRateCm
public import WideDirectFixedClockCm

@[expose] public section

/-! Sum the actual wide preparation and the exact reached queue cap
at the same charged native wide prefix. -/
noncomputable section
namespace CofinalWideNativePrefixRateCm

open Filter BitTape BitXCode BitYBackend
open WideAuxNumericScheduleCm (Rates)
open WideReachedContextCodecCm (Input)
open RelaxedDispatchCm (Mount)
open CappedPrivateDescendantDemandCm (Record)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

def price {N : ℕ} (r : Rates) (q : ProbePlanNumbersCm.Query) (x : Input) (seed : T)
    (c : Mount N) (W alg occurrence ordinal lo hi firstLo firstHi B K : ℕ) (main : List (Record N)) : ℕ :=
  WideEnumeratedReachedPrefixCm.prepareFee r q x seed + 1 +
    WideDirectFixedPrefixCm.cap c W alg occurrence ordinal lo hi firstLo firstHi
      (WideDirectArchiveRoomsCm.room B) K main

theorem rate {X : ℕ → Type} {a b : ℝ} (r : Rates)
    (q : ∀ N, X N → ProbePlanNumbersCm.Query) (x : ∀ N, X N → Input) (seed : ∀ N, X N → T)
    (cfg : ∀ N, X N → Mount N) (main : ∀ N, X N → List (Record N))
    (W alg occurrence ordinal lo hi firstLo firstHi B K : Cost X)
    (prepared : Rate 0 (fun N z => WideEnumeratedReachedPrefixCm.prepareFee r (q N z) (x N z) (seed N z)))
    (demandCount : Rate a (fun N z => (WideMainDemandCm.primes (lo N z) (hi N z) (main N z)).length))
    (demandWork : Rate a (fun N z => WideMainDemandCm.fee (lo N z) (hi N z)
      (firstLo N z) (firstHi N z) (K N z) (main N z)))
    (core : Rate b (fun N z => WideDirectDescentCm.price (cfg N z) (W N z) (alg N z)))
    (address : Rate 0 (fun N z => (WideMainDemandCm.info (lo N z) (hi N z) (main N z)).u))
    (room : Rate 0 B)
    (geometry : ∀ᶠ N : ℕ in atTop, ∀ z : X N,
      WideDirectCoefficientCm.Ready (cfg N z) (W N z) ∧
      (∀ R,(cfg N z).field.Active R →
        WideDirectDescentCm.reportUnit (cfg N z) (W N z)*LateInternalGatePrices.genus R.child ≤ alg N z) ∧
      (∀ p ∈ WideMainDemandCm.primes (lo N z) (hi N z) (main N z),p.size ≤ W N z) ∧
      W N z ≤ B N z ∧ 2 ≤ B N z ∧ (occurrence N z).size ≤ B N z ∧
      (ordinal N z+(WideMainDemandCm.primes (lo N z) (hi N z) (main N z)).length).size ≤ B N z ∧
      WideDirectDescentCm.area (cfg N z) (W N z) (WideDirectDescentCm.depth (cfg N z)) ≤ B N z) :
    Rate (a+b) (fun N z => price r (q N z) (x N z) (seed N z) (cfg N z) (W N z) (alg N z)
      (occurrence N z) (ordinal N z) (lo N z) (hi N z) (firstLo N z) (firstHi N z) (B N z) (K N z) (main N z)) := by
  obtain ⟨d,uniform⟩ := WideDirectFixedClockCm.uniform
  have cap := WideDirectFixedClockCm.rate cfg main W alg lo hi firstLo firstHi K B d
    demandCount demandWork core address room
  have front := prepared.add (Rate.c 1)
  apply ((front.widen cap.sign).add cap).mono
  filter_upwards [geometry] with N conditions
  intro z
  obtain ⟨ready,reports,fits,width,pos,field,index,area⟩ := conditions z
  have charged := uniform ready (alg N z) (occurrence N z) (ordinal N z) (lo N z) (hi N z)
    (firstLo N z) (firstHi N z) (B N z) (K N z) (main N z) reports fits width pos field index area
  exact add_le_add le_rfl charged

end CofinalWideNativePrefixRateCm

#print axioms CofinalWideNativePrefixRateCm.rate
