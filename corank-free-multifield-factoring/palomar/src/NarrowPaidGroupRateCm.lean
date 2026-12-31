/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowPaidGroupCensusCm
public import NarrowStrictWorkJoinCm

@[expose] public section

/-! Convert the exact grouped field and rational charges to the two
source and bulk rates at the same fixed scheduled cutoff. -/
noncomputable section
namespace NarrowPaidGroupRateCm

open Filter Real BitYBackend IntegerInputScales
open NarrowCarrierRankWalkCm (rawBudget)
open NarrowActualCensusChargesCm (perField)
open NarrowRationalCarrierWidthCm (room)
open NarrowStrictWorkJoinCm (groups sourceRaw sharedRaw retainedSource retainedBulk)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6300000

def algebraicFare (entry : BitXCode.T) (N L : ℕ) :=
  5*room N L+3+NarrowUniformCarrierFareCm.fare entry N L (room N L)+3*L+20

theorem retained_le (entry : BitXCode.T) (N L cap : ℕ) (positive : 0<cap) :
    perField cap (room N L) L (NarrowUniformCarrierFareCm.fare entry N L (room N L))≤
      cap*algebraicFare entry N L := by
  have overhead : 3*L+20 ≤ cap*(3*L+20) :=
    Nat.le_mul_of_pos_left _ positive
  have split : cap*algebraicFare entry N L =
      cap*(5*room N L+3+NarrowUniformCarrierFareCm.fare entry N L (room N L))+cap*(3*L+20) := by
    rw [← Nat.mul_add]
    congr 1
  unfold perField
  rw [split]
  omega

theorem algebraic_rate {X : ℕ→Type} (entry : BitXCode.T) {L : Cost X} (bound : Rate 0 L) :
    Rate 0 (fun N x=>algebraicFare entry N (L N x)) := by
  let c := Rate.c (X:=X)
  have carrier := NarrowUniformCarrierRateCm.retainedRoom_rate bound
  have fee := NarrowUniformCarrierRateCm.rate entry bound carrier
  exact (((((c 5).left carrier).add (c 3)).add fee).add ((c 3).left bound)).add (c 20)

theorem counter_room {X : ℕ→Type} {a b : ℝ} {rationalCap raw : Cost X}
    (cap : Rate a rationalCap) (rank : Rate b raw) :
    Rate 0 (fun N x=>(rationalCap N x).size+(raw N x).size) :=
  cap.size.add rank.size

theorem scheduled {X : ℕ→Type} {B margin u W : ℝ} {η : ℚ} (entry : BitXCode.T)
    {q V tasks bulkV sourceRoom bulkRoom sourceCountRoom bulkCountRoom control measured : Cost X}
    (close : Coppersmith.b_copp<B) (marginPos : 0 ≤ margin) (window : 2*W-u ≤ B+margin/8)
    (etaPos : 0<(η:ℝ)) (pool : (η:ℝ) ≤ Coppersmith.eta_copp)
    (requests : Rate B tasks) (box : Rate W V) (bulkBox : Rate B bulkV)
    (prime : ∀ δ : ℝ,0<δ → ∀ᶠ N : ℕ in atTop,∀ x : X N,exp ((u-δ)*H N)≤(q N x:ℝ))
    (sourceWidth : Rate 0 sourceRoom) (bulkWidth : Rate 0 bulkRoom)
    (sourceCounters : Rate 0 sourceCountRoom) (bulkCounters : Rate 0 bulkCountRoom)
    (other : Rate (2*B+margin/4) control)
    (paid : ∀ᶠ N : ℕ in atTop,∀ x,measured N x≤
      sourceRaw N (tasks N x) (V N x) (q N x)
        (NarrowRationalCallbackFareCm.fare entry false N (sourceRoom N x) (sourceCountRoom N x))+
      2*sharedRaw N (bulkV N x) 2 (NarrowRationalCallbackFareCm.fare entry true N (bulkRoom N x) (bulkCountRoom N x))+
      retainedSource η N (tasks N x) (algebraicFare entry N (sourceRoom N x))+
      2*retainedBulk η N (algebraicFare entry N (bulkRoom N x))+control N x) :
    Rate (2*B+margin/4) measured :=
  NarrowStrictWorkJoinCm.reached_rate close marginPos window etaPos pool requests box bulkBox prime
    (NarrowRationalCallbackFareCm.rate entry false sourceWidth sourceCounters)
    (NarrowRationalCallbackFareCm.rate entry true bulkWidth bulkCounters)
    (algebraic_rate entry sourceWidth) (algebraic_rate entry bulkWidth) other paid

end NarrowPaidGroupRateCm

#print axioms NarrowPaidGroupRateCm.retained_le
#print axioms NarrowPaidGroupRateCm.scheduled
