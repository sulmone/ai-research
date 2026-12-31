/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowReachedGroupBillsCm
public import NarrowScheduledCapsCm
public import CofinalOddNarrowCostCm
public import CofinalFixedIndexClosureCm
public import ScheduledNativeClockCm

@[expose] public section

/-! Combine the source rational budget, both bulk census passes, the
source and shared-bulk retained charges, and measured native overhead.
The strict cutoff is the same one printed by the scheduled clock. -/
noncomputable section
namespace NarrowStrictWorkJoinCm

open Filter Real BitYBackend IntegerInputScales
open NarrowCarrierRankWalkCm (rawBudget)
open NarrowScheduledCapsCm (sourceCap bulkCap)
open ScheduledNativeClockCm (gen cutoff)

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 6150000

variable {X : ℕ → Type}

abbrev groups (N : ℕ) := AddressGroupAmplificationCm.groups N

def sourceRaw (N tasks V q fare : ℕ) := groups N*(tasks*(rawBudget V q*(fare+2)+1))
def sharedRaw (N V q fare : ℕ) := groups N*(rawBudget V q*(fare+2)+1)
def retainedSource (η : ℚ) (N tasks fare : ℕ) := groups N*(tasks*(LatePrivateCutoffs.units η N*(sourceCap N*fare)))
def retainedBulk (η : ℚ) (N fare : ℕ) := groups N*(LatePrivateCutoffs.units η N*(bulkCap N*fare))

theorem source_raw_rate {B margin u W : ℝ} {q V tasks fare : Cost X}
    (marginPos : 0 ≤ margin) (width : 2*W-u ≤ B+margin/8)
    (demand : Rate B tasks) (box : Rate W V)
    (prime : ∀ δ : ℝ,0<δ → ∀ᶠ N : ℕ in atTop,∀ x : X N,exp ((u-δ)*H N)≤(q N x:ℝ))
    (localFare : Rate 0 fare) :
    Rate (2*B+margin/4) (fun N x=>sourceRaw N (tasks N x) (V N x) (q N x) (fare N x)) := by
  have addresses : Rate (X:=X) 0 (fun N _=>groups N) := (Rate.c 8).left Rate.bits
  have fuel := NarrowCarrierRankWalkCm.raw_budget_rate (add_nonneg demand.sign (by positivity)) width box prime
  have localWork := (fuel.right (localFare.add (Rate.c 2))).add ((Rate.c 1).widen fuel.sign)
  exact (addresses.left (demand.mul localWork)).widen (by linarith only [marginPos])

theorem shared_raw_rate {B : ℝ} {q V fare : Cost X} (box : Rate B V) (localFare : Rate 0 fare) :
    Rate (2*B) (fun N x=>sharedRaw N (V N x) (q N x) (fare N x)) := by
  have addresses : Rate (X:=X) 0 (fun N _=>groups N) := (Rate.c 8).left Rate.bits
  have fuel : Rate (2*B) (fun N x=>rawBudget (V N x) (q N x)) := by
    have bound := (((Rate.c 4).left (box.mul box)).add ((Rate.c 2).widen (add_nonneg box.sign box.sign)))
    rw [show B+B=2*B by ring] at bound
    apply bound.mono
    exact Eventually.of_forall fun N x=>by
      unfold rawBudget
      rw [pow_two]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) _
  have localWork := (fuel.right (localFare.add (Rate.c 2))).add ((Rate.c 1).widen fuel.sign)
  exact addresses.left localWork

theorem reached_rate {B margin u W : ℝ} {η : ℚ}
    {q V target bulkQ bulkV sourceRat bulkRat sourceAlg bulkAlg control measured : Cost X}
    (close : Coppersmith.b_copp<B) (marginPos : 0 ≤ margin) (window : 2*W-u ≤ B+margin/8)
    (etaPos : 0<(η:ℝ)) (pool : (η:ℝ) ≤ Coppersmith.eta_copp)
    (demand : Rate B target) (box : Rate W V) (bulkBox : Rate B bulkV)
    (prime : ∀ δ : ℝ,0<δ → ∀ᶠ N : ℕ in atTop,∀ x : X N,exp ((u-δ)*H N)≤(q N x:ℝ))
    (sourceRational : Rate 0 sourceRat) (bulkRational : Rate 0 bulkRat)
    (sourceAlgebraic : Rate 0 sourceAlg) (bulkAlgebraic : Rate 0 bulkAlg)
    (other : Rate (2*B+margin/4) control)
    (dominated : ∀ᶠ N : ℕ in atTop,∀ x,measured N x≤
      sourceRaw N (target N x) (V N x) (q N x) (sourceRat N x) +
      2*sharedRaw N (bulkV N x) (bulkQ N x) (bulkRat N x)+
      retainedSource η N (target N x) (sourceAlg N x)+2*retainedBulk η N (bulkAlg N x)+control N x) :
    Rate (2*B+margin/4) measured := by
  have source := source_raw_rate marginPos window demand box prime sourceRational
  have shared := ((Rate.c 2).left (shared_raw_rate (q:=bulkQ) bulkBox bulkRational)).widen
    (show 2*B≤2*B+margin/4 by linarith only [marginPos])
  have shaved : 2*B-7/100≤2*B+margin/4 := by linarith only [marginPos]
  have retained : Rate (2*B+margin/4) (fun N x=>retainedSource η N (target N x) (sourceAlg N x)) :=
    (NarrowScheduledCapsCm.retained_work close etaPos pool demand sourceAlgebraic).widen shaved
  have ordinary : Rate (2*B+margin/4) (fun N x=>2*retainedBulk η N (bulkAlg N x)) :=
    ((Rate.c 2).left (NarrowScheduledCapsCm.retained_bulk_work close etaPos pool bulkAlgebraic)).widen shaved
  exact ((((source.add shared).add retained).add ordinary).add other).mono dominated

theorem same_cutoff {a : ℝ} (k : ℕ) {measured : Cost X} (bound : Rate a measured)
    (strict : a<(BitYCutoffCm.coefficient (gen k):ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ x,measured N x ≤ cutoff k N/2 ∧ measured N x ≤ cutoff k N-cutoff k N/2 := by
  have fits := CofinalFixedIndexClosureCm.fits (gen k) ((Rate.c 2).left bound) strict
  filter_upwards [fits] with N fit
  intro x
  have within : 2*measured N x ≤ cutoff k N := fit x
  omega

end NarrowStrictWorkJoinCm

#print axioms NarrowStrictWorkJoinCm.source_raw_rate
#print axioms NarrowStrictWorkJoinCm.shared_raw_rate
#print axioms NarrowStrictWorkJoinCm.reached_rate
#print axioms NarrowStrictWorkJoinCm.same_cutoff
