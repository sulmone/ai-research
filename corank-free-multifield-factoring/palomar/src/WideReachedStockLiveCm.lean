/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedErasureKeysCm
public import WideAuxCarrierMountCm
public import Batteries.Tactic.OpenPrivate
import all WideAuxCarrierMountCm

@[expose] public section

/-! Actual rational-factor certificates certify the literal wide root
test at its mounted endpoints. -/
noncomputable section
namespace WideReachedStockLiveCm

open Real Filter BitTape IntegerInputScales
open CappedPrivateDescendantDemandCm (Record)
open FifthOwnRationalPopulation (rationalCutoff rationalBits timeTop)
open WideAuxNumericScheduleCm (Rates mount algebraicBase)
open RelaxedDispatchCm (Mount)
open private first_limit from WideAuxCarrierMountCm
open scoped Topology

set_option maxRecDepth 28000
set_option maxHeartbeats 4500000

variable {N : ℕ}

def RationalPrimes (main : List (Record N)) : Prop :=
  ∀ i rows, (i,.row rows)∈main →
    ∀ r∈rows, ∀ a∈r.2, ∀ f∈a.rational, f.1.Prime

theorem offered_prime {main : List (Record N)} (proof : RationalPrimes main) {p : ℕ}
    (seen : HistoryDemandClosureCm.MainOffered main p) : p.Prime := by
  obtain ⟨⟨i,o⟩,inMain,key⟩ := seen
  cases o with
  | failed => cases key
  | factor d proper => cases key
  | row rows =>
    obtain ⟨r,hr,chosen⟩ := List.mem_flatMap.mp key
    obtain ⟨a,ha,printed⟩ := List.mem_flatMap.mp chosen
    obtain ⟨_,_,e,fac⟩ := (BandLowerDependenciesCm.prime_mem 0 p p a.rational).mp printed
    exact proof i rows inMain r hr a ha (p,e) fac

theorem parent (r : Rates) (f : Public.Field N) (pos : 0<N) :
    (mount r f).field.S.first.parent = rationalCutoff N := by
  change (WideAuxNumericScheduleCm.first r N f.d).parent=rationalCutoff N
  rw [first_limit r f.d pos]
  unfold AuxiliaryPrintedScales.alphabet AuxiliaryPrintedScales.bits AuxiliaryPrintedScales.time
    RetimedWideGeometryCm.sourceCap rationalCutoff rationalBits FifthWindowCase.timeBits FifthWindowCase.mainDegree
  norm_num

theorem live (c : Mount N) (top : ℕ) (main : List (Record N)) (proof : RationalPrimes main)
    (base : c.field.S.base≤top) (upper : rationalCutoff N≤c.field.S.first.parent) :
    ∀ p∈WideMainDemandCm.primes top (rationalCutoff N) main,
      ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p=true := by
  intro p key
  obtain ⟨ks,rows,mem⟩ := (BandDemandTargetMountCm.key_mem _ _).mp key
  have queried : p∈(CappedPrivateDescendantDemandCm.requests top (rationalCutoff N) main).flatten :=
    List.mem_flatten.mpr ⟨ks,rows,mem⟩
  obtain ⟨above,below,offered⟩ := WideReachedErasureKeysCm.request_interval queried
  exact (ReachedAuxiliarySource.interval_iff c.field.rh c.field.grh _ _ _).mpr
    ⟨offered_prime proof offered,base.trans_lt above,below.trans upper⟩

theorem below_narrow (r : Rates) (positive : 0<(r.base:ℝ)) (less : (r.base:ℝ)<103/100) :
    ∀ᶠ N : ℕ in atTop, algebraicBase r N≤AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103/100) N := by
  obtain ⟨z,left,right⟩ := exists_between less
  have base := (LatePrivateCutoffs.units_limit positive).eventually (Iio_mem_nhds left)
  have narrow := (AuxiliaryPrintedScales.alphabetScale Coppersmith.kappa_u (103/100)
    Coppersmith.kappa_u_pos (by norm_num)).eventually (Ioi_mem_nhds right)
  filter_upwards [base,narrow,timeTop.eventually_gt_atTop 0] with N b n h
  have edge := ((div_lt_iff₀ h).mp b).trans ((lt_div_iff₀ h).mp n)
  have bp : (0:ℝ)<algebraicBase r N := by unfold algebraicBase LatePrivateCutoffs.units; positivity
  have np : (0:ℝ)<AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103/100) N :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact Nat.cast_le.mp ((Real.log_lt_log_iff bp np).mp edge).le

end WideReachedStockLiveCm

#print axioms WideReachedStockLiveCm.parent
#print axioms WideReachedStockLiveCm.live
#print axioms WideReachedStockLiveCm.below_narrow
