/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideMainDemandCm
public import LateAuxiliarySchedule
import all LateAuxiliarySchedule

@[expose] public section

/-! The high request queue includes exactly the in-range reached Main
factor occurrences. Its stock upper cap is the auxiliary source cap. -/
noncomputable section
namespace WideDemandRangesCm

open BitTape
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainKeys)
open MainInternalChildLoop (Outcome)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

theorem selected {N : ℕ} (rows : List (Record N)) (lo hi p : ℕ)
    (hit : p ∈ WideMainDemandCm.primes lo hi rows) :
    lo<p ∧ p≤hi ∧ HistoryDemandClosureCm.MainOffered rows p := by
  obtain ⟨ks,source,key⟩ := (BandDemandTargetMountCm.key_mem (WideMainDemandCm.demand lo hi rows) p).mp hit
  obtain ⟨⟨i,o⟩,live,eq⟩ := List.mem_map.mp source
  subst ks
  cases o with
  | failed => cases key
  | factor d good => cases key
  | row rs =>
    obtain ⟨r, hr, hw⟩ := List.mem_flatMap.mp key
    obtain ⟨a, ha, fact⟩ := List.mem_flatMap.mp hw
    obtain ⟨lower,upper,e,actual⟩ := (BandLowerDependenciesCm.prime_mem lo hi p _).mp fact
    refine ⟨lower,upper,(i,.row rs),live,?_⟩
    change p ∈ PrivateDescendantTagsCm.recordKeys 0 p rs
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨a,ha,
      (BandLowerDependenciesCm.prime_mem 0 p p _).mpr ⟨by omega,le_rfl,e,actual⟩⟩⟩

theorem stock_endpoint (k N : ℕ) :
    LateAuxiliarySchedule.parentAt k (LateAuxiliarySchedule.first k) N = FifthOwnRationalPopulation.rationalCutoff N :=
  rfl

theorem needed {N : ℕ} (rows : List (Record N)) (top p : ℕ) :
    p ∈ WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) rows ↔
      top<p ∧ p≤FifthOwnRationalPopulation.rationalCutoff N ∧
        HistoryDemandClosureCm.MainOffered rows p := by
  constructor
  · exact selected rows top _ p
  · rintro ⟨above,below,seen⟩
    exact WideMainDemandCm.stock_inputs rows seen above below

end WideDemandRangesCm

#print axioms WideDemandRangesCm.needed
#print axioms WideDemandRangesCm.stock_endpoint
