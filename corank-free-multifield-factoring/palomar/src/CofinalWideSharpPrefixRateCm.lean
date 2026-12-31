/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideResidentGeometryCm
public import CofinalWideDemandMeasureCm
public import CofinalWideNativePrefixRateCm

@[expose] public section

/-! Rate of the enumerated Wide prefix on the reached field and the
numbered Main demand archive. -/
noncomputable section
namespace CofinalWideSharpPrefixRateCm

open Filter BitTape BitXCode BitYBackend
open TreeIO (width)
open CappedPrivateDescendantDemandCm (Record)
open WideAuxNumericScheduleCm (Rates)
open CofinalWideResidentGeometryCm (Reached resident config levels physical reports room)
open HistoryDemandSurveyCm (mainFrame mainKeys)
open FifthOwnRationalPopulation (rationalCutoff)
open RetimedWideGeometryCm (degreeRate rationalCap)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6900000

abbrev keyCount {N : ℕ} (lo hi : ℕ) (main : List (Record N)) :=
  (WideMainDemandCm.primes lo hi main).length

def price {N : ℕ} (r : Rates) (q : ProbePlanNumbersCm.Query) (z : Reached N) (seed : T)
    (lo hi firstLo firstHi M : ℕ) (main : List (Record N)) : ℕ :=
  CofinalWideNativePrefixRateCm.price r q z.input seed (config r z) (physical r z) (reports r z)
    z.input.row.occurrence z.input.row.ordinal lo hi firstLo firstHi (room r z (keyCount lo hi main)) M main

theorem stockFit (r : Rates) {N lo hi p : ℕ} (z : Reached N) (main : List (Record N))
    (stock : hi≤rationalCutoff N) (key : p∈WideMainDemandCm.primes lo hi main) : p.size≤physical r z := by
  obtain ⟨ks,rows,seen⟩ := (BandDemandTargetMountCm.key_mem _ _).mp key
  have offered : p∈(CappedPrivateDescendantDemandCm.requests lo hi main).flatten :=
    List.mem_flatten.mpr ⟨ks,rows,seen⟩
  exact CofinalWideResidentGeometryCm.fits r z ((WideReachedErasureKeysCm.request_interval offered).2.1.trans stock)

theorem rate {X : ℕ → Type} {a : ℝ} (r : Rates) (rad : (r.rational:ℝ)=rationalCap)
    (lower : (95/100:ℝ)≤r.base) (upper : (r.base:ℝ)≤24/25)
    (eps : 0≤(r.reserve:ℝ)) (small : (r.reserve:ℝ)≤1/10000)
    (q : ∀ N, X N → ProbePlanNumbersCm.Query) (z : ∀ N, X N → Reached N) (seed : ∀ N, X N → T)
    (main : ∀ N, X N → List (Record N)) (lo hi firstLo firstHi M : Cost X) (literal : T)
    (sameQuery : ∀ N x,(q N x).N=N)
    (fixed : ∀ N x,PlannedCompactSetupCm.schedulePlan (WideEnumeratedContextPlanCm.attach (q N x) r) = literal)
    (degree : ∀ᶠ N : ℕ in atTop,∀ x,(resident (z N x)).d=ActualFieldDegree.degree (degreeRate r.base) N)
    (heightExact : ∀ᶠ N : ℕ in atTop,∀ x,(resident (z N x)).S.height=AuxiliaryPrintedScales.height (degreeRate r.base) N)
    (eligible : ∀ᶠ N : ℕ in atTop,∀ x,
      (WideReachedResidentRowCm.bad (z N x).input.row).natAbs.size≤N.size^3+1)
    (archive : Rate 0 (fun N x=>width (z N x).input.row.raw))
    (coefficient : Rate 0 (fun N x=>(z N x).input.row.B))
    (height : Rate 0 (fun N x=>(z N x).input.row.height.size))
    (geometry : Rate 0 (fun N x=>width (WideDirectContextBlockCm.payload (z N x).input (seed N x))))
    (occ : Rate 0 (fun N x=>(z N x).input.row.occurrence.size))
    (ord : Rate 0 (fun N x=>(z N x).input.row.ordinal.size))
    (stock : ∀ᶠ N : ℕ in atTop,∀ x,hi N x≤rationalCutoff N)
    (rows : Rate a (fun N x=>(main N x).length)) (frame : Rate 0 M)
    (measured : ∀ᶠ N : ℕ in atTop,∀ x,
      width (BandLowerDependenciesCm.bounds (lo N x) (hi N x))≤M N x ∧
      (main N x).length.size≤M N x ∧
      ∀ y∈main N x,width (mainFrame (firstLo N x) (firstHi N x) y)≤M N x ∧
        BitTape.Packing.Survey.wr (mainKeys (lo N x) (hi N x) y)≤M N x) :
    Rate (a+(r.base:ℝ)) (fun N x=>price r (q N x) (z N x) (seed N x)
      (lo N x) (hi N x) (firstLo N x) (firstHi N x) (M N x) (main N x)) := by
  let f := fun N x=>resident (z N x)
  let W := fun N x=>physical r (z N x)
  let count := fun N x=>keyCount (lo N x) (hi N x) (main N x)
  have positive : (0:ℝ)<r.base := (by norm_num : (0:ℝ)<95/100).trans_le lower
  obtain ⟨rational,screen,_,_⟩ := WideDirectReportGeometryCm.scheduled r rad lower upper eps small f (Rate.c 0) degree
  have levelRate := WideDirectScheduleRateCm.room_rate r rad lower upper eps small _ degree
  have wRate : Rate 0 W :=
    CofinalWideResidentGeometryCm.physical_rate r z positive archive coefficient height rational levelRate
  obtain ⟨_,_,reportRate,reportBound⟩ := WideDirectReportGeometryCm.scheduled r rad lower upper eps small f wRate degree
  have core := WideDirectSharpFareCm.search_rate r positive f wRate rational screen reportRate
  obtain ⟨demandCount,address,demandWork⟩ := CofinalWideDemandMeasureCm.rates main lo hi firstLo firstHi M rows frame measured
  have roomRate := CofinalWideResidentGeometryCm.room_rate r z count wRate rational occ ord demandCount
  have ready : ∀ᶠ N : ℕ in atTop,∀ x,WideDirectCoefficientCm.Ready (config r (z N x)) (W N x) := by
    filter_upwards [WideDirectScheduleRateCm.large r positive,heightExact,eligible] with N large heights admitted
    intro x
    exact CofinalWideResidentGeometryCm.ready r (z N x) (admitted x) (large (f N x) (heights x))
  have sized := ready.mono fun N yes x=>(CofinalWideResidentGeometryCm.original_ready r (z N x) (yes x)).sized
  have prepared := CofinalWidePrepareRateCm.prepare_rate r q (fun N x=>(z N x).input) seed W literal sameQuery
    (fun N x=>(z N x).modulus) fixed wRate archive geometry occ ord sized
  apply CofinalWideNativePrefixRateCm.rate r q (fun N x=>(z N x).input) seed (fun N x=>config r (z N x)) main W
    (fun N x=>reports r (z N x)) (fun N x=>(z N x).input.row.occurrence) (fun N x=>(z N x).input.row.ordinal)
    lo hi firstLo firstHi (fun N x=>room r (z N x) (count N x)) M prepared demandCount demandWork core address roomRate
  filter_upwards [ready,reportBound,stock] with N started report upperKey
  intro x
  refine ⟨started x,report x,fun p k=>stockFit r (z N x) (main N x) (upperKey x) k,?_,?_,?_,?_,?_⟩ <;>
    dsimp only [W,room,count,keyCount] <;> omega

end CofinalWideSharpPrefixRateCm

#print axioms CofinalWideSharpPrefixRateCm.rate
