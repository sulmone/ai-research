/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideSharpPrefixRateCm

@[expose] public section

/-! The subexponential preparation and sharp Wide charge are the exact
bill of a physical run on the reached field and the original demand tape. -/
noncomputable section
namespace CofinalWideBilledRunCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open WideAuxNumericScheduleCm (Rates)
open WideDirectContextBlockCm (mounted)
open WideReachedQueueBookCm (Book outcome)
open WideReachedQueueArchiveCm (items Item rules certificates)
open WideReachedMainErasureCm (queueStart queueEnd exportStart exportEnd)
open PrivateCompletionDictionaryCm (frames)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open CofinalWideResidentGeometryCm (Reached physical reports room)
open CofinalWideSharpPrefixRateCm (keyCount price stockFit)
open FifthOwnRationalPopulation (rationalCutoff)

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 7200000

theorem reached (r : Rates) (q : ProbePlanNumbersCm.Query) (x : WideReachedContextCodecCm.Input) (u : T)
    (wide : Store WideDirectContextWireCm.Wide Cell)
    (geometry : wide WideDirectContextWireCm.geometryAt=tape (WideDirectContextBlockCm.payload x u))
    (archive : wide WideDirectContextWireCm.rowsAt=tape (WideReachedResidentRowCm.entry x.row))
    (ready : WideDirectCoefficientCm.Ready (mounted r x) (physical r ⟨x,rfl⟩))
    (paid : ∀ R,(mounted r x).field.Active R → WideDirectDescentCm.reportUnit (mounted r x) (physical r ⟨x,rfl⟩)*
      LateInternalGatePrices.genus R.child≤reports r (⟨x,rfl⟩ : Reached x.row.N))
    (source : Store WideMainDemandCm.Base Cell) (main : List (Record x.row.N))
    (mask : Store WideQualifiedMaskCm.Port Cell) (lo hi firstLo firstHi K : ℕ)
    (stock : hi≤rationalCutoff x.row.N)
    (sourceMain : source CappedPrivateDescendantBatchCm.descendantPort=(batch (mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo hi)≤K) (count : main.length.size≤K)
    (fitMain : ∀ a∈main,width (mainFrame firstLo firstHi a)≤K ∧ Survey.wr (mainKeys lo hi a)≤K ∧ mainFee lo hi a≤K)
    (fair : Stream) (b : Book (mounted r x) (WideMainDemandCm.primes lo hi main))
    (cover : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b)) :
    let plan := WideEnumeratedContextWireCm.saved q r
    let c := mounted r x
    let ps := WideMainDemandCm.primes lo hi main
    let xs := items x.row.occurrence x.row.ordinal ps (outcome c ps b)
    let before := WideReachedMainErasureCm.bank
      (queueStart c source lo hi x.row.occurrence x.row.ordinal) (exportStart []) mask
    let after := WideReachedMainErasureCm.bank
      (queueEnd c source lo hi x.row.occurrence x.row.ordinal main xs) (exportEnd xs) mask
    let last := WideEnumeratedReachedPrefixCm.bank (WideEnumeratedContextWireCm.done r wide x plan) after
    ∃ used left,
      MainInternalFreshTape.toList _ b=used++left ∧ Draw.Covers fair 0 used ∧
      WideEnumeratedReachedPrefixCm.block.Exec
        (WideEnumeratedReachedPrefixCm.bank (WideEnumeratedContextWireCm.start wide x plan)
          (WideEnumeratedReachedPrefixCm.vacant before))
        last used (price r q ⟨x,rfl⟩ u lo hi firstLo firstHi K main) ∧
      last WideEnumeratedReachedPrefixCm.rawPort=(batch Item.raw xs).reverse ∧
      last WideEnumeratedReachedPrefixCm.rulePort=OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules xs) ∧
      last WideEnumeratedReachedPrefixCm.certificatePort=(frames (certificates xs)).reverse := by
  let z : Reached x.row.N := ⟨x,rfl⟩
  let ps := WideMainDemandCm.primes lo hi main
  let W := physical r z
  let B := room r z ps.length
  let alg := reports r z
  have fits : ∀ p∈ps,p.size≤W := fun _ key=>stockFit r z main stock key
  have archiveRoom := WideDirectArchiveRoomsCm.book ready alg B x.row.occurrence paid
    (show W≤B by dsimp only [B,room]; omega) (show 2≤B by dsimp only [B,room]; omega)
    (show x.row.occurrence.size≤B by dsimp only [B,room,z]; omega)
    (show WideDirectDescentCm.area (mounted r x) W (WideDirectDescentCm.depth (mounted r x))≤B by
      change WideDirectDescentCm.area (CofinalWideResidentGeometryCm.config r z) W
        (WideDirectDescentCm.depth (CofinalWideResidentGeometryCm.config r z))≤B
      dsimp only [B,room,W]
      omega)
    ps fits x.row.ordinal (show (x.row.ordinal+ps.length).size≤B by dsimp only [B,room,z]; omega) b
  exact WideEnumeratedReachedPrefixCm.reached r q x u wide geometry archive W alg ready.sized ready.childLabels
    paid source main mask lo hi firstLo firstHi (WideDirectArchiveRoomsCm.room B) K
    sourceMain ctx count fitMain fits fair b cover archiveRoom

end CofinalWideBilledRunCm

#print axioms CofinalWideBilledRunCm.reached
