/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideBilledRunCm
public import CofinalWideFirstHistoryCm
public import CofinalOddNarrowReachedClockCm
public import CofinalWideFirstNarrowScheduleCoverCm

@[expose] public section

/-! Concrete Wide + Odd-Narrow stage composition: the billed Wide run and
the first history install are packaged together, and the odd Narrow run is
paired with the compiled band coverage certificate. -/
noncomputable section
namespace Wave3GConcreteWideAndNarrowExecCm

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
open CofinalWinningDriverCm (Tape)
open CofinalWideUniformDemandAppendCm (write)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 7200000

local instance : DecidableEq Tape := Classical.decEq _

/-- Package the billed Wide run together with the first history install and
the survey receipt. -/
theorem wide_billed_and_history_install
    (r : Rates) (q : ProbePlanNumbersCm.Query) (x : WideReachedContextCodecCm.Input) (u : T)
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
    (cover : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b))
    (room : ℕ) (rs : List (WideNarrowReceiptCm.Receipt x.row.N))
    (m : Store Tape Cell)
    (raw : m CofinalWideFirstHistoryCm.rawSource=(Packing.batch WideNarrowReceiptCm.Receipt.signed rs).reverse)
    (context : m CofinalWideFirstHistoryCm.contextSource=TreeIO.tape (BandLowerDependenciesCm.bounds lo hi))
    (fit : ∀ r'∈rs,(WideNarrowHistoryCm.Job.mk lo hi r').room≤room) :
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
      last WideEnumeratedReachedPrefixCm.certificatePort=(frames (certificates xs)).reverse ∧
      CofinalWideFirstHistoryCm.install.Exec m
        (write m CofinalWideFirstHistoryCm.ledger
          ((WideNarrowHistoryCm.output lo hi rs).reverse++m CofinalWideFirstHistoryCm.ledger))
        (CofinalWideUniformDemandAppendCm.cost lo hi room rs) ∧
      (HistoryDemandLiveInputCm.bank
        (fun i=>if i=HistoryDemandLiveInputCm.mainLedger then
          (WideNarrowHistoryCm.output lo hi rs).reverse++
            (Packing.batch (HistoryDemandSurveyCm.mainFrame lo hi) main).reverse
          else [])
        (fun _=>[]) []) (.inl HistoryDemandLiveInputCm.mainLedger) =
        (Packing.batch (HistoryDemandSurveyCm.mainFrame lo hi)
          (main++rs.map WideNarrowReceiptCm.Receipt.record)).reverse := by
  intro plan c ps xs before after last
  obtain ⟨used,left,join,covers,run,rawOut,ruleOut,certOut⟩ :=
    CofinalWideBilledRunCm.reached r q x u wide geometry archive ready paid source main mask
      lo hi firstLo firstHi K stock sourceMain ctx count fitMain fair b cover
  refine ⟨used,left,join,covers,run,rawOut,ruleOut,certOut,
    CofinalWideFirstHistoryCm.extended lo hi room rs m raw context fit, ?_⟩
  simpa only [HistoryDemandLiveInputCm.bank, WideNarrowHistoryCm.output, Packing.batch,
    List.flatMap_append, List.reverse_append] using
    CofinalWideFirstHistoryCm.survey_receipt lo hi main rs

/-- Combine the odd Narrow execution with the compiled band coverage
certificate for the lower Main demands. -/
theorem odd_narrow_exec_and_cover
    (r : CofinalOddNarrowReachedClockCm.Reach)
    {B B' A : ℚ} {margin : ℝ} {steps : List RationalPeelingPlanCm.Step}
    (parameters : FixedCofinalParametersCm.Parameters)
    (base : RationalBandSpecsCm.value parameters.base = B')
    (chain : CoppersmithUnaryPeeling.PeelingChainValidAt B Coppersmith.kappa_u Coppersmith.eta_copp margin
      (steps.map RationalPeelingPlanCm.Step.real) B (103/100))
    (specs : List.Forall₂ (CofinalCommonBaseCm.carriesWithBase B A parameters.base)
      steps.reverse parameters.descending)
    (N : ℕ) (positive : 0<N)
    (covers : AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u B N ≤ LatePrivateCutoffs.units B' N)
    (main : List (CappedPrivateDescendantDemandCm.Record N))
    (bands : List (CofinalWideFirstNarrowScheduleCoverCm.Band main)) (hi : ℕ)
    (physical : let plan := CofinalCommonBaseCm.query parameters N positive
      bands.map CofinalWideFirstNarrowScheduleCoverCm.Band.job =
        ExactAuxJobListCm.jobs plan.numeric plan.bands) :
    CofinalOddNarrowRunCm.block.Exec r.input
        (CofinalOddNarrowRunCm.returned r.input (CofinalOddNarrowReachedClockCm.done r))
        (r.front ++ r.tail) (CofinalOddNarrowReachedClockCm.work r) ∧
      Draw.Covers r.fair 0 (r.front ++ r.tail) ∧
      ∀ p∈(CappedPrivateDescendantDemandCm.requests (LatePrivateCutoffs.units B' N) hi main).flatten,
        p ≤ AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103/100) N →
          PrivateCompletionMaskCm.covered (bands.flatMap CofinalWideFirstNarrowScheduleCoverCm.Band.certificates) p = true := by
  obtain ⟨run,cover⟩ := CofinalOddNarrowReachedClockCm.reached r
  exact ⟨run,cover,
    CofinalWideFirstNarrowScheduleCoverCm.actual parameters base chain specs N positive covers
      main bands hi physical⟩

end Wave3GConcreteWideAndNarrowExecCm

#print axioms Wave3GConcreteWideAndNarrowExecCm.wide_billed_and_history_install
#print axioms Wave3GConcreteWideAndNarrowExecCm.odd_narrow_exec_and_cover
