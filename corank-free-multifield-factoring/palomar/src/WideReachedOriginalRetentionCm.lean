/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedOriginalTapeCm
public import WideReachedSourceTailCm

@[expose] public section

/-! Finish the source-to-retention transfer on the literal original
wide field law. The remaining analytic inputs are the per-frame
reached losses on one consistently mounted field. -/
noncomputable section
namespace WideReachedOriginalRetentionCm

open Filter Real BitTape FiniteExpectation IntegerInputScales FifthIncoming
open RelaxedDispatchCm (Mount)
open WideReachedTreeDebitCm (Resident Good)
open CappedPrivateDescendantDemandCm (Record requests)
open PrivateCompletionMaskCm (Certificate covered)
open WideReachedOriginalTapeCm (Raw law reached)
open WideReachedErasureRawMixCm (minimum)
open MainInternalDepthFirst (budgetScale)
open WideReachedSuffixDebitCm (Compatible added total)
open BitAuxiliaryNumberSchedule (Frame)
open LateAuxiliaryRowDebit (factor seed)
open scoped Classical

set_option maxRecDepth 26000
set_option maxHeartbeats 5100000

theorem mask (depth : ℕ) {T : ℝ} (positiveT : 0<T) :
    ∀ᶠ N : ℕ in atTop,∀ n M base top lower occurrence ordinal want margin : ℕ,
      ∀ (large : 64≤N.size) (env : 0<envSize M) (main : List (Record N))
        (keep : ℕ→ℕ→List (Option ℤ)→Prop) (mount : ℕ→ℕ→List (Option ℤ)→Mount N)
        (narrow : Raw→List Certificate) (report : Raw→List Bool),
      let P := law N n M large env
      let selected := reached keep mount
      let u := AuxiliaryActualRootLaw.sampler N large
      let hi := FifthOwnRationalPopulation.rationalCutoff N
      let ps := WideMainDemandCm.primes top hi main
      let qs := (requests lower hi main).flatten
      ∀ (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (rows : List Frame),
      (∀ a∈P.support,¬LaterBandTargetLatchCm.missed (report a)) →
      (∀ a∈P.support,∀ c,selected a=some c → Resident c) →
      0 < margin → want+margin≤(MainOutcomeBitsCm.flags main).count true →
      (∀ a∈P.support,∀ p,HistoryDemandClosureCm.MainOffered main p → lower<p → p≤top → covered (narrow a) p=true) →
      (∀ a∈P.support,∀ c,selected a=some c →
        ∀ p∈ps,ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p=true) →
      Compatible base rows → rows.length=depth+1 →
      (∀ R rs,(R::rs) <:+ rows →
        added (M:=M) u f mount R rs≤factor N*(seed N+sqrt (total (M:=M) base u f mount rs))) →
      (∀ p∈ps,AuxiliaryCleanTape.tapeMean u M (n+2) (fun Q r xs=>
        let c := mount Q r xs
        if keep Q r xs ∧ ¬Good c (.source p) (c.field.S.first::c.field.S.tail) then 1 else 0)≤
          factor N*(seed N+sqrt (total (M:=M) base u f mount rows))) →
      P.mean (minimum selected ps occurrence ordinal narrow report main lower hi want)≤
        (qs.length:ℝ)*((D N)^(-T)+1/(budgetScale N:ℝ))/margin := by
  filter_upwards [WideReachedSourceTailCm.eventual depth positiveT,IntegerInputScales.geometry] with N tail geo
  intro n M base top lower occ ord want margin large env main keep mount narrow report P selected u hi ps qs
    f rows clear resident pos enough completed live compatible length subtree source
  apply WideReachedErasureRawMixCm.below P selected occ ord top lower want margin main narrow report clear resident
    pos enough completed live ((D N)^(-T)) (Real.rpow_nonneg (zero_le_one.trans geo.1) _)
  intro p present
  rw [show P.mean (WideReachedErasureRawMixCm.bad selected p)=
    AuxiliaryCleanTape.tapeMean u M (n+2) (fun Q r xs=>
      let c := mount Q r xs
      if keep Q r xs ∧ ¬Good c (.source p) (c.field.S.first::c.field.S.tail) then 1 else 0) from
      WideReachedOriginalTapeCm.bad_exact n M p large env keep mount]
  exact tail n M base u f mount rows compatible length subtree _ (source p present)

end WideReachedOriginalRetentionCm

#print axioms WideReachedOriginalRetentionCm.mask
